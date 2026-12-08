//! Runtime-dispatched SIMD kernels (AVX-512BW / AVX2 / Scalar) for SoA column scans.

use crate::format::NodeId;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum SimdLevel {
    Avx512Bw,
    Avx2,
    Scalar,
}

impl SimdLevel {
    pub fn detect() -> Self {
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("avx512bw")
                && std::arch::is_x86_feature_detected!("avx512f")
            {
                return Self::Avx512Bw;
            }
            if std::arch::is_x86_feature_detected!("avx2") {
                return Self::Avx2;
            }
        }
        Self::Scalar
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Avx512Bw => "AVX-512BW",
            Self::Avx2 => "AVX2",
            Self::Scalar => "Scalar",
        }
    }
}

/// Counts occurrences of `needle` in `data` using the widest available SIMD ISA.
#[inline]
pub fn count_u8(data: &[u8], needle: u8) -> usize {
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx512bw")
            && std::arch::is_x86_feature_detected!("avx512f")
        {
            // SAFETY: CPU feature checked above.
            return unsafe { count_u8_avx512(data, needle) };
        }
        if std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: CPU feature checked above.
            return unsafe { count_u8_avx2(data, needle) };
        }
    }
    count_u8_scalar(data, needle)
}

/// Appends `NodeId(base + idx)` for every `idx` where `data[idx] == needle`.
#[inline]
pub fn filter_u8_indices(data: &[u8], needle: u8, base: u32, out: &mut Vec<NodeId>) {
    assert!(
        u64::from(base).saturating_add(data.len() as u64) <= u64::from(u32::MAX),
        "filter_u8_indices: base ({}) + data.len() ({}) exceeds u32::MAX",
        base,
        data.len()
    );
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx512bw")
            && std::arch::is_x86_feature_detected!("avx512f")
        {
            // SAFETY: CPU feature checked above.
            unsafe { filter_u8_avx512(data, needle, base, out) };
            return;
        }
        if std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: CPU feature checked above.
            unsafe { filter_u8_avx2(data, needle, base, out) };
            return;
        }
    }
    filter_u8_scalar(data, needle, base, out);
}

#[inline]
fn count_u8_scalar(data: &[u8], needle: u8) -> usize {
    data.iter().filter(|&&b| b == needle).count()
}

#[inline]
fn filter_u8_scalar(data: &[u8], needle: u8, base: u32, out: &mut Vec<NodeId>) {
    for (i, &b) in data.iter().enumerate() {
        if b == needle {
            out.push(NodeId(base + i as u32));
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn count_u8_avx2(data: &[u8], needle: u8) -> usize {
    use std::arch::x86_64::*;

    let ptr = data.as_ptr();
    let len = data.len();
    let mut i = 0usize;
    let mut count = 0usize;
    let v_needle = _mm256_set1_epi8(needle as i8);

    while i + 128 <= len {
        let m0 = _mm256_movemask_epi8(_mm256_cmpeq_epi8(
            _mm256_loadu_si256(ptr.add(i) as *const __m256i),
            v_needle,
        )) as u32;
        let m1 = _mm256_movemask_epi8(_mm256_cmpeq_epi8(
            _mm256_loadu_si256(ptr.add(i + 32) as *const __m256i),
            v_needle,
        )) as u32;
        let m2 = _mm256_movemask_epi8(_mm256_cmpeq_epi8(
            _mm256_loadu_si256(ptr.add(i + 64) as *const __m256i),
            v_needle,
        )) as u32;
        let m3 = _mm256_movemask_epi8(_mm256_cmpeq_epi8(
            _mm256_loadu_si256(ptr.add(i + 96) as *const __m256i),
            v_needle,
        )) as u32;
        count += (m0.count_ones() + m1.count_ones() + m2.count_ones() + m3.count_ones()) as usize;
        i += 128;
    }
    while i + 32 <= len {
        let m = _mm256_movemask_epi8(_mm256_cmpeq_epi8(
            _mm256_loadu_si256(ptr.add(i) as *const __m256i),
            v_needle,
        )) as u32;
        count += m.count_ones() as usize;
        i += 32;
    }
    count + count_u8_scalar(&data[i..], needle)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn filter_u8_avx2(data: &[u8], needle: u8, base: u32, out: &mut Vec<NodeId>) {
    use std::arch::x86_64::*;

    let ptr = data.as_ptr();
    let len = data.len();
    let mut i = 0usize;
    let v_needle = _mm256_set1_epi8(needle as i8);

    while i + 32 <= len {
        let mut mask = _mm256_movemask_epi8(_mm256_cmpeq_epi8(
            _mm256_loadu_si256(ptr.add(i) as *const __m256i),
            v_needle,
        )) as u32;
        let chunk_base = base + i as u32;
        while mask != 0 {
            let tz = mask.trailing_zeros();
            out.push(NodeId(chunk_base + tz));
            mask &= mask - 1;
        }
        i += 32;
    }
    filter_u8_scalar(&data[i..], needle, base + i as u32, out);
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512bw")]
unsafe fn count_u8_avx512(data: &[u8], needle: u8) -> usize {
    use std::arch::x86_64::*;

    let ptr = data.as_ptr();
    let len = data.len();
    let mut i = 0usize;
    let mut count = 0usize;
    let v_needle = _mm512_set1_epi8(needle as i8);

    while i + 256 <= len {
        let m0 = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(ptr.add(i) as *const _), v_needle);
        let m1 = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(ptr.add(i + 64) as *const _), v_needle);
        let m2 = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(ptr.add(i + 128) as *const _), v_needle);
        let m3 = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(ptr.add(i + 192) as *const _), v_needle);
        count += (m0.count_ones() + m1.count_ones() + m2.count_ones() + m3.count_ones()) as usize;
        i += 256;
    }
    while i + 64 <= len {
        let m = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(ptr.add(i) as *const _), v_needle);
        count += m.count_ones() as usize;
        i += 64;
    }
    count + count_u8_scalar(&data[i..], needle)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512bw")]
unsafe fn filter_u8_avx512(data: &[u8], needle: u8, base: u32, out: &mut Vec<NodeId>) {
    use std::arch::x86_64::*;

    let ptr = data.as_ptr();
    let len = data.len();
    let mut i = 0usize;
    let v_needle = _mm512_set1_epi8(needle as i8);

    while i + 64 <= len {
        let mut mask =
            _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(ptr.add(i) as *const _), v_needle);
        let chunk_base = base + i as u32;
        while mask != 0 {
            let tz = mask.trailing_zeros();
            out.push(NodeId(chunk_base + tz));
            mask &= mask - 1;
        }
        i += 64;
    }
    filter_u8_scalar(&data[i..], needle, base + i as u32, out);
}
