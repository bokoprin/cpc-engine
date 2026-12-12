# cpc-engine 第2回実装指示書

第1回の採点環境を固定し、解析エンジンの誤接続、C++抽出失敗、診断の見逃しを直してください。修正前後を同じ入力で比較し、再現可能な差分を提出してください。未達でも結果を残し、原因と残件を明示してください。

## 1. 開始点

- リポジトリは https://github.com/bokoprin/cpc-engine 。この文書を含む main から専用ブランチを切り、最初に開始SHAと作業ツリーの状態を保存する。実装・採点の基準コミットは 1918704ffcf704a43d092ac67452bf46fad9677e。文書しか変わっていなければ同じ測定条件。
- Gemini提出の旧6パッチは fd280e4 までで取り込み済み。旧ZIPの full.patch は再適用しない。後続の 1396841 は厳格なClang抽出、1918704 は採点一式。前回VM停止直前の未提出変更は未検証。
- scripts/accuracy のGitツリーは c2b49b4d105005159be1e671017654a1e5b0bbdc。採点器・参照生成器・入力・閾値は固定し、追加テストを製品側の tests などに置く。採点器に疑義があれば再現例と理由を別紙に残す。
- OSS名、特定関数名、ファイル名、行、変数名で解析結果を調整しない。失敗を分母から除外しない。解析対象の縮小、クラッシュする構文の一律無視、警告の一律抑制は禁止。
- 次に予定する独立評価用のOSSを選定・使用しない。今回の23件と診断試験はすべて開発用。Joern超え、商用精度達成、総合達成率はこの試験だけでは判定しない。

## 2. 作業方法

Google Drive に cpc-round2-start-20261212.zip がある場合は、展開先で次を実行すれば GitHub と23件の入力アーカイブを再取得せずに開始できる。Rust依存やシステムライブラリは別途必要。GitHubから開始する場合は通常どおり clone してリポジトリに移動する。

~~~bash
sha256sum -c SHA256SUMS
git clone -b main ./cpc-engine.bundle engine
export CPC_ARCHIVES="$PWD/archives"
cd engine
~~~

LinuxまたはWSL、Python 3.12、Clang/LLVM 18。前提は [採点環境の説明](../scripts/accuracy/README.md) に従う。まず次を実行する。出力先は毎回新しくし、同じ作業中はアーカイブ用キャッシュを共有できる。

~~~bash
set -eu
BASE=$(git rev-parse HEAD)
git status --short
git rev-parse HEAD:scripts/accuracy
git switch -c fix/round2-accuracy
WORK=$(mktemp -d)
export LLVM_CONFIG=llvm-config-18 RAYON_NUM_THREADS=4
if [ -n "${CPC_ARCHIVES:-}" ]; then
  mkdir -p "$HOME/.cache/cpc-corpus"
  cp -n "$CPC_ARCHIVES"/*.tar.gz "$HOME/.cache/cpc-corpus/"
fi
export CARGO_TARGET_DIR="$WORK/target"
export CPG_CLANG_EXTRACT="$CARGO_TARGET_DIR/accuracy/cpg-clang-extract"
printf '%s\n' "$BASE" > "$WORK/base.sha"
bash scripts/accuracy/run.sh --suite smoke --out "$WORK/smoke"
~~~

確認したい範囲だけ繰り返せる。Rust変更後はCLIを、C++抽出器変更後は抽出器を必ず再ビルドする。次の関数は上記と同じシェルで使う。

~~~bash
check_accuracy() {
  python3 scripts/accuracy/run.py --cli "$CARGO_TARGET_DIR/release/cpg-cli" \
    --extractor "$CPG_CLANG_EXTRACT" --oracle "$CARGO_TARGET_DIR/accuracy/oracle" \
    --suite "$1" --out "$WORK/$2"
}
if ! check_accuracy probes probes-before; then
  cat "$WORK/probes-before/summary.json"
fi
~~~

初期状態の probes は order と callback で失敗する。全件実行の all には zlib_branch も含む。診断は diag、追加OSSは oss、固定3件は fixed。未完了の場合は各対象の error.log、graph/cli.log、graph.oracle.log を確認。出力なしや RUNNING は採点完了と扱わない。

## 3. 実装順と合格条件

### P0　同名の内部関数と処理順序

1. order の one.c と two.c はそれぞれ a/common.h、b/common.h の static inline same を参照する。実行結果は11、22。現状は2本の正しい辺に誤接続1本が混ざり、順序で誤接続先が入れ替わる。
2. 両方の Clang USR が c:common.h@F@same となる。crates/cpg-analysis/src/linker.rs の usr_fn_defs、call_node_usr、intra_call_target、抽出器の emit_usr を確認。内部リンケージは翻訳単位と正規化したファイル識別子で区別し、局所的に確定した宛先に他の翻訳単位の候補を足さない。外部関数の翻訳単位間接続を保つ。
3. 正順・逆順と冷キャッシュ・再利用の4条件で one → a、two → b の2辺のみを確認する。件数だけで判定しない。別名の内部関数と外部関数を含む追加の恒久試験も残す。

### P1　C++抽出の完走と定義・呼び出し精度

1. nlohmann_json 1件、rapidjson 2件、simpleini 1件の計4翻訳単位で抽出器が異常終了した。strict実行の未完了ログを確認し、縮小例を作成。依存テンプレートでのCFG生成が前回の原因仮説。抽出器の戻り値0、Clang全件成功、定義・呼び出しの正しさをすべて確認する。
2. fmt は37/79。compile_string_to_view と ignore_unused が各13件欠落。ラムダ、暗黙変換、テンプレート実体化を抽出・リンクに分けて調べる。cpp-httplib のラムダ内 set_content も確認。snappy の3件と box2d の1件も残件を報告。
3. 3件のクラッシュだけ解消し各満点でも旧方式の平均は94.32%。C++ 10件完走、直接呼び出しF1の単純平均98%以上、ヘッダー定義再現率の単純平均98%以上、Snappy実行先の捕捉95%以上を満たす。C 10件は99%以上、今回の満点から低下した箇所は個別に調査。

### P2　状態追跡、コールバック、分岐

1. callback の呼び出し順は first → second → first。現状は3回とも first。単一の代入先が確定すれば古い値を置換し、別名や複数経路がある場合は可能な値を合流させる。呼び出し地点ごとの正解集合で比較する。単純な全候補の和集合は不合格。
2. 構造体フィールド経由の登録・再登録・リセットと別オブジェクト分離を独自の恒久試験に追加。cJSON、zlib、TinyXML-2 の14件を維持する。
3. zlib deflate.c の1185行ではレベル0は直前の分岐で除外済み。間接候補は deflate_fast、deflate_slow の2件。値域をテーブル参照まで追う一般的な処理で deflate_stored の混入を解消する。

### P3　診断

- まずNULL参照の見逃し15件。代入、添字、分岐のない経路を区別して調べる。続いてゼロ除算、解放後使用の見逃しを減らす。各修正には対応する安全なケースを含める。
- 主な基準はゼロ除算25/30、NULL参照15/30、解放後使用18/24、二重解放6/6。各ルールで適合率・再現率とも95%以上、改名前後の変化0件。ルールと原因行を一致させる。17パターンの反復を90種類の独立問題と呼ばない。
- 固定試験は10.0点、両プロファイル12/12組、Fuzzyの非退行、キャッシュの切替・旧形式拒否を維持する。TUSHARD6のファイル表と互換性も文書に残す。

## 4. 最終検証と提出

各項目を別コミットに分ける。VM停止に備えて節目ごとにパッチとログを永続領域へ保存する。次の最終検証は終了値も記録し、失敗した場合も証跡を保管する。

~~~bash
git diff --exit-code "$BASE" -- scripts/accuracy
git status --short
git rev-parse HEAD > "$WORK/head.sha"
rc=0
bash scripts/accuracy/run.sh --suite all --out "$WORK/final" > "$WORK/all.log" 2>&1 || rc=$?
echo "$rc" > "$WORK/all.exit"
test -f "$WORK/final/summary.json"
python3 scripts/accuracy/pack.py "$WORK/final" "$WORK/accuracy.zip"
test_rc=0
cargo test --locked --release --workspace --all-features --no-fail-fast > "$WORK/cargo.log" 2>&1 || test_rc=$?
echo "$test_rc" > "$WORK/cargo.exit"
git format-patch --stdout "$BASE"..HEAD > "$WORK/round2.patch"
git diff --check "$BASE"..HEAD
sha256sum "$WORK/accuracy.zip" "$WORK/round2.patch"
~~~

提出物は round2.patch、accuracy.zip、base.sha、head.sha、両ログと終了値、日本語の REPORT.md。変更点、未達、再現コマンド、各ルールと各OSSの修正前後、残る未完了ファイル、実行時間・最大メモリ、採点器の変更有無を記載。Google Driveの gemini に新しい名前で保存する。既存証跡を上書きしない。mainへの統合と新しい独立試験はレビュー側で行う。
