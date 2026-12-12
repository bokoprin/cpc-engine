"""Pinned translation units and generated inputs for the development corpus."""

from pathlib import Path


def build_c_cc(name, d: Path):
    flags = ["clang", "-std=gnu11", "-O2", f"-I{d}"]
    files = []
    if name == "parson":
        files = [d / "parson.c"]
    elif name == "picohttpparser":
        files = [d / "picohttpparser.c"]
    elif name == "http-parser":
        files = [d / "http_parser.c"]
    elif name == "xxHash":
        files = [d / "xxhash.c", *sorted((d / "cli").glob("*.c"))]
    elif name == "BLAKE3":
        cdir = d / "c"
        flags.extend(
            [
                f"-I{cdir}",
                "-DBLAKE3_NO_SSE2",
                "-DBLAKE3_NO_SSE41",
                "-DBLAKE3_NO_AVX2",
                "-DBLAKE3_NO_AVX512",
            ]
        )
        files = [cdir / "blake3.c", cdir / "blake3_dispatch.c", cdir / "blake3_portable.c"]
    elif name == "tiny-AES-c":
        files = [d / "aes.c"]
    elif name == "btree.c":
        files = [d / "btree.c"]
    elif name == "mjson":
        files = [d / "src" / "mjson.c"]
        flags.append(f"-I{d / 'src'}")
    elif name == "miniz":
        files = [d / "miniz.c", d / "miniz_tdef.c", d / "miniz_tinfl.c", d / "miniz_zip.c"]
        # Static library build, no shared-library visibility decorations.
        (d / "miniz_export.h").write_text("#pragma once\n#define MINIZ_EXPORT\n")
    elif name == "libtommath":
        files = sorted(f for f in d.glob("bn_*.c") if f.is_file())
        if not files:
            files = sorted(
                f
                for f in d.glob("*.c")
                if f.is_file() and "test" not in f.name and "demo" not in f.name
            )
    return files, flags


def build_cpp_cc(name, d: Path):
    flags = ["clang++", "-std=c++17", "-O2"]
    files = []
    if name == "snappy":
        # Generate standard Linux snappy-stubs-public.h & config.h from .in
        in_h = (d / "snappy-stubs-public.h.in").read_text()
        out_h = in_h
        for k, v in [
            ("@HAVE_SYS_UIO_H_01@", "1"),
            ("@SNAPPY_MAJOR@", "1"),
            ("@SNAPPY_MINOR@", "2"),
            ("@SNAPPY_PATCHLEVEL@", "1"),
            ("${HAVE_SYS_UIO_H_01}", "1"),
            ("${SNAPPY_MAJOR}", "1"),
            ("${SNAPPY_MINOR}", "2"),
            ("${SNAPPY_PATCHLEVEL}", "1"),
        ]:
            out_h = out_h.replace(k, v)
        (d / "snappy-stubs-public.h").write_text(out_h)
        (d / "config.h").write_text(
            "#define HAVE_STDDEF_H 1\n#define HAVE_STDINT_H 1\n#define HAVE_SYS_UIO_H 1\n#define HAVE_UNISTD_H 1\n#define HAVE_BUILTIN_CTZ 1\n#define HAVE_BUILTIN_EXPECT 1\n"
        )
        flags.extend([f"-I{d}", "-DHAVE_CONFIG_H"])
        files = [
            d / "snappy.cc",
            d / "snappy-sinksource.cc",
            d / "snappy-stubs-internal.cc",
            d / "snappy-c.cc",
        ]
    elif name == "fmt":
        flags.extend([f"-I{d / 'include'}"])
        files = [d / "src" / "format.cc", d / "src" / "os.cc"]
    elif name == "nlohmann_json":
        flags.extend([f"-I{d / 'single_include'}", f"-I{d / 'include'}"])
        drv = d / "eval_driver.cpp"
        drv.write_text("""#include <nlohmann/json.hpp>
#include <string>
using nlohmann::json;
int use_json(const std::string& s) {
    json j = json::parse(s);
    j["added"] = 42;
    std::string out = j.dump();
    return static_cast<int>(out.size()) + j.value("added", 0);
}
""")
        files = [drv]
    elif name == "rapidjson":
        flags.extend([f"-I{d / 'include'}"])
        ex = d / "example" / "simpledom" / "simpledom.cpp"
        ex2 = d / "example" / "tutorial" / "tutorial.cpp"
        files = [ex, ex2]
    elif name == "doctest":
        flags.extend([f"-I{d / 'doctest'}", "-DDOCTEST_CONFIG_IMPLEMENT"])
        drv = d / "eval_driver.cpp"
        drv.write_text("""#include "doctest.h"
TEST_CASE("basic") { CHECK(1 + 1 == 2); }
int run_tests(int argc, char** argv) {
    doctest::Context ctx;
    ctx.applyCommandLine(argc, argv);
    return ctx.run();
}
""")
        files = [drv]
    elif name == "CLI11":
        flags.extend([f"-I{d / 'include'}"])
        ex = d / "examples" / "simple.cpp"
        if ex.exists():
            files = [ex]
        else:
            drv = d / "eval_driver.cpp"
            drv.write_text(
                '#include "CLI/CLI.hpp"\nint run_cli(int argc, char** argv){ CLI::App app{"demo"}; int x=0; app.add_option("-x", x); app.parse(argc, argv); return x; }\n'
            )
            files = [drv]
    elif name == "cpp-httplib":
        flags.extend([f"-I{d}"])
        drv = d / "eval_driver.cpp"
        drv.write_text("""#include "httplib.h"
int make_srv() {
    httplib::Server svr;
    svr.Get("/hi", [](const httplib::Request&, httplib::Response& res) {
        res.set_content("ok", "text/plain");
    });
    return svr.is_running() ? 1 : 0;
}
""")
        files = [drv]
    elif name == "argparse":
        flags.extend([f"-I{d / 'include'}"])
        drv = d / "eval_driver.cpp"
        drv.write_text("""#include <argparse/argparse.hpp>
int parse_args(int argc, char** argv) {
    argparse::ArgumentParser p("app");
    p.add_argument("--num").default_value(1).scan<'i', int>();
    p.parse_args(argc, argv);
    return p.get<int>("--num");
}
""")
        files = [drv]
    elif name == "simpleini":
        flags.extend([f"-I{d}"])
        drv = d / "eval_driver.cpp"
        drv.write_text("""#include "SimpleIni.h"
int use_ini(const char* data) {
    CSimpleIniA ini;
    ini.SetUnicode();
    SI_Error rc = ini.LoadData(data);
    const char* v = ini.GetValue("sec", "key", "def");
    return (rc == SI_OK && v) ? 1 : 0;
}
""")
        files = [drv]
    elif name == "box2d":
        flags.extend([f"-I{d / 'include'}", f"-I{d / 'src'}"])
        files = sorted((d / "src").rglob("*.cpp"))

    return files, flags
