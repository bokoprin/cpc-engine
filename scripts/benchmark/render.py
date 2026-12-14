def _esc(text):
    return str(text).replace("\\", "\\\\").replace("|", "\\|").replace("\n", "<br>")


def _pct(value):
    return "未集計" if value is None else f"{value * 100:.4f}%"


def markdown(report):
    lines = [f"# CPC-Engine 評価　{_esc(report.get('suite', ''))}", ""]
    if report.get("suite") == "commercial":
        lines.append(f"**商用受入判定**　{_esc(report.get('release', '未集計'))}")
        lines.append("")
        lines.append(f"**開発回帰試験**　{_esc(report.get('status', '不明'))}")
    else:
        lines.append(f"**判定**　{_esc(report.get('status', '不明'))}")
    lines.append("")

    lines.append("回帰試験と独立評価を区別します。INCOMPLETE は未測定または資料不足を示します。")
    lines.append("")
    lines.append("## チェック結果")
    lines.append("")
    lines.append("| チェック名 | 結果 |")
    lines.append("| --- | --- |")
    checks = report.get("checks") or {}
    if checks:
        for name, ok in checks.items():
            status = "PASS" if ok is True else "FAIL" if ok is False else "INCOMPLETE"
            lines.append(f"| {_esc(name)} | {status} |")
    else:
        lines.append("| (なし) | - |")
    lines.append("")

    lines.extend(["## 商用受入判定　"+report.get("release","未集計"),""])
    for name, ok in report.get("release_checks",{}).items():
        verdict = "PASS" if ok is True else "FAIL" if ok is False else "INCOMPLETE"
        lines.append(f"- {_esc(name)}　{verdict}")
    lines.append("")
    lines.append("## セクション集計")
    lines.append("")
    for sec_name, sec in (report.get("sections") or {}).items():
        lines.append(f"### {_esc(sec_name)}")
        lines.append("")
        groups = sec.get("groups") or {}
        if groups:
            lines.append("| グループ | total | valid | macro | micro | minimum | zero_fill | macro_recall |")
            lines.append("| --- | --- | --- | --- | --- | --- | --- | --- |")
            for g_name, g in groups.items():
                g = g or {}
                row = [_esc(g_name), str(g["total"]), str(g["valid"])]
                row.extend(_pct(g.get(k)) for k in ("macro","micro","minimum","zero_fill","macro_recall"))
                lines.append("| " + " | ".join(row) + " |")
            lines.append("")
        if "median_seconds" in sec:
            lines.extend(["|モード|初回の中央値（秒）|再解析の中央値（秒）|打ち切り（初回）|",
                          "|---|---:|---:|---:|"])
            for m, values in sec["median_seconds"].items():
                lines.append(f"|{m}|{values['cold']:.3f}|{values['warm']:.3f}|{sec['cutoffs'][m]}|")
            lines.append("")
        if "totals" in sec:
            t = sec["totals"]
            lines.append(f"翻訳単位 {t['tus']}、探索打ち切り {t['cutoffs']}、未解決の間接呼び出し {t['unresolved']} / {t['sites']}。")
        for n,v in sec.get("projects",{}).items():
            q = v.get("quality", {})
            stat = (f"、打ち切り {q['budget']['cutoffs']}、未解決 {q['unresolved_indirect']}/{q['indirect_sites']}"
                    if q else "")
            work = q.get("budget", {}).get("path_5_work", {})
            if work:
                stat += f"、旧上限超過 {work['extended_queries']}、訪問上限による省略 {work['visit_cap_skips']}"
                if "visit_limited_queries" in work:
                    stat += (f"、省略があった探索 {work['visit_limited_queries']}/{work['queries']}"
                             f"、1探索あたり最大 {work['max_skips_per_query']}回")
            lines.append(f"- {_esc(n)}　" + (_esc(v['error']) if 'error' in v else
                         f"直接F1 {_pct(v['direct']['f1'])}、ヘッダー再現率 {_pct(v['headers']['recall'])}{stat}"))
        for n,v in sec.get("metrics",{}).items():
            lines.append(f"- {_esc(n)}　TP {v['tp']} / FP {v['fp']} / FN {v['fn']}")
        if "dispatch" in sec:
            v = sec["dispatch"]
            lines.append(f"一致 {v['tp']}、余分 {v['fp']}、欠落 {v['fn']}。")
        lines.append("")
        if sec.get("error") is not None:
            lines.append(f"エラー　{_esc(sec['error'])}")
            lines.append("")

    lines.append("## 入力と実行ファイルのSHA-256")
    lines.append("")
    binaries = report.get("binaries") or {}
    if binaries:
        for name, sha in binaries.items():
            lines.append(f"- {_esc(name)}　`{_esc(sha)}`")
    else:
        lines.append("（なし）")
    lines.append("")
    return "\n".join(lines)
