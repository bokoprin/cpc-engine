# 工程4.7　間接呼び出しの内訳と照合

解析時に CLI は `dispatch-sites.ndjson` に間接呼び出しを1ノード1行で記録する。各行に翻訳単位（tu）、展開先のファイル（file）、開始バイト位置（offset）、長さ（length）、ノード番号（node）、分類（kind）、候補の有無（resolved）を含む。番号は同一実行のグラフとの照合用。ヘッダー内の式は翻訳単位ごとに数えられる。同じ開始位置でも、例えば `obj.get().size()` は内側と外側の2呼び出しになる。

analysis-quality.json の dispatch_counts に種類別の total と unresolved を出力する。合計は従来の indirect_sites と unresolved_indirect に一致する。resolved は INDIRECT_CALL 辺が1本以上あることだけを表し、候補の正しさを保証しない。

| kind | Clang で確認したこと |
| --- | --- |
| dependent | 呼び出し式か呼び出される式が型依存、または名前解決前のオーバーロードや依存名。具体化した呼び出しと同じソース位置を共有することがある |
| virtual | Clang が仮想メソッドと認識。受信側が確定している場合も含む |
| parameter | 仮引数への参照 |
| static_storage | グローバルまたは静的な記憶域の変数への参照 |
| local | その他の変数への参照 |
| member | メンバー式 |
| index | 配列添字式 |
| expression | 上記以外の式。例として関数が返した関数ポインタ |
| unknown | 旧抽出器や Fuzzy などで分類情報がない場合 |

TUSHARD6 の CallSiteMeta は56バイトを維持し、オフセット49の予約領域を使用する。古いキャッシュを再利用しないようキーを更新した。CLI と抽出器は対で更新する。

## 固定入力との突き合わせ

評価の前提とパネルの作り方は [評価手順](README.md) を参照。解析時と同じチェックアウトとコンパイル DB を用意する。

```bash
b=scripts/benchmark
bash "$b/build-oracle.sh" "$PWD/dispatch-ref"
python3 -B "$b/dispatch_audit.py" plan.json results/panel "$PWD/dispatch-ref" audit
```

- 参照側は別の Clang AST 走査で種類と個数を記録する。Clang に共通する誤りは検出できない。実行時の正例は [観測試験](OBSERVED.md) で別途確認する。
- Neo4j CSV の DYNAMIC_DISPATCH から抽出器のインラインアセンブリ用疑似ノードを除き、全件数・未解決数を検査する。照合には翻訳単位、ファイル、開始位置、種類を使い、各参照レコードは1回まで使う。参照側にだけある間接式は reference-only.json に残す。余りがある場合や旧版で式分類がない場合は終了値2とし、全件対応した場合だけ0とする。余りは抽出器と参照側の対象範囲を確認する手掛かりであり、実行時の見逃し数とは限らない。
- audit.json の total と unresolved は位置だけから見た内訳。複数種類の候補がある位置は ambiguous、対応なしは unmatched。engine は抽出時の式分類を照合した集計。旧版のグラフでは engine が null になる。各プロジェクトの sites.json に個別の証拠を残す。
- 依存式を削除して再現率を算出しない。仮引数に渡される関数がプロジェクト内で定義されるか、利用者から提供されるかは種類だけでは判断できない。独立評価の正解や合否には流用しない。
