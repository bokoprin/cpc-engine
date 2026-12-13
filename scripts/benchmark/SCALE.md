# 工程4　開発用の規模・再現性試験

Linux または WSL2 で systemd のユーザーサービスと cgroup v2 の memory.peak が使える環境を用いる。Python 3.12、Clang 18、ビルド済みの CLI と抽出器を使用する。実行ごとに新しいディレクトリを指定する。標準構成で少なくとも約10 GiBの空きディスクを見込む。

## 再現する手順

以下では CLI、EXTRACTOR、REFERENCE に実行ファイル、SQLITE に Chromium 同梱の SQLite amalgamation の sqlite3.c を指定する。COMMERCIAL は既存手順で測定した commercial の出力、PLAN はそのとき使った固定入力一覧。評価用バイナリは測定中に再ビルドしない。

```bash
b=scripts/benchmark
args=(--cli "$CLI" --extractor "$EXTRACTOR")
python3 -B "$b/scale.py" "${args[@]}" --out million
python3 -B "$b/scale_score.py" million --report "$COMMERCIAL/summary.json"
python3 -B "$b/scale_controls.py" "${args[@]}" --out bad
python3 -B "$b/scale_controls.py" "${args[@]}" --out sqlite-modes --sqlite "$SQLITE" --reference "$REFERENCE"
python3 -B "$b/scale_controls.py" "${args[@]}" --out gen-modes --modes
python3 -B "$b/quality.py" "$COMMERCIAL" --plan "$PLAN" --evidence million/development.json
```

## 計測範囲

- 標準入力は100翻訳単位の C17。1万関数、各関数に64個の係数、16組の演算、分岐と2か所の呼び出しを含む。合計1,040,102物理行で、共通ヘッダーを行数に含めない。生成規則が同じため、多様な構文や仮想呼び出しを持つ実OSSへの外挿はできない。
- 各 CLI 実行を個別のサービスに入れる。4スレッド、メモリ上限8 GiB、スワップなし、30分上限。resources.json は CLI 起動から終了までの経過時間と、Clang子プロセス、計測ラッパー、課金対象ページキャッシュを含む cgroup のピーク。サービス終了時に表示される簡易統計や単一プロセスのRSSとは異なる。新規キャッシュはCPCの解析結果についての条件で、OSのページキャッシュは消去しない。
- precise で新規3回、再利用、逆順、ソース変更、比較用の新規、共通ヘッダー変更、比較用の新規を測る。ソース編集は1ファイルに限定し、その状態からヘッダーを編集する。各回で Clang 件数、上限、キャッシュ件数、処理順、呼び出し位置と定義位置を確認する。
- 正規化対象はメソッド、直接・間接の呼び出し辺と両端の位置・型、診断ルール・位置・確信度。重複は保持する。全グラフのバイト列一致や値伝播の証明は含まない。小規模試行には --units 2 を使える。score.py ではなく scale_score.py で採点し、整合性に失敗すると非ゼロ終了する。資源と行数は score.json の capacity と quality.py で別判定する。
- 不正入力は正常なTUを混ぜて欠落ヘッダー、構文エラー、明示的 #error を検査する。対象ファイルと non_clang_units の記録を確認する。個別のコンパイルエラー文の分類は含まない。
- SQLite は SQLITE_OMIT_WINDOWFUNC 付きの1翻訳単位。モードごとに独立キャッシュで1回ずつ実行する。比較用の Clang 参照器でプロジェクト内直接呼び出しを採点する。各モードの単発値は傾向の確認に限る。
- 開発用のFの観測値を同じバイナリのレポートに結びつける。独立評価を示すフラグは設定しない。A の実OSSの省略と G の独立性は引き続き別判定とする。失敗したサービスでは service.log、cli.log と残存する測定ファイルを保存し、未完了の実行は合格扱いしない。

## 補足のC++実測

ChromiumのICUを別の開発用入力として使用できる。COMMON は source/common の絶対パス。sources.txt の全翻訳単位を選択する。

```bash
python3 -B "$b/scale_icu.py" "${args[@]}" --reference "$REFERENCE" --common "$COMMON" --out icu
```

同じ関数の開始位置が翻訳単位間で異なる場合、通常の判定は従来通り失敗する。この補足集計だけは、参照器の全呼び出しを調べて対象識別子が一度も呼ばれていない場合に限り、異なる位置をすべて定義集合に残す。該当箇所は supplement.json の unused_conflicts で確認する。呼び出し辺の正解が曖昧になる場合は停止する。独立評価や既存の合否には加算しない。
