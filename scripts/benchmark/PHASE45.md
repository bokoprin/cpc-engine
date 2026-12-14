# 工程4.5　開発試験と独立評価の準備

[品質計画](../../docs/COMMERCIAL_QUALITY_PLAN.md) の工程4と5の間に行う確認。エンジン本体と impact-2 の合格条件は維持する。以下の測定はすべて開発用で、独立試験のプロジェクト数に算入しない。

## 実行方法

Linux、Clang/LLVM 18 とビルド済みの CLI・Clang 抽出器を使用する。CLI と EXTRACT はそれぞれの絶対パス、ICU は [ICU 補足試験](SCALE.md) の出力先。出力先は新規ディレクトリを使用する。

```bash
b=scripts/benchmark
export CPG_STRICT_CLANG=1 CPG_CLANG_EXTRACT="$EXTRACT" RAYON_NUM_THREADS=4
python3 -B -m unittest discover -s "$b"
cargo test --locked --workspace --all-features --no-fail-fast
bash "$b/build-oracle.sh" "$PWD/contexts-ref"
./contexts-ref "$ICU/src" > ordinary.ref
cmp "$ICU/oracle.ref" ordinary.ref
./contexts-ref "$ICU/src" --contexts > contexts.ref
python3 -B "$b/contexts.py" "$ICU" contexts.ref contexts.json
python3 -B "$b/dispatch_matrix.py" "$CLI" "$EXTRACT" "$PWD/dispatch"
python3 -B "$b/flow_matrix.py" "$CLI" "$EXTRACT" "$PWD/flow"
```

### 探索省略の読み方

frontier の追加テストは互いに包含しない5条件を循環順に投入し、全32通りの真理値のうち元々成立する31通りを調べる。保持枠4では1通りが失われ、どの条件が失われるかは到着順で変わる。保持枠5では損失0。最後に無条件の経路が到着すると、以前省略があった側も元の31通りすべてを含む。これは上限の影響を分離する単体試験で、実プロジェクトの見逃し率を推定するものではない。

実データでは同じバイナリと入力で fast、precise、exhaustive の上限到達と正規化出力を比較する。いずれも同じ局所上限を共有するため、出力一致だけで A の未確認は解消しない。

### C++ の差分

参照器の通常出力に変更がないことを cmp で検証する。追加モードでは既定生成された関数の本体とテンプレート引数の走査中に生じた直接参照を記録する。呼び出し元のファイル・オフセットと、スコープ付き USR から一意に引ける定義位置がともに合う差分のみを分類する。判別不能は unknown。テンプレート引数内の参照は実行時呼び出しとは限らない。差分の分類は元の TP、FP、FN を変更しない。

### 間接呼び出しと値の伝播

- C と C++ で各50組の関数群を作り、各組6地点を2入力で実行する。識別値・呼び出し行・入力の全件一致を確認した上で、定義行まで含む候補集合を比較する。系列番号0〜5は生成器の calls の順。入力を全列挙できるため、実行で観測した集合とこの教材の正解集合は一致する。全件一致しなければ終了コード1。
- flow_matrix は100関数を各2入力で実行し、別名関係と分岐の CFG 辺を指定した正負の組だけで採点する。任意のパスの実行可能性や関数間の経路全体を保証しない。
- transfer_summary の追加試験は2翻訳単位で引数順序とポインタのコピー回数を変える。非ゼロ引数、常に非ゼロの戻り値、別名経由の書き込み、引数を入れ替えたラッパーの書き込みについて100組ずつを検証する。書き込みは可能性を表す。
- 各系列は反復生成した教材。独立した600個のプログラムという扱いはしない。

## 実OSSの規模測定

信頼できるビルドツリーに compile_commands.json を用意する。systemd ユーザーサービスと cgroup v2 が必要。測定中はソース、生成ヘッダー、ツールチェーンを固定する。測定器が照合するのは翻訳単位の実ファイル、DB、実行ファイルとマシンの情報。ヘッダーの固定は別途確認する。

```bash
./contexts-ref "$ROOT" > real.ref
python3 -B "$b/scale_real.py" --cli "$CLI" --extractor "$EXTRACT" \
  --root "$ROOT" --out real --oracle "$PWD/real.ref"
```

TU の重複、キャッシュ件数、グラフのファイル一覧、正規化署名を検査する。署名は定義、直接・間接呼び出し、診断位置等から作成し、多重度を保存する。全グラフのバイト一致は要求しない。任意指定の参照ファイルは同じ入力で事前に生成する。初回と再利用の2試行だけでは F の全条件を満たさない。

## 独立審査の引き継ぎ

```bash
python3 -B "$b/review_pack.py" candidates.json forms
python3 -B "$b/review_pack.py" --check forms status.json
```

候補は language（C または C++）、repository、revision（40桁の Git SHA）の配列。候補名と既知の開発案件名を照合する。選定担当は別名、派生元、過去の利用歴、ライセンス、対象構成の実際の言語と行数を確認してから確定する。初期配置は各言語の先頭10件に各10問。先頭は100万行、次の2件は10万行を要求する仮配置。未達なら実装結果を見る前に再選定する。

1. 選定担当が questions.json に対象記号、定義行、ファイル、条件と観測範囲、ソースとコンパイル DB の SHA-256 を記入して凍結する。分類の割り当ては目標数。正解を仮定しない。
2. CPC 出力を提示せずに2名へ同じ問題を別々に配布する。各自が reviewer、evidence と targets を記入する。各対象には file、line、symbol、relation、path_evidence が必要。空集合 [] にも根拠が必要。null は未記入。
3. ID で照合する。未記入は incomplete、相違は arbitrate、空集合の割当と実際の不整合は check_category。第三者が証拠を確認し、原票と裁定記録を別々に保管する。終了コード0は両票の一致のみを意味する。本人確認、独立性、根拠の正しさ、認定判断は人が別途確認する。
4. 凍結後に採点し、全問取りこぼし、根拠経路、100経路の監査結果を含めて [impact-2](IMPACT.md) に渡す。開発者が既に閲覧した入力を最終評価に転用しない。

### 分類を伏せた配布と再照合

questions.json は選定担当用。予定分類や連番から空集合を推測できるので、そのまま配布しない。配布時は次の手順を使う。

```bash
pin=$(python3 -B "$b/blind_review.py" forms/questions.json inputs sealed)
printf '%s\n' "$pin"
# 回収後
python3 -B "$b/blind_review.py" sealed/private.json inputs status.json --check "$pin" left.json right.json
```

- inputs の直下に revision ごとのディレクトリを用意し、対象ソースと compile_commands.json だけを置く。シンボリックリンクは使えない。file はこのディレクトリからの相対パス（区切りは /）。DB は原本バイト列、ソースは DB 以外の全ファイルについて相対パスから SHA-256 と行数への辞書をキー順に JSON 化したものをハッシュする。未記入のハッシュは準備時に補完する。既に指定した値との相違はエラーになる。
- 出力した pin は配布前に別途保管する。sealed/packet と対象入力だけを各確認者に渡す。質問は順不同で ID を再発行し、予定分類と元 ID は private.json にだけ残す。condition 本文に答えを含めない。answers.json の記入済みコピーを別々に回収する。
- 回収後の照合では固定した原票、DB、ソースの変更と、存在しないファイルや範囲外の行を拒否する。行の存在は意味の正しさを保証しない。入力の出所や本人性の確認、自由記述の根拠の確認、第三者裁定は引き続き必要。AI 同士の一致だけでは認定しない。
