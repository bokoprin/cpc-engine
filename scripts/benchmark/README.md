# CPC-Engine 商用品質評価基盤

工程4.7の間接呼び出し調査は [種類別の照合手順](DISPATCH_AUDIT.md) を参照。

工程4の開発予行は [大規模入力と再現性の測定](SCALE.md) を参照。

[商用解析品質の定義と到達計画](../../docs/COMMERCIAL_QUALITY_PLAN.md) の工程0・1は [A〜G 判定と変更影響20問](IMPACT.md) を参照。以下の従来の release 判定と併用する。

## 評価手順

Linux または WSL の Linux ファイルシステムで実行する。Python 3.12 以降、Rust stable、Clang と LLVM 18 の開発パッケージ、libclang-cpp、g++、Z3、Git、curl が必要。出力先は毎回新しいディレクトリを指定する。

```bash
work="$(mktemp -d)"
bash scripts/benchmark/run.sh --suite smoke --repeat 1 --out "$work/smoke"
bash scripts/benchmark/run.sh --suite commercial --out "$work/development"
```

- `smoke` は同梱の C/C++ 例で実行した仮想関数10地点と関数ポインタ3地点を、出力された候補集合と対照する。別の小例でポインタの指す対象、別名、CFG、制御依存、関数間を含むデータ依存、直接呼び出しを検査する。行番号は正解ラベルの一部なので flow.c と probes.py を合わせて管理する。
- `commercial` は smoke と既存の固定3件・OSS20件・診断・キャッシュ・入力順序などの回帰試験を実行する。初回のソース取得先と固定ハッシュは [既存の評価手順](../accuracy/README.md) を参照。キャッシュ作成後は `--offline` を指定できる。任意のプロジェクト群と独立した診断ペアも後述の手順で追加できる。
- `panel` は事前に凍結したプロジェクト群を測定する。実OSSの評価対象は構造と処理状況に限定する。
- `compare` は1つの入力に対して3モードの時間と出力を比較する。平均値に偏りが出ないよう順序を変更する。

結果は `REPORT.md` と `summary.json` に保存する。後者は各チェック、分子・分母、実行ファイルと測定規則のハッシュを含む。実行中の RUNNING は未完了。**status は指定した試験の結果、release は商用受入条件の結果**。通常は status、`--require-release` 付きでは release を終了コードに反映する。0 は PASS、1 は FAIL、2 は INCOMPLETE。前提条件や引数の不備による起動エラーも成功として扱わない。未測定は合格に数えず、確認した失敗を優先する。

## モードと精度の観測

CLI の `--accuracy fast|precise|exhaustive` は9か所の作業リストの処理上限を変更する。fast は従来値、標準の precise は基準の4倍、exhaustive は16倍。path_5 の precise と exhaustive は、終点に到達できるノード数を256〜16,384の範囲に収めて基準値とする。これらの倍率は精度保証や時間の倍率を表さない。exhaustive にも上限がある。Rust ライブラリ単体は明示的な設定がなければ従来値を使用する。

```bash
target/release/cpg-cli /path/to/project --accuracy precise --out "$work/analysis"
bash scripts/benchmark/run.sh --suite compare --repeat 3 \
  --project /path/to/project --out "$work/compare"
```

入力には信頼できるビルドで生成した compile_commands.json を使う。各方式で解析キャッシュが空の状態と全件ヒット状態を照合する。OSのページキャッシュは消去しない。時間比較時は他の重い処理を止めて測定する。呼び出し辺の両端の位置とシンボル、辺種別、MISRA/CERT のルール・位置・確信度をハッシュ化し、同一モードでの再現性を検査する。モード間での差は distinct_outputs と measurements.json に残す。差の正誤には正解データが必要。

`analysis-quality.json` の budget.passes は各処理が従来の上限を超えた回数と実際の打ち切り回数を記録する。zone は関係抽象解釈、abstract は SSA 上の抽象解釈、concurrency は並行性解析。path_1 から path_6 は path_check.rs の各探索箇所に対応する。Andersen と IFDS の打ち切りは別の真偽値。SMT の時間切れやすべての近似を網羅する値ではない。unresolved_indirect は間接扱いの呼び出しのうち出力に宛先辺がない件数。未実体化テンプレートや外部定義も含み得る。誤判定率として使用しない。小例での確認用に `--emit-points-to` を指定すると points-to.json も出力する。

budget.path_5_work は旧固定上限 fixed_limit、最大上限 maximum_limit、従来の上限を超えて継続したクエリ数 extended_queries、最大処理数 peak_pops を記録する。visit_cap_skips は同一地点の既存の4回制限で省略された到着回数。クエリ全体の打ち切りと別に数え、同じ経路の重複を含み得る。回帰群・追加群でこれが正数または未計測なら quality.py の A は合格させない。incomplete_reasons は Clang 以外の処理、Andersen・IFDS の打ち切り、作業リスト打ち切りを示す。空でも全経路の網羅は保証しない。

## プロジェクト群の事前登録

各リポジトリはビルドを完了し、ルートに compile_commands.json を置く。ファイルはプロジェクト配下の正規化した絶対パスを使い、別のビルド構成や別実行ファイルを混ぜない。ディレクトリを移動した場合はコンパイルDBから作り直す。選定ファイルは次の形式にする。

```json
[
  {"name":"sample-c","lang":"C","root":"/path/to/repo-a","independent":false},
  {"name":"sample-cpp","lang":"C++","root":"/path/to/repo-b","included":["src/part.cc"],"independent":false}
]
```

included は Unity Build などで主ファイルから取り込む実装ファイルを比較範囲に含める場合だけ指定する。事前登録時に Git HEAD、追跡ファイルの変更有無、コンパイルDB、対象ソースと行数を確認する。測定前後で再照合する。

各プロジェクトの任意項目 `dependencies` に、Clang の `-MD` などで全翻訳単位から収集した生成ヘッダーや外部ヘッダーの絶対パスを重複なく配列で指定できる。指定時はファイル名、リンク解決先、内容を測定前後とディスパッチ監査時に照合する。これらの行数は規模に加算しない。従来の省略時は依存ファイルを検査しない。入力リストの完全性は別途確認し、コンパイラ、システムのライブラリ環境、検索パス上のファイル追加も管理すること。

```bash
bash scripts/benchmark/run.sh --freeze selection.json --out "$work/plan.json"
bash scripts/benchmark/run.sh --suite panel --plan "$work/plan.json" --out "$work/panel"
bash scripts/benchmark/run.sh --suite commercial --require-release \
  --plan "$work/plan.json" --holdout pairs.json --out "$work/release"
```

panel では別ビルドの Clang 参照生成器を使う。通常の sizeof 式や decltype の非評価オペランド、ラムダの関数本体、テンプレートとラムダの識別、ユーザー定義リテラルの開始位置を扱う。同じ Clang を利用するためフロントエンド由来の共通の誤りは排除できない。従来の23件の参照生成器と採点規則は変更していない。

## 診断ペアと受入条件

独立した正解付きの教材用 C コードを pairs.json に用意する。トップレベルは `{"independent":false,"pairs":[...]}`。各ペアは rule、line、positive、negative、positive_renamed、negative_renamed の6項目。line は陽性例の原因行を1から数えた整数。4つのソースはそれぞれ自己完結したテキストとし、改名版では改行位置と意味を保持する。入力は静的解析にのみ使う。ルールは holdout.py の RULES から選ぶ。適合率・再現率はルール、ファイル、原因行で照合する。

受入条件は本プロジェクトの開発目標。第三者認証や他製品との優劣を示さない。

- 回帰試験の全項目と指定した試験が合格。仮想関数・コールバックは適合率95%以上、再現率98%以上、同梱の意味解析例は全件一致。
- 追加対象30件以上、各言語10件以上。対象ソースの物理行数が10万以上のものが5件以上、100万以上が2件以上。行数は空行とコメントを含む。対象外のリポジトリ全体の規模は使わない。
- 追加群の直接呼び出しF1はプロジェクト別単純平均と合算の両方で C 99.5%以上、C++ 98%以上。C++ヘッダー定義の平均再現率98%以上。最低値と未測定を0とした平均を併記する。分母0や測定不能は INCOMPLETE。
- 追加群で計測対象の探索打ち切りと Andersen・IFDS の打ち切りがゼロ。Clang の処理が不完全なプロジェクトは合格させない。
- 独立診断は3ルール以上で各30組以上。各ルールの適合率・再現率がともに95%以上、改名による判定変化が0件。
- independent は選定者による未使用性の申告。development.json の既知の名前は除外する。別名での再利用や独立性の確認は人による記録が必要。評価結果を見て実装修正した場合、その入力は以後の開発試験として扱う。

候補の妥当性を独立した大規模な間接呼び出し集合で評価することや、市販ツールの同条件比較は別の調査対象となる。

工程4.5の追加試験と独立審査票は [工程4.5の実行手順](PHASE45.md) を参照。

[実行で観測した間接呼び出しの照合](OBSERVED.md) は、固定した6件の利用例とポインタ解析の計測方法を説明する。

### 探索の省略と判定の読み方

商用スイートの REPORT.md 冒頭は商用受入と開発回帰を別々に表示する。最終的な A〜G の判定には quality.py の出力も必要となる。

budget.path_5_work の queries はこの探索の実行回数、visit_limited_queries は1回以上の局所省略があった探索の数、max_skips_per_query は1探索で生じた最大省略回数。早期リターンも探索に含める。visit_cap_skips は従来どおり全探索での省略回数の合計で、異なる地点数や見逃し件数ではない。コマンド終了時の集計を使う。旧版にない指標は未計測として扱う。局所省略が残る場合の合格条件は変更しない。

### C++ 既定引数

抽出器は利用者コードの CXXDefaultArgExpr を引数の省略ごとに展開する。ソース上の同じ既定式から、複数の呼び出し元や同じ関数内の複数の呼び出しに対応するノードが生じる。宣言位置だけで重複除去すると情報を失う。dispatch_inventory のテストでは、入れ子、明示引数、後続の再宣言で追加した既定引数、同一式中の反復について呼び出し元と個数を確認する。システムヘッダー内の既定式、未解析・未実体化の既定引数は展開しない。初期化子の CXXDefaultInitExpr はこの試験の対象外。

### 独立評価候補の事前照合

選定時点で保存した JSON の `projects` 配列に、各候補の `name`、`repository`、`revision`（40桁の Git SHA）、`language`、`scope` を記録する。ビルド準備中の確認には、上記の dependencies を含む凍結済みの計画を使う。

```bash
python3 scripts/benchmark/preflight.py selection-inventory.json plan.json new-report.json
```

選定外の追加、開発集合との名前の重複、同じリビジョンの再利用、言語や固定入力の不一致はエラーになる。準備途中なら未登録の候補を pending に残し、照合できた分だけ集計して終了コード2を返す。全候補の照合完了で0を返す。出力は新規ファイルに限る。選定ファイルと出力のハッシュを別途保管し、由来やフォーク、対象範囲、コンパイラ設定、必要な依存ファイルがすべて登録されていることを審査する。終了コード0でも、独立性の認定、問題の審査、エンジンの完走確認、商用判定は別途必要。
