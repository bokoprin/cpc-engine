# 変更影響調査の開発試験と判定仕様 impact-2

[品質計画](../../docs/COMMERCIAL_QUALITY_PLAN.md) の工程0・1。基準版 aca2af1 の解析ロジックを使用。従来の commercial の終了コードは変更していない。新しい判定は明示的に次のコマンドで実行する。

工程2で impact-1 から impact-2 に更新した。ノードごとの訪問回数制限が初めて可視化されたため、回帰群・追加群で省略がある場合や測定記録が欠ける場合は A の当該項目を未確認とする。旧版との単純な合否比較は避ける。工程1の20問と採点範囲は変更していない。

## 工程0　判定

```bash
# legacy は --suite commercial --plan ... で生成したディレクトリ
python3 -B scripts/benchmark/quality.py "$legacy" --plan "$original_plan" > quality.json
# 独立審査後に補助証拠ファイルを指定する場合
python3 -B scripts/benchmark/quality.py "$legacy" --plan "$original_plan" --evidence reviewed.json
```

元の計画ファイルの SHA-256 と、保存された panel/plan.json の内容を照合する。既存の release と再計算した条件と A〜G を併記する。終了コードは合格0、不合格1、資料不足2。未達と資料不足が混在するときは不合格。資料破損や計画不一致で評価を開始できなければ資料不足。少数プロジェクトの開発試験は独立試験の入力に使わない。

補助証拠は審査済みの集計を受け取る JSON で、生成元の監査記録は別途必要。自己申告の真偽を検証する仕組みは含まない。入力例の構造は [判定テスト](test_decision.py) を参照。テスト中の架空の数値を実績に流用しない。

- version は impact-2、summary_sha256 は legacy/summary.json のバイト列の SHA-256。
- A は unsupported_explained、independent_review、no_silent_failures を真偽値で申告。B は既存の回帰群と追加群から判定する。
- C の callback と virtual、D の alias、transfer、branch、E の impact は projects に登録名ごとの tp、fp、fn を記録。C は sites と実行捕捉率 observed、D は陰性数 negative も必要。信頼区間はプロジェクト単位で復元抽出を2,000回行う。乱数シード1729、両側95%の下端が閾値を割れば判定を保留する。点推定自体の未達は不合格。
- E は impact 内に questions、c、cpp、direct、indirect、cross_file、conditional、empty、large、audited、verified の件数を記録。トップレベルの all_traces と no_total_miss は真偽値。
- F は repeat、warm、reverse、source_edit、header_edit、fixed_machine の真偽値と、million に各試行の lines、seconds、peak_bytes を記録。G は旧回帰・独立教材試験を読み取る。
- 既知の違反、全件空、余分な候補のみ、未測定、閾値の両側をテストする。補助証拠を省略した場合は該当条件が未確認になる。

## 工程1　20問の実行

```bash
cargo build --locked --release -p cpg-analysis --example impact_probe
python3 -B scripts/benchmark/pilot.py "$legacy/regression" \
  "${CARGO_TARGET_DIR:-target}/release/examples/impact_probe" > pilot.json
```

[問題定義](pilot_cases.py) に対象ファイルのハッシュ、観測する関数の定義行、変更対象、正解行、根拠を固定した。ファイル名を省いた根拠行は観測対象ファイルの行。各問とも変更対象自身を候補から除く。定義行でオーバーロードを区別して観測する。変更する側は同名の全オーバーロードを対象とする。明示した2段の設問以外は直接利用だけを尋ねる。開発用にソースを読んで作った正解で、独立した複数人の審査は未実施。

現行 CLI の --impact はシンボル名から前方と後方のノード数を返す。プローブは同じ探索の深さ8で両方向のノードIDを取り出す。METHOD 自身と CONTAINS で所属するノードから、指定範囲の関数へ射影した和集合を主集計にする。方向別も記録する。利用者向けの候補表示、経路説明、自然言語の条件指定はこの測定に含まれない。直接・間接の区別は設問側の条件であり、余分な候補にはより広い意味で関係のある関数も含まれる。

### 初回結果

| 対象 | 完全一致 | 正解と一致した候補 | 余分 | 見逃し |
| --- | ---: | ---: | ---: | ---: |
| cJSON | 4/5 | 8 | 0 | 1 |
| parson | 3/5 | 17 | 3 | 0 |
| TinyXML-2 | 2/5 | 9 | 6 | 0 |
| Snappy | 5/5 | 9 | 0 | 0 |
| 合計 | 14/20 | 43 | 9 | 1 |

合算適合率82.69%、再現率97.73%、F1 89.58%。プロジェクト別平均の適合率86.25%、再現率97.22%。対象を全件見落とした問いは0件。目標の適合率90%、再現率98%にはどちらの集計でも届かない。20問は開発用であり、対象外の関数は採点していない。独立した E の判定は未完了。

### 差が生じた6問

| 変更対象 | 差分と解釈 |
| --- | --- |
| cJSON parse_hex4 | 直接の利用先 utf16_literal_to_utf8 は検出。さらに戻り値を使う parse_string（869行）を見逃した。677、705行と869行の CALL 辺はいずれも存在。エクスポート上で対象の辺を同方向にたどり切っても前方27、後方5ノードで止まり、869行に届かない。呼び出し元の関数へ結果を伝える処理を調査する |
| parson read_file | ファイル読込結果を引数として受け取る文字列解析2関数も返した。直接利用と後続処理の違い |
| parson json_object_get_value | 1466行の dotget_number も返した。点区切りキーの別関数を通る間接利用 |
| TinyXML-2 callfopen | ファイル名版から呼ばれる FILE* 版の LoadFile と SaveFile も返した |
| TinyXML-2 XMLPrinter::VisitEnter | Accept より外側の Print と SaveFile まで候補に含まれた |
| TinyXML-2 XMLDocument::Accept | 文書の印字を経由する SaveFile と、子の Accept を呼ぶ XMLElement::Accept を含んだ。後者は文書を子にできるかという型・構造条件を要確認 |

元の CLI で20問を再実行し、各問のシード数と両方向のノード数を照合した。4プロジェクトで新たに作ったグラフからも全20問の候補集合が再現した。工程2以降では候補を単純に削ると別の設問の見逃しを増やす恐れがある。直接利用、間接利用、値の伝播を区別した表示を優先する。

## 工程3　呼び出し元の調査

`cpg-cli src --out result --impact foo --impact bar --impact-depth 2`
で result/impact.json を生成する。段数は1〜32、既定2。既存のコンソールの
スライス集計は従来通り深さ8。JSONは完全一致する定義をすべて起点に、
CALL と INDIRECT_CALL を逆向きにたどる。起点を除いた各呼び出し元に
最短経路を1本添える。各段の from は呼び出される定義、to は呼び出し元、
site は呼び出し位置、target_count は同種の辺での候補数を表す。
not_found と候補なしを区別する。多候補は実行可能性を保証しない。
値の伝播や戻り値への影響には別途確認が必要。

```sh
python3 -B scripts/benchmark/caller_eval.py --cli target/release/cpg-cli \
  --extractor tools/cpg-clang-extract/cpg-clang-extract --out /tmp/caller-run \
  --regression /path/to/commercial/regression
```

出力は新規ディレクトリを使う。最後の引数を省くとCI用の合成試験のみ。
既存20問では同じ観測範囲・正解表を使い、2段と指定した4問以外は
距離1に絞る。範囲外も含め根拠の各段をCSVの位置・呼び出し辺・所属と照合。
旧 pilot.py は従来の投影を測るため併存する。transfer.cpp は別名と
選定したグラフ辺を照合し、2分岐も実行する。実行結果は静的な戻り値・
副作用の正解率に含めない。いずれも開発用で、独立評価には算入しない。

path_5_work.matching_arrivals は訪問上限で省略した到着のうち、同じ
探索で同じノードの受理済み状態と制約列が一致した件数。探索結果の
同一性を証明するものではなく、visit_cap_skips から差し引かない。

### 工程3追加　探索状態と追加の変更影響試験

同一探索の同じ地点・同じ状態で、条件を論理積として比較する。
条件の順番や重複だけが違う場合は equivalent_merges、受理済みの条件に
さらに制約を加えた場合は covered_merges に記録する。弱い制約が後から
来た場合も受理できる。包含しない条件の上限は4のままで、超過は従来通り
visit_cap_skips に記録し、受入判定から除外しない。従来の matching_arrivals
は上限で省略した中の同一状態数で、同一状態は上限検査前に統合するため0。
探索順と処理件数が変わるので、各カウンタの和は旧省略数と一致しない。
これらは探索の統計であり、検出精度の直接の指標には使えない。

C++ 合成試験では new 式と一時オブジェクト、呼び出し先が複数あり得る
参照引数も調べる。抽出器を再構築してから使う。キャッシュは v9。
written_params は同一関数内でポインタのコピー元も追う。代入順によっては
過大な候補が残る。必ず書くことや書いた値の保証には使わない。

次の10問は開発試験用で、先の20問とは別集計。log.c と bignum.cc の
各1翻訳単位を対象に、それぞれのファイル内の直接の呼び出し元を採点する。
固定リビジョンのソースとヘッダーを git show で取得し、対象プログラムは実行しない。

```sh
git clone https://github.com/rxi/log.c external/logc
git clone https://github.com/google/double-conversion external/double
python3 -B scripts/benchmark/caller_extra.py --cli target/release/cpg-cli \
  --extractor tools/cpg-clang-extract/cpg-clang-extract --sources external --out /tmp/caller-extra
```
