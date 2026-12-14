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

## libevent の登録経路を追う開発用回帰試験

libevent 5df3037d10556bfcb675bc73e516978b75fc7bc7 の固定パネル用19翻訳単位を root/compile_commands.json に置き、同じ構成の CMake 生成ファイル root/build/compile_commands.json を残す。後者から evdns.c と evthread_pthread.c の最初の項目を加える。元のパネルに変更は加えない。Linux、Clang 18 で実施。

```sh
CPG_STRICT_CLANG=1 python3 -B scripts/benchmark/libevent_registration.py "$root" "$cli" "$extractor" "$out"
```

新規出力先の extended.json は実際の入力、result.json は個別の地点と宛先。以下を満たす場合に終了値0、測定値の不一致は2とする。

- Clang が21単位を処理し、指定した25地点に欠落・重複がない。
- evthread_pthread.c の登録（189行）と evthread.c の代入を経て evthread_id_fn_ の15地点に同じ定義（evthread_pthread.c の宣言先頭85行）が結び付く。利用者が差し替える可能性はある。
- evdns_getaddrinfo_request の user_cb 8地点、evdns_server_port の user_callback と evbuffer_file_segment の cleanup_cb 各1地点に event.c の通知用関数2個を誤って結び付けない。通知用関数の先頭2引数は整数で、各フィールドの先頭または第2引数はポインタ。この10地点の正しい宛先は網羅判定していない。未解決を正解に数えない。

この試験の合否は指定経路だけに適用する。incomplete_reasons が残る場合は全体の完全性を主張できない。C の関数プロトタイプの先頭12引数を2ビットずつ格納する。TUSHARD6 の CallSiteMeta の dispatch_kind 直後3バイト、SymbolUsrMeta の末尾3バイトを使用し、0は不明、1は整数、2はポインタ。C++、型情報なし、上限外はこの比較による除外を行わない。旧抽出器と新抽出器のキャッシュを混用しない。

## テンプレートの実体化

dispatch-sites.ndjson の dependent レコードに任意の template_instances を追加した。値は同じグラフ内の CALL ノードIDの配列。直接呼び出しの場合は NDJSON には現れないので neo4j/nodes_data.csv と edges_data.csv を参照する。元の式には実体化先の呼び出し辺を付けず、resolved や未解決数も変えない。実体化とリンク先の確定は個別に確認する。

TUSHARD6 の CallSiteMeta の末尾3バイトをリトルエンディアンで使う。下位23ビットは翻訳単位内の正規化した関数テンプレート宣言のグループ（0は不明）、最上位ビットは実体化を表す。グループ、ファイル、開始位置、長さが一致し、元の依存式が一意の場合だけ対応付ける。マクロ展開フラグ付き、長さゼロ、依存したままの実体化は除外する。関連情報の欠落を未使用の証明には使えない。

```sh
python3 -B scripts/benchmark/template_audit.py results/panel/Catch2/graph audit/Catch2/dispatch.tsv
```

別走査の参照と翻訳単位、ファイル、開始位置、呼び出し種別、出現回数を照合する。with_target は宛先のあるインスタンス数。参照は Clang を共有し、テンプレートの対応関係そのものや宛先の正しさを保証しない。独立評価の正解数に含めない。

## 実体化後の宛先の内訳

CLI は template-instances.ndjson に対応元 pattern と実体化した node のID、抽出時の origin、グラフで CALL または INDIRECT_CALL の宛先があるかを示す linked を出力する。ID は同じ解析の Neo4j CSV と対応する。template_audit.py に --require-origins を付けると全件のID・重複・欠落・辺との整合性も検査する。旧版を調べるときだけファイル省略を許容する。

- system_header はシステムヘッダーで宣言・定義された関数。definition_in_tu は現在の翻訳単位に定義が見える関数。declaration_only はここで宣言しか見えない関数で、他の翻訳単位に定義がある場合も含む。
- implicit_destructor はコンパイラが暗黙生成するデストラクタ。メンバーや基底の破棄を伴う場合があり、未解析の処理を含み得る。pseudo_destructor は実体化後のスカラーなどへの疑似デストラクタ式。関数への辺を作らない。元の間接呼び出しの分母は維持する。
- indirect は通常の間接呼び出し。unknown は情報なし。いずれも外部実装の証明にはならない。outcomes は辺があるものを linked として優先集計し、辺のないものだけを origin ごとに示す。候補の存在から正しさは判定できない。

TUSHARD6 の CallSiteMeta の49バイト目（0起点）は下位4ビットが従来の種類、上位4ビットが宛先の由来。SymbolUsrMeta の呼び出しノード用予約領域の先頭 0xfd と 0xfe はメンバ関数ポインタの候補と純粋仮想候補を示し、同じ地点で複数の登録を許す。同一翻訳単位内の値渡しとその転送を対象とし、関数の実体化と引数の位置を区別する。再代入や参照への流出を否定できない場合はこの推定を行わない。純粋仮想関数と実体化されていないテンプレートのオーバーライドは具体的な呼び出し先として追加しない。
