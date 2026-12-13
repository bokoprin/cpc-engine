"""Development labels from source lines. Each question is scoped to the listed observers.
Tuple: changed symbol, definition lines, affected observer lines, rationale with source sites.
Unless stated, inspect all overloads and only direct uses within the observer file.
"""

# file, sha256, definition file, observer lines, questions
CASES = {
    "cJSON": ("cJSON.c", "75c51de8fa40ac9d7a99319c6330719bd692eb81c0a869265f3d4c682533f9b9",
              "cJSON.c", [307, 553, 660, 781, 1088, 1184, 1189, 3009], [
        ("get_decimal_point", [279], [307, 553], "小数点の変更が数値の読込・出力に届く。312,560行"),
        ("compare_double", [546], [553, 3009], "比較結果が出力形式と等価判定を変える。583,3048行"),
        ("parse_hex4", [623], [660, 781], "変換した符号値の変更を2段追う。677,705行から869行の文字列処理へ"),
        ("cJSON_ParseWithLengthOpts", [1104], [1088, 1184, 1189],
         "パース結果を返すラッパーを2段追う。1100,1191行と1186行"),
        ("cJSON_GetErrorPtr", [94], [], "エラー位置の取得値はこの範囲で未使用。定義94行のみ"),
    ]),
    "parson": ("parson.c", "a61370722e98609342278591c755a1632bf52281b0a054f2ef8a550ef456e799",
               "parson.c", [1369, 1380, 1391, 1401, 1425, 1429, 1433, 1437, 1441, 1445,
                            1449, 1466, 1507, 1511, 1541], [
        ("read_file", [206], [1369, 1380], "読込結果とNULL判定。1370,1381行"),
        ("remove_comments", [239], [1401, 1380], "バッファ変更の影響を2段追う。1408–1409行から1386行へ"),
        ("json_parse_string", [1391], [1369], "1375行が通常版の戻り値を使う。1386行はコメント版"),
        ("json_object_get_value", [1418], [1425,1429,1433,1437,1441,1445,1449,1507,1511],
         "直接取得と存在判定。1426–1446行、点なしキー1452行、1508,1512行。間接利用は対象外"),
        ("json_value_get_number", [1595], [1433,1466,1541], "数値を返す3つの経路。1434,1467,1542行"),
    ]),
    "tinyxml2": ("tinyxml2.cpp", "d5a7fd2ad255d716c4d2a64d5686f90c7e27a8285c49c59a5d105cb400bdf703",
                 "tinyxml2.cpp", [795,1525,1534,1543,1837,1850,1863,2156,2357,2376,2430,2449,2491], [
        ("tinyxml2::XMLUtil::ToBool", [641], [1525,1837], "真偽値への変換成功判定。1527,1841行"),
        ("tinyxml2::XMLUtil::ToDouble", [676], [1543,1850], "倍精度への変換成功判定。1545,1854行"),
        ("tinyxml2::callfopen", [2323], [2357,2430], "ファイル名版だけが開く。2366,2438行。FILE*版は対象外"),
        ("tinyxml2::XMLPrinter::VisitEnter", [2972,2982], [795,2156],
         "XMLPrinterをvisitorに渡す場合の継続判定。仮想呼び出し798,2159行"),
        ("tinyxml2::XMLDocument::Accept", [795], [2491],
         "文書の走査順変更。2494,2498行の印字が対象。子ノードに文書は含めない"),
    ]),
    "snappy": ("snappy-c.cc", "0e9f1315e2bfdfd4d2901f9a2a9173261f08a85ef88833264dbb995d94beafba",
               "snappy.cc", [34,48,67,87,91,103], [
        ("snappy::MaxCompressedLength", [197], [87,34,48], "長さの上限変更。88行から38,52行の容量判定まで2段"),
        ("snappy::RawCompress", [2460,2466,2493], [34,48], "出力長の更新。41,59行で異なるオーバーロード"),
        ("snappy::GetUncompressedLength", [731,1881], [67,91], "復元サイズの成功判定。72,94行"),
        ("snappy::RawUncompress", [2379,2385], [67], "復元の成否。80行のみ"),
        ("snappy::IsValidCompressedBuffer", [2449], [103], "妥当性の返り値。105行のみ"),
    ]),
}
SNAPPY_CC = "8a209cc8cc4803cc26e9010596cf9d7089130e026f256d43718d7c4d6ca37fbb"
