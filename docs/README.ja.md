# 日本語ガイド

世界共通に使える「帳簿の計算」を、小さな独立ライブラリとして作ります。正本は英語の [SPEC](SPEC.md) です。

科目別残高と繰越は `calculate`、PL・BS・CSの3表は `calculateStatements` で生成します。C#などの別実装で計算する場合は、同じ入力と候補結果を `check` または `checkStatements` に渡して照合できます。

## 計算と検算のデモ

![JSON v1とC# SDKで試算表・財務3表を計算し、期末現金の1円のずれを検出するデモ](media/calculate-and-check.ja.gif)

[30秒のMP4を見る](media/calculate-and-check.ja.mp4) · [英語版](../README.md#calculation-and-checking-demo)

C# SDKが送ったJSONをCoreに直接渡し、対応するAPI呼び出しと結果を並べています。試算表とキャッシュフローの集計で、期末現金を1円変えた候補が不一致になるところまで確認できます。 [試算表のJSON例](../examples/calculate.json) · [検算の不一致例](../examples/check-wrong.json) · [財務3表のJSON例](../examples/calculate-statements.json)

`qadiff-accounting-tools` のルートから、Coreの実行ファイルの絶対パスを指定してC#のデモを実行できます。

```sh
dotnet run --project examples/CSharpDemo -- /absolute/path/to/accounting-core --statements
```

## 金額の計算と入力の範囲

`calculateRate` は金額に分数で指定した率を掛け、選んだ桁数と丸め方式で結果を返します。`checkRate` で同じ入力に対する候補を照合できます。小数4桁を残す設定では第5位以降の端数を使って結果を決めます。 [計算例](../examples/calculate-rate.json) · [率と丸めの仕様](SPEC.md#9-exact-rate-application-and-rounding)

JSONリクエストの上限は計算が16 MiB、入力と結果を一緒に送る検査が256 MiBです。

初版は、整数の最小単位、明示的な通貨/単位と小数桁、通貨別の貸借一致、科目別の月初・借方・貸方・月末残高、非ゼロ残高の繰越、反対仕訳の性質を扱います。日本の勘定科目表、税率、引当の計上判断、年度/期間の選択は内蔵しません。

## 3表の連携

1. 呼び出し側が対象期間、科目区分と、現金・現金同等物に当たる明細の活動区分を指定します。決算整理仕訳は含め、当期の収益・費用を締める振替より前の帳簿を使います。
2. PLの当期純損益をBSの純資産に含めます。前期末の未振替損益を期首残高として受け取った場合は、BSの期首未振替損益として当期PLと区別します。
3. CSは指定した現金明細から営業・投資・財務の純額を集計します。期首現金に増減を足した額がBSの期末現金と一致することを確認します。

```sh
lake build
.lake/build/bin/accounting-core < examples/calculate-statements.json
```

サンプルのJPYでは、PLの当期純利益は160、BSの資産は2,100、負債は440、純資産は1,660です。CSの期首現金1,300に営業150、投資−220、財務350を足すと、BSと同じ期末現金1,580になります。 [JSON入力例](../examples/calculate-statements.json)・[3表の仕様](SPEC.md#8-linked-financial-statements)

## 補助簿・台帳

`calculateRegister` は売掛金・買掛金、先入先出法か移動平均法の在庫、固定資産の取引を、呼び出し側が日付などで並べた順に受け取ります。残高、払出原価、減価償却、除却損益と仕訳案をすべてLeanで計算し、統制勘定を仕訳案の元帳と外部の残高に照合します。[台帳の仕様](SPEC.md#11-subsidiary-registers)

## 式の正確な計算

`calculateExpressions` は整数、四則演算と max・min の後置記法の式を有理数のまま計算します。帳簿を渡すと、勘定の期首・借方・貸方・期末残高や3表の合計を名前で参照できます。[式の仕様](SPEC.md#12-exact-expressions-over-ledger-values)

## 精算表・元帳・CVP

`calculateWorksheet` は財務3表、試算表と合計、8桁精算表（損益欄の差額の行と列合計を含む。期首に未振替損益がなければ当期純利益と一致）、残高付きの勘定元帳、仕訳ごとの借方・貸方合計を1回で返します。入力途中の仕訳には `calculateEntryTotals`、損益分岐の表には `calculateCostVolumeProfit` を使います。[仕様](SPEC.md#13-worksheet-views-entry-totals-and-cost-volume-profit)

## 締切仕訳と繰越

`calculateClosing` に締める科目と振替先を渡すと、単位ごとに貸借が一致する振替仕訳と締切後元帳が得られます。締切後の `carryForward` を翌期首へ渡します。締切仕訳と元帳は `checkClosing` で照合できます。当期の3表には、決算整理を反映した締切前の元帳を使います。[JSON入力例](../examples/calculate-closing.json) · [締切の仕様](SPEC.md#10-closing-transfers-and-next-opening)

| 読みたいこと | 文書 |
|---|---|
| 何をどこまで保証するか | [保証と証拠](guarantees.md) |
| 外部アプリとどう接続するか | [構成・シーケンス図](architecture.md) |
| 日本向け・会社別の処理をどう追加するか | [hookの境界](hooks.md) |
| 公開・信用につなげる仕組み | [リリース計画](releasing.md) |
| 実際に検証できたこと | [検証記録](validation.md) |

検査器は参照計算を再実行して結果全体を照合します。C#実装のすべての入力に対する正しさや、現実の取引が入力へ漏れなく反映されたことまで証明するものではありません。数式が意図した会計上の意味を持つかは、仕様と証明を並べてレビューできるようにします。
