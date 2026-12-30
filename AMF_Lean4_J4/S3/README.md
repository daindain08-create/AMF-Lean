# S3 · AMF for Lean 4 J4　証明判定・補完比較・複製比較

`AMF_Lean4_J4_Desk.html` をブラウザで開きます。図、操作部、固定データ、入力例、Lean 用の連携キットはこの1ファイルに入っています。表示には JavaScript が必要です。ブラウザは保存済みの集合を照合します。現在の Lean 環境で証明を再検査する手順は別にあります。

## n20 で変化を見る

1. **証明判定**の初期画面では、命題 n20 に3公理の完全一致を指定し、And.left を禁止しています。simp は公理不一致、grind は禁止名に依存し、split が残ります。証明名を押すと根拠と手順を表示します。
2. And.right も禁止します。3公理を報告した登録済みの2本がどちらも使えなくなります。
3. **同じ目標・公理・禁止名で補完を比較**を押します。**補完比較**タブを開き「n20　両方を禁止」を選んでもこの条件を試せます。左は登録済み85本から、右は保存元と補完で作った証明から、指定の命題・公理集合に一致する候補だけを表示します。左は不可、右は可です。
4. 右の `aug_n20_simp_3` を押します。生成元の simp に Classical.choice と Quot.sound への参照を加えた新しい証明です。詳細には監視名、生成元、追加した参照、型のハッシュ、実験時の Lean コードを示します。この結果から、元の85本に適合候補が存在したことや、追加した公理が数学的に必要だったことは言えません。

## 補完比較の読み方

- 「極小51本」は禁止条件だけに備えた最小案の一つです。この51本には35件、全85本には50件の補完の記録があります。いずれも同じ命題で観測した公理集合への真の拡張です。右側では、既に一致する保存元も使えます。左側の登録済み85本は常に固定です。
- 「全70組を見る」から目標と公理集合を選べます。「変化のある32組」は、登録済みでは不可、補完すると可になる禁止条件が少なくとも一つある組です。選択時は1名だけの禁止例を設定します。51本に含まれなかった19組すべてと、含まれていた51組のうち13組が該当します。32組は24題にまたがります。禁止条件の個数や実務での発生率を示す数字ではありません。
- 保存方法や提案を引き継ぐことはありません。補完結果は登録候補、提案、履歴、外部データに追加されません。外部 JSON を読み込んだ後でも、補完比較は内蔵の S1・S4 データに限ります。

## 複製比較で38本の根拠を調べる

上部の **38本の実測結果を見る** または **複製比較** を押します。ローカルのファイル名の末尾に `#copies` を付けた URL からも直接開けます。アプリは内蔵記録を使って適合判定と旧「可」の網羅を計算します。複製実験と最小性証明は手元の Lean で別に再実行できます。

1. 初期条件は **複製 v2**、**n23　3公理・1名禁止** です。禁止名は `Nat.add_pos_right`。元の登録候補では grind が可です。v2 では omega だけを残しても「可 → 可」です。omega の「公理補完」と「複製後」を押して、監視名が195個から3公理だけに減る様子を確かめられます。複製後の詳細には宣言の追加処理598回と、新しく登録された定数名600個が別々に表示されます。
2. **複製 v1** に切り替えると、n23 では最小案が2本になります。grind のチェックを外し、omega だけにすると「可 → 不可」です。複製後も禁止名を含む44名が残るためです。構成子 `LawfulGetElem.mk` の型にある自動証明用の注釈から、この禁止名に到達します。v2 ではこの注釈を省けます。
3. **最小案に戻す** を押し、**n23　2公理・禁止なし** を選びます。今度は omega のチェックを外します。grind の公理集合は3個で、減らす操作は許していないので「可 → 不可」です。v1 の最小案では n23 に限って2本必要です。
4. **n23　2公理・1名禁止** を選ぶと、同じ禁止名の下で v1 の最小案は不可、v2 の最小案は可です。**v1 と v2 の差　5題8組** を開くと、同じ禁止名で差が生じる8組から1組を選べます。選んだ先では v2 の最小案に戻ります。
5. **全70組** から内蔵の任意の目標と公理集合を選べます。方式または目標を変えると保存元は最小案に戻ります。同一目標で公理集合だけを変えるとチェックの状態を維持します。「同じ条件での最小案」では手動選択にかかわらず v1 と v2 の最小案の結果を表示します。どちらかを押すとその案に切り替わります。

| 許す操作 | 最小の登録元数 | 最適案数 | 新しい「可」がある組 |
|---|---:|---:|---:|
| 登録済みのまま | 71 | 256 | 0 / 70 |
| 公理への参照を補完 | 51 | 32 | 32 / 70 |
| 補完に加え、簡約なしで複製（対照） | 42 | 512 | 62 / 70 |
| 補完に加え、v1 で複製 | 39 | 512 | 67 / 70 |
| 補完に加え、v2 で複製 | 38 | 512 | 67 / 70 |

- 数えるのは、以前の「可」をすべて満たすために残す登録元の ID です。各題で観測された公理集合への完全一致と、L6 の監視名の任意の禁止を扱います。題をまたいで保存元を共有できず、合成40題のうち登録証明のある38題で各1本は必要です。n05 と n24 に登録証明はありません。新しい補助宣言、保存容量、実行時間は本数に含みません。
- 各方式は独立の事後比較です。複製を許す方式では登録85経路と補完50経路のそれぞれで複製を1回試し、成功した出力と複製前の経路を利用できます。対照は24経路、v1 は2経路が未対応でした。v2 の135経路はすべて指定公理と監視集合が一致しました。L6 が監視対象とする名前に限った結果です。数学的な必要性や任意の複製器への一般化は扱いません。
- 1組は目標と指定公理集合の組合せです。右端の列では、登録時の「不可」が「可」に変わる禁止条件が少なくとも一つある組を数えます。v1 と v2 では同じ67組に変化があります。そのうち5題8組では通る禁止条件が v2 でさらに増えます。手動の変更は上段の集計、登録データ、提案、履歴に反映しません。外部 JSON の読込後もこのタブは内蔵の S1・S5・S6 を参照します。
- 「比較の範囲」で、表2の標準公理だけを禁止する場合と v2 の保存案が一致する条件を読めます。S6 の一般補題では条件付きの同値を証明しています。v2 の固定データは別途検査しています。

## 提案、保存方法、外部データ

- **証明判定**の「提案を照合」で、登録済みIDまたは保留を選びます。「判定と一緒に記録」を押すと、提案を含む履歴が残ります。複数候補の照合は、論文中の二択の形式証明からアプリで拡張した機能です。
- **保存比較**は登録済みの4方式を比較します。内蔵データでの保存数は85、51、70、71本です。最後の方式は公理の完全一致と監視名の任意の同時禁止に対し、適合候補の有無を保存します。個々のIDまで保存するとは限りません。
- **データ読込**で同じフォルダの `example.json` を試せます。読み込みで禁止名、公理指定、保存方法、提案が初期化されます。「J4 研究データに戻す」で初期例に戻ります。自分のデータは「Lean 連携キット」を保存し、展開後の README.md に従って手元の信頼できるプロジェクトで作成します。
- 内蔵データでは報告公理と、型側を除き本体側から抽出した指定10名前空間直下の定理名を監視します。連携キットでは型もたどり、指定名と照合します。公理は別欄に記録します。入力例の監視名は And.left と And.right の2名だけです。
- JSON の形式や内部の整合性は調べますが、真正性や現在の環境での有効性は保証できません。プロジェクト改訂後は元の候補群から再検査してください。読込データと履歴は再読み込みや画面を閉じると消えます。監査用の書き出し JSON と入力用の JSON は形式が異なります。

## 検査

読者用キットを展開し、`review.py` のあるディレクトリから実行します。

```sh
python3 review.py --js
python3 review.py --lean --js --jobs 3
```

1行目は Python と Node を使って保存記録と JavaScript を検査します。2行目ではさらに Lean 4.33.1 を使用し、S1、S4、S5、S6 と39本および38本の証明書を再検査します。S3 のみの照合はこのフォルダから `python3 -IB check.py` と `node check.cjs` を実行します。Python 検査には隣の S1、S4、S5、S6 が必要です。

## English guide

Open `AMF_Lean4_J4_Desk.html` locally with JavaScript enabled. The browser compares archived records. Lean replay is a separate command. S1 contains a bilingual figure.

- **証明判定** shows registered proofs. The default n20 request admits split. Add And.right to the existing ban on And.left to block both three-axiom proofs.
- **補完比較** opens the built-in comparison. Select **n20　両方を禁止**. The left pane reports no matching registered proof. The right pane accepts a new proof derived from simp. Tap the new ID to inspect its source and added references. The seed switches select 51 seeds with 35 extensions or all 85 with 50 extensions. Across 70 observed goal–axiom pairs, 32 have at least one ban yielding a new YES. The comparison never adds proofs to the registry and cannot extend imported data.
- **複製比較** compares five policies. Use the top shortcut **38本の実測結果を見る** or append `#copies` to the local URL. The minimum numbers of retained original IDs covering every former YES at exact observed profiles under arbitrary L6 bans are 71 for registered proofs, 51 with extension, 42 for copying without simplification, 39 for v1 and 38 for v2. The last three are separate copying procedures that also retain access to the original and extended routes. The archive has 135 attempts per procedure. Unsupported attempts number 24, 2 and 0 respectively. All 135 v2 copies reached monitored support equal to the specified axiom set. Newly generated declarations are excluded from the ID count.
- Under **複製 v2**, start at **n23　3公理・1名禁止**. Selecting just omega suffices. Inspect its copy to see 598 declaration additions and 600 fresh constant names. Switch to **複製 v1**, then uncheck grind. Both the extension of omega and its copy still reach Nat.add_pos_right. Press **最小案に戻す**, choose **n23　2公理・禁止なし**, then uncheck omega. Grind cannot remove an axiom. Both seeds are needed in v1.
- Select **n23　2公理・1名禁止** with the same ban. The v1 optimum fails and the v2 optimum succeeds. **v1 と v2 の差　5題8組** lists all eight pairs with additional feasible requests. In both versions the same 67 of 70 observed goal–profile pairs admit some new YES over the registry. Select **全70組** to see every observed pair. Manual changes do not affect global counts, registry, proposals or history.
- **提案を照合** checks a proposed ID or hold. **判定と一緒に記録** saves the decision and proposal for this session. **判定履歴** shows the saved records. Export before closing or reloading.
- **保存比較** compares four registered storage strategies. **データ読込** imports records and resets the decision conditions. The example monitors only And.left and And.right. **Lean 連携キット** downloads the bundled exporter. Its projection can differ from S1.

The Python check binds the displayed statements, scripts, revised captions, extension sources, dependency records and example to their archived inputs. The Node check covers four registered modes, proposal outcomes, bridge inputs and both extension scopes. It enumerates survivor masks over the union of old and augmented proofs for each exact request. The reference calculation uses S1 support unions. The Python check also binds 200 goal–policy rows, three sets of 135 copy attempts and 135 v2 count records to the S5 and S6 tables. The Node test evaluates 9,118 combinations over the five policies, every local seed subset and all distinct joint ban effects. Another 487 checks compare v1 and v2 local optima under joint ban effects, including the eight pairs above. These checks concern archived measurements. Pass `--lean` to the parent script to replay the Lean experiment.
