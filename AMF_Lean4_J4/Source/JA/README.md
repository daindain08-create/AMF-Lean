# AMF for Lean 4 J4 日本語版の編集と組版

イーハトーブ研究所　dinastand研究チーム　2026年12月29日改稿

日本語版は英文稿と同じ結果を24頁に再構成した。文献番号は共通で、各章の配置と頁番号は異なる。

## ファイル

- `jp.in` は本文1〜13頁、`jp2.in` は14〜20頁。各頁は `@@` と見出しで始まり、その下が本文のHTML断片となる。
- `bibliography.psv` と `refs.py` は文献28件のデータと読込処理。21〜24頁を構成する。
- `ja.css` と `render.py` はレイアウトと組版処理。
- 英語版のLaTeXソースは電子付録のZIP内の `Source/AMF_Lean4_J4_Overleaf.zip` にある。

## 和文の組版

Python 3.10以上、PlaywrightのPython版、Chromium、Noto Sans CJK JP、Noto Serif CJK JP、DejaVu Sans Mono を利用する。検証にはLinuxのChromium 138を使用した。ローカルに準備した信頼できる実行環境で、このディレクトリを別の作業場所に複製し、複製したディレクトリから実行する。Chromiumの実行ファイルが `chromium` の名前でPATHにある場合は、次の1行でよい。

```sh
python3 -B render.py
```

別の名前、または別の場所にあるChromiumを使う場合は、`CHROMIUM` 環境変数に実行ファイルの絶対パスを指定する。

出力は `AMF_Lean4_J4_JA.html` と `AMF_Lean4_J4_JA.pdf` である。HTML本文と誌面の生成に通信は要らない。文献リンクを開くには通信が必要となる。版やフォントによって改行が変わるので、A4で24頁あること、本文・表・脚注が重ならないこと、19頁のコマンドをコピーするとハイフンが2文字ずつ残ることを確認する。

組版でLeanの検査は行わない。実験の再検査は電子付録のZIPの最上層で `python3 review.py --lean --js --jobs 3` を実行する。必要な環境と対象範囲は同梱のREADMEに記載した。
