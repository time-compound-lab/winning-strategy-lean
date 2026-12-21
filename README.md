# 『必勝法は、あるのか』のコード

パズルと組合せゲームの数学　Lean で確かめる大学数学

Time & Compound Lab の本『必勝法は、あるのか』（コール・デュケイド）に載っているコードの全部です。

## 手に入れ方

- 緑の「Code」ボタン →「Download ZIP」で、まとめて手に入ります。
- git を使うなら：`git clone https://github.com/time-compound-lab/winning-strategy-lean.git`

## 動かし方

必要なもの：Lean 4（elan で入れる。版は lean-toolchain のとおり 4.34.1）と Mathlib v4.34.1（下の lake exe cache get で取ってくる）。付録B に入れ方があります

例：

```
lake exe cache get
lake build
```

## フォルダ

**押すだけで遊べる画面**：[ニムの対戦](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Ftime-compound-lab%2Fwinning-strategy-lean%2Fmain%2Fweb%2Fnim.lean)・[並べた石の答え合わせ](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Ftime-compound-lab%2Fwinning-strategy-lean%2Fmain%2Fweb%2Fishi.lean)（書き換えるのは、いちばん下の `[ ]` だけ。返事が出るまで 1 分ほど待つことがあります）。**印刷用**：[チョンプの板](print/chomp.pdf)。`Hissho/Ch01.lean` は第1章、`Hissho/Ch11.lean` は第11章のように、第11章までは、本の章ごとに 1 つのファイルです（`Ch00.lean` は「はじめに」）。`code-hen` は「コード編」：本に載せなかった長い証明を、読み方の説明と一緒に、章ごとに並べたページです（[ここから読めます](code-hen/README.md)）。`Hissho/` の章ごとのファイルは、そのコードだけを同じ順に並べたものです。本の付録B の短いコードは `Hissho/Honbun.lean` です。第13・14章の定理は `Ch14.lean` です。`Ch12.lean` と、その続きの `Ch13.lean` は、石の列に限らない、どんなゲームでも成り立つ形です。`lake build` が通れば、全章のコードが Lean に受け入れられたということです。1 章だけなら `lake build Hissho.Ch05` のように打ちます。

## 使ってよい範囲

MIT ライセンスです。自由に写し、直し、使ってください。
