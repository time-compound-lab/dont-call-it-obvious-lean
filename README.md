# 『「自明」なんて言わないで』のコード

名定理編

Time & Compound Lab の本『「自明」なんて言わないで』（コール・デュケイド）に載っているコードの全部です。

## 手に入れ方

- 緑の「Code」ボタン →「Download ZIP」で、まとめて手に入ります。
- git を使うなら：`git clone https://github.com/time-compound-lab/dont-call-it-obvious-lean.git`

## 動かし方

必要なもの：Lean 4（elan で入れる。版は lean-toolchain のとおり 4.34.1）と Mathlib v4.34.1（下の lake exe cache get で取ってくる）。付録B に入れ方があります

例：

```
lake exe cache get
lake build
```

## フォルダ

`Jimei/Jimei/Ch01.lean` は第1章、`Jimei/Jimei/Ch16.lean` は第16章のように、本の章ごとに 1 つのファイルです。`Problems.lean` は練習問題（sorry 入りの問題文）、`Exercises.lean` は付録C の答えです。本に載せたコードを、本と同じ順に並べてあります。`lake build` が通れば、全章のコードが Lean に受け入れられたということです（出る警告は、練習問題の sorry による declaration uses 'sorry' だけです）。1 章だけなら `lake build Jimei.Ch05` のように打ちます。本の中で、わざとエラーを見せたコードは入れていません。

## 使ってよい範囲

MIT ライセンスです。自由に写し、直し、使ってください。
