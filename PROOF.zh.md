<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII 第 354 题：57 点反例与无界差值反例族

题源：[University of Houston–Downtown，Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)。[官方目录 JSON 第 354 条](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) 明确含系数 ½，断言：对三点或更多顶点的树 T，令 C 为中心集合，A₂ 为度数恰好为 2 的顶点集合，N 为开邻域，则全支配数满足 γₜ(T) ≥ (|C|/2)·c(T[N(A₂)])，其中 c 是诱导子图的连通分量数。

## 构造

取整数 m≥2。设中心枢纽为 o，给它接 m 个分支顶点 vᵢ。每个 vᵢ 接两条长度为 4 的路径 vᵢ–u–a–x–d，每条路径使用不同的新顶点；再给每个 a 接一个额外叶子 l。选 v₁ 上的一条路径，在其末端 d* 再接一个叶子 e。共 11m+2 个顶点。构造只逐步接入新顶点，所以得到一棵树。

## 中心与邻域分量

普通最远叶子距 o 为 5。e 距 o 为 6，是唯一更深的点；它到另一个分支末端的距离为 11。不含 e 的点对距离至多 10，因此直径是 11，直径路径的中间两个顶点恰为 o 和 v₁。于是 |C|=2。

二度点包括每条路径的 u、x，以及延长的那个 d*；当 m=2 时，o 也是二度点，但它的邻点 vᵢ 均已计入。开邻域恰包含：
- m 个 vᵢ；
- 2m 个 a；
- 2m 个 d；
- 延长分支的 x*、e。

在这个诱导子图中，只有 a*–x*–d*–e 的三条边，其余顶点均孤立。于是分量数是 (m+2m+2m+2)−3=5m−1。

## 全支配数

取 o、v₁、所有 a 与 x，再取 d*，共 4m+3 个顶点。o 与 v₁ 相互支配，其他 vᵢ 由 o 支配；u 由 a 支配，a 与 x 相互支配，l 由 a 支配，d 由 x 支配，e 由 d* 支配。因此 γₜ≤4m+3。

实际上等号成立。叶子 l 强制所有 a 入选，未延长的叶子 d 强制其对应 x 入选，e 强制 d* 入选，这三类合计 4m 点。已选的 d* 必须再由 x* 或 e 支配；o 必须由某个 vᵢ 支配；任意 vᵢ 都必须由 o 或它相邻的 u 支配。三项分别要求至少一个来自互不相交、且不在那 4m 点内的顶点，故 γₜ≥4m+3。

因此两侧相差 (5m−1)−(4m+3)=m−4。m=5 时得到 57 点树，左边为 23，右边为 24；所有 m≥5 都给出反例，差值随 m 增长。未声称 57 是最小顶点数。

对于 m=5，Lean 中的 `Wowii354.counterexample_exact`、`Wowii354.totalDominationNumber_eq` 和 `Wowii354.components_exact` 已形式化两个中心、全支配数恰为 23、连通分量数恰为 24。参数化无穷族另见 `WOWII354Family.lean`。Lean 以 `m ≥ 0` 为索引，对应本文分支数 `q = m + 2`；`exact_components` 与 `totalDominationNumber_eq` 分别验证精确分量数和全支配数，`every_large_member` 与 `unbounded_exact` 验证每个 `q ≥ 5` 都构成反例，且差值无界。Python 脚本只提供可选的独立交叉检查，不是 Lean 证明的依赖。

## 相关工作与版本差异

Gebendorfer 的 [§6](https://doi.org/10.5281/zenodo.21553771) 讨论系数为 1 的版本。该节的五点例子在官方目录现行的 ½ 版本中恰好取等，而不是反例。本文检验的是现行的 ½ 版本，不主张优先权或反例顶点数最小。
