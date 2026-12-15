# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős–Hall’s little-o comparison for adjacent lengths of consecutive products (E394)

## Original statement

    For positive integers $k,n$, let $t_k(n)$ be the least positive integer $m$ for which
    $$
    n\mid\prod_{j=0}^{k-1}(m+j).
    $$
    
    For a real cutoff $x\ge 1$, write $S_k(x)=\sum_{1\le n\le x}t_k(n)$, with integer $n$.
    
    For every fixed integer $k\ge 2$, is it true that
    $$
    S_{k+1}(x)=o\!\left(S_k(x)\right)
    \quad(x\to+\infty)?
    $$

## Source or original work

    Paul Erdős and Richard R. Hall, On some unconventional problems on the divisors of integers, Journal of the Australian Mathematical Society, Series A 25 (1978), 479–485. Section 2, printed p. 481, equation (3) and the following sentence.

## Definitions and assumptions

    The limit is along real $x\to+\infty$. Fix $k$ before taking the limit.

## Source attribution

Authors: Paul Erdős, Richard R. Hall

Location: 第 2 节，印本第 481 页，式 (3) 及随后提及长度二的一句。

Erdős 和 Hall 提出逐级小 o 问题。Colin Snyder 证明任一固定长度至少为二时的完整公式。Will Blair 托管和核查固定 Lean 文件。

Previous manuscript commit: `a1a99e1b54164efe3d22f25888d16d3e2b203d4a`

## 中文题名

埃尔德什–霍尔关于相邻长度的连续整数乘积最小起点总和的小 o 问题（E394）

## 中文题面

对正整数 $k,n$，令 $t_k(n)$ 为满足下列整除条件的最小正整数 $m$。
$$
n\mid\prod_{j=0}^{k-1}(m+j).
$$

对实数截点 $x\ge 1$，记 $S_k(x)=\sum_{1\le n\le x}t_k(n)$，其中 $n$ 取整数。

对每个固定整数 $k\ge 2$，是否都有
$$
S_{k+1}(x)=o\!\left(S_k(x)\right)
\quad(x\to+\infty)?
$$

## 中文假设

取实数 $x\to+\infty$。先固定 $k$，再对 $x$ 取极限。

## 中文来源说明

保罗·埃尔德什、理查德·R. 霍尔，《关于整数约数的若干非常规问题》，《澳大利亚数学会会刊》A 辑第 25 卷（1978 年），第 479–485 页。 第 2 节，印本第 481 页，式 (3) 及随后提及长度二的一句。
