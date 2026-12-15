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
