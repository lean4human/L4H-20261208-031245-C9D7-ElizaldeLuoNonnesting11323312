# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Elizalde and Luo’s conjecture on nonnesting permutations avoiding 1132 and 3312

## Original statement

    Let $c_n$ count nonnesting permutations of the doubled multiset $\{1,1,2,2,\ldots,n,n\}$ that avoid both classical patterns $1132$ and $3312$. Prove or refute the conjecture that $c_n=3^n-3\cdot2^{n-1}+1$ for every $n\ge1$. At $n=0$ the empty word gives $c_0=1$.

## Source or original work

    Sergi Elizalde and Amya Luo, Pattern avoidance in nonnesting permutations, arXiv:2412.00336v6 (16 January 2026). §4, Table 4, fourth data row ({1132, 3312}, A168583).

## Definitions and assumptions

    A permutation of the doubled multiset is a word of length $2n$ with exactly two copies of each of $1,\dots,n$. An occurrence of a pattern is a subsequence at strictly increasing indices that preserves all strict comparisons and equalities. A word is nonnesting when joining the two copies of each letter gives no pair of strictly nested arcs, equivalently when the word avoids both $1221$ and $2112$.
