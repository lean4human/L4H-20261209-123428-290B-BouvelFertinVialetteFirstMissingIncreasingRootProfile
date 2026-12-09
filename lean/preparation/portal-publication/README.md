# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    First failure of increasing-root profile realizability

## Original statement

    For a positive integer $n$, let $S(n)$ be the set of permutations of $\{1,\ldots,n\}$ and let $P(n)=\{k:k\mid n,\ 1<k<n\}$, ordered by divisibility. A permutation $\pi\in S(n)$ admits an increasing $k$-root if its positions can be partitioned into $k$ parts of size $n/k$ and the values of $\pi$ strictly increase along the positions of each part. Write $E^*(\pi)$ for the set of $k\in P(n)$ for which $\pi$ admits such a root.
    
    Find the least positive length $n$ at which some upward-closed subset $U$ of $P(n)$ is not $E^*(\pi)$ for any $\pi\in S(n)$. The Lean target states that this least length is $30$. It requires that every such $U$ has a realizing permutation for each $1\le n<30$ and that at $n=30$ at least one such $U$ has no realizing permutation.

## Source or original work

    Mathilde Bouvel, Guillaume Fertin and Stéphane Vialette, Equitable Increasing Decompositions of Permutations, arXiv:2612.05879v1 (3 December 2026). §5.2, p. 33, first question in the paragraph beginning “Generally, several questions may be asked on the root profiles that can appear.” This target asks for the first failure of the universality property posed there.

## Definitions and assumptions

    An upward-closed set $U$ is a subset of $P(n)$ such that if $k\in U$, $\ell\in P(n)$, and $k\mid\ell$, then $\ell\in U$. Realizability requires equality $E^*(\pi)=U$ for a single permutation.
