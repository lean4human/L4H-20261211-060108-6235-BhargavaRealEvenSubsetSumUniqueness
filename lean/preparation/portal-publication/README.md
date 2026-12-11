# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bhargava’s question on recovering real sets from even subset sums

## Original statement

    Let $n\geq 2$ be an even integer and let $B,D\subseteq\mathbb R$ be finite sets with $|B|=|D|=n+1$. For any finite set $X\subseteq\mathbb R$, define
    $$\mathcal E(X)=\left\{\sum_{x\in T}x:T\subseteq X,\ |T|\text{ is even}\right\},$$
    where the empty subset contributes the sum zero. Assume that the even-sized subset sums of each set are pairwise distinct, so that $|\mathcal E(B)|=|\mathcal E(D)|=2^n$.
    
    Does the following uniqueness assertion hold for every such choice of $n,B,D$?
    $$\mathcal E(B)=\mathcal E(D)\ \Longrightarrow\ B=D.$$
    Equivalently, can two different sets satisfying these hypotheses have exactly the same set of even-sized subset sums?

## Source or original work

    Manjul Bhargava (2026). The existence and uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect magic squares, cubes, and hypercubes. arXiv preprint 2609.26762v1. Section Six, subsection two, printed page twenty-nine, third question in the concluding list, even-dimensional part.

## Definitions and assumptions

    The common entry set is the unshifted set of even-sized subset sums, as in Example Twenty-five before the common translation. Its size is $2^n$, the number of even-sized subsets of a set of size $n+1$. The question concerns positive even dimensions. In dimension zero, every singleton has the same sole even-sized subset sum, zero, as explained in Proposition Nineteen, part a.
