# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kagey’s explicit bijection exchanging k-cycles and colored fixed points (§5.3)

## Original statement

    Let $c_k(\pi)$ count the cycles of length exactly $k$ in $\pi\in S_{kn}$, and let $f_k(\sigma)$ count the fixed points of $\sigma\in(\mathbb Z/k\mathbb Z)\wr S_n$ as defined below. For $0\leq\alpha,\beta\leq n$, Kagey’s equation (5.7) asks for an explicit bijection from the fiber $(c_k,f_k)=(\alpha,\beta)$ to the fiber $(c_k,f_k)=(\beta,\alpha)$. Lemma 3.7 of the 2021 paper yields equality of the fiber sizes for $k\geq 2$, and $k=1$ is elementary.
    
    Verify the specific algorithm of Kagey and Mawhinney (2026). In the Stanley word of $\pi$, group consecutive letters into blocks of size $k$. Let $\delta$ be the permutation whose cycles are those blocks, let $\widehat{\tau}$ be the word of ranks of the block maxima, and assign each rank a color given by the distance from its block maximum to the next record or end sentinel, taken modulo $k$. This gives $F(\pi)=(\delta,\sigma)$. Undo $F$ by putting the cycles of $\delta$ in the order specified by $\widehat{\tau}$ and rotating them from right to left according to the supplied colors. For every input $(\pi,\sigma')$, prove that the resulting map $(\pi,\sigma')\mapsto(F^{-1}(\delta,\sigma'),\sigma)$ returns an output, exchanges $c_k$ and $f_k$, and returns the original input on its second application. Its restrictions give the two inverse maps in (5.7).

## Source or original work

    Peter Kagey, Expected value of letters of permutations with a given number of k-cycles, arXiv:2112.05281v1 (2021), §5.3, equation (5.7).

## Definitions and assumptions

    $k,n$ are positive integers. Write a wreath-product element as $(x,\tau)$ with $x\in(\mathbb Z/k\mathbb Z)^n$ and $\tau\in S_n$. Its fixed points are the indices $i$ with $\tau(i)=i$ and $x_i=0$.
