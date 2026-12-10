# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kotěšovec’s conjecture on the diagonal first-zero lattice path limit

## Original statement

    For each natural number $n$, let $a(n)$ count the lattice paths that start at $(n,\ldots,n)$ in $n$ labelled coordinates. Each step decreases the coordinates in a nonempty subset by one and leaves the others unchanged. The path stops as soon as any coordinate is zero. Paths are distinguished by their ordered sequences of steps. Prove that the following limit holds as $n$ runs through the positive integers.
    
    $$\lim_{n\to\infty}\frac{a(n)^{1/n^2}}{n}=\frac{1}{\log 2}.$$

## Source or original work

    Václav Kotěšovec, OEIS A263160, revision 21, conjecture dated 9 November 2026.

## Definitions and assumptions

    When $n=0$, the empty path gives $a(0)=1$. A step that brings several coordinates to zero produces a single terminal path. The formula uses real exponentiation, and $\log$ is the natural logarithm.
