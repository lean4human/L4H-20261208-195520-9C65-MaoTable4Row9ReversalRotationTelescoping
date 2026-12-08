# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mao’s Foatic Homomesy, Table 4 row 9, on the reversal–rotation telescoping identity

## Original statement

    Write every cycle of $\pi$ with its largest label first and order the cycles by increasing largest label. Erasing the parentheses gives the Foata bijection $F$. Its inverse splits a one-line word just before each left-to-right maximum. Include fixed points as singleton cycles.
    
    In one-line notation, let $R$ reverse the positions and let $C$ replace each value $i$ with $N+1-i$. Write $Q^2=C\circ R$ for rotation and set $T=Q^2\circ F^{-1}\circ R\circ F$.
    
    Write $A(\pi)=[\pi(1)=1]$, $B(\pi)=[\pi(N)=N]$ and $E(\pi)=[\pi\text{ has exactly one cycle}]$, where each bracket equals $1$ if its condition holds and $0$ otherwise. Set $f(\pi)=A(\pi)+E(\pi)$. For every positive integer $N$ and every $\pi\in S_N$, does the pointwise identity
    $$
    A(\pi)-B(\pi)=f(\pi)-f(T(\pi))
    $$
    hold?

## Source or original work

    Peter Mao, Foatic Homomesy, arXiv:2610.40882v1 (2026). Section 7, Table 4, row 9 and caption, printed and PDF p. 36. The conjectures are introduced on p. 35. Definitions 2.4 and 2.7–2.11 and Lemma 4.1 fix the notation.

## Definitions and assumptions

    Let $N$ be a positive integer and let $\pi$ be an arbitrary permutation of $\{1,\dots,N\}$.
