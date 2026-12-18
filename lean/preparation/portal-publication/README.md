# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exponential decay in the fraction of crossword grids admitting a complete rook placement

## Original statement

    Let $A_n$ be the number of grids that admit a complete rook placement. Each such grid contributes one to the count. The unconditional fraction is $p_n=A_n/2^{n^2}$. With natural logarithms, there is a constant $c$ such that
    $$
    \lim_{n\to\infty}\frac{-\log p_n}{n^2}
    = c
    = \log 2-\sup_{k\ge 1}\frac{\log A_k}{(k+1)^2},
    \qquad
    0<\frac{-\log(255/256)}{12}\le c\le \frac{\log 2}{2}.
    $$
    Equivalently, $p_n=\exp(-c n^2+o(n^2))$.
    
    This answers the second sentence of Question 4.3. The exact finite-fraction question and the expected-number question are separate. The paper also discusses conditioning on a prescribed number or density of black cells. Its examples with equal numbers of horizontal and vertical words use another conditioned sample.

## Source or original work

    Joel Brewster Lewis and Robert Won, Non-Attacking Rook Placements on Crossword Grids, arXiv:2609.03081v1, Section 4.3, Question 4.3, second sentence, p. 22. The result is established in the separately cited complete written proof, Exponential decay for random crossword grids with a complete rook placement.

## Definitions and assumptions

    For each positive integer $n$, sample uniformly from all black-and-white colorings of an $n\times n$ grid. This is equivalent to choosing each cell independently with probability one half for white. Symmetry, connectedness, minimum word length, black-cell count, and equality of the two word counts are unrestricted. A word is a maximal contiguous white run in a row or column. A complete rook placement is a subset of the white cells that meets each horizontal and each vertical word exactly once.
