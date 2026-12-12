# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nath and coauthors’ conjecture on common-neighborhood energy of disjoint unions of complete graphs

## Original statement

    Let $G$ be any finite disjoint union of complete graphs and let $n=|V(G)|$. Nath and coauthors conjectured that $G$ is not CN-hyperenergetic. Equivalently, its common-neighborhood energy satisfies
    
    $$E_{\mathrm{cn}}(G)\le E_{\mathrm{cn}}(K_n).$$
    
    For $n\ge 1$, the comparison value is $E_{\mathrm{cn}}(K_n)=2(n-1)(n-2)$. For the empty graph both energies are zero.

## Source or original work

    Rajat Kanti Nath, Walaa Nabil Taha Fasfous, Kinkar Chandra Das, and Yilun Shang. Common Neighborhood Energy of Commuting Graphs of Finite Groups. Symmetry, volume 13, issue 9, article 1651, 2021. Section Four, Conjecture Three, printed page eleven.

## Definitions and assumptions

    For an integer $k\ge 0$, write $G=\bigsqcup_{i=1}^{k}\ell_i K_{m_i}$, where $\ell_i$ and $m_i$ are positive integers for $1\le i\le k$, and $\ell_i K_{m_i}$ is the disjoint union of $\ell_i$ copies of the complete graph on $m_i$ vertices. Thus $n=\sum_{i=1}^{k}\ell_i m_i$. Component orders may repeat, and $K_1$ contributes one isolated vertex.
    
    The common-neighborhood matrix $C$ has $C_{uu}=0$. For $u\ne v$, its entry is $C_{uv}=|N_G(u)\cap N_G(v)|$, where $N_G(u)$ is the set of neighbors of $u$. If $\lambda_1,\ldots,\lambda_n$ are the real eigenvalues of $C$, counted with multiplicity, then $E_{\mathrm{cn}}(G)=\sum_{j=1}^{n}|\lambda_j|$.
