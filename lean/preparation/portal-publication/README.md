# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Griffiths–Hurst–Sherman marginal criterion conjecture for exponential random graphs

## Original statement

    Let $\mathcal E_n$ be the set of unordered edges of the complete graph on $\mathrm{Fin}(n)$, and let $X_e(G)=\mathbf 1_{e\in E(G)}$. The third Ursell function is
    
    $$
    \begin{aligned}
    u_3(e,f,g)={}&\mathbb E(X_eX_fX_g)-\mathbb E(X_e)\mathbb E(X_fX_g)\\
    &-\mathbb E(X_f)\mathbb E(X_eX_g)-\mathbb E(X_g)\mathbb E(X_eX_f)\\
    &+2\mathbb E(X_e)\mathbb E(X_f)\mathbb E(X_g).
    \end{aligned}
    $$
    
    For every choice of graph size, motifs and coefficients satisfying the assumptions, is having all edge marginals at least one half equivalent to the Griffiths–Hurst–Sherman inequality for all edge triples?
    
    $$
    \bigl(\forall e\in\mathcal E_n,\ \mathbb E(X_e)\ge \tfrac12\bigr)
    \quad\Longleftrightarrow\quad
    \bigl(\forall e,f,g\in\mathcal E_n,\ u_3(e,f,g)\le 0\bigr).
    $$
    
    The triple quantifier includes repeated edges.

## Source or original work

    Alessandra Bianchi, Francesca Collet and Elena Magnanini, The GHS and other correlation inequalities for the two-star model, arXiv:2107.08889v2 (6 December 2021). ALEA 19 (2022), 1679–1695. DOI 10.30757/ALEA.v19-64. Section 4, p. 16, final paragraph before References, containing “we can conjecture that the necessary and sufficient condition”.

## Definitions and assumptions

    For every positive integer $n$ and every integer $k\ge 0$, choose an indexed family of finite simple graphs $H_0,\ldots,H_k$ with $H_0=K_2$. Each $H_j$ has labeled vertex set $\mathrm{Fin}(m_j)$. Choose real coefficients $\beta_0,\ldots,\beta_k$ with $\beta_j\ge 0$ for $1\le j\le k$. The coefficient $\beta_0$ is arbitrary.
    
    For a labeled simple graph $G$ on $\mathrm{Fin}(n)$, define the homomorphism density and Hamiltonian by
    $$
    t(H_j,G)=\frac{|\operatorname{hom}(H_j,G)|}{n^{m_j}},
    \qquad H_\beta(G)=n^2\sum_{j=0}^k\beta_jt(H_j,G).
    $$
    Here $\operatorname{hom}(H_j,G)$ consists of all adjacency-preserving vertex maps. The Gibbs probability of $G$ is
    $$
    \mu_\beta(G)=\frac{\exp(H_\beta(G))}{\sum_{G'}\exp(H_\beta(G'))},
    $$
    where the sum runs over all labeled simple graphs on $\mathrm{Fin}(n)$. Write $\mathbb E$ for expectation under this law. The Lean target also includes $n=0$, where both edge conditions are vacuous.
