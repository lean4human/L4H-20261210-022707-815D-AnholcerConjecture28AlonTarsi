# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Anholcer et al.’s Conjecture 28 on the Alon–Tarsi bound for fully unbalanced hypergraph polynomials

## Original statement

    For every field $K$, every finite hypergraph $H=(V,E)$ with a nonempty vertex set, and every fully unbalanced hypergraph polynomial $p$ of $H$ over $K$, Conjecture 28 asserts the following bound for $p$ with its given coefficients.
    
    $$\operatorname{AT}(p)\le 2\lceil\operatorname{ed}(H)\rceil+1.$$
    
    TrureTuring formalized a counterexample over $K=\mathbb{F}_3$. Take $V=\{1,2,3\}$ and three occurrences of the edge $\{1,2,3\}$, each with coefficient vector $(1,1,-1)$ in vertex order. Then $p$ is fully unbalanced, $\operatorname{ed}(H)=1$, and
    
    $$p=(x_1+x_2-x_3)^3=x_1^3+x_2^3-x_3^3.$$
    
    Hence $\operatorname{AT}(p)=4>3=2\lceil\operatorname{ed}(H)\rceil+1$.

## Source or original work

    Marcin Anholcer, Bartłomiej Bosek, Grzegorz Gutowski, Michał Lasoń, Jakub Przybyło, Oriol Serra, Michał Tuczyński, Lluís Vena, and Mariusz Zając, “Alon–Tarsi for hypergraphs,” arXiv:2501.00157v2 (18 August 2026). §5, “Remarks and open problems”, Conjecture 28, printed and PDF p. 19.

## Definitions and assumptions

    Each edge occurrence $e\in E$ is a subset of $V$ with $|e|\ge 2$. The same subset may occur more than once, and each occurrence is counted separately. Choose $a_{e,v}\in K\setminus\{0\}$ for every $e\in E$ and every $v\in e$, and form
    
    $$p=\prod_{e\in E}\left(\sum_{v\in e}a_{e,v}x_v\right).$$
    
    The polynomial $p$ is fully unbalanced if, for every $e\in E$, there exist $u,v\in e$ with $a_{e,u}\ne a_{e,v}$. For every nonempty $X\subseteq V$, let $E(X)$ be the family of edge occurrences contained in $X$. The edge density is
    
    $$\operatorname{ed}(H)=\max_{\varnothing\ne X\subseteq V}\frac{|E(X)|}{|X|}.$$
    
    For each $\alpha\in\mathbb{N}^{V}$, let $c_\alpha$ be the coefficient of $\prod_{v\in V}x_v^{\alpha_v}$ in $p$. Set $S(p)=\{\alpha\in\mathbb{N}^{V}\mid c_\alpha\ne 0,\ \sum_{v\in V}\alpha_v=\deg(p)\}$. The Alon–Tarsi number is
    
    $$\operatorname{AT}(p)=1+\min_{\alpha\in S(p)}\max_{v\in V}\alpha_v.$$
