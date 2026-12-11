# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lagarias–Sun conjecture on reciprocal supernorm sums at fixed perimeter

## Original statement

    For $n\in\mathbb N$, let
    $$
    \widehat W_{\mathrm{per}}(n)=
    \sum_{\lambda:\,\operatorname{per}(\lambda)=n}\frac{1}{\widehat N(\lambda)},
    $$
    where the sum ranges over all partitions of perimeter exactly $n$. Prove the conjectured asymptotic
    $$
    \widehat W_{\mathrm{per}}(n)\sim \frac{e^\gamma}{n}
    \qquad (n\to\infty,\ n\in\mathbb N).
    $$
    Equivalently, for every real $\varepsilon>0$ there is an $N\in\mathbb N$ such that every $n\in\mathbb N$ with $n\ge N$ satisfies
    $$
    \bigl|n\,\widehat W_{\mathrm{per}}(n)-e^\gamma\bigr|<\varepsilon.
    $$

## Source or original work

    Jeffrey C. Lagarias and Chenyang Sun, Asymptotics of Reciprocal Supernorm Partition Statistics, first arXiv version, August 2023. Section Three, subsection Three, printed page eleven, Conjecture Three dot Six and Equation Three dot Seventeen. Section Three, subsection One, printed page six, Equation Three dot Two defines the sum. Section Two, subsections One and Two, printed pages four and five, define perimeter and supernorm.

## Definitions and assumptions

    A partition $\lambda=(\lambda_1,\ldots,\lambda_r)$ is a finite weakly decreasing list of positive integers. For $r\ge 1$ its perimeter is $\operatorname{per}(\lambda)=\lambda_1+r-1$. The empty partition has $\operatorname{per}(\varnothing)=1$.
    
    Let $p_k$ be the $k$-th prime in increasing order for $k\ge 1$, with $p_1=2$ and the convention $p_0=1$. Define the supernorm by
    $$
    \widehat N(\lambda)=\prod_{i=1}^{r}p_{\lambda_i}.
    $$
    Each occurrence of a part contributes its own factor, and the empty product is one. The constant $\gamma$ is the Euler–Mascheroni constant.
