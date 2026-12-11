# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Compatible measure-and-prepare channels without a measure-and-prepare joint channel

## Original statement

    Can every compatible pair of measure-and-prepare quantum channels be realized as the marginals of a measure-and-prepare channel? Prove the negative answer given by Girard, Plávala and Sikora.
    
    Show that there exist nonzero finite-dimensional complex Hilbert spaces $X$, $Y_1$ and $Y_2$ and measure-and-prepare channels $\Phi_1\colon\mathcal L(X)\to\mathcal L(Y_1)$ and $\Phi_2\colon\mathcal L(X)\to\mathcal L(Y_2)$ with the following properties.
    
    1. There exists a quantum channel $\Gamma\colon\mathcal L(X)\to\mathcal L(Y_1\otimes Y_2)$ such that for every $A\in\mathcal L(X)$,
       $$
       \operatorname{Tr}_{Y_2}\bigl(\Gamma(A)\bigr)=\Phi_1(A),\qquad
       \operatorname{Tr}_{Y_1}\bigl(\Gamma(A)\bigr)=\Phi_2(A).
       $$
    2. Every quantum channel $\Gamma$ with these two marginals fails to be measure-and-prepare.

## Source or original work

    Mark Girard, Martin Plávala and Jamie Sikora, Jordan products of quantum channels and their compatibility. First arXiv version, 2020. The opening of Section Four on page sixteen poses the question. Example Fifteen in Subsection Four point Three, pages eighteen through twenty, proves the negative answer.

## Definitions and assumptions

    Here $\mathcal L(X)$ is the algebra of linear operators on $X$. A quantum channel is a complex-linear, completely positive, trace-preserving map. A channel $\Psi\colon\mathcal L(X)\to\mathcal L(Y)$ is measure-and-prepare if there are a finite positive operator-valued measure $(M_i)_{i=1}^m$ on $X$ and density operators $(\rho_i)_{i=1}^m$ on $Y$ such that
    $$
    M_i\succeq 0,\qquad \sum_{i=1}^m M_i=I_X,\qquad
    \rho_i\succeq 0,\qquad \operatorname{Tr}(\rho_i)=1,
    $$
    and for every $A\in\mathcal L(X)$,
    $$
    \Psi(A)=\sum_{i=1}^{m}\operatorname{Tr}(M_i A)\,\rho_i.
    $$
    For a joint channel, the same definition uses $Y=Y_1\otimes Y_2$. Each prepared state may be any density operator on the joint output space.
