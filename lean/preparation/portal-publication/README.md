# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum separable joint numerical range area ratio for two observables on two qubits

## Original statement

    For every pair $(A,B)$ of Hermitian observables on $\mathbb C^2\otimes\mathbb C^2$ with $\operatorname{area}(L(A,B))>0$, is it true that
    $$
    \frac{\operatorname{area}(L_{\mathrm{Sep}}(A,B))}{\operatorname{area}(L(A,B))}
    \ge \frac14,
    $$
    with equality for at least one such pair?

## Source or original work

    Timo Simnacher, Jakub Czartowski, Konrad Szymański and Karol Życzkowski. Confident entanglement detection via separable numerical range. Physical Review A, volume 104, article 042420, 2021. Section Two, subsection C, page six of the first arXiv version, the last sentence of the paragraph summarizing the bounds in Table One.

## Definitions and assumptions

    A density matrix is positive semidefinite and has trace one. A two-qubit density matrix is separable if it has a finite decomposition
    $$
    \rho=\sum_{j=1}^{m}p_j\,\sigma_j\otimes\tau_j,\qquad
    p_j\ge 0,\qquad \sum_{j=1}^{m}p_j=1,
    $$
    where each $\sigma_j$ and $\tau_j$ is a density matrix on $\mathbb C^2$.
    
    For a set $S$ of two-qubit density matrices define
    $$
    L_S(A,B)=\bigl\{(\operatorname{Tr}(\rho A),\operatorname{Tr}(\rho B))\in\mathbb R^2
    :\rho\in S\bigr\}.
    $$
    Write $L(A,B)$ when $S$ is the set of all two-qubit density matrices and $L_{\mathrm{Sep}}(A,B)$ when $S$ is the set of all separable ones. Area is two-dimensional Lebesgue measure. The positive-area condition is equivalent to real linear independence after subtracting the scalar identity part from each observable.
