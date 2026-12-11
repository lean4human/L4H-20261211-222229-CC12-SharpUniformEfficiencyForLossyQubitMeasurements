# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharp uniform efficiency bound for lossy qubit measurements

## Original statement

    Fix an integer $n\ge 3$, an angle $\theta\in[0,\pi/2]$, and a common detection efficiency $\eta\in[0,1]$. Among indexed families of $n$ unit Bloch vectors $r_1,\ldots,r_n\in\mathbb{R}^3$, consider all those with
    $$
    \max_{2\le y\le n}\arccos\bigl(\lvert r_1\cdot r_y\rvert\bigr)=\theta.
    $$
    Is it true for every $n$, $\theta$, and $\eta$ in these ranges that **every** family at that angle is $G$-jointly measurable at efficiency $\eta$ if and only if
    $$
    \eta\le \frac{1+\sin\theta}{1+2\sin\theta}?
    $$
    The paper proves the sufficient direction. Sharpness asks whether for every efficiency above the bound there is a family of the prescribed size and angle that fails $G$-joint measurability. The authors report numerical evidence from the symmetric triple $r_1=\hat z$, $r_2=\cos\theta\,\hat z+\sin\theta\,\hat x$, $r_3=\cos\theta\,\hat z-\sin\theta\,\hat x$, where $\hat x$ and $\hat z$ are the standard coordinate unit vectors.

## Source or original work

    Edwin Peter Lobo, Maria Balanzó-Juandó, and Stefano Pironio, Generalized measurement incompatibility, arXiv preprint 2605.16151, version one, 2026. Section Four, subsection B, case d, Equations Thirty-Seven and Thirty-Eight and the following paragraph on page eight.

## Definitions and assumptions

    Let $\boldsymbol{\sigma}=(X,Y,Z)$ be the Pauli matrices and let $I$ be the identity on $\mathbb{C}^2$. The lossy effects are
    $$
    B^\eta_{\pm\mid y}=\frac{\eta}{2}(I\pm r_y\cdot\boldsymbol{\sigma}),\qquad B^\eta_{\varnothing\mid y}=(1-\eta)I.
    $$
    Use $G_1=\{+,-\}$ and $G_y=\emptyset$ for $y\ge 2$. A deterministic guess is a sign $g\in\{+,-\}$ for the first setting. In the paper's definition, $G$-joint measurability means there are positive semidefinite two-by-two complex matrices $E_{g,b\mid y}$ for $b\in\{+,-,\varnothing\}$, and common marginals $W_g$, satisfying
    $$
    \sum_{g,b}E_{g,b\mid y}=I,\qquad \sum_b E_{g,b\mid y}=W_g,\qquad
    \sum_g E_{g,b\mid y}=B^\eta_{b\mid y}
    $$
    for every applicable index. For each $g$, $S_g=W_g-E_{g,\varnothing\mid 1}$ is positive semidefinite and $E_{g,b\mid 1}=\mathbf{1}_{b=g}S_g$ for $b\in\{+,-\}$. The settings with empty $G_y$ have zero starred effect. Setting labels can repeat a Bloch axis.
