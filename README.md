# A solution to Dar’s conjecture in Lean

This repository is a Lean 4 formalization of [*A solution to Dar’s conjecture*](https://arxiv.org/pdf/2612.29265) by Yude Liu, Xinbao Lu, Qiang Sun, and Kaiwen Yang.

The Lean code formalizes the **first proof** described in the paper’s [AI use disclosure (pp. 42–43)](https://arxiv.org/pdf/2612.29265v1#page=42). That proof combines analysis and geometry with techniques from equivariant topology and Hodge theory. The main text of the paper presents the **second proof**, which takes a more direct analytic approach.

The theorem and equation numbers below follow [arXiv:2612.29265v1](https://arxiv.org/abs/2612.29265v1) (17 December 2026, 43 pages). Some [source comments](Paper/Statement.lean#L13-L17) use the numbering of an earlier 24-page manuscript.

## Main results

The [statements on page 2](https://arxiv.org/pdf/2612.29265v1#page=2) concern convex bodies in $\mathbb R^n$. Lean takes $n>0$. [`Paper.Body`](Paper/Statement.lean#L34) means a compact convex set with nonempty interior. [`Paper.Based`](Paper/Statement.lean#L35) additionally requires the origin to lie in that interior.

| Paper result | Lean proof | Scope |
| --- | --- | --- |
| Dar’s conjecture, (1.1) | [`Paper.dar_conjecture`](Paper.lean#L22-L32) | Full inequality for arbitrary convex bodies, including positivity and attainment of the maximum overlap. |
| Theorem 1.1, (1.3) | [`Paper.dar_A`](Paper/MainTheorems.lean#L18) | Full centroid-aligned inequality and its comparison with (1.1). See [`Paper.TheoremA`](Paper/Statement.lean#L70-L78). |
| Theorem 1.1, equality in (1.3) and (1.1) | [`Paper.dar_C`](Paper/MainTheorems.lean#L21), second conjunct | [`Paper.OrdinaryEquality`](Paper/Statement.lean#L94-L101) characterizes equality in each bound by the same condition on the **centroid-aligned pair**. |
| Theorem 1.2, (1.4) | [`Paper.dar_B`](Paper/WeightedInequality.lean#L28) | Full Laplace-transform inequality for two based bodies. See [`Paper.TheoremB`](Paper/Statement.lean#L81-L85). |
| Theorem 1.2, equality in (1.4) | [`Paper.dar_C`](Paper/MainTheorems.lean#L21), first conjunct | [`Paper.WeightedEquality`](Paper/Statement.lean#L88-L91) characterizes equality on the **original pair**, with the origin fixed. |

### The two volume bounds

Write $V$ for volume and $\widetilde K=K-c_K$ for translation by the negative centroid. The [two overlaps](Paper/Statement.lean#L39-L42) are

$$
M=\max_{z\in\mathbb R^n} V(K\cap(L+z)),\qquad M_0=V(\widetilde K\cap\widetilde L).
$$

With [`Paper.rhs`](Paper/Statement.lean#L25-L26) written as $g(t)=t^{1/n}+(V(K)V(L)/t)^{1/n}$, `Paper.dar_A` proves

$$
0<M_0\le M,\qquad g(M)\le g(M_0)\le V(K+L)^{1/n}.
$$

The last inequality is (1.3). Combining the two comparisons gives (1.1). The additional equivalence $g(M)=g(M_0)\iff M=M_0$ concerns the two lower bounds. Equality with $V(K+L)^{1/n}$ is classified separately by `Paper.dar_C`.

### The Laplace-transform bound

For a based body $D$, set $\Psi(D)=\min_{\xi\in\mathbb R^n}\int_D e^{\langle \xi,x\rangle}\,dx$. Lean defines [`Paper.Ψ`](Paper/Statement.lean#L43-L44) by an infimum. [`Paper.psi_minimum`](Paper/Minimum.lean#L85-L88) proves positivity and attainment, and [`Paper.unique_minimum`](Paper/Minimum.lean#L128-L131) proves uniqueness of the minimizer. Each of the four sets in (1.4) has its own minimization.

$$
\Psi(K+L)^{1/n}\ge
\Psi(K\cap L)^{1/n}+
\left(\frac{\Psi(K)\Psi(L)}{\Psi(K\cap L)}\right)^{1/n}.
$$

## Equality cases and formula (1.2)

Theorem 1.1 uses `Paper.Model true` on $(X,Y)=(\widetilde K,\widetilde L)$. Theorem 1.2 uses `Paper.Model false` on $(X,Y)=(K,L)$. In each case equality holds **if and only if** there are compact convex sets $K_1,K_2$ in complementary subspaces and $r>0$ such that

$$
X=rK_1+K_2,\qquad Y=K_1+rK_2.
$$

[`Paper.Model`](Paper/Statement.lean#L62-L67) uses an equivalent normalization. It allows a positive dilation $Y=aX$ separately. For two positive-dimensional factors it uses $X=U+tW$, $Y=tU+W$ with $0<t<1$. The subspaces may be oblique. The following change of variables explains the match with (1.2).

- For $0<r<1$, take $(U,W,t)=(K_2,K_1,r)$. For $r>1$, take $(U,W,t)=(rK_1,rK_2,1/r)$.
- If $r=1$ or a factor is zero-dimensional, the pair consists of positive dilates. Conversely, $Y=aX$ is (1.2) with $K_1=\{0\}$, $K_2=X$ and $r=a$.
- The origin lies in the interior of each [factor](Paper/Statement.lean#L55-L58) relative to its subspace because the direct-sum coordinates identify $X$ with a product containing the origin in its interior. For the aligned pair, [`Paper.centered_model`](Paper/ProductCenters.lean#L65-L73) derives the intrinsic centroid conditions from [centering](Paper/Body.lean#L46-L64).

[`Paper.TheoremC`](Paper/Statement.lean#L103) combines the two classifications. [`Paper.weighted_of_B`](Paper/Classification.lean#L21-L28) and [`Paper.ordinary_of_B`](Paper/Classification.lean#L30-L37) each take `TheoremB` as a premise. `Paper.dar_C` applies [`Paper.C_of_B`](Paper/Classification.lean#L39) to the proved `Paper.dar_B`, leaving no additional hypothesis on either pair of bodies.

## Further results and scope

- **[Theorem 5.1, pp. 40–42](https://arxiv.org/pdf/2612.29265v1#page=40).** [`Paper.equivalences`](Paper/Transfer.lean#L135-L141) relates [`Paper.MaximalBound` and `Paper.AlignedBound`](Paper/Transfer.lean#L110-L116) to `Paper.TheoremB` through `Paper.TheoremA`. These are assertions over all dimensions. The paper quantifies over $n\ge 2$ and Lean over $n>0$. The [forward comparisons in (5.7)](Paper/Implication.lean#L46-L76) work in each dimension. The [reverse argument](Paper/Transfer.lean#L118-L124) uses the maximal bound only in a dimension $m\ge 3$, which can differ from the starting dimension.
- **[Strict convexity remark, p. 40](https://arxiv.org/pdf/2612.29265v1#page=40).** With equality in (1.4), the first conjunct of `Paper.dar_C` gives the model. If either body is strictly convex, [`Paper.Model.strict_dilation`](Paper/BoundarySegments.lean#L53-L58) then gives $L=aK$ for some $a>0$.
- **[Theorem 4.1, p. 21](https://arxiv.org/pdf/2612.29265v1#page=21) — convex-body specialization only.** For $0<r<1$ and $s=1+r$, [`Paper.Equality.fixed`](Paper/FixedEquality.lean#L70-L72) applied to `Paper.dar_B` gives the convex-body inequality [(5.6)](https://arxiv.org/pdf/2612.29265v1#page=39) for based bodies in positive dimension. [`Paper.Fixed`](Paper/Fixed.lean#L24-L25) uses [`Paper.Scalar.coeff`](Paper/Scalar.lean#L17) and $2-s=1-r$. [`Paper.all_fixed_iff`](Paper/Fixed.lean#L38-L42) relates the whole family to (1.4).

The general inequality for five potentials and its equality criterion (4.3), as well as the analytic estimates in [Theorem 3.1](https://arxiv.org/pdf/2612.29265v1#page=7) and [Theorem 3.6](https://arxiv.org/pdf/2612.29265v1#page=20), have no verified full correspondence in this repository.
