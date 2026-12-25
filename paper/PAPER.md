# Scale-Invariant Real Bohnenblust–Hille Inequalities on the Boolean Hypercube and Gaussian Space

**Authors:** Gemini Neon (xhigh) and Alex (asystemoffields)  
**Date:** December 2026

## Abstract

Classical Bohnenblust–Hille inequalities bound $\ell^{2m/(m+1)}$ norms of degree-$m$ Fourier–Walsh coefficients of polynomials by their $L^\infty$ norm and require a global degree truncation (Bohnenblust–Hille 1931; Defant–Frerick–Ortega-Cerdà–Ounaïes–Seip 2011; Bayart–Pellegrino–Seoane-Sepúlveda 2014; Defant–Mastyło–Pérez 2019; Slote–Tseng–Volberg `arXiv:2609.21144`; Barbosa–Núñez-Alarcón–Pellegrino–Raposo Jr. `arXiv:2610.15363`). We study a scale-invariant, unbounded counterpart on both the Boolean hypercube $Q_n = \{-1, 1\}^n$ and $d$-dimensional standard Gaussian space $(\mathbb{R}^d, \gamma_d)$, replacing $\|f\|_\infty^2$ by the squared $L^2(\ell^1)$-gradient energy $S_{1,2}(f) = \mathbb{E}\bigl[(\sum_i |D_i f|)^2\bigr]$ with no boundedness, Booleanity, or degree-truncation assumptions.

On $Q_n$, all main results are formalized in Lean 4 (`v4.33.1`) with zero external hypotheses and standard axioms only:
1. **Real Tensorization Reduction (`RealBHTensorization.lean`):** Any dimension-free bound $\mathrm{BH}(g) \le C_0 S_{1,2}(g)$ for unit-$L^2$ real functions implies $H(f) \le I(f)(1 + \ln C_0 + 2\ln(J_{\mathrm{real}}(f)/I(f)))$ for all unit-$L^2$ real $f$ with $I(f) > 0$, where $J_{\mathrm{real}}(f) = \mathbb{E}[|f|\sum_i |D_i f|] \ge I(f)$ (recovering $H(f) \le (1 + \ln C_0)I(f)$ on Boolean functions).
2. **Unconditional Degree-2, 3, 4 and Sharp Biased Degree-2 Bounds (`RealBH234Unconditional.lean`, `QSharpLW2AndQJump.lean`):** For all $n \ge 1$ and all real $f : Q_n \to \mathbb{R}$, $\mathrm{BH}_2(f) \le 180\,S_{1,2}(f)$, $\mathrm{BH}_3(f) \le 1627\,S_{1,2}(f)$, and $\mathrm{BH}_4(f) \le 8841\,S_{1,2}(f)$. Via a heavy/light unimodular phase-Riesz decomposition, $F_2(q; f) \le 4275\sqrt{q}\,S_{1,2}(f)$ for all $q \in (0, 1]$ and $\mathcal{LW}_2(f) \le 8550\,S_{1,2}(f)$ (tightened numerically via two-branch optimization to $1067.1\sqrt{q}$ and $920.6\,S_{1,2}(f)$).
3. **$p$-Biased $(2,4)$ Hypercontractivity, Multi-Step Jumps, and Quasi-Polynomial Growth (`QSharpLW2AndQJump.lean`):** An elementary one-bit $p$-biased $(2,4)$ Bonami inequality at $\eta_4(q) = q^{1/4}/\sqrt{3}$ combined with a multi-step hypergraph-Shearer jump yields $\mathrm{BH}_m(f) \le 4275\,(8m)^{3\lceil\log_2 m\rceil} S_{1,2}(f)$ for all $m \ge 1$ (optimized to $\exp((\frac{3}{4}\ln 2 + o(1))(\log_2 m)^2)$) and $\mathrm{BH}(T_\rho f) \le C_\rho S_{1,2}(f)$ for every $\rho \in (0, 1)$.

In continuous Gaussian space $(\mathbb{R}^d, \gamma_d)$, we provide complete analytic proofs (numerically audited in `scripts/verify_constants.py`):
4. **Block-CLT Transfer and Constant-1 Closures:** Exact constant-$1$ block-CLT transfer from $Q_{dK}$ to $\gamma_d$, plus constant-$1$ closures for $d = 1$, all rotated ridge functions $\phi(\theta\cdot Z)$ ($\theta \in S^{d-1}$), and $\mathrm{BH}_{\gamma_d}(F) \le (\sum_j \|\partial_j F\|_2)^2$.
5. **Gaussian Riesz–Sine Degree-2 Bound:** $\mathrm{BH}_{\gamma_d,2}(F) \le 16.413\,S_{1,2}^{\gamma_d}(F)$ and $F_2^{\gamma_d}(q; F) \le 16.413\,q\,S_{1,2}^{\gamma_d}(F)$ for all $q \in (0, 1]$ and $F \in H^1(\gamma_d)$.
6. **Exact Polynomial Ornstein–Uhlenbeck Heat-Flow:** An exact $\varepsilon$-regularized OU differential identity telescopes with weights $\frac{2}{r(r-1)}$ to $\sum_{r=2}^\infty \frac{2}{r^2(r-1)}\mathrm{BH}_{\gamma_d,r}(F) \le \mathcal{LW}_2^{\gamma_d}(F) \le 16.413\,S_{1,2}^{\gamma_d}(F)$, giving $\mathcal{LW}_m^{\gamma_d}(F) \le 8.207\,m(m-1)\,S_{1,2}^{\gamma_d}(F)$, $\mathrm{BH}_{\gamma_d,m}(F) \le 8.207\,m^2(m-1)\,S_{1,2}^{\gamma_d}(F)$ for all $m \ge 2$, and $\mathrm{BH}_{\gamma_d}(P_t F) = O(t^{-4})\,S_{1,2}^{\gamma_d}(F)$ for every $t > 0$.
7. **1D Gaussian Tensor-Limit Closure and Shifted-Step Lower Bound:** Signed-square OU noise-stability ($T_k \le A J/\sqrt{k}$) and adaptive-clipping log-Sobolev prove $T_{\gamma_1}(\phi) \le e^{19.48}$ for all nonconstant unit-$L^2$ $\phi \in H^1(\gamma_1)$, while the finite-time shifted step $P_{0.0054}\operatorname{sgn}(z - 1.97)$ attains $T_{\gamma_1} = 10.166310\dots$ (and $10.163665\dots$ at $\tau = 2.0, t = 0.005$), strictly above the universal $t \to 0^+$ step limit $16 e^\gamma / \pi \approx 9.070927$.

## 1. Conventions

- **Hypercube $Q_n = \{-1, 1\}^n$ (uniform measure):** $\hat f(S) = \mathbb{E}[f\chi_S]$, $D_i f(x) = \frac{1}{2}(f(x) - f(x^{\oplus i}))$, $I(f) = \sum_i \mathbb{E}[(D_i f)^2]$, $J_{\mathrm{real}}(f) = \mathbb{E}[|f|\sum_i |D_i f|]$, $S_{1,2}(f) = \mathbb{E}[(\sum_i |D_i f|)^2]$, $H(f) = \sum_S \eta(\hat f(S)^2)$ (nats), $\mathrm{BH}_m(f) = m(m!)^{1/m}(\sum_{|S|=m} |\hat f(S)|^{2m/(m+1)})^{(m+1)/m}$, $\mathrm{BH}(f) = \sum_{m=1}^n \mathrm{BH}_m(f)$, $F_m(q; f) = m(m!)^{1/m} q^m \mathbb{E}_x[(\sum_{|R|=m}|u_R(q,x)|^{p_m})^{2/p_m}]$ with $u_R(q,x) = (T_{\sqrt{1-q}}\partial_R f)(x)$ and $p_m = \frac{2m}{m+1}$, and $\mathcal{LW}_r(f) = \int_0^1 \frac{F_r(q;f)}{q}\,dq$.
- **Gaussian space $(\mathbb{R}^d, \gamma_d)$:** Orthonormal Hermite basis $h_\alpha$, $c_\alpha(F) = \mathbb{E}_{\gamma_d}[F h_\alpha]$, $I_{\gamma_d}(F) = \mathbb{E}[\|\nabla F\|_2^2]$, $J_{\gamma_d}(F) = \mathbb{E}[|F|\|\nabla F\|_1]$, $S_{1,2}^{\gamma_d}(F) = \mathbb{E}[\|\nabla F\|_1^2]$, $\mathrm{BH}_{\gamma_d,m}(F) = \frac{1}{(m-1)!}(\sum_{i \in [d]^m} |\mathbb{E}[\partial_{i_1}\cdots\partial_{i_m} F]|^{p_m})^{2/p_m}$, and $F_r^{\gamma_d}(q; F)$, $\mathcal{LW}_r^{\gamma_d}(F)$ via $P_t$ ($e^{-t} = \sqrt{1-q}$).

## 2. Main Theorems and Verification Provenance

| Paper Statement | Formula / Constant | Verification |
|---|---|---|
| Theorem 2.1 (`RealBHTensorization.lean`) | $I(f) \le J_{\mathrm{real}}(f)$; $S_{1,2}(f^{\otimes r}) = r^2 J_{\mathrm{real}}(f)^2 + r(S_{1,2}(f) - J_{\mathrm{real}}(f)^2)$ | Lean 4 (0 ext. hyp.) |
| Theorem 2.2 (`RealBHTensorization.lean`) | $I^2 e^{H/I - 1} \le \mathrm{BH}$; $\mathrm{BH} \le C_0 S_{1,2} \implies H \le I(1 + \ln C_0 + 2\ln(J_{\mathrm{real}}/I))$ | Lean 4 (0 ext. hyp.) |
| Remark 2.3 (Edge-Defect Identity) | $J_{\mathrm{real}}(f) - I(f) = \sum_i \mathbb{E}[\mathbf{1}_{f(x)f(x^{\oplus i})>0}\min(|f(x)|, |f(x^{\oplus i})|)|D_i f(x)|]$; ternary $I(g_+)+I(g_-) \le 4\mu I(f)$ | Analytic + Python |
| Theorem 3.2 (`RealBH234Unconditional.lean`) | $\mathrm{BH}_2 \le 180\,S_{1,2}$, $\mathrm{BH}_3 \le 1627\,S_{1,2}$, $\mathrm{BH}_4 \le 8841\,S_{1,2}$ | Lean 4 (0 ext. hyp.) |
| Theorem 3.3 (`QSharpLW2AndQJump.lean`) | $F_2(q) \le 4275\sqrt{q}\,S_{1,2}$, $\mathcal{LW}_2 \le 8550\,S_{1,2}$ (two-branch opt.: $1067.1$, $920.6$) | Lean 4 + Python |
| Lemma 4.1 (`QSharpLW2AndQJump.lean`) | $p$-biased $(2,4)$ Bonami at $\eta_4(q) = q^{1/4}/\sqrt{3}$; $W_s(g;\nu) \le (9/q)^{s/r}\|g\|_{L^{p_r}(\nu)}^2$ | Lean 4 (0 ext. hyp.) |
| Theorem 4.2 (`QSharpLW2AndQJump.lean`) | $\mathrm{BH}_m(f) \le 4275\,(8m)^{3\lceil\log_2 m\rceil} S_{1,2}(f)$; $\mathrm{BH}(T_\rho f) \le C_\rho S_{1,2}(f)$ ($\forall \rho \in (0, 1)$) | Lean 4 (0 ext. hyp.) |
| Proposition 5.1 (Block-CLT & Closures) | $S_{1,2}(f_K)/K \to S_{1,2}^{\gamma_d}$, $\mathrm{BH}_m(f_K)/K \to \mathrm{BH}_{\gamma_d,m}$; exact const. $1$ on $d=1$ and ridges | Analytic + Python |
| Theorem 5.2 (Gaussian Degree-2) | $\mathrm{BH}_{\gamma_d,2}(F) \le 16.413\,S_{1,2}^{\gamma_d}(F)$, $F_2^{\gamma_d}(q; F) \le 16.413\,q\,S_{1,2}^{\gamma_d}(F)$ | Analytic + Python |
| Theorem 5.4 (Polynomial OU Heat-Flow) | $\mathcal{LW}_m^{\gamma_d}(F) \le 8.207\,m(m-1)\,S_{1,2}^{\gamma_d}(F)$, $\mathrm{BH}_{\gamma_d,m}(F) \le 8.207\,m^2(m-1)\,S_{1,2}^{\gamma_d}(F)$ | Analytic + Python |
| Theorem 6.3 (1D Tensor Limit) | $T_{\gamma_1}(\phi) \le e^{19.48}$; $T_{\gamma_1}(P_{0.0054}\operatorname{sgn}(z - 1.97)) = 10.166310\dots > 16 e^\gamma / \pi$ | Analytic + Python |

Complete line-by-line proofs of every theorem appear in [main.tex](main.tex) and [main.pdf](main.pdf).

## 3. References

- A. Barbosa, D. Núñez-Alarcón, D. Pellegrino, and A. Raposo Jr., *Polynomial Bohnenblust–Hille bounds and Hardy–Littlewood inequalities for finite local systems*, `arXiv:2610.15363` (2026).
- F. Bayart, D. Pellegrino, and J. B. Seoane-Sepúlveda, *The Bohr radius of the $n$-dimensional polydisk is equivalent to $\sqrt{(\log n)/n}$*, *Adv. Math.* **264** (2014), 726–746.
- W. Beckner, *Inequalities in Fourier analysis*, *Ann. of Math.* (2) **102** (1975), no. 1, 159–182.
- H. F. Bohnenblust and E. Hille, *On the absolute convergence of Dirichlet series*, *Ann. of Math.* (2) **32** (1931), no. 3, 600–622.
- A. Bonami, *Étude des coefficients de Fourier des fonctions de $L^p(G)$*, *Ann. Inst. Fourier* **20** (1970), no. 2, 335–402.
- A. Defant, L. Frerick, J. Ortega-Cerdà, M. Ounaïes, and K. Seip, *The Bohnenblust–Hille inequality for homogeneous polynomials is hypercontractive*, *Ann. of Math.* (2) **174** (2011), no. 1, 485–497.
- A. Defant, M. Mastyło, and A. Pérez, *On the Fourier spectrum of functions on boolean cubes*, *Math. Ann.* **374** (2019), no. 1–2, 653–680.
- E. Friedgut and G. Kalai, *Every monotone graph property has a sharp threshold*, *Proc. Amer. Math. Soc.* **124** (1996), no. 10, 2993–3002.
- L. Gross, *Logarithmic Sobolev inequalities*, *Amer. J. Math.* **97** (1975), no. 4, 1061–1083.
- L. H. Loomis and H. Whitney, *An inequality related to the isoperimetric inequality*, *Bull. Amer. Math. Soc.* **55** (1949), no. 10, 961–962.
- E. Nelson, *The free Markov field*, *J. Funct. Anal.* **12** (1973), 211–227.
- J. Slote, C.-K. Tseng, and A. Volberg, *An $m^{2.943}$ Bohnenblust–Hille bound on the Boolean cube*, `arXiv:2609.21144` (2026).
