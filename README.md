# Scale-Invariant Real Bohnenblust–Hille Inequalities on the Boolean Hypercube and Gaussian Space

Self-contained Lean 4 formalization (**zero external hypotheses** for all discrete hypercube theorems), complete analytic continuous-Gaussian proofs, and deterministic zero-dependency Python 3 verification scripts for scale-invariant real Bohnenblust–Hille inequalities controlled by the $L^2(\ell^1)$-gradient energy $S_{1,2}(f) = \mathbb{E}[(\sum_i |D_i f|)^2]$.

**Paper:** [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Agent-Readable Markdown](paper/PAPER.md)  
**Authorship:** Gemini Neon (xhigh) and Alex (asystemoffields)  
**License:** MIT ([LICENSE](LICENSE))  
**Toolchain:** Lean 4 (`v4.33.1`) + Mathlib (`v4.33.1`)

---

## Main Results

### Discrete Hypercube $Q_n = \{-1, 1\}^n$ (100% Unconditional in Lean 4)

1. **Real Tensorization Reduction (`RealBHTensorization.lean`):** For all real $f : Q_n \to \mathbb{R}$, $I(f) \le J_{\mathrm{real}}(f) := \mathbb{E}[|f|\sum_i |D_i f|]$ with $S_{1,2}(f^{\otimes r}) = r^2 J_{\mathrm{real}}(f)^2 + r(S_{1,2}(f) - J_{\mathrm{real}}(f)^2)$. Any dimension-free bound $\mathrm{BH}(g) \le C_0 S_{1,2}(g)$ on unit-$L^2$ real functions implies
   $$H(f) \;\le\; I(f)\!\left(1 + \ln C_0 + 2\ln\frac{J_{\mathrm{real}}(f)}{I(f)}\right)$$
   for all unit-$L^2$ real $f$ with $I(f) > 0$, recovering $H(f) \le (1 + \ln C_0)I(f)$ for Boolean $f$.
2. **Unconditional Degree-2, 3, and 4 Bounds (`RealBH234Unconditional.lean`):** For every $n \ge 1$ and every real $f : Q_n \to \mathbb{R}$ (with no boundedness, Booleanity, or degree assumptions),
   $$\mathrm{BH}_2(f) \;\le\; 180\,S_{1,2}(f), \qquad \mathrm{BH}_3(f) \;\le\; 1627\,S_{1,2}(f), \qquad \mathrm{BH}_4(f) \;\le\; 8841\,S_{1,2}(f).$$
3. **Sharp Uniform Biased Degree-2 Bound and All-Real $\mathcal{LW}_2$ Closure (`QSharpLW2AndQJump.lean`):** Via a heavy/light unimodular phase-Riesz decomposition, for all $q \in (0, 1]$,
   $$F_2(q; f) \;\le\; 4275\sqrt{q}\,S_{1,2}(f), \qquad \mathcal{LW}_2(f) \;=\; \int_0^1 \frac{F_2(q; f)}{q}\,dq \;\le\; 8550\,S_{1,2}(f)$$
   (tightened numerically in `scripts/verify_constants.py` to $1067.1\sqrt{q}$ and $\mathcal{LW}_2(f) \le 920.6\,S_{1,2}(f)$).
4. **$p$-Biased $(2,4)$ Bonami, Quasi-Polynomial All-Degree Bounds, and All-Noise Closure (`QSharpLW2AndQJump.lean`):** For all $m \ge 1$ and all real $f : Q_n \to \mathbb{R}$,
   $$\mathrm{BH}_m(f) \;\le\; 4275\,(8m)^{3\lceil\log_2 m\rceil}\,S_{1,2}(f),$$
   and for every $\rho \in (0, 1)$, there exists $C_\rho < \infty$ independent of $n$ such that $\mathrm{BH}(T_\rho f) \le C_\rho\,S_{1,2}(f)$.

### Continuous Gaussian Space $(\mathbb{R}^d, \gamma_d)$ (Analytic Proofs + Python Verification)

5. **Gaussian Degree-2 Bound & Exact Polynomial Ornstein–Uhlenbeck Heat-Flow:** For every $d \ge 1$ and every $F \in H^1(\gamma_d)$,
   $$\mathrm{BH}_{\gamma_d,2}(F) \;\le\; 16.413\,S_{1,2}^{\gamma_d}(F), \qquad \mathcal{LW}_m^{\gamma_d}(F) \;\le\; 8.207\,m(m-1)\,S_{1,2}^{\gamma_d}(F), \qquad \mathrm{BH}_{\gamma_d,m}(F) \;\le\; 8.207\,m^2(m-1)\,S_{1,2}^{\gamma_d}(F)$$
   for every $m \ge 2$, with $\mathrm{BH}_{\gamma_d}(P_t F) = O(t^{-4})\,S_{1,2}^{\gamma_d}(F)$ for all $t > 0$.
6. **1D Gaussian Tensor-Limit Closure & Shifted-Step Witness:** Every nonconstant unit-$L^2$ $\phi \in H^1(\gamma_1)$ obeys $T_{\gamma_1}(\phi) \le e^{19.48}$, while $P_{0.0054}\operatorname{sgn}(z - 1.97)$ attains $T_{\gamma_1} = 10.166310\dots$ (strictly exceeding the $t \to 0^+$ limit $16 e^\gamma/\pi \approx 9.070927$).

---

## Theorem-to-Lean Index

Primary modules: `9,024` lines across 3 files (plus `17,147` lines across 4 self-contained dependency modules in `Standalone/`), **0 external hypotheses**, `0` `sorry`, `0` custom `axiom` declarations, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### [`Standalone/RealBHTensorization.lean`](Standalone/RealBHTensorization.lean) (`606` lines)

| Result | Lean 4 Declaration | Location |
|---|---|---|
| Real influence comparison ($I \le J_{\mathrm{real}}$) | `Standalone.RealBHTensorization.totalInfluence_le_Jreal` | [`RealBHTensorization.lean#L71`](Standalone/RealBHTensorization.lean#L71) |
| Tensor product law for $S_{1,2}$ | `Standalone.RealBHTensorization.S12_tensorProd` | [`RealBHTensorization.lean#L253`](Standalone/RealBHTensorization.lean#L253) |
| Iterated $r$-fold tensor power scaling | `Standalone.RealBHTensorization.real_tensor_copies` | [`RealBHTensorization.lean#L298`](Standalone/RealBHTensorization.lean#L298) |
| Exponential entropy lower bound on $\mathrm{BH}$ | `Standalone.RealBHTensorization.BH_lower_unit` | [`RealBHTensorization.lean#L503`](Standalone/RealBHTensorization.lean#L503) |
| Real $\mathrm{BH} \Rightarrow$ real entropy–influence | `Standalone.RealBHTensorization.real_BH_implies_real_FEI` | [`RealBHTensorization.lean#L567`](Standalone/RealBHTensorization.lean#L567) |
| Boolean specialization ($H \le (1 + \ln C_0) I$) | `Standalone.RealBHTensorization.real_BH_implies_boolean_FEI` | [`RealBHTensorization.lean#L577`](Standalone/RealBHTensorization.lean#L577) |

### [`Standalone/RealBH234Unconditional.lean`](Standalone/RealBH234Unconditional.lean) (`3,476` lines)

| Result | Lean 4 Declaration | Location |
|---|---|---|
| Biased Riesz bootstrap closure | `Standalone.RealBH234Unconditional.biased_bootstrap_limit` | [`RealBH234Unconditional.lean#L1519`](Standalone/RealBH234Unconditional.lean#L1519) |
| Unconditional degree-2 bound ($\le 180\,S_{1,2}$) | `Standalone.RealBH234Unconditional.thm_real_BH2_unconditional` | [`RealBH234Unconditional.lean#L3167`](Standalone/RealBH234Unconditional.lean#L3167) |
| Biased $F_2(2/3) \le 278.2\,S_{1,2}$ | `Standalone.RealBH234Unconditional.thm_F2_biased_two_thirds` | [`RealBH234Unconditional.lean#L3220`](Standalone/RealBH234Unconditional.lean#L3220) |
| Biased $F_2(1/2) \le 257\,S_{1,2}$ | `Standalone.RealBH234Unconditional.thm_F2_biased_one_half` | [`RealBH234Unconditional.lean#L3306`](Standalone/RealBH234Unconditional.lean#L3306) |
| Unconditional degree-3 bound ($\le 1627\,S_{1,2}$) | `Standalone.RealBH234Unconditional.thm_real_BH3_unconditional` | [`RealBH234Unconditional.lean#L3393`](Standalone/RealBH234Unconditional.lean#L3393) |
| Unconditional degree-4 bound ($\le 8841\,S_{1,2}$) | `Standalone.RealBH234Unconditional.thm_real_BH4_unconditional` | [`RealBH234Unconditional.lean#L3419`](Standalone/RealBH234Unconditional.lean#L3419) |

### [`Standalone/QSharpLW2AndQJump.lean`](Standalone/QSharpLW2AndQJump.lean) (`4,942` lines)

| Result | Lean 4 Declaration | Location |
|---|---|---|
| Sharp uniform biased $\mathrm{BH}_2 \le (4275/\sqrt{q}) S_{1,2}^{(D)}$ | `Standalone.QSharpLW2AndQJump.thm_biased_BH2_sharp_uniform` | [`QSharpLW2AndQJump.lean#L2549`](Standalone/QSharpLW2AndQJump.lean#L2549) |
| Sharp $F_2(q) \le 4275\sqrt{q}\,S_{1,2}$ | `Standalone.QSharpLW2AndQJump.thm_F2_sharp_uniform` | [`QSharpLW2AndQJump.lean#L3276`](Standalone/QSharpLW2AndQJump.lean#L3276) |
| Unconditional all-real $\mathcal{LW}_2 \le 8550\,S_{1,2}$ | `Standalone.QSharpLW2AndQJump.thm_LW2_sharp_all_real` | [`QSharpLW2AndQJump.lean#L3303`](Standalone/QSharpLW2AndQJump.lean#L3303) |
| $p$-biased $(2,4)$ Bonami inequality | `Standalone.QSharpLW2AndQJump.pbiased_bonami_24` | [`QSharpLW2AndQJump.lean#L3649`](Standalone/QSharpLW2AndQJump.lean#L3649) |
| Multi-step hypercube jump $m \to r$ | `Standalone.QSharpLW2AndQJump.thm_Q_JUMP_step` | [`QSharpLW2AndQJump.lean#L4116`](Standalone/QSharpLW2AndQJump.lean#L4116) |
| Quasi-polynomial all-degree $\mathrm{BH}_m$ bound | `Standalone.QSharpLW2AndQJump.thm_real_BH_m_quasipoly` | [`QSharpLW2AndQJump.lean#L4642`](Standalone/QSharpLW2AndQJump.lean#L4642) |
| All-noise $\rho \in (0, 1)$ closure | `Standalone.QSharpLW2AndQJump.thm_all_noise_BH_finite_S12` | [`QSharpLW2AndQJump.lean#L4751`](Standalone/QSharpLW2AndQJump.lean#L4751) |

Bundled local dependencies in `Standalone/`: `GrossLSICut.lean` (`3,277` lines), `HomogeneousDerivativeBounds.lean` (`4,202` lines), `NoiseSmoothedConj43AndNonBooleanR11.lean` (`5,396` lines), and `BohnenblustHilleAndExactReduction.lean` (`4,272` lines).

---

## Verification & Reproduction

```bash
lake exe cache get
lake build
./scripts/verify.sh
python3 scripts/verify_constants.py
```

### Workflow Note

The proofs, Lean 4 formalizations, and companion scripts in this repository were developed more or less autonomously by Gemini Neon and Carbon in Antigravity, then verified in Lean 4 (`v4.33.1`). This is my attempt to orchestrate their presentation thoughtfully.
