import Standalone.GrossLSICut
import Standalone.HomogeneousDerivativeBounds

/-!
# Noise-Smoothed Conjecture 4.3, Unconditional Non-Boolean `R11-1`,
  All-`m` Hypergraph Shearer (`Thm B5-m`), Dimension-Free `Thm B3`,
  and Zero-Pole `k = 3` / Degree-`d` `SV-HFD` & Conjecture 4.3

100% self-contained, zero-external-hypothesis, completely verified Lean 4.33.1
formalization of Strike Team B's audited Stage-2 theorem chain on the Boolean hypercube `Q_n`:

1. **Parts I–II (Elementary Foundations, Heat Semigroup, Stroock–Varopoulos & Bonami–Beckner):**
   - `signedPow` calculus, MVT power inequalities, and pointwise Stroock–Varopoulos inequality
     (proved without singular integrals via the `sinh` Cauchy–Schwarz identity on `[-1, 1]`).
   - Hypercube noise / heat semigroup `noiseOp`, `heatOp`, Markov kernel representation,
     and exact `E_p` heat-flow dissipation with sharp diagonal retention.
   - Self-contained **Bonami–Beckner Hypercontractivity** (`bonami_beckner_L2_le_Lp`):
     `‖T_{√(p-1)} u‖₂^p ≤ ‖u‖_p^p` for all `n`, `p ∈ (1, 2]`, proved directly from
     `GrossLSICut.gross_lsi` + Stroock–Varopoulos via Gross's semigroup derivative.
2. **Part III (`the corresponding analytic bound` — Dimension-Free `Q_n` Skorokhod, `𝔼[S²]`, Hessian `L^r`, Heavy Spectrum, `k = 1, 2`):**
   - `thm_B3a_discrete_skorokhod`: `‖∑_j h_j‖₂² ≤ E(f)` (exact constant `1`).
   - `thm_B3b_grad_r_L2`: `𝔼[(∑_j |D_j f|^r)²] ≤ (1 + 2r / (1 - ε))² E(f)`.
   - `thm_B3c_hessian_Lr_offdiag` & `thm_B3c_hessian_Lr`:
     `∑_{j ≠ ℓ} ‖D_j D_ℓ f‖_r^r ≤ A(ε) E(f)^{ε/2} E_off(f)^{1 - ε/2} ≤ A(ε) E(f)`.
   - `thm_B3_heavy_spectrum`: `‖L f‖₂² ≤ (1 - ε)^{-2} E(f)`.
   - `thm_B3d_k12_sv_hfd` & `thm_B3d_deg2_the convex L1-gradient inequality`.
3. **Part IV (`the corresponding analytic bound-m` — Exact All-`m` Hypergraph Shearer Inequality, `1 ≤ m ≤ k`):**
   - `friedgut_loomis_whitney_hypergraph`: log-free direct Hölder induction for all `1 ≤ m ≤ k`.
   - `thm_B5m_hypergraph_shearer` and `m = 1` (Singleton) / `m = 2` (Pairwise) corollaries.
4. **Part V (`the corresponding analytic bound` & `the corresponding analytic bound` — Zero-Pole `k = 3` `SV-HFD` & Degree-3 / Degree-`d` `Conj 4.3`):**
   - `thm_B6_k3_zero_pole_sv_hfd` (zero pole even at `ε = 1/2`, via `deg1_khintchine_fourth_moment`).
   - `thm_B6_deg3_the convex L1-gradient inequality`, `thm_B4_all_degree_sv_hfd`, and `thm_B4_deg_d_the convex L1-gradient inequality`.
5. **Part VI (`the corresponding analytic bound` — Sharp `ε`-Uniform Noise-Smoothed `Conj 4.3` & Unconditional Non-Boolean `R11-1`):**
   - `thm_B7_noise_smoothed_the convex L1-gradient inequality_sharp`: `ℳ_ε(T_{e^{-2ε}} f) ≤ E_{2-2ε}(f)` (exact constant `1`!)
     for ALL `f : Q_n → [-1, 1]` and ALL `ε ∈ (0, 1/5]`.
   - `thm_B7_noise_smoothed_the convex L1-gradient inequality`: `ℳ_ε(T_{e^{-2ε}} f) ≤ ((1 - ε)/(1 - 2ε)) E_{2-2ε}(f)`
     for ALL `f : Q_n → [-1, 1]` and ALL `ε ∈ (0, 1/4]`.
   - `thm_B7_nonboolean_R11_sharp` & `thm_B7_nonboolean_R11`:
     `H_{≠∅}(f) - E_ent(f) ≤ 4 ‖L f‖₂² ≤ I₂(f) + 4 ‖L f‖₂²` for ALL `f : Q_n → [-1, 1]`.
-/

open scoped BigOperators
open Finset

namespace Standalone.NoiseSmoothedConj43AndNonBooleanR11

open Standalone.GrossLSICut
open Standalone.HomogeneousDerivativeBounds

/-! ## Part I: Signed Power, Elementary Calculus Bounds, and Pointwise Stroock–Varopoulos -/

/-- Odd signed power `ϕ_q(u) = sgn(u) |u|^q` (with `ϕ_q(0) = 0` for `q ≠ 0`). -/
noncomputable def signedPow (q u : ℝ) : ℝ :=
  if 0 ≤ u then u ^ q else -((-u) ^ q)

lemma signedPow_of_nonneg {q u : ℝ} (hu : 0 ≤ u) : signedPow q u = u ^ q :=
  if_pos hu

lemma signedPow_of_neg {q u : ℝ} (hu : u < 0) : signedPow q u = -((-u) ^ q) :=
  if_neg (not_le.mpr hu)

lemma signedPow_zero {q : ℝ} (hq : q ≠ 0) : signedPow q 0 = 0 := by
  rw [signedPow_of_nonneg le_rfl, Real.zero_rpow hq]

lemma signedPow_neg {q : ℝ} (hq : q ≠ 0) (u : ℝ) : signedPow q (-u) = -signedPow q u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [signedPow_of_neg hu, signedPow_of_nonneg (by linarith), neg_neg]
  · simp [signedPow_zero hq]
  · rw [signedPow_of_nonneg hu.le, signedPow_of_neg (by linarith), neg_neg]

lemma abs_signedPow {q : ℝ} (u : ℝ) : |signedPow q u| = |u| ^ q := by
  rcases le_or_gt 0 u with hu | hu
  · rw [signedPow_of_nonneg hu, abs_of_nonneg (Real.rpow_nonneg hu q), abs_of_nonneg hu]
  · rw [signedPow_of_neg hu, abs_neg, abs_of_nonneg (Real.rpow_nonneg (by linarith) q),
      abs_of_neg hu]

lemma signedPow_sq {q : ℝ} (u : ℝ) : (signedPow q u) ^ 2 = |u| ^ (2 * q) := by
  have h1 : (signedPow q u) ^ 2 = |signedPow q u| ^ 2 := (sq_abs _).symm
  rw [h1, abs_signedPow u, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg u)]
  ring_nf

lemma mul_signedPow {q : ℝ} (hq : 0 < q) (u : ℝ) : u * signedPow q u = |u| ^ (q + 1) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [signedPow_of_neg hu, abs_of_neg hu]
    have hpos : 0 < -u := by linarith
    calc u * -((-u) ^ q) = (-u) * (-u) ^ q := by ring
      _ = (-u) ^ (1 : ℝ) * (-u) ^ q := by rw [Real.rpow_one]
      _ = (-u) ^ (1 + q) := (Real.rpow_add hpos 1 q).symm
      _ = (-u) ^ (q + 1) := by ring_nf
  · rw [zero_mul, abs_zero, Real.zero_rpow (by linarith)]
  · rw [signedPow_of_nonneg hu.le, abs_of_pos hu]
    calc u * u ^ q = u ^ (1 : ℝ) * u ^ q := by rw [Real.rpow_one]
      _ = u ^ (1 + q) := (Real.rpow_add hu 1 q).symm
      _ = u ^ (q + 1) := by ring_nf

lemma signedPow_nonneg_iff {q u : ℝ} (hu : 0 ≤ u) :
    0 ≤ signedPow q u := by
  rw [signedPow_of_nonneg hu]
  exact Real.rpow_nonneg hu q

/-- Elementary power inequality for `r ≥ 1` and `t ∈ [0, 1]`: `1 - t^r ≤ r (1 - t)`. -/
lemma one_sub_rpow_le_mul_one_sub {r t : ℝ} (hr : 1 ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t ^ r ≤ r * (1 - t) := by
  let g : ℝ → ℝ := fun x => x ^ r - r * x
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
    exact continuousOn_id.rpow_const fun x _ => Or.inr (by linarith)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (r * x ^ (r - 1) - r) x := by
    intro x hx
    have h1 := Real.hasDerivAt_rpow_const (p := r) (x := x) (Or.inl hx.1.ne')
    have h2 : HasDerivAt (fun y : ℝ => r * y) r x := by
      simpa using (hasDerivAt_id x).const_mul r
    exact h1.fun_sub h2
  have hanti : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x hx).deriv]
      have hpow : x ^ (r - 1) ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le (by linarith)
      nlinarith
  have hle : g 1 ≤ g t := hanti ⟨ht0, ht1⟩ ⟨by norm_num, le_rfl⟩ ht1
  dsimp [g] at hle
  rw [Real.one_rpow] at hle
  linarith

/-- MVT bound for `u ↦ |u|^r` (`r ≥ 1`):
    `| |a|^r - |b|^r | ≤ r * (max |a| |b|)^(r - 1) * |a - b|`. -/
lemma abs_rpow_sub_le {r : ℝ} (hr : 1 ≤ r) (a b : ℝ) :
    abs (|a| ^ r - |b| ^ r) ≤ r * (max |a| |b|) ^ (r - 1) * |a - b| := by
  have haux : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ^ r - x ^ r ≤ r * y ^ (r - 1) * (y - x) := by
    intro x y hx hxy
    rcases eq_or_lt_of_le (hx.trans hxy) with rfl | hypos
    · have hx0 : x = 0 := le_antisymm hxy hx
      subst hx0
      simp [Real.zero_rpow (by linarith : r ≠ 0)]
    · have ht0 : 0 ≤ x / y := div_nonneg hx hypos.le
      have ht1 : x / y ≤ 1 := (div_le_one hypos).mpr hxy
      have h1 := one_sub_rpow_le_mul_one_sub hr ht0 ht1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hypos.le r)
      have hdiv : y ^ r * (x / y) ^ r = x ^ r := by
        rw [Real.div_rpow hx hypos.le]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hypos r)]
      have hpow : y ^ r = y ^ (r - 1) * y := by
        calc y ^ r = y ^ ((r - 1) + 1) := by ring_nf
          _ = y ^ (r - 1) * y ^ (1 : ℝ) := Real.rpow_add hypos (r - 1) 1
          _ = y ^ (r - 1) * y := by rw [Real.rpow_one]
      have hlhs : y ^ r * (1 - (x / y) ^ r) = y ^ r - x ^ r := by
        rw [mul_sub, mul_one, hdiv]
      have hrhs : y ^ r * (r * (1 - x / y)) = r * y ^ (r - 1) * (y - x) := by
        rw [hpow]
        field_simp [hypos.ne']
      linarith
  have hrev : abs (|a| - |b|) ≤ |a - b| := abs_abs_sub_abs_le_abs_sub a b
  have hM_nonneg : 0 ≤ r * (max |a| |b|) ^ (r - 1) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (le_trans (abs_nonneg a) (le_max_left _ _)) _)
  rcases le_total |a| |b| with hle | hle
  · have hmax : max |a| |b| = |b| := max_eq_right hle
    have hpow_le : |a| ^ r ≤ |b| ^ r := Real.rpow_le_rpow (abs_nonneg a) hle (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hpow_le), neg_sub, hmax]
    calc |b| ^ r - |a| ^ r ≤ r * |b| ^ (r - 1) * (|b| - |a|) := haux (abs_nonneg a) hle
      _ ≤ r * |b| ^ (r - 1) * |a - b| := by
        have hba : |b| - |a| ≤ |a - b| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hrev
          exact hrev
        exact mul_le_mul_of_nonneg_left hba (by rw [← hmax]; exact hM_nonneg)
  · have hmax : max |a| |b| = |a| := max_eq_left hle
    have hpow_le : |b| ^ r ≤ |a| ^ r := Real.rpow_le_rpow (abs_nonneg b) hle (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hpow_le), hmax]
    calc |a| ^ r - |b| ^ r ≤ r * |a| ^ (r - 1) * (|a| - |b|) := haux (abs_nonneg b) hle
      _ ≤ r * |a| ^ (r - 1) * |a - b| := by
        have hab : |a| - |b| ≤ |a - b| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hrev
          exact hrev
        exact mul_le_mul_of_nonneg_left hab (by rw [← hmax]; exact hM_nonneg)

/-- Elementary concave power inequality for `α ∈ (0, 1)` and `t ∈ [0, 1]`: `α (1 - t) ≤ 1 - t^α`. -/
lemma mul_one_sub_le_one_sub_rpow {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    α * (1 - t) ≤ 1 - t ^ α := by
  let g : ℝ → ℝ := fun x => x ^ α - α * x
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
    exact continuousOn_id.rpow_const fun x _ => Or.inr hα0.le
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (α * x ^ (α - 1) - α) x := by
    intro x hx
    have h1 := Real.hasDerivAt_rpow_const (p := α) (x := x) (Or.inl hx.1.ne')
    have h2 : HasDerivAt (fun y : ℝ => α * y) α x := by
      simpa using (hasDerivAt_id x).const_mul α
    exact h1.fun_sub h2
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x hx).deriv]
      have hpow : 1 ≤ x ^ (α - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2.le (by linarith)
      nlinarith
  have hle : g t ≤ g 1 := hmono ⟨ht0, ht1⟩ ⟨by norm_num, le_rfl⟩ ht1
  dsimp [g] at hle
  rw [Real.one_rpow] at hle
  linarith

/-- Lower bound for `ϕ_{1-ε}(a) - ϕ_{1-ε}(b)` on all of `ℝ²` (`ε ∈ (0, 1)`):
    `(1 - ε) |a - b| ≤ (max |a| |b|)^ε * |ϕ_{1-ε}(a) - ϕ_{1-ε}(b)|`. -/
lemma diff_le_signedPow_diff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (a b : ℝ) :
    (1 - ε) * |a - b| ≤
      (max |a| |b|) ^ ε * |signedPow (1 - ε) a - signedPow (1 - ε) b| := by
  set α : ℝ := 1 - ε
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith
  have hsame : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → α * (y - x) ≤ y ^ ε * (y ^ α - x ^ α) := by
    intro x y hx hxy
    rcases eq_or_lt_of_le (hx.trans hxy) with rfl | hypos
    · have hx0 : x = 0 := le_antisymm hxy hx
      subst hx0
      simp [Real.zero_rpow hε0.ne', Real.zero_rpow hα0.ne']
    · have ht0 : 0 ≤ x / y := div_nonneg hx hypos.le
      have ht1 : x / y ≤ 1 := (div_le_one hypos).mpr hxy
      have h1 := mul_one_sub_le_one_sub_rpow hα0 hα1 ht0 ht1
      have hmul := mul_le_mul_of_nonneg_left h1 hypos.le
      have hpow : y = y ^ ε * y ^ α := by
        calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
          _ = y ^ (ε + α) := by congr 1; dsimp [α]; ring
          _ = y ^ ε * y ^ α := Real.rpow_add hypos ε α
      have hdiv : y ^ α * (x / y) ^ α = x ^ α := by
        rw [Real.div_rpow hx hypos.le]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hypos α)]
      have hlhs : y * (α * (1 - x / y)) = α * (y - x) := by
        field_simp [hypos.ne']
      have hrhs : y * (1 - (x / y) ^ α) = y ^ ε * (y ^ α - x ^ α) := by
        calc y * (1 - (x / y) ^ α)
            = (y ^ ε * y ^ α) * (1 - (x / y) ^ α) := by rw [← hpow]
          _ = y ^ ε * (y ^ α - y ^ α * (x / y) ^ α) := by ring
          _ = y ^ ε * (y ^ α - x ^ α) := by rw [hdiv]
      linarith
  have hopp : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → α * (x + y) ≤ (max x y) ^ ε * (x ^ α + y ^ α) := by
    intro x y hx hy
    have hM : 0 ≤ max x y := le_trans hx (le_max_left x y)
    have hx_le : x ≤ (max x y) ^ ε * x ^ α := by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp [Real.zero_rpow hα0.ne']
      · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
          _ = x ^ (ε + α) := by congr 1; dsimp [α]; ring
          _ = x ^ ε * x ^ α := Real.rpow_add hxpos ε α
          _ ≤ (max x y) ^ ε * x ^ α :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx (le_max_left x y) hε0.le)
              (Real.rpow_nonneg hx α)
    have hy_le : y ≤ (max x y) ^ ε * y ^ α := by
      rcases eq_or_lt_of_le hy with rfl | hypos
      · simp [Real.zero_rpow hα0.ne']
      · calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
          _ = y ^ (ε + α) := by congr 1; dsimp [α]; ring
          _ = y ^ ε * y ^ α := Real.rpow_add hypos ε α
          _ ≤ (max x y) ^ ε * y ^ α :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy (le_max_right x y) hε0.le)
              (Real.rpow_nonneg hy α)
    have hsum : x + y ≤ (max x y) ^ ε * (x ^ α + y ^ α) := by linarith
    nlinarith
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [signedPow_of_nonneg ha, signedPow_of_nonneg hb, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ha hab hα0.le)), neg_sub]
      exact hsame ha hab
    · rw [max_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hab hα0.le))]
      exact hsame hb hab
  · rw [signedPow_of_nonneg ha, signedPow_of_neg hb, abs_of_nonneg ha, abs_of_neg hb]
    have hsub : a - b = a + (-b) := by ring
    have hsub2 : a ^ α - -((-b) ^ α) = a ^ α + (-b) ^ α := by ring
    rw [hsub, hsub2, abs_of_nonneg (by linarith),
      abs_of_nonneg (add_nonneg (Real.rpow_nonneg ha α) (Real.rpow_nonneg (by linarith) α))]
    exact hopp ha (by linarith)
  · rw [signedPow_of_neg ha, signedPow_of_nonneg hb, abs_of_neg ha, abs_of_nonneg hb]
    have hsub : |a - b| = (-a) + b := by
      rw [abs_of_nonpos (by linarith)]; ring
    have hle0 : -((-a) ^ α) - b ^ α ≤ 0 := by
      linarith [Real.rpow_nonneg (by linarith : 0 ≤ -a) α, Real.rpow_nonneg hb α]
    have hsub2 : |-((-a) ^ α) - b ^ α| = (-a) ^ α + b ^ α := by
      rw [abs_of_nonpos hle0]; ring
    rw [hsub, hsub2]
    exact hopp (by linarith) hb
  · rw [signedPow_of_neg ha, signedPow_of_neg hb, abs_of_neg ha, abs_of_neg hb]
    set x := -a; set y := -b
    have hx : 0 ≤ x := by linarith
    have hy : 0 ≤ y := by linarith
    have h1 : |a - b| = |y - x| := by
      have : a - b = y - x := by dsimp [x, y]; ring
      rw [this]
    have h2 : |-((-a) ^ α) - -((-b) ^ α)| = |y ^ α - x ^ α| := by
      have : -((-a) ^ α) - -((-b) ^ α) = y ^ α - x ^ α := by dsimp [x, y]; ring
      rw [this]
    rw [h1, h2]
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy, abs_of_nonneg (sub_nonneg.mpr hxy),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy hα0.le))]
      exact hsame hx hxy
    · rw [max_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hy hxy hα0.le)), neg_sub]
      exact hsame hy hxy

/-- Integral of `exp(a s)` on `[-1, 1]` equals `(e^a - e^{-a}) / a` for `a > 0`. -/
lemma integral_exp_mul_neg_one_one {a : ℝ} (ha : a ≠ 0) :
    ∫ s in (-1 : ℝ)..1, Real.exp (a * s) = (Real.exp a - Real.exp (-a)) / a := by
  have hderiv : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x => Real.exp (a * x) / a) (Real.exp (a * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun x => a * x) a s := by
      simpa using (hasDerivAt_id s).const_mul a
    have h2 := h1.exp.div_const a
    have hsimp : Real.exp (a * s) * a / a = Real.exp (a * s) := mul_div_cancel_right₀ _ ha
    simpa [hsimp] using h2
  have hint : IntervalIntegrable (fun s => Real.exp (a * s)) MeasureTheory.volume (-1) 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring_nf

/-- Log-midpoint-convexity of `(e^a - e^{-a}) / a` via `[-1, 1]` Cauchy–Schwarz:
    `((e^{(a+b)/2} - e^{-(a+b)/2}) / ((a+b)/2))^2 ≤ ((e^a - e^{-a})/a) * ((e^b - e^{-b})/b)`. -/
lemma exp_sinh_cauchy_schwarz {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((Real.exp ((a + b) / 2) - Real.exp (-((a + b) / 2))) / ((a + b) / 2)) ^ 2 ≤
      ((Real.exp a - Real.exp (-a)) / a) * ((Real.exp b - Real.exp (-b)) / b) := by
  set m := (a + b) / 2
  have hm : 0 < m := by positivity
  set Ia := ∫ s in (-1 : ℝ)..1, Real.exp (a * s)
  set Ib := ∫ s in (-1 : ℝ)..1, Real.exp (b * s)
  set Im := ∫ s in (-1 : ℝ)..1, Real.exp (m * s)
  have hIa : Ia = (Real.exp a - Real.exp (-a)) / a := integral_exp_mul_neg_one_one ha.ne'
  have hIb : Ib = (Real.exp b - Real.exp (-b)) / b := integral_exp_mul_neg_one_one hb.ne'
  have hIm : Im = (Real.exp m - Real.exp (-m)) / m := integral_exp_mul_neg_one_one hm.ne'
  have hIb_pos : 0 < Ib := by
    rw [hIb]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) hb
  set lam := Im / Ib
  have hnonneg : 0 ≤ ∫ s in (-1 : ℝ)..1,
      (Real.exp ((a / 2) * s) - lam * Real.exp ((b / 2) * s)) ^ 2 := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun s _ => sq_nonneg _
  have hexpand : ∀ s : ℝ, (Real.exp ((a / 2) * s) - lam * Real.exp ((b / 2) * s)) ^ 2 =
      Real.exp (a * s) - (2 * lam) * Real.exp (m * s) + lam ^ 2 * Real.exp (b * s) := by
    intro s
    have h1 : Real.exp ((a / 2) * s) * Real.exp ((a / 2) * s) = Real.exp (a * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp ((b / 2) * s) * Real.exp ((b / 2) * s) = Real.exp (b * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp ((a / 2) * s) * Real.exp ((b / 2) * s) = Real.exp (m * s) := by
      rw [← Real.exp_add]; congr 1; dsimp [m]; ring
    calc (Real.exp ((a / 2) * s) - lam * Real.exp ((b / 2) * s)) ^ 2
        = Real.exp ((a / 2) * s) * Real.exp ((a / 2) * s) -
          2 * lam * (Real.exp ((a / 2) * s) * Real.exp ((b / 2) * s)) +
          lam ^ 2 * (Real.exp ((b / 2) * s) * Real.exp ((b / 2) * s)) := by ring
      _ = Real.exp (a * s) - (2 * lam) * Real.exp (m * s) + lam ^ 2 * Real.exp (b * s) := by
          rw [h1, h2, h3]
  have hint_a : IntervalIntegrable (fun s => Real.exp (a * s)) MeasureTheory.volume (-1) 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint_b : IntervalIntegrable (fun s => Real.exp (b * s)) MeasureTheory.volume (-1) 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint_m : IntervalIntegrable (fun s => Real.exp (m * s)) MeasureTheory.volume (-1) 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hcalc : ∫ s in (-1 : ℝ)..1,
      (Real.exp ((a / 2) * s) - lam * Real.exp ((b / 2) * s)) ^ 2 =
      Ia - (2 * lam) * Im + lam ^ 2 * Ib := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_add (hint_a.sub (hint_m.const_mul _)) (hint_b.const_mul _),
      intervalIntegral.integral_sub hint_a (hint_m.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hcalc] at hnonneg
  have hquad : 0 ≤ Ia * Ib - Im ^ 2 := by
    have hmul := mul_nonneg hnonneg hIb_pos.le
    have hsimp : (Ia - 2 * lam * Im + lam ^ 2 * Ib) * Ib = Ia * Ib - Im ^ 2 := by
      dsimp [lam]; field_simp [hIb_pos.ne']; ring
    linarith
  rw [← hIa, ← hIb, ← hIm]
  linarith

/-- Pointwise **Stroock–Varopoulos inequality** for ALL `p > 1` and ALL `a, b ∈ ℝ`:
    `(4 (p - 1) / p) (ϕ_{p/2}(a) - ϕ_{p/2}(b))² ≤ p (a - b) (ϕ_{p-1}(a) - ϕ_{p-1}(b))`. -/
lemma stroock_varopoulos_pointwise {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    (4 * (p - 1) / p) * (signedPow (p / 2) a - signedPow (p / 2) b) ^ 2 ≤
      p * (a - b) * (signedPow (p - 1) a - signedPow (p - 1) b) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p / 2 := by linarith
  -- Equivalent multiplied by `p > 0`:
  suffices h : 4 * (p - 1) * (signedPow (p / 2) a - signedPow (p / 2) b) ^ 2 ≤
      p ^ 2 * ((a - b) * (signedPow (p - 1) a - signedPow (p - 1) b)) by
    have hdiv := div_le_div_of_nonneg_right h hp0.le
    have hlhs : 4 * (p - 1) * (signedPow (p / 2) a - signedPow (p / 2) b) ^ 2 / p =
        (4 * (p - 1) / p) * (signedPow (p / 2) a - signedPow (p / 2) b) ^ 2 := by ring
    have hrhs : p ^ 2 * ((a - b) * (signedPow (p - 1) a - signedPow (p - 1) b)) / p =
        p * (a - b) * (signedPow (p - 1) a - signedPow (p - 1) b) := by
      field_simp [hp0.ne']
    linarith
  -- Helper for `0 ≤ x ≤ y`:
  have hsame : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      4 * (p - 1) * (y ^ (p / 2) - x ^ (p / 2)) ^ 2 ≤
        p ^ 2 * ((y - x) * (y ^ (p - 1) - x ^ (p - 1))) := by
    intro x y hx hxy
    rcases eq_or_lt_of_le (hx.trans hxy) with rfl | hypos
    · have hx0 : x = 0 := le_antisymm hxy hx
      subst hx0
      simp [Real.zero_rpow hp2.ne', Real.zero_rpow hp1.ne']
    · rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp only [Real.zero_rpow hp2.ne', Real.zero_rpow hp1.ne', sub_zero]
        have hsq : (y ^ (p / 2)) ^ 2 = y ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hypos.le]; ring_nf
        have hmul : y * y ^ (p - 1) = y ^ p := by
          calc y * y ^ (p - 1) = y ^ (1 : ℝ) * y ^ (p - 1) := by rw [Real.rpow_one]
            _ = y ^ (1 + (p - 1)) := (Real.rpow_add hypos 1 (p - 1)).symm
            _ = y ^ p := by ring_nf
        rw [hsq, hmul]
        have hquad : 4 * (p - 1) ≤ p ^ 2 := by nlinarith [sq_nonneg (p - 2)]
        exact mul_le_mul_of_nonneg_right hquad (Real.rpow_nonneg hypos.le p)
      · rcases eq_or_lt_of_le hxy with rfl | hlt
        · simp
        · -- Set `t = x / y ∈ (0, 1)`, `u = -(1/2) log t > 0` so `t = exp(-2u)`.
          set t := x / y
          have ht0 : 0 < t := div_pos hxpos hypos
          have ht1 : t < 1 := (div_lt_one hypos).mpr hlt
          set u := -(Real.log t) / 2
          have hu : 0 < u := by
            have hlog : Real.log t < 0 := Real.log_neg ht0 ht1
            dsimp [u]; linarith
          have ht_eq : t = Real.exp (-2 * u) := by
            have : -2 * u = Real.log t := by dsimp [u]; ring
            rw [this, Real.exp_log ht0]
          have hcs := exp_sinh_cauchy_schwarz hu (mul_pos hp1 hu)
          have hmid : (u + (p - 1) * u) / 2 = (p / 2) * u := by ring
          rw [hmid] at hcs
          have hcle : 4 * (p - 1) * (Real.exp ((p / 2) * u) - Real.exp (-((p / 2) * u))) ^ 2 ≤
              p ^ 2 * ((Real.exp u - Real.exp (-u)) *
                (Real.exp ((p - 1) * u) - Real.exp (-((p - 1) * u)))) := by
            have hpos_den : 0 < (p / 2 * u) ^ 2 * (u * ((p - 1) * u)) := by positivity
            have hmul := mul_le_mul_of_nonneg_right hcs hpos_den.le
            have hL : ((Real.exp ((p / 2) * u) - Real.exp (-((p / 2) * u))) / ((p / 2) * u)) ^ 2 *
                ((p / 2 * u) ^ 2 * (u * ((p - 1) * u))) =
                (p - 1) * u ^ 2 * (Real.exp ((p / 2) * u) - Real.exp (-((p / 2) * u))) ^ 2 := by
              field_simp [hp0.ne', hu.ne']
            have hR : ((Real.exp u - Real.exp (-u)) / u *
                ((Real.exp ((p - 1) * u) - Real.exp (-((p - 1) * u))) / ((p - 1) * u))) *
                ((p / 2 * u) ^ 2 * (u * ((p - 1) * u))) =
                (p ^ 2 / 4) * u ^ 2 * ((Real.exp u - Real.exp (-u)) *
                  (Real.exp ((p - 1) * u) - Real.exp (-((p - 1) * u)))) := by
              field_simp [hp1.ne', hu.ne']; ring
            have h4 : 4 * ((p - 1) * u ^ 2 * (Real.exp ((p / 2) * u) -
                Real.exp (-((p / 2) * u))) ^ 2) ≤
                4 * ((p ^ 2 / 4) * u ^ 2 * ((Real.exp u - Real.exp (-u)) *
                  (Real.exp ((p - 1) * u) - Real.exp (-((p - 1) * u))))) := by linarith
            have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
            nlinarith
          have hscale : 4 * (p - 1) * (1 - t ^ (p / 2)) ^ 2 ≤
              p ^ 2 * ((1 - t) * (1 - t ^ (p - 1))) := by
            have hmul := mul_le_mul_of_nonneg_right hcle (Real.exp_pos (-p * u)).le
            have ht_half : t ^ (p / 2) = Real.exp (-p * u) := by
              rw [ht_eq, ← Real.exp_mul]; congr 1; ring
            have ht_pm1 : t ^ (p - 1) = Real.exp (-2 * (p - 1) * u) := by
              rw [ht_eq, ← Real.exp_mul]; congr 1; ring
            have hL : (Real.exp ((p / 2) * u) - Real.exp (-((p / 2) * u))) ^ 2 *
                Real.exp (-p * u) = (1 - t ^ (p / 2)) ^ 2 := by
              rw [ht_half]
              have he1 : Real.exp ((p / 2) * u) * Real.exp (-(p / 2) * u) = 1 := by
                rw [← Real.exp_add]; simp
              have he2 : Real.exp (-((p / 2) * u)) * Real.exp (-(p / 2) * u) =
                  Real.exp (-p * u) := by
                rw [← Real.exp_add]; congr 1; ring
              have he3 : Real.exp (-p * u) = Real.exp (-(p / 2) * u) ^ 2 := by
                rw [sq, ← Real.exp_add]; congr 1; ring
              calc (Real.exp ((p / 2) * u) - Real.exp (-((p / 2) * u))) ^ 2 * Real.exp (-p * u)
                  = (Real.exp ((p / 2) * u) - Real.exp (-((p / 2) * u))) ^ 2 *
                      Real.exp (-(p / 2) * u) ^ 2 := by rw [he3]
                _ = ((Real.exp ((p / 2) * u) - Real.exp (-((p / 2) * u))) *
                      Real.exp (-(p / 2) * u)) ^ 2 := by ring
                _ = (Real.exp ((p / 2) * u) * Real.exp (-(p / 2) * u) -
                      Real.exp (-((p / 2) * u)) * Real.exp (-(p / 2) * u)) ^ 2 := by ring
                _ = (1 - Real.exp (-p * u)) ^ 2 := by rw [he1, he2]
            have hR : ((Real.exp u - Real.exp (-u)) *
                (Real.exp ((p - 1) * u) - Real.exp (-((p - 1) * u)))) * Real.exp (-p * u) =
                (1 - t) * (1 - t ^ (p - 1)) := by
              rw [ht_pm1, ht_eq]
              have hsp : Real.exp (-p * u) = Real.exp (-u) * Real.exp (-(p - 1) * u) := by
                rw [← Real.exp_add]; congr 1; ring
              have hA : (Real.exp u - Real.exp (-u)) * Real.exp (-u) =
                  1 - Real.exp (-2 * u) := by
                rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
                simp only [add_neg_cancel, Real.exp_zero]
                congr 2; ring
              have hB : (Real.exp ((p - 1) * u) - Real.exp (-((p - 1) * u))) *
                  Real.exp (-(p - 1) * u) = 1 - Real.exp (-2 * (p - 1) * u) := by
                rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
                have h0 : (p - 1) * u + -(p - 1) * u = 0 := by ring
                rw [h0, Real.exp_zero]
                congr 2; ring
              rw [hsp]
              calc (Real.exp u - Real.exp (-u)) *
                    (Real.exp ((p - 1) * u) - Real.exp (-((p - 1) * u))) *
                    (Real.exp (-u) * Real.exp (-(p - 1) * u))
                  = ((Real.exp u - Real.exp (-u)) * Real.exp (-u)) *
                    ((Real.exp ((p - 1) * u) - Real.exp (-((p - 1) * u))) *
                      Real.exp (-(p - 1) * u)) := by ring
                _ = (1 - Real.exp (-2 * u)) * (1 - Real.exp (-2 * (p - 1) * u)) := by rw [hA, hB]
            calc 4 * (p - 1) * (1 - t ^ (p / 2)) ^ 2
                = 4 * (p - 1) * (Real.exp ((p / 2) * u) - Real.exp (-((p / 2) * u))) ^ 2 *
                    Real.exp (-p * u) := by rw [← hL]; ring
              _ ≤ p ^ 2 * ((Real.exp u - Real.exp (-u)) *
                    (Real.exp ((p - 1) * u) - Real.exp (-((p - 1) * u)))) *
                    Real.exp (-p * u) := hmul
              _ = p ^ 2 * ((1 - t) * (1 - t ^ (p - 1))) := by rw [← hR]; ring
          -- Multiply by `y^p > 0`:
          have hmul := mul_le_mul_of_nonneg_left hscale (Real.rpow_nonneg hypos.le p)
          have hy_half : (y ^ (p / 2)) ^ 2 = y ^ p := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hypos.le]; ring_nf
          have hy_pm1 : y * y ^ (p - 1) = y ^ p := by
            calc y * y ^ (p - 1) = y ^ (1 : ℝ) * y ^ (p - 1) := by rw [Real.rpow_one]
              _ = y ^ (1 + (p - 1)) := (Real.rpow_add hypos 1 (p - 1)).symm
              _ = y ^ p := by ring_nf
          have hL2 : y ^ p * (4 * (p - 1) * (1 - t ^ (p / 2)) ^ 2) =
              4 * (p - 1) * (y ^ (p / 2) - x ^ (p / 2)) ^ 2 := by
            rw [← hy_half]
            have htx : y ^ (p / 2) * t ^ (p / 2) = x ^ (p / 2) := by
              dsimp [t]; rw [Real.div_rpow hxpos.le hypos.le]
              field_simp [ne_of_gt (Real.rpow_pos_of_pos hypos (p / 2))]
            calc (y ^ (p / 2)) ^ 2 * (4 * (p - 1) * (1 - t ^ (p / 2)) ^ 2)
                = 4 * (p - 1) * (y ^ (p / 2) - y ^ (p / 2) * t ^ (p / 2)) ^ 2 := by ring
              _ = 4 * (p - 1) * (y ^ (p / 2) - x ^ (p / 2)) ^ 2 := by rw [htx]
          have hR2 : y ^ p * (p ^ 2 * ((1 - t) * (1 - t ^ (p - 1)))) =
              p ^ 2 * ((y - x) * (y ^ (p - 1) - x ^ (p - 1))) := by
            rw [← hy_pm1]
            have htx1 : y * t = x := mul_div_cancel₀ x hypos.ne'
            have htx2 : y ^ (p - 1) * t ^ (p - 1) = x ^ (p - 1) := by
              dsimp [t]; rw [Real.div_rpow hxpos.le hypos.le]
              field_simp [ne_of_gt (Real.rpow_pos_of_pos hypos (p - 1))]
            calc (y * y ^ (p - 1)) * (p ^ 2 * ((1 - t) * (1 - t ^ (p - 1))))
                = p ^ 2 * ((y - y * t) * (y ^ (p - 1) - y ^ (p - 1) * t ^ (p - 1))) := by ring
              _ = p ^ 2 * ((y - x) * (y ^ (p - 1) - x ^ (p - 1))) := by rw [htx1, htx2]
          linarith
  -- Helper for opposite signs `x ≥ 0, y ≥ 0`:
  have hopp : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      4 * (p - 1) * (x ^ (p / 2) + y ^ (p / 2)) ^ 2 ≤
        p ^ 2 * ((x + y) * (x ^ (p - 1) + y ^ (p - 1))) := by
    intro x y hx hy
    have hprod : x * y ^ (p - 1) + y * x ^ (p - 1) ≥ 2 * (x ^ (p / 2) * y ^ (p / 2)) := by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp [Real.zero_rpow hp2.ne', Real.zero_rpow hp1.ne']
      · rcases eq_or_lt_of_le hy with rfl | hypos
        · simp [Real.zero_rpow hp2.ne', Real.zero_rpow hp1.ne']
        · have hsq : 0 ≤ (Real.sqrt (x * y ^ (p - 1)) - Real.sqrt (y * x ^ (p - 1))) ^ 2 :=
            sq_nonneg _
          have h1 : Real.sqrt (x * y ^ (p - 1)) ^ 2 = x * y ^ (p - 1) :=
            Real.sq_sqrt (mul_nonneg hx (Real.rpow_nonneg hy (p - 1)))
          have h2 : Real.sqrt (y * x ^ (p - 1)) ^ 2 = y * x ^ (p - 1) :=
            Real.sq_sqrt (mul_nonneg hy (Real.rpow_nonneg hx (p - 1)))
          have h3 : Real.sqrt (x * y ^ (p - 1)) * Real.sqrt (y * x ^ (p - 1)) =
              x ^ (p / 2) * y ^ (p / 2) := by
            rw [← Real.sqrt_mul (mul_nonneg hx (Real.rpow_nonneg hy (p - 1)))]
            have hprod_eq : (x * y ^ (p - 1)) * (y * x ^ (p - 1)) = (x ^ (p / 2) * y ^ (p / 2)) ^ 2 := by
              have hxp : x * x ^ (p - 1) = (x ^ (p / 2)) ^ 2 := by
                calc x * x ^ (p - 1) = x ^ (1 : ℝ) * x ^ (p - 1) := by rw [Real.rpow_one]
                  _ = x ^ p := by rw [← Real.rpow_add hxpos]; ring_nf
                  _ = (x ^ (p / 2)) ^ 2 := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf
              have hyp : y * y ^ (p - 1) = (y ^ (p / 2)) ^ 2 := by
                calc y * y ^ (p - 1) = y ^ (1 : ℝ) * y ^ (p - 1) := by rw [Real.rpow_one]
                  _ = y ^ p := by rw [← Real.rpow_add hypos]; ring_nf
                  _ = (y ^ (p / 2)) ^ 2 := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; ring_nf
              calc (x * y ^ (p - 1)) * (y * x ^ (p - 1))
                  = (x * x ^ (p - 1)) * (y * y ^ (p - 1)) := by ring
                _ = (x ^ (p / 2)) ^ 2 * (y ^ (p / 2)) ^ 2 := by rw [hxp, hyp]
                _ = (x ^ (p / 2) * y ^ (p / 2)) ^ 2 := by ring
            rw [hprod_eq, Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _))]
          nlinarith
    have hx_eq : x * x ^ (p - 1) = (x ^ (p / 2)) ^ 2 := by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp [Real.zero_rpow hp2.ne', Real.zero_rpow hp1.ne']
      · calc x * x ^ (p - 1) = x ^ (1 : ℝ) * x ^ (p - 1) := by rw [Real.rpow_one]
          _ = x ^ p := by rw [← Real.rpow_add hxpos]; ring_nf
          _ = (x ^ (p / 2)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf
    have hy_eq : y * y ^ (p - 1) = (y ^ (p / 2)) ^ 2 := by
      rcases eq_or_lt_of_le hy with rfl | hypos
      · simp [Real.zero_rpow hp2.ne', Real.zero_rpow hp1.ne']
      · calc y * y ^ (p - 1) = y ^ (1 : ℝ) * y ^ (p - 1) := by rw [Real.rpow_one]
          _ = y ^ p := by rw [← Real.rpow_add hypos]; ring_nf
          _ = (y ^ (p / 2)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; ring_nf
    have hmid : (x ^ (p / 2) + y ^ (p / 2)) ^ 2 ≤ (x + y) * (x ^ (p - 1) + y ^ (p - 1)) := by
      nlinarith
    have hquad : 4 * (p - 1) ≤ p ^ 2 := by nlinarith [sq_nonneg (p - 2)]
    calc 4 * (p - 1) * (x ^ (p / 2) + y ^ (p / 2)) ^ 2
        ≤ p ^ 2 * (x ^ (p / 2) + y ^ (p / 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right hquad (sq_nonneg _)
      _ ≤ p ^ 2 * ((x + y) * (x ^ (p - 1) + y ^ (p - 1))) :=
          mul_le_mul_of_nonneg_left hmid (sq_nonneg p)
  -- Case split on signs of `a, b`:
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [signedPow_of_nonneg ha, signedPow_of_nonneg hb, signedPow_of_nonneg ha, signedPow_of_nonneg hb]
    rcases le_total a b with hab | hab
    · have h1 : (a ^ (p / 2) - b ^ (p / 2)) ^ 2 = (b ^ (p / 2) - a ^ (p / 2)) ^ 2 := by ring
      have h2 : (a - b) * (a ^ (p - 1) - b ^ (p - 1)) = (b - a) * (b ^ (p - 1) - a ^ (p - 1)) := by ring
      rw [h1, h2]; exact hsame ha hab
    · exact hsame hb hab
  · rw [signedPow_of_nonneg ha, signedPow_of_neg hb, signedPow_of_nonneg ha, signedPow_of_neg hb]
    have h1 : a ^ (p / 2) - -((-b) ^ (p / 2)) = a ^ (p / 2) + (-b) ^ (p / 2) := by ring
    have h2 : (a - b) * (a ^ (p - 1) - -((-b) ^ (p - 1))) =
        (a + (-b)) * (a ^ (p - 1) + (-b) ^ (p - 1)) := by ring
    rw [h1, h2]; exact hopp ha (by linarith)
  · rw [signedPow_of_neg ha, signedPow_of_nonneg hb, signedPow_of_neg ha, signedPow_of_nonneg hb]
    have h1 : (-((-a) ^ (p / 2)) - b ^ (p / 2)) ^ 2 = ((-a) ^ (p / 2) + b ^ (p / 2)) ^ 2 := by ring
    have h2 : (a - b) * (-((-a) ^ (p - 1)) - b ^ (p - 1)) =
        ((-a) + b) * ((-a) ^ (p - 1) + b ^ (p - 1)) := by ring
    rw [h1, h2]; exact hopp (by linarith) hb
  · rw [signedPow_of_neg ha, signedPow_of_neg hb, signedPow_of_neg ha, signedPow_of_neg hb]
    set x := -a; set y := -b
    have hx : 0 ≤ x := by linarith
    have hy : 0 ≤ y := by linarith
    have h1 : (-((-a) ^ (p / 2)) - -((-b) ^ (p / 2))) ^ 2 = (y ^ (p / 2) - x ^ (p / 2)) ^ 2 := by
      dsimp [x, y]; ring
    have h2 : (a - b) * (-((-a) ^ (p - 1)) - -((-b) ^ (p - 1))) =
        (y - x) * (y ^ (p - 1) - x ^ (p - 1)) := by
      dsimp [x, y]; ring
    rw [h1, h2]
    rcases le_total x y with hxy | hxy
    · exact hsame hx hxy
    · have h3 : (y ^ (p / 2) - x ^ (p / 2)) ^ 2 = (x ^ (p / 2) - y ^ (p / 2)) ^ 2 := by ring
      have h4 : (y - x) * (y ^ (p - 1) - x ^ (p - 1)) = (x - y) * (x ^ (p - 1) - y ^ (p - 1)) := by ring
      rw [h3, h4]; exact hsame hy hxy

/-- `u ↦ |u|^p` is differentiable everywhere on `ℝ` for `p > 1`, with derivative `p * ϕ_{p-1}(u)`. -/
lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (u : ℝ) :
    HasDerivAt (fun x : ℝ => |x| ^ p) (p * signedPow (p - 1) u) u := by
  have hp1 : 0 < p - 1 := by linarith
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [signedPow_of_neg hu]
    have hne : -u ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ => (-x) ^ p) (p * (-u) ^ (p - 1) * (-1)) u :=
      (Real.hasDerivAt_rpow_const (p := p) (x := -u) (Or.inl hne)).comp u (hasDerivAt_neg u)
    have hev : (fun x : ℝ => |x| ^ p) =ᶠ[nhds u] (fun x : ℝ => (-x) ^ p) := by
      filter_upwards [gt_mem_nhds hu] with x hx
      rw [abs_of_neg hx]
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  · rw [signedPow_zero hp1.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : ContinuousAt (fun t : ℝ => |t| ^ (p - 1)) 0 :=
      (continuous_abs.rpow_const fun _ => Or.inr hp1.le).continuousAt
    have hlim : Filter.Tendsto (fun t : ℝ => |t| ^ (p - 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa [Real.zero_rpow hp1.ne'] using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [zero_add, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)]
    have hpow : |t| ^ p = |t| * |t| ^ (p - 1) := by
      calc |t| ^ p = |t| ^ (1 + (p - 1)) := by ring_nf
        _ = |t| ^ (1 : ℝ) * |t| ^ (p - 1) := Real.rpow_add (abs_pos.mpr ht) 1 (p - 1)
        _ = |t| * |t| ^ (p - 1) := by rw [Real.rpow_one]
    rw [hpow, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr ht).ne', one_mul]
  · rw [signedPow_of_nonneg hu.le]
    have h1 := Real.hasDerivAt_rpow_const (p := p) (x := u) (Or.inl hu.ne')
    have hev : (fun x : ℝ => |x| ^ p) =ᶠ[nhds u] (fun x : ℝ => x ^ p) := by
      filter_upwards [lt_mem_nhds hu] with x hx
      rw [abs_of_pos hx]
    exact h1.congr_of_eventuallyEq hev

/-! ## Part II: Hypercube Dirichlet Form, Heat Semigroup, Stroock–Varopoulos Dissipation & Bonami–Beckner -/

/-- Bilinear Dirichlet form `ℰ(u, v) = ∑_i 𝔼[D_i u · D_i v]`. -/
noncomputable def dirichletBilin {n : ℕ} (u v : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, expect (fun x => deriv i u x * deriv i v x)

/-- Hypercube Laplacian `(L f)(x) = ∑_i D_i f(x)`. -/
noncomputable def laplacian {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ i : Fin n, deriv i f x

/-- Self-adjointness of `D_i`: `𝔼[u · D_i v] = 𝔼[D_i u · D_i v] = 𝔼[D_i u · v]`. -/
lemma expect_mul_deriv_eq_deriv_mul_deriv {n : ℕ} (i : Fin n) (u v : Cube n → ℝ) :
    expect (fun x => u x * deriv i v x) = expect (fun x => deriv i u x * deriv i v x) := by
  have h1 : expect (fun x => u (flipCoord x i) * deriv i v x) =
      -expect (fun x => u x * deriv i v x) := by
    calc expect (fun x => u (flipCoord x i) * deriv i v x)
        = expect (fun x => u (flipCoord (flipCoord x i) i) * deriv i v (flipCoord x i)) :=
          (expect_flipCoord i _).symm
      _ = expect (fun x => -(u x * deriv i v x)) := by
          refine expect_congr fun x => ?_
          rw [flipCoord_involutive, deriv_flipCoord]; ring
      _ = -expect (fun x => u x * deriv i v x) := expect_neg _
  have h2 : expect (fun x => deriv i u x * deriv i v x) =
      (expect (fun x => u x * deriv i v x) -
        expect (fun x => u (flipCoord x i) * deriv i v x)) / 2 := by
    rw [← expect_sub, ← expect_div_const]
    exact expect_congr fun x => by unfold GrossLSICut.deriv; ring
  linarith

lemma expect_deriv_mul_eq_mul_deriv {n : ℕ} (i : Fin n) (u v : Cube n → ℝ) :
    expect (fun x => deriv i u x * v x) = expect (fun x => u x * deriv i v x) := by
  calc expect (fun x => deriv i u x * v x)
      = expect (fun x => v x * deriv i u x) := expect_congr fun x => mul_comm _ _
    _ = expect (fun x => deriv i v x * deriv i u x) := expect_mul_deriv_eq_deriv_mul_deriv i v u
    _ = expect (fun x => deriv i u x * deriv i v x) := expect_congr fun x => mul_comm _ _
    _ = expect (fun x => u x * deriv i v x) := (expect_mul_deriv_eq_deriv_mul_deriv i u v).symm

lemma expect_mul_laplacian {n : ℕ} (u v : Cube n → ℝ) :
    expect (fun x => v x * laplacian u x) = dirichletBilin u v := by
  unfold laplacian dirichletBilin
  have h1 : expect (fun x => v x * ∑ i : Fin n, deriv i u x) =
      ∑ i : Fin n, expect (fun x => v x * deriv i u x) := by
    rw [← expect_sum]
    exact expect_congr fun x => mul_sum _ _ _
  rw [h1]
  refine sum_congr rfl fun i _ => ?_
  rw [expect_mul_deriv_eq_deriv_mul_deriv]
  exact expect_congr fun x => mul_comm _ _

lemma dirichletBilin_self {n : ℕ} (u : Cube n → ℝ) :
    dirichletBilin u u = totalInfluence u := by
  unfold dirichletBilin totalInfluence influence
  refine sum_congr rfl fun i _ => expect_congr fun x => by ring

/-- Commutativity of coordinate derivatives: `D_j (D_i f) = D_i (D_j f)`. -/
lemma deriv_comm {n : ℕ} (i j : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    deriv j (deriv i f) x = deriv i (deriv j f) x := by
  unfold GrossLSICut.deriv
  rw [flipCoord_comm]
  ring

/-- Idempotence of coordinate derivatives: `D_i (D_i f) = D_i f`. -/
lemma deriv_idem {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    deriv i (deriv i f) x = deriv i f x := by
  unfold GrossLSICut.deriv
  rw [flipCoord_involutive]
  ring

/-- Oddness implies `D_i h = h`. -/
lemma deriv_eq_self_of_odd {n : ℕ} (i : Fin n) {h : Cube n → ℝ}
    (hodd : ∀ x, h (flipCoord x i) = -h x) (x : Cube n) :
    deriv i h x = h x := by
  unfold GrossLSICut.deriv
  rw [hodd x]
  ring

/-- Evenness implies `D_i g = 0`. -/
lemma deriv_eq_zero_of_even {n : ℕ} (i : Fin n) {g : Cube n → ℝ}
    (heven : ∀ x, g (flipCoord x i) = g x) (x : Cube n) :
    deriv i g x = 0 := by
  unfold GrossLSICut.deriv
  rw [heven x]
  ring

/-- Hypercube noise operator `(T_ρ f)(x) = ∑_S ρ^|S| f̂(S) χ_S(x)`. -/
noncomputable def noiseOp {n : ℕ} (ρ : ℝ) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ S : Finset (Fin n), ρ ^ S.card * fourierCoeff f S * walsh S x

/-- Heat semigroup `P_t f = T_{e^{-t}} f`. -/
noncomputable def heatOp {n : ℕ} (t : ℝ) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  noiseOp (Real.exp (-t)) f x

lemma fourierCoeff_noiseOp {n : ℕ} (ρ : ℝ) (f : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (noiseOp ρ f) S = ρ ^ S.card * fourierCoeff f S := by
  have h2 : expect (fun x => (∑ T : Finset (Fin n), ρ ^ T.card * fourierCoeff f T * walsh T x) *
      walsh S x) =
      ∑ T : Finset (Fin n), (ρ ^ T.card * fourierCoeff f T) *
        expect (fun x => walsh T x * walsh S x) := by
    calc expect (fun x => (∑ T : Finset (Fin n), ρ ^ T.card * fourierCoeff f T * walsh T x) *
            walsh S x)
        = expect (fun x => ∑ T : Finset (Fin n),
            (ρ ^ T.card * fourierCoeff f T) * (walsh T x * walsh S x)) := by
          refine expect_congr fun x => ?_
          rw [sum_mul]; refine sum_congr rfl fun T _ => by ring
      _ = ∑ T : Finset (Fin n), expect (fun x =>
            (ρ ^ T.card * fourierCoeff f T) * (walsh T x * walsh S x)) := expect_sum _ _
      _ = ∑ T : Finset (Fin n), (ρ ^ T.card * fourierCoeff f T) *
            expect (fun x => walsh T x * walsh S x) := by
          refine sum_congr rfl fun T _ => expect_const_mul _ _
  change expect (fun x => (∑ T : Finset (Fin n), ρ ^ T.card * fourierCoeff f T * walsh T x) *
      walsh S x) = ρ ^ S.card * fourierCoeff f S
  rw [h2]
  simp_rw [walsh_orthonormal]
  simp

lemma noiseOp_one {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : noiseOp 1 f x = f x := by
  unfold noiseOp
  simpa using walsh_inversion f x

lemma noiseOp_noiseOp {n : ℕ} (ρ₁ ρ₂ : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    noiseOp ρ₁ (noiseOp ρ₂ f) x = noiseOp (ρ₁ * ρ₂) f x := by
  change (∑ S : Finset (Fin n), ρ₁ ^ S.card * fourierCoeff (noiseOp ρ₂ f) S * walsh S x) =
    ∑ S : Finset (Fin n), (ρ₁ * ρ₂) ^ S.card * fourierCoeff f S * walsh S x
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_noiseOp, mul_pow]
  ring

lemma heatOp_zero {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : heatOp 0 f x = f x := by
  unfold heatOp
  simp [noiseOp_one]

lemma heatOp_add {n : ℕ} (s t : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    heatOp (s + t) f x = heatOp s (heatOp t f) x := by
  unfold heatOp
  rw [noiseOp_noiseOp, ← Real.exp_add]
  congr 1; ring

lemma deriv_noiseOp {n : ℕ} (i : Fin n) (ρ : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    deriv i (noiseOp ρ f) x = noiseOp ρ (deriv i f) x := by
  rw [← walsh_inversion (deriv i (noiseOp ρ f)) x]
  change (∑ S : Finset (Fin n), fourierCoeff (deriv i (noiseOp ρ f)) S * walsh S x) =
    ∑ S : Finset (Fin n), ρ ^ S.card * fourierCoeff (deriv i f) S * walsh S x
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_deriv, fourierCoeff_noiseOp, fourierCoeff_deriv]
  split_ifs <;> ring

lemma deriv_heatOp {n : ℕ} (i : Fin n) (t : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    deriv i (heatOp t f) x = heatOp t (deriv i f) x :=
  deriv_noiseOp i (Real.exp (-t)) f x

lemma fourierCoeff_laplacian {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (laplacian f) S = (S.card : ℝ) * fourierCoeff f S := by
  unfold GrossLSICut.fourierCoeff laplacian
  have h1 : expect (fun x => (∑ i : Fin n, deriv i f x) * walsh S x) =
      ∑ i : Fin n, expect (fun x => deriv i f x * walsh S x) := by
    rw [← expect_sum]
    exact expect_congr fun x => sum_mul _ _ _
  rw [h1]
  have h2 : ∀ i : Fin n, expect (fun x => deriv i f x * walsh S x) =
      if i ∈ S then expect (fun x => f x * walsh S x) else 0 := fun i => fourierCoeff_deriv i f S
  simp_rw [h2]
  have h3 : ∑ i : Fin n, (if i ∈ S then expect (fun x => f x * walsh S x) else 0) =
      ∑ _i ∈ S, expect (fun x => f x * walsh S x) := by
    rw [← sum_filter]; congr 1; ext i; simp
  rw [h3, sum_const, nsmul_eq_mul]

lemma laplacian_eq_sum_fourier {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    laplacian f x = ∑ S : Finset (Fin n), (S.card : ℝ) * fourierCoeff f S * walsh S x := by
  rw [← walsh_inversion (laplacian f) x]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_laplacian]

lemma hasDerivAt_heatOp {n : ℕ} (f : Cube n → ℝ) (x : Cube n) (t : ℝ) :
    HasDerivAt (fun s => heatOp s f x) (-laplacian (heatOp t f) x) t := by
  rw [laplacian_eq_sum_fourier, ← sum_neg_distrib]
  change HasDerivAt (fun s => ∑ S : Finset (Fin n), (Real.exp (-s)) ^ S.card * fourierCoeff f S * walsh S x)
    (∑ S : Finset (Fin n), -((S.card : ℝ) * fourierCoeff (noiseOp (Real.exp (-t)) f) S * walsh S x)) t
  refine HasDerivAt.fun_sum fun S _ => ?_
  have hexp : HasDerivAt (fun s : ℝ => (Real.exp (-s)) ^ S.card)
      (-(S.card : ℝ) * (Real.exp (-t)) ^ S.card) t := by
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t := h1.exp
    have h3 : HasDerivAt (fun s : ℝ => (Real.exp (-s)) ^ S.card)
        ((S.card : ℝ) * (Real.exp (-t)) ^ (S.card - 1) * (Real.exp (-t) * (-1))) t :=
      h2.pow S.card
    refine h3.congr_deriv ?_
    cases hS : S.card with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring
  have hterm := (hexp.mul_const (fourierCoeff f S)).mul_const (walsh S x)
  refine hterm.congr_deriv ?_
  rw [fourierCoeff_noiseOp]
  ring

/-- Markov transition kernel `K_ρ(x, y) = ∏_i (1 + ρ x_i y_i) / 2` for `noiseOp ρ`. -/
noncomputable def noiseKernel {n : ℕ} (ρ : ℝ) (x y : Cube n) : ℝ :=
  ∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (y i)) / 2

lemma noiseKernel_nonneg {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : Cube n) :
    0 ≤ noiseKernel ρ x y := by
  unfold noiseKernel
  refine prod_nonneg fun i _ => ?_
  have h1 : |ρ * bitSign (x i) * bitSign (y i)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_bitSign, abs_bitSign, mul_one, mul_one]; exact hρ
  have h2 := neg_abs_le (ρ * bitSign (x i) * bitSign (y i))
  linarith

lemma noiseOp_eq_sum_noiseKernel {n : ℕ} (ρ : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    noiseOp ρ f x = ∑ y : Cube n, noiseKernel ρ x y * f y := by
  have hker : ∀ y : Cube n,
      (2 : ℝ) ^ n * noiseKernel ρ x y = ∑ S : Finset (Fin n), ρ ^ S.card * walsh S x * walsh S y := by
    intro y
    have hprod : (2 : ℝ) ^ n * noiseKernel ρ x y =
        ∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (y i)) := by
      unfold noiseKernel
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
      field_simp
    rw [hprod, ← sum_prod_univ (fun i => ρ * bitSign (x i) * bitSign (y i))]
    refine sum_congr rfl fun S _ => ?_
    unfold walsh
    rw [prod_mul_distrib, prod_mul_distrib, prod_const]
  unfold noiseOp GrossLSICut.fourierCoeff GrossLSICut.expect
  calc ∑ S : Finset (Fin n), ρ ^ S.card * ((∑ y : Cube n, f y * walsh S y) / (2 : ℝ) ^ n) * walsh S x
      = ∑ S : Finset (Fin n), ∑ y : Cube n,
          (ρ ^ S.card * walsh S x * walsh S y) * f y / (2 : ℝ) ^ n := by
        refine sum_congr rfl fun S _ => ?_
        rw [← sum_div]
        calc ρ ^ S.card * ((∑ y : Cube n, f y * walsh S y) / (2 : ℝ) ^ n) * walsh S x
            = (ρ ^ S.card * (∑ y : Cube n, f y * walsh S y) * walsh S x) / (2 : ℝ) ^ n := by ring
          _ = (∑ y : Cube n, (ρ ^ S.card * walsh S x * walsh S y) * f y) / (2 : ℝ) ^ n := by
              congr 1; rw [mul_sum, sum_mul]; exact sum_congr rfl fun y _ => by ring
    _ = ∑ y : Cube n, (∑ S : Finset (Fin n), ρ ^ S.card * walsh S x * walsh S y) * f y / (2 : ℝ) ^ n := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_mul, sum_div]
    _ = ∑ y : Cube n, noiseKernel ρ x y * f y := by
        refine sum_congr rfl fun y _ => ?_
        rw [← hker y]
        field_simp

lemma sum_noiseKernel {n : ℕ} (ρ : ℝ) (x : Cube n) :
    ∑ y : Cube n, noiseKernel ρ x y = 1 := by
  have h := noiseOp_eq_sum_noiseKernel ρ (fun _ : Cube n => (1 : ℝ)) x
  have h1 : noiseOp ρ (fun _ : Cube n => (1 : ℝ)) x = 1 := by
    unfold noiseOp
    simp_rw [fourierCoeff_const]
    simp [walsh]
  simpa using h.symm.trans h1

lemma abs_noiseOp_le_noiseOp_abs {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : Cube n → ℝ) (x : Cube n) :
    |noiseOp ρ f x| ≤ noiseOp ρ (fun y => |f y|) x := by
  rw [noiseOp_eq_sum_noiseKernel, noiseOp_eq_sum_noiseKernel]
  calc |∑ y : Cube n, noiseKernel ρ x y * f y|
      ≤ ∑ y : Cube n, |noiseKernel ρ x y * f y| := abs_sum_le_sum_abs _ _
    _ = ∑ y : Cube n, noiseKernel ρ x y * |f y| := by
        refine sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (noiseKernel_nonneg hρ x y)]

lemma abs_noiseOp_le_one {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : Cube n → ℝ}
    (hf : ∀ y, |f y| ≤ 1) (x : Cube n) :
    |noiseOp ρ f x| ≤ 1 := by
  calc |noiseOp ρ f x| ≤ noiseOp ρ (fun y => |f y|) x := abs_noiseOp_le_noiseOp_abs hρ f x
    _ = ∑ y : Cube n, noiseKernel ρ x y * |f y| := noiseOp_eq_sum_noiseKernel _ _ _
    _ ≤ ∑ y : Cube n, noiseKernel ρ x y * 1 :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y) (noiseKernel_nonneg hρ x y)
    _ = 1 := by simpa using sum_noiseKernel ρ x

lemma abs_heatOp_le_one {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {f : Cube n → ℝ}
    (hf : ∀ y, |f y| ≤ 1) (x : Cube n) :
    |heatOp t f x| ≤ 1 := by
  apply abs_noiseOp_le_one _ hf x
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith)

lemma noiseOp_pos {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {v : Cube n → ℝ}
    (hv : ∀ y, 0 < v y) (x : Cube n) :
    0 < noiseOp ρ v x := by
  rw [noiseOp_eq_sum_noiseKernel]
  have hsum := sum_noiseKernel ρ x
  have hne : ∃ y : Cube n, 0 < noiseKernel ρ x y := by
    by_contra hall
    push Not at hall
    have h0 : ∑ y : Cube n, noiseKernel ρ x y ≤ 0 :=
      sum_nonpos fun y _ => hall y
    linarith
  obtain ⟨y₀, hy₀⟩ := hne
  exact sum_pos' (fun y _ => mul_nonneg (noiseKernel_nonneg hρ x y) (hv y).le)
    ⟨y₀, mem_univ y₀, mul_pos hy₀ (hv y₀)⟩

lemma heatOp_pos {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {v : Cube n → ℝ}
    (hv : ∀ y, 0 < v y) (x : Cube n) :
    0 < heatOp t v x := by
  apply noiseOp_pos _ hv x
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- Global Stroock–Varopoulos lower bound on the Dirichlet form for `p > 1`:
    `(4 (p - 1) / p) * totalInfluence (ϕ_{p/2} ∘ u) ≤ p * dirichletBilin u (ϕ_{p-1} ∘ u)`. -/
lemma stroock_varopoulos_dirichlet {n : ℕ} {p : ℝ} (hp : 1 < p) (u : Cube n → ℝ) :
    (4 * (p - 1) / p) * totalInfluence (fun x => signedPow (p / 2) (u x)) ≤
      p * dirichletBilin u (fun x => signedPow (p - 1) (u x)) := by
  unfold totalInfluence influence dirichletBilin
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← expect_const_mul, ← expect_const_mul]
  refine expect_mono fun x => ?_
  unfold GrossLSICut.deriv
  have hpt := stroock_varopoulos_pointwise hp (u x) (u (flipCoord x i))
  have hL : (4 * (p - 1) / p) * ((signedPow (p / 2) (u x) -
      signedPow (p / 2) (u (flipCoord x i))) / 2) ^ 2 =
      ((4 * (p - 1) / p) * (signedPow (p / 2) (u x) -
        signedPow (p / 2) (u (flipCoord x i))) ^ 2) / 4 := by ring
  have hR : p * ((u x - u (flipCoord x i)) / 2 *
      ((signedPow (p - 1) (u x) - signedPow (p - 1) (u (flipCoord x i))) / 2)) =
      (p * (u x - u (flipCoord x i)) *
        (signedPow (p - 1) (u x) - signedPow (p - 1) (u (flipCoord x i)))) / 4 := by ring
  linarith

/-- Self-contained **Bonami–Beckner Hypercontractivity** on `Q_n` for all `n ≥ 0`, `p ∈ (1, 2]`:
    `‖T_{√(p - 1)} u‖₂^p ≤ ‖u‖_p^p` (proved via Gross's Log-Sobolev semigroup derivative). -/
theorem bonami_beckner_L2_le_Lp {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (u : Cube n → ℝ) :
    (expect (fun x => (noiseOp (Real.sqrt (p - 1)) u x) ^ 2)) ^ (p / 2) ≤
      expect (fun x => |u x| ^ p) := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hpm1_le : p - 1 ≤ 1 := by linarith
  -- First prove for strictly positive `v : Cube n → ℝ`:
  have hpos : ∀ (v : Cube n → ℝ), (∀ x, 0 < v x) →
      (expect (fun x => (noiseOp (Real.sqrt (p - 1)) v x) ^ 2)) ^ (p / 2) ≤
        expect (fun x => (v x) ^ p) := by
    intro v hv
    set tStar : ℝ := -(Real.log (p - 1)) / 2
    have htStar_nonneg : 0 ≤ tStar := by
      have hlog : Real.log (p - 1) ≤ 0 := Real.log_nonpos hpm1.le hpm1_le
      dsimp [tStar]; linarith
    have hexp_tStar : Real.exp (-tStar) = Real.sqrt (p - 1) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpm1]
      congr 1; dsimp [tStar]; ring
    let q : ℝ → ℝ := fun t => 1 + (p - 1) * Real.exp (2 * t)
    have hq_gt_one : ∀ t : ℝ, 1 < q t := fun t => by
      dsimp [q]; linarith [mul_pos hpm1 (Real.exp_pos (2 * t))]
    have hq_pos : ∀ t : ℝ, 0 < q t := fun t => by linarith [hq_gt_one t]
    have hq_zero : q 0 = p := by dsimp [q]; simp
    have hq_tStar : q tStar = 2 := by
      dsimp [q]
      have h2t : 2 * tStar = -Real.log (p - 1) := by dsimp [tStar]; ring
      rw [h2t, Real.exp_neg, Real.exp_log hpm1, mul_inv_cancel₀ hpm1.ne']
      ring
    have hq_deriv : ∀ t : ℝ, HasDerivAt q (2 * (q t - 1)) t := fun t => by
      have h1 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have h2 := (h1.exp.const_mul (p - 1)).const_add 1
      refine h2.congr_deriv ?_
      dsimp [q]; ring
    let Z : ℝ → ℝ := fun t => expect (fun x => (heatOp t v x) ^ (q t))
    have hZ_pos : ∀ t : ℝ, 0 ≤ t → 0 < Z t := fun t ht => by
      dsimp [Z]
      unfold GrossLSICut.expect
      exact div_pos (sum_pos (fun x _ => Real.rpow_pos_of_pos (heatOp_pos ht hv x) _) univ_nonempty)
        (by positivity)
    let g : ℝ → ℝ := fun t => Real.log (Z t) / q t
    have hZ_deriv : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt Z
          (expect (fun x => (heatOp t v x) ^ (q t) *
            (2 * (q t - 1) * Real.log (heatOp t v x) -
              q t * laplacian (heatOp t v) x / heatOp t v x))) t := by
      intro t ht
      dsimp [Z]
      unfold GrossLSICut.expect
      have hsum : HasDerivAt (fun s => ∑ x : Cube n, (heatOp s v x) ^ (q s))
          (∑ x : Cube n, (heatOp t v x) ^ (q t) *
            (2 * (q t - 1) * Real.log (heatOp t v x) -
              q t * laplacian (heatOp t v) x / heatOp t v x)) t := by
        refine HasDerivAt.fun_sum fun x _ => ?_
        have hu_pos : 0 < heatOp t v x := heatOp_pos ht hv x
        have hu_d := hasDerivAt_heatOp v x t
        have hrpow := hu_d.rpow (hq_deriv t) hu_pos
        refine hrpow.congr_deriv ?_
        have hpow_div : (heatOp t v x) ^ (q t - 1) = (heatOp t v x) ^ (q t) / heatOp t v x := by
          rw [Real.rpow_sub hu_pos, Real.rpow_one]
        rw [hpow_div]
        ring
      simpa using hsum.div_const ((2 : ℝ) ^ n)
    have hg_deriv : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt g
          ((2 * (q t - 1) * phiEntropy (fun x => (heatOp t v x) ^ (q t / 2)) -
            (q t) ^ 2 * dirichletBilin (heatOp t v)
              (fun x => signedPow (q t - 1) (heatOp t v x))) / ((q t) ^ 2 * Z t)) t := by
      intro t ht
      have hZp := hZ_pos t ht
      have hqp := hq_pos t
      have hq1 := hq_gt_one t
      have h1 : HasDerivAt (fun s => Real.log (Z s)) (
          (expect (fun x => (heatOp t v x) ^ (q t) *
            (2 * (q t - 1) * Real.log (heatOp t v x) -
              q t * laplacian (heatOp t v) x / heatOp t v x))) / Z t) t :=
        (hZ_deriv t ht).log hZp.ne'
      have h2 := h1.div (hq_deriv t) hqp.ne'
      refine h2.congr_deriv ?_
      set u := heatOp t v
      have hu_pos : ∀ x, 0 < u x := heatOp_pos ht hv
      have hterm1 : expect (fun x => (u x) ^ (q t) *
          (2 * (q t - 1) * Real.log (u x) - q t * laplacian u x / u x)) =
          (2 * (q t - 1) / q t) * expect (fun x => (u x) ^ (q t) * Real.log ((u x) ^ (q t))) -
          q t * dirichletBilin u (fun x => signedPow (q t - 1) (u x)) := by
        have hsplit : expect (fun x => (u x) ^ (q t) *
            (2 * (q t - 1) * Real.log (u x) - q t * laplacian u x / u x)) =
            expect (fun x => (2 * (q t - 1) / q t) * ((u x) ^ (q t) * Real.log ((u x) ^ (q t)))) -
            expect (fun x => q t * (signedPow (q t - 1) (u x) * laplacian u x)) := by
          rw [← expect_sub]
          refine expect_congr fun x => ?_
          rw [Real.log_rpow (hu_pos x), signedPow_of_nonneg (hu_pos x).le]
          have hpow : (u x) ^ (q t) / u x = (u x) ^ (q t - 1) := by
            rw [Real.rpow_sub (hu_pos x), Real.rpow_one]
          rw [← hpow]
          field_simp [hqp.ne', (hu_pos x).ne']
        rw [hsplit, expect_const_mul, expect_const_mul, expect_mul_laplacian]
      have hphi : phiEntropy (fun x => (u x) ^ (q t / 2)) =
          expect (fun x => (u x) ^ (q t) * Real.log ((u x) ^ (q t))) -
            Z t * Real.log (Z t) := by
        unfold phiEntropy eta
        have hsq : ∀ x, ((u x) ^ (q t / 2)) ^ 2 = (u x) ^ (q t) := fun x => by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hu_pos x).le]; ring_nf
        have hE1 : expect (fun x => ((u x) ^ (q t / 2)) ^ 2) = Z t :=
          expect_congr hsq
        have hE2 : expect (fun x => -((u x) ^ (q t / 2)) ^ 2 * Real.log (((u x) ^ (q t / 2)) ^ 2)) =
            -expect (fun x => (u x) ^ (q t) * Real.log ((u x) ^ (q t))) := by
          rw [← expect_neg]
          refine expect_congr fun x => ?_
          rw [hsq x]; ring
        rw [hE1, hE2]; ring
      rw [hterm1]
      have hexp_eq : expect (fun x => (u x) ^ (q t) * Real.log ((u x) ^ (q t))) =
          phiEntropy (fun x => (u x) ^ (q t / 2)) + Z t * Real.log (Z t) := by linarith
      rw [hexp_eq]
      field_simp [hqp.ne', hZp.ne']
      ring
    -- Show `g'(t) ≤ 0` on `[0, tStar]` using `gross_lsi` + `stroock_varopoulos_dirichlet`:
    have hg_anti : AntitoneOn g (Set.Icc 0 tStar) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 tStar) ?_ ?_ ?_
      · intro t ht
        exact (hg_deriv t ht.1).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ht.1.le).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t ht.1.le).deriv]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg (sq_nonneg _) (hZ_pos t ht.1.le).le)
        set u := heatOp t v
        have hlsi := gross_lsi (fun x => (u x) ^ (q t / 2))
        have hsv := stroock_varopoulos_dirichlet (hq_gt_one t) u
        have hsv_eq : totalInfluence (fun x => signedPow (q t / 2) (u x)) =
            totalInfluence (fun x => (u x) ^ (q t / 2)) := by
          unfold totalInfluence influence
          refine sum_congr rfl fun i _ => expect_congr fun x => ?_
          unfold GrossLSICut.deriv
          dsimp only [u]
          rw [signedPow_of_nonneg (heatOp_pos ht.1.le hv x).le,
            signedPow_of_nonneg (heatOp_pos ht.1.le hv (flipCoord x i)).le]
        rw [hsv_eq] at hsv
        have hqp := hq_pos t
        have hq1 : 0 < q t - 1 := by linarith [hq_gt_one t]
        have hsv2 : 4 * (q t - 1) * totalInfluence (fun x => (u x) ^ (q t / 2)) ≤
            (q t) ^ 2 * dirichletBilin u (fun x => signedPow (q t - 1) (u x)) := by
          have hmul := mul_le_mul_of_nonneg_left hsv hqp.le
          have hL : q t * ((4 * (q t - 1) / q t) * totalInfluence (fun x => (u x) ^ (q t / 2))) =
              4 * (q t - 1) * totalInfluence (fun x => (u x) ^ (q t / 2)) := by
            field_simp [hqp.ne']
          have hR : q t * (q t * dirichletBilin u (fun x => signedPow (q t - 1) (u x))) =
              (q t) ^ 2 * dirichletBilin u (fun x => signedPow (q t - 1) (u x)) := by ring
          linarith
        nlinarith
    have hle : g tStar ≤ g 0 := hg_anti ⟨le_rfl, htStar_nonneg⟩ ⟨htStar_nonneg, le_rfl⟩ htStar_nonneg
    dsimp [g, Z] at hle
    rw [hq_tStar, hq_zero] at hle
    have hZ0_pos : 0 < expect (fun x => (v x) ^ p) := by
      have h := hZ_pos 0 le_rfl
      simpa [Z, heatOp_zero, hq_zero] using h
    have hZ0_eq : expect (fun x => (heatOp 0 v x) ^ p) = expect (fun x => (v x) ^ p) :=
      expect_congr fun x => by rw [heatOp_zero]
    have hZt_eq : expect (fun x => (heatOp tStar v x) ^ (2 : ℝ)) =
        expect (fun x => (noiseOp (Real.sqrt (p - 1)) v x) ^ 2) :=
      expect_congr fun x => by unfold heatOp; rw [hexp_tStar, Real.rpow_two]
    have hZt_pos : 0 < expect (fun x => (noiseOp (Real.sqrt (p - 1)) v x) ^ 2) := by
      have h := hZ_pos tStar htStar_nonneg
      dsimp [Z] at h
      rw [hq_tStar, hZt_eq] at h
      exact h
    rw [hZ0_eq, hZt_eq] at hle
    have hlog_le : (p / 2) * Real.log (expect (fun x => (noiseOp (Real.sqrt (p - 1)) v x) ^ 2)) ≤
        Real.log (expect (fun x => (v x) ^ p)) := by
      have hmul := mul_le_mul_of_nonneg_left hle hp0.le
      have hL : p * (Real.log (expect (fun x => (noiseOp (Real.sqrt (p - 1)) v x) ^ 2)) / 2) =
          (p / 2) * Real.log (expect (fun x => (noiseOp (Real.sqrt (p - 1)) v x) ^ 2)) := by ring
      have hR : p * (Real.log (expect (fun x => (v x) ^ p)) / p) =
          Real.log (expect (fun x => (v x) ^ p)) := mul_div_cancel₀ _ hp0.ne'
      linarith
    have hexp_le := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hZ0_pos] at hexp_le
    rw [Real.rpow_def_of_pos hZt_pos, mul_comm]
    exact hexp_le
  -- Extend from strictly positive `v` to arbitrary `u` via `v_δ = |u| + δ` and `δ → 0+`:
  have hρ_le : |Real.sqrt (p - 1)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr hpm1_le
  have hδ : ∀ δ : ℝ, 0 < δ →
      (expect (fun x => (noiseOp (Real.sqrt (p - 1)) u x) ^ 2)) ^ (p / 2) ≤
        expect (fun x => (|u x| + δ) ^ p) := by
    intro δ hδ0
    have hv : ∀ x, 0 < |u x| + δ := fun x => by linarith [abs_nonneg (u x)]
    have hpt : ∀ x, (noiseOp (Real.sqrt (p - 1)) u x) ^ 2 ≤
        (noiseOp (Real.sqrt (p - 1)) (fun y => |u y| + δ) x) ^ 2 := by
      intro x
      have h1 : |noiseOp (Real.sqrt (p - 1)) u x| ≤
          noiseOp (Real.sqrt (p - 1)) (fun y => |u y| + δ) x := by
        calc |noiseOp (Real.sqrt (p - 1)) u x|
            ≤ noiseOp (Real.sqrt (p - 1)) (fun y => |u y|) x :=
              abs_noiseOp_le_noiseOp_abs hρ_le u x
          _ = ∑ y : Cube n, noiseKernel (Real.sqrt (p - 1)) x y * |u y| :=
              noiseOp_eq_sum_noiseKernel _ _ _
          _ ≤ ∑ y : Cube n, noiseKernel (Real.sqrt (p - 1)) x y * (|u y| + δ) :=
              sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by linarith)
                (noiseKernel_nonneg hρ_le x y)
          _ = noiseOp (Real.sqrt (p - 1)) (fun y => |u y| + δ) x :=
              (noiseOp_eq_sum_noiseKernel _ _ _).symm
      rw [← sq_abs (noiseOp (Real.sqrt (p - 1)) u x)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc (expect (fun x => (noiseOp (Real.sqrt (p - 1)) u x) ^ 2)) ^ (p / 2)
        ≤ (expect (fun x => (noiseOp (Real.sqrt (p - 1)) (fun y => |u y| + δ) x) ^ 2)) ^ (p / 2) :=
          Real.rpow_le_rpow (expect_nonneg fun _ => sq_nonneg _) (expect_mono hpt) (by positivity)
      _ ≤ expect (fun x => (|u x| + δ) ^ p) := hpos (fun y => |u y| + δ) hv
  -- Pass `δ → 0+`:
  have hcont : Continuous (fun δ : ℝ => expect (fun x => (|u x| + δ) ^ p)) := by
    unfold GrossLSICut.expect
    refine (continuous_finsetSum univ fun x _ => ?_).div_const _
    exact (continuous_const.add continuous_id).rpow_const fun _ => Or.inr hp0.le
  have hlim : Filter.Tendsto (fun δ : ℝ => expect (fun x => (|u x| + δ) ^ p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (expect (fun x => |u x| ^ p))) := by
    have := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hδ)

/-- Degree-`d` spectral consequence of Bonami–Beckner:
    `(∑_{|S|=d} û(S)^2)^{r/2} ≤ (r - 1)^{-r d / 2} ‖u‖_r^r` for `r ∈ (1, 2]`. -/
lemma bonami_beckner_deg_level {n : ℕ} (d : ℕ) {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (u : Cube n → ℝ) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard d, (fourierCoeff u S) ^ 2) ^ (r / 2) ≤
      (r - 1) ^ (-(r * (d : ℝ)) / 2) * lpPow r u := by
  have hr0 : 0 < r := by linarith
  have hrm1 : 0 < r - 1 := by linarith
  have hbb := bonami_beckner_L2_le_Lp hr1 hr2 u
  have hparse : expect (fun x => (noiseOp (Real.sqrt (r - 1)) u x) ^ 2) =
      ∑ S : Finset (Fin n), (r - 1) ^ S.card * (fourierCoeff u S) ^ 2 := by
    rw [← parseval]
    refine sum_congr rfl fun S _ => ?_
    rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul,
      Real.sq_sqrt hrm1.le]
  have hge : (r - 1) ^ d *
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, (fourierCoeff u S) ^ 2 ≤
      expect (fun x => (noiseOp (Real.sqrt (r - 1)) u x) ^ 2) := by
    rw [hparse, mul_sum]
    calc ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, (r - 1) ^ d * (fourierCoeff u S) ^ 2
        = ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, (r - 1) ^ S.card * (fourierCoeff u S) ^ 2 := by
          refine sum_congr rfl fun S hS => ?_
          rw [(Finset.mem_powersetCard.mp hS).2]
      _ ≤ ∑ S : Finset (Fin n), (r - 1) ^ S.card * (fourierCoeff u S) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ =>
            mul_nonneg (pow_nonneg hrm1.le _) (sq_nonneg _)
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (pow_nonneg hrm1.le d) (sum_nonneg fun _ _ => sq_nonneg _)) hge (by positivity : 0 ≤ r / 2)
  rw [Real.mul_rpow (pow_nonneg hrm1.le d) (sum_nonneg fun _ _ => sq_nonneg _)] at hpow
  have hcomb := hpow.trans hbb
  have hpow_fac : ((r - 1) ^ d) ^ (r / 2) = (r - 1) ^ (r * (d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrm1.le]; ring_nf
  rw [hpow_fac] at hcomb
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg hrm1.le (-(r * (d : ℝ)) / 2))
  have hcancel : (r - 1) ^ (-(r * (d : ℝ)) / 2) * (r - 1) ^ (r * (d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hrm1]; ring_nf; exact Real.rpow_zero _
  unfold lpPow
  calc (∑ S ∈ (univ : Finset (Fin n)).powersetCard d, (fourierCoeff u S) ^ 2) ^ (r / 2)
      = ((r - 1) ^ (-(r * (d : ℝ)) / 2) * (r - 1) ^ (r * (d : ℝ) / 2)) *
        (∑ S ∈ (univ : Finset (Fin n)).powersetCard d, (fourierCoeff u S) ^ 2) ^ (r / 2) := by
        rw [hcancel, one_mul]
    _ = (r - 1) ^ (-(r * (d : ℝ)) / 2) *
        ((r - 1) ^ (r * (d : ℝ) / 2) *
          (∑ S ∈ (univ : Finset (Fin n)).powersetCard d, (fourierCoeff u S) ^ 2) ^ (r / 2)) := by ring
    _ ≤ (r - 1) ^ (-(r * (d : ℝ)) / 2) * expect (fun x => |u x| ^ r) := hmul

/-- Exact heat-flow derivative of `derivEnergy p (heatOp t f)` and its sharp diagonal+off-diagonal
    Stroock–Varopoulos lower bound for `p = 2 - 2ε ∈ (1, 2)`:
    `-(d/dt) E_p(P_t f) ≥ p * E_diag(P_t f) + (4(p - 1)/p) * E_off(P_t f)`. -/
noncomputable def hField {n : ℕ} (ε : ℝ) (f : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  signedPow (1 - ε) (deriv i f x)

noncomputable def svEnergy {n : ℕ} (ε : ℝ) (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, totalInfluence (hField ε f i)

noncomputable def svEnergyOff {n : ℕ} (ε : ℝ) (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ univ.erase i, influence j (hField ε f i)

lemma hField_flipCoord {n : ℕ} {ε : ℝ} (hε1 : ε < 1) (f : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    hField ε f i (flipCoord x i) = -hField ε f i x := by
  unfold hField
  rw [deriv_flipCoord, signedPow_neg (by linarith)]

lemma deriv_self_hField {n : ℕ} {ε : ℝ} (hε1 : ε < 1) (f : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    deriv i (hField ε f i) x = hField ε f i x :=
  deriv_eq_self_of_odd i (hField_flipCoord hε1 f i) x

lemma influence_self_hField {n : ℕ} {ε : ℝ} (hε1 : ε < 1) (f : Cube n → ℝ) (i : Fin n) :
    influence i (hField ε f i) = lpPow (2 - 2 * ε) (deriv i f) := by
  unfold influence lpPow
  refine expect_congr fun x => ?_
  rw [deriv_self_hField hε1 f i x]
  unfold hField
  rw [signedPow_sq]
  congr 1; ring

lemma svEnergy_eq_diag_add_off {n : ℕ} {ε : ℝ} (hε1 : ε < 1) (f : Cube n → ℝ) :
    svEnergy ε f = derivEnergy (2 - 2 * ε) f + svEnergyOff ε f := by
  unfold svEnergy derivEnergy svEnergyOff totalInfluence
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_sum_erase univ (fun j => influence j (hField ε f i)) (mem_univ i),
    influence_self_hField hε1]

lemma svEnergyOff_nonneg {n : ℕ} (ε : ℝ) (f : Cube n → ℝ) : 0 ≤ svEnergyOff ε f :=
  sum_nonneg fun _ _ => sum_nonneg fun j _ => influence_nonneg j _

lemma svEnergy_nonneg {n : ℕ} (ε : ℝ) (f : Cube n → ℝ) : 0 ≤ svEnergy ε f :=
  sum_nonneg fun _ _ => totalInfluence_nonneg _

lemma hasDerivAt_derivEnergy_heat {n : ℕ} {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (f : Cube n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => derivEnergy (2 - 2 * ε) (heatOp s f))
      (-(2 - 2 * ε) * ∑ i : Fin n,
        dirichletBilin (deriv i (heatOp t f))
          (fun x => signedPow (1 - 2 * ε) (deriv i (heatOp t f) x))) t := by
  set p : ℝ := 2 - 2 * ε
  have hp : 1 < p := by linarith
  unfold derivEnergy lpPow GrossLSICut.expect
  have hsum : HasDerivAt
      (fun s => ∑ i : Fin n, (∑ x : Cube n, |deriv i (heatOp s f) x| ^ p) / (2 : ℝ) ^ n)
      (∑ i : Fin n, (∑ x : Cube n,
        p * signedPow (p - 1) (deriv i (heatOp t f) x) *
          (-laplacian (deriv i (heatOp t f)) x)) / (2 : ℝ) ^ n) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    refine (HasDerivAt.fun_sum fun x _ => ?_).div_const _
    have hfun : deriv i (heatOp t f) = heatOp t (deriv i f) := funext (deriv_heatOp i t f)
    have h1 : HasDerivAt (fun s => deriv i (heatOp s f) x) (-laplacian (deriv i (heatOp t f)) x) t := by
      have hhe := hasDerivAt_heatOp (deriv i f) x t
      rw [← hfun] at hhe
      simpa [deriv_heatOp] using hhe
    exact (hasDerivAt_abs_rpow hp (deriv i (heatOp t f) x)).comp t h1
  refine hsum.congr_deriv ?_
  have hpm1 : p - 1 = 1 - 2 * ε := by dsimp [p]; ring
  rw [hpm1, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h1 : (∑ x : Cube n, p * signedPow (1 - 2 * ε) (deriv i (heatOp t f) x) *
      (-laplacian (deriv i (heatOp t f)) x)) / (2 : ℝ) ^ n =
      (-p) * expect (fun x => signedPow (1 - 2 * ε) (deriv i (heatOp t f) x) *
        laplacian (deriv i (heatOp t f)) x) := by
    unfold GrossLSICut.expect
    calc (∑ x : Cube n, p * signedPow (1 - 2 * ε) (deriv i (heatOp t f) x) *
            (-laplacian (deriv i (heatOp t f)) x)) / (2 : ℝ) ^ n
        = ((-p) * ∑ x : Cube n, signedPow (1 - 2 * ε) (deriv i (heatOp t f) x) *
            laplacian (deriv i (heatOp t f)) x) / (2 : ℝ) ^ n := by
          congr 1; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = (-p) * ((∑ x : Cube n, signedPow (1 - 2 * ε) (deriv i (heatOp t f) x) *
            laplacian (deriv i (heatOp t f)) x) / (2 : ℝ) ^ n) := by ring
  rw [h1, expect_mul_laplacian]

/-- Sharp diagonal + off-diagonal Stroock–Varopoulos dissipation bound:
    `2(1 - ε) E_diag(f) + (2(1 - 2ε)/(1 - ε)) E_off(f) ≤ (2 - 2ε) ∑_i ℰ(D_i f, ϕ_{1-2ε}(D_i f))`. -/
lemma sv_dissipation_sharp {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (f : Cube n → ℝ) :
    2 * (1 - ε) * derivEnergy (2 - 2 * ε) f +
      (2 * (1 - 2 * ε) / (1 - ε)) * svEnergyOff ε f ≤
      (2 - 2 * ε) * ∑ i : Fin n,
        dirichletBilin (deriv i f) (fun x => signedPow (1 - 2 * ε) (deriv i f x)) := by
  set p : ℝ := 2 - 2 * ε
  have hp : 1 < p := by linarith
  have h1me : 0 < 1 - ε := by linarith
  unfold derivEnergy svEnergyOff dirichletBilin
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← add_sum_erase univ (fun j => expect (fun x => deriv j (deriv i f) x *
      deriv j (fun y => signedPow (1 - 2 * ε) (deriv i f y)) x)) (mem_univ i),
    mul_add]
  refine add_le_add ?_ ?_
  · -- Diagonal term `j = i`: EXACT equality `2(1 - ε) ‖D_i f‖_p^p`!
    have hdiag : expect (fun x => deriv i (deriv i f) x *
        deriv i (fun y => signedPow (1 - 2 * ε) (deriv i f y)) x) =
        lpPow (2 - 2 * ε) (deriv i f) := by
      unfold lpPow
      refine expect_congr fun x => ?_
      rw [deriv_idem]
      have hodd : ∀ y, signedPow (1 - 2 * ε) (deriv i f (flipCoord y i)) =
          -signedPow (1 - 2 * ε) (deriv i f y) := fun y => by
        rw [deriv_flipCoord, signedPow_neg (by linarith)]
      rw [deriv_eq_self_of_odd i (h := fun y => signedPow (1 - 2 * ε) (deriv i f y)) hodd x,
        mul_signedPow (by linarith)]
      congr 1; ring
    rw [hdiag]
    exact le_of_eq (by ring)
  · -- Off-diagonal terms `j ≠ i`: pointwise Stroock–Varopoulos!
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    unfold influence
    rw [← expect_const_mul, ← expect_const_mul]
    refine expect_mono fun x => ?_
    have hpt := stroock_varopoulos_pointwise hp (deriv i f x) (deriv i f (flipCoord x j))
    have hp2 : p / 2 = 1 - ε := by dsimp [p]; ring
    have hpm1 : p - 1 = 1 - 2 * ε := by dsimp [p]; ring
    have hcoef : 4 * (p - 1) / p = 2 * (1 - 2 * ε) / (1 - ε) := by
      dsimp [p]; field_simp [h1me.ne']; ring
    rw [hcoef, hp2, hpm1] at hpt
    change (2 * (1 - 2 * ε) / (1 - ε)) *
        ((signedPow (1 - ε) (deriv i f x) - signedPow (1 - ε) (deriv i f (flipCoord x j))) / 2) ^ 2 ≤
      p * ((deriv i f x - deriv i f (flipCoord x j)) / 2 *
        ((signedPow (1 - 2 * ε) (deriv i f x) -
          signedPow (1 - 2 * ε) (deriv i f (flipCoord x j))) / 2))
    linarith

/-! ## Part III: the corresponding analytic bound — Discrete Skorokhod Isometry, Dimension-Free `𝔼[S²]`,
    Dimension-Free Hessian `L^r`, Heavy Spectrum, and `k = 1, 2` `SV-HFD` -/

/-- Elementary Cauchy–Schwarz for finite sums: `∑ i ∈ s, u i * v i ≤ √(∑ u²) * √(∑ v²)`. -/
lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    ∑ i ∈ s, u i * v i ≤ Real.sqrt (∑ i ∈ s, (u i) ^ 2) * Real.sqrt (∑ i ∈ s, (v i) ^ 2) := by
  have hsq : (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, (u i) ^ 2) * (∑ i ∈ s, (v i) ^ 2) :=
    sum_mul_sq_le_sq_mul_sq s u v
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)] at h1
  exact (le_abs_self _).trans (by simpa [Real.sqrt_sq_eq_abs] using h1)

/-- Elementary Cauchy–Schwarz for `expect`: `𝔼[u * v] ≤ √𝔼[u²] * √𝔼[v²]`. -/
lemma expect_mul_le_sqrt_mul_sqrt {n : ℕ} (u v : Cube n → ℝ) :
    expect (fun x => u x * v x) ≤
      Real.sqrt (expect (fun x => (u x) ^ 2)) * Real.sqrt (expect (fun x => (v x) ^ 2)) := by
  unfold GrossLSICut.expect
  have hcs := sum_mul_le_sqrt_mul_sqrt (univ : Finset (Cube n)) u v
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _)]
  calc (∑ x : Cube n, u x * v x) / (2 : ℝ) ^ n
      ≤ (Real.sqrt (∑ x : Cube n, (u x) ^ 2) * Real.sqrt (∑ x : Cube n, (v x) ^ 2)) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hcs h2n.le
    _ = Real.sqrt (∑ x : Cube n, (u x) ^ 2) / Real.sqrt ((2 : ℝ) ^ n) *
        (Real.sqrt (∑ x : Cube n, (v x) ^ 2) / Real.sqrt ((2 : ℝ) ^ n)) := by
        rw [div_mul_div_comm, Real.mul_self_sqrt h2n.le]

/-- **the corresponding analytic bound(a) (Exact Discrete Skorokhod / `r`-Laplacian Isometry, constant `1`):**
    For every `f : Q_n → ℝ` and `ε < 1`: `‖∑_j h_j‖₂² ≤ E(f)`. -/
theorem thm_B3a_discrete_skorokhod {n : ℕ} {ε : ℝ} (hε1 : ε < 1) (f : Cube n → ℝ) :
    expect (fun x => (∑ j : Fin n, hField ε f j x) ^ 2) ≤ svEnergy ε f := by
  have hexp : expect (fun x => (∑ j : Fin n, hField ε f j x) ^ 2) =
      ∑ j : Fin n, ∑ ℓ : Fin n, expect (fun x => hField ε f j x * hField ε f ℓ x) := by
    calc expect (fun x => (∑ j : Fin n, hField ε f j x) ^ 2)
        = expect (fun x => ∑ j : Fin n, ∑ ℓ : Fin n, hField ε f j x * hField ε f ℓ x) := by
          refine expect_congr fun x => ?_
          rw [sq, sum_mul]; refine sum_congr rfl fun j _ => mul_sum _ _ _
      _ = ∑ j : Fin n, expect (fun x => ∑ ℓ : Fin n, hField ε f j x * hField ε f ℓ x) :=
          expect_sum _ _
      _ = ∑ j : Fin n, ∑ ℓ : Fin n, expect (fun x => hField ε f j x * hField ε f ℓ x) := by
          refine sum_congr rfl fun j _ => expect_sum _ _
  have hpair : ∀ j ℓ : Fin n,
      expect (fun x => hField ε f j x * hField ε f ℓ x) ≤
        (influence ℓ (hField ε f j) + influence j (hField ε f ℓ)) / 2 := by
    intro j ℓ
    have h1 : expect (fun x => hField ε f j x * hField ε f ℓ x) =
        expect (fun x => deriv ℓ (hField ε f j) x * deriv j (hField ε f ℓ) x) := by
      calc expect (fun x => hField ε f j x * hField ε f ℓ x)
          = expect (fun x => deriv j (hField ε f j) x * hField ε f ℓ x) :=
            expect_congr fun x => by rw [deriv_self_hField hε1]
        _ = expect (fun x => hField ε f j x * deriv j (hField ε f ℓ) x) :=
            expect_deriv_mul_eq_mul_deriv j _ _
        _ = expect (fun x => hField ε f j x * deriv j (deriv ℓ (hField ε f ℓ)) x) :=
            expect_congr fun x => by
              have hfun : deriv ℓ (hField ε f ℓ) = hField ε f ℓ := funext (deriv_self_hField hε1 f ℓ)
              rw [hfun]
        _ = expect (fun x => hField ε f j x * deriv ℓ (deriv j (hField ε f ℓ)) x) :=
            expect_congr fun x => by rw [deriv_comm]
        _ = expect (fun x => deriv ℓ (hField ε f j) x * deriv j (hField ε f ℓ) x) :=
            (expect_deriv_mul_eq_mul_deriv ℓ _ _).symm
    rw [h1]
    unfold influence
    rw [← expect_add, ← expect_div_const]
    refine expect_mono fun x => ?_
    nlinarith [sq_nonneg (deriv ℓ (hField ε f j) x - deriv j (hField ε f ℓ) x)]
  rw [hexp]
  calc ∑ j : Fin n, ∑ ℓ : Fin n, expect (fun x => hField ε f j x * hField ε f ℓ x)
      ≤ ∑ j : Fin n, ∑ ℓ : Fin n, (influence ℓ (hField ε f j) + influence j (hField ε f ℓ)) / 2 :=
        sum_le_sum fun j _ => sum_le_sum fun ℓ _ => hpair j ℓ
    _ = (∑ j : Fin n, ∑ ℓ : Fin n, influence ℓ (hField ε f j) +
          ∑ j : Fin n, ∑ ℓ : Fin n, influence j (hField ε f ℓ)) / 2 := by
        simp_rw [← sum_div, sum_add_distrib]
    _ = ∑ j : Fin n, ∑ ℓ : Fin n, influence ℓ (hField ε f j) := by
        have hswap : ∑ j : Fin n, ∑ ℓ : Fin n, influence j (hField ε f ℓ) =
            ∑ j : Fin n, ∑ ℓ : Fin n, influence ℓ (hField ε f j) := sum_comm
        rw [hswap]; ring
    _ = svEnergy ε f := rfl

/-- Local edge maximum `M_{ℓ, j}(x) = max(|D_ℓ f(x)|, |D_ℓ f(x^{⊕ j})|)`. -/
noncomputable def edgeMax {n : ℕ} (f : Cube n → ℝ) (ℓ j : Fin n) (x : Cube n) : ℝ :=
  max |deriv ℓ f x| |deriv ℓ f (flipCoord x j)|

lemma edgeMax_nonneg {n : ℕ} (f : Cube n → ℝ) (ℓ j : Fin n) (x : Cube n) :
    0 ≤ edgeMax f ℓ j x :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- Key symmetric geometric-mean bound on the discrete Hessian `D_j D_ℓ f`:
    `|D_j D_ℓ f(x)| ≤ (1 - ε)⁻¹ (M_{ℓ,j}(x) M_{j,ℓ}(x))^{ε/2} √(|D_j h_ℓ(x)| |D_ℓ h_j(x)|)`. -/
lemma abs_hessian_le_geom_mean {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Cube n → ℝ) (j ℓ : Fin n) (x : Cube n) :
    |deriv j (deriv ℓ f) x| ≤
      (1 - ε)⁻¹ * ((edgeMax f ℓ j x) ^ (ε / 2) * (edgeMax f j ℓ x) ^ (ε / 2)) *
        Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) := by
  have h1me : 0 < 1 - ε := by linarith
  have hbound : ∀ (a b : Fin n),
      (1 - ε) * |deriv a (deriv b f) x| ≤
        (edgeMax f b a x) ^ ε * |deriv a (hField ε f b) x| := by
    intro a b
    have hpt := diff_le_signedPow_diff hε0 hε1 (deriv b f x) (deriv b f (flipCoord x a))
    have h1 : |deriv a (deriv b f) x| = |deriv b f x - deriv b f (flipCoord x a)| / 2 := by
      change |(deriv b f x - deriv b f (flipCoord x a)) / 2| = _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : |deriv a (hField ε f b) x| =
        |signedPow (1 - ε) (deriv b f x) - signedPow (1 - ε) (deriv b f (flipCoord x a))| / 2 := by
      change |(signedPow (1 - ε) (deriv b f x) -
        signedPow (1 - ε) (deriv b f (flipCoord x a))) / 2| = _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h1, h2]
    unfold edgeMax
    linarith
  have h1 := hbound j ℓ
  have h2 := hbound ℓ j
  rw [deriv_comm] at h2
  have hprod : ((1 - ε) * |deriv j (deriv ℓ f) x|) ^ 2 ≤
      ((edgeMax f ℓ j x) ^ ε * (edgeMax f j ℓ x) ^ ε) *
        (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) := by
    have hm := mul_le_mul h1 h2 (mul_nonneg h1me.le (abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (edgeMax_nonneg f ℓ j x) ε) (abs_nonneg _))
    linarith [show ((1 - ε) * |deriv j (deriv ℓ f) x|) ^ 2 =
        ((1 - ε) * |deriv j (deriv ℓ f) x|) * ((1 - ε) * |deriv j (deriv ℓ f) x|) by ring,
      show ((edgeMax f ℓ j x) ^ ε * |deriv j (hField ε f ℓ) x|) *
          ((edgeMax f j ℓ x) ^ ε * |deriv ℓ (hField ε f j) x|) =
          ((edgeMax f ℓ j x) ^ ε * (edgeMax f j ℓ x) ^ ε) *
            (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) by ring]
  have hsqrt := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_sq (mul_nonneg h1me.le (abs_nonneg _)),
    Real.sqrt_mul (mul_nonneg (Real.rpow_nonneg (edgeMax_nonneg f ℓ j x) ε)
      (Real.rpow_nonneg (edgeMax_nonneg f j ℓ x) ε)),
    Real.sqrt_mul (Real.rpow_nonneg (edgeMax_nonneg f ℓ j x) ε)] at hsqrt
  have hsq1 : Real.sqrt ((edgeMax f ℓ j x) ^ ε) = (edgeMax f ℓ j x) ^ (ε / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (edgeMax_nonneg f ℓ j x)]; ring_nf
  have hsq2 : Real.sqrt ((edgeMax f j ℓ x) ^ ε) = (edgeMax f j ℓ x) ^ (ε / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (edgeMax_nonneg f j ℓ x)]; ring_nf
  rw [hsq1, hsq2] at hsqrt
  have hmul := mul_le_mul_of_nonneg_left hsqrt (inv_nonneg.mpr h1me.le)
  have hlhs : (1 - ε)⁻¹ * ((1 - ε) * |deriv j (deriv ℓ f) x|) = |deriv j (deriv ℓ f) x| := by
    rw [← mul_assoc, inv_mul_cancel₀ h1me.ne', one_mul]
  rw [hlhs] at hmul
  linarith

/-- Exact 4-shifted-term identity: for `j ≠ ℓ` and `r ≥ 0`,
    `𝔼[M_{ℓ,j}^r M_{j,ℓ}^r] ≤ 4 𝔼[|D_ℓ f|^r |D_j f|^r]`. -/
lemma expect_edgeMax_rpow_mul_le {n : ℕ} {r : ℝ} (f : Cube n → ℝ)
    (j ℓ : Fin n) :
    expect (fun x => (edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r) ≤
      4 * expect (fun x => |deriv ℓ f x| ^ r * |deriv j f x| ^ r) := by
  have hpt : ∀ x : Cube n, (edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r ≤
      |deriv ℓ f x| ^ r * |deriv j f x| ^ r +
      |deriv ℓ f x| ^ r * |deriv j f (flipCoord x ℓ)| ^ r +
      |deriv ℓ f (flipCoord x j)| ^ r * |deriv j f x| ^ r +
      |deriv ℓ f (flipCoord x j)| ^ r * |deriv j f (flipCoord x ℓ)| ^ r := by
    intro x
    have hle1 : (edgeMax f ℓ j x) ^ r ≤ |deriv ℓ f x| ^ r + |deriv ℓ f (flipCoord x j)| ^ r := by
      unfold edgeMax
      rcases le_total |deriv ℓ f x| |deriv ℓ f (flipCoord x j)| with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (deriv ℓ f x)) r]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg (deriv ℓ f (flipCoord x j))) r]
    have hle2 : (edgeMax f j ℓ x) ^ r ≤ |deriv j f x| ^ r + |deriv j f (flipCoord x ℓ)| ^ r := by
      unfold edgeMax
      rcases le_total |deriv j f x| |deriv j f (flipCoord x ℓ)| with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (deriv j f x)) r]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg (deriv j f (flipCoord x ℓ))) r]
    have hm := mul_le_mul hle1 hle2 (Real.rpow_nonneg (edgeMax_nonneg f j ℓ x) r)
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (Real.rpow_nonneg (abs_nonneg _) r))
    linarith
  have heven : ∀ (i : Fin n) (x : Cube n), |deriv i f (flipCoord x i)| = |deriv i f x| := by
    intro i x; rw [deriv_flipCoord, abs_neg]
  have hT2 : expect (fun x => |deriv ℓ f x| ^ r * |deriv j f (flipCoord x ℓ)| ^ r) =
      expect (fun x => |deriv ℓ f x| ^ r * |deriv j f x| ^ r) := by
    rw [← expect_flipCoord ℓ]
    refine expect_congr fun x => by rw [heven ℓ x, flipCoord_involutive]
  have hT3 : expect (fun x => |deriv ℓ f (flipCoord x j)| ^ r * |deriv j f x| ^ r) =
      expect (fun x => |deriv ℓ f x| ^ r * |deriv j f x| ^ r) := by
    rw [← expect_flipCoord j]
    refine expect_congr fun x => by rw [heven j x, flipCoord_involutive]
  have hT4 : expect (fun x => |deriv ℓ f (flipCoord x j)| ^ r * |deriv j f (flipCoord x ℓ)| ^ r) =
      expect (fun x => |deriv ℓ f x| ^ r * |deriv j f x| ^ r) := by
    calc expect (fun x => |deriv ℓ f (flipCoord x j)| ^ r * |deriv j f (flipCoord x ℓ)| ^ r)
        = expect (fun x => |deriv ℓ f (flipCoord (flipCoord x j) j)| ^ r *
            |deriv j f (flipCoord (flipCoord x j) ℓ)| ^ r) := (expect_flipCoord j _).symm
      _ = expect (fun x => |deriv ℓ f x| ^ r * |deriv j f (flipCoord x ℓ)| ^ r) := by
          refine expect_congr fun x => ?_
          rw [flipCoord_involutive, flipCoord_comm x j ℓ, heven j (flipCoord x ℓ)]
      _ = expect (fun x => |deriv ℓ f x| ^ r * |deriv j f x| ^ r) := hT2
  calc expect (fun x => (edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r)
      ≤ expect (fun x =>
          |deriv ℓ f x| ^ r * |deriv j f x| ^ r +
          |deriv ℓ f x| ^ r * |deriv j f (flipCoord x ℓ)| ^ r +
          |deriv ℓ f (flipCoord x j)| ^ r * |deriv j f x| ^ r +
          |deriv ℓ f (flipCoord x j)| ^ r * |deriv j f (flipCoord x ℓ)| ^ r) := expect_mono hpt
    _ = expect (fun x => |deriv ℓ f x| ^ r * |deriv j f x| ^ r) +
        expect (fun x => |deriv ℓ f x| ^ r * |deriv j f (flipCoord x ℓ)| ^ r) +
        expect (fun x => |deriv ℓ f (flipCoord x j)| ^ r * |deriv j f x| ^ r) +
        expect (fun x => |deriv ℓ f (flipCoord x j)| ^ r * |deriv j f (flipCoord x ℓ)| ^ r) := by
        rw [expect_add, expect_add, expect_add]
    _ = 4 * expect (fun x => |deriv ℓ f x| ^ r * |deriv j f x| ^ r) := by
        rw [hT2, hT3, hT4]; ring

/-- Helper: `∑_{j ≠ ℓ} 𝔼[|D_j h_ℓ| |D_ℓ h_j|] ≤ E_off(f)`. -/
lemma sum_offdiag_expect_abs_deriv_hField_le {n : ℕ} (ε : ℝ) (f : Cube n → ℝ) :
    ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
      expect (fun x => |deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) ≤
      svEnergyOff ε f := by
  have hpt : ∀ j ℓ : Fin n,
      expect (fun x => |deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) ≤
        (influence j (hField ε f ℓ) + influence ℓ (hField ε f j)) / 2 := by
    intro j ℓ
    unfold influence
    rw [← expect_add, ← expect_div_const]
    refine expect_mono fun x => ?_
    have hsq := sq_nonneg (|deriv j (hField ε f ℓ) x| - |deriv ℓ (hField ε f j) x|)
    rw [sub_sq, sq_abs, sq_abs] at hsq
    linarith
  have hsum_swap : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, influence j (hField ε f ℓ) = svEnergyOff ε f := by
    unfold svEnergyOff
    have h1 : ∀ a b : Fin n, (if b ≠ a then influence a (hField ε f b) else 0) =
        if a ≠ b then influence a (hField ε f b) else 0 := fun a b => by
      by_cases h : a = b <;> simp [h, ne_comm]
    calc ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, influence j (hField ε f ℓ)
        = ∑ j : Fin n, ∑ ℓ : Fin n, if ℓ ≠ j then influence j (hField ε f ℓ) else 0 := by
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_filter]; congr 1; ext ℓ; simp
      _ = ∑ j : Fin n, ∑ ℓ : Fin n, if j ≠ ℓ then influence j (hField ε f ℓ) else 0 := by
          refine sum_congr rfl fun j _ => sum_congr rfl fun ℓ _ => h1 j ℓ
      _ = ∑ ℓ : Fin n, ∑ j : Fin n, if j ≠ ℓ then influence j (hField ε f ℓ) else 0 := sum_comm
      _ = ∑ ℓ : Fin n, ∑ j ∈ univ.erase ℓ, influence j (hField ε f ℓ) := by
          refine sum_congr rfl fun ℓ _ => ?_
          rw [← sum_filter]; congr 1; ext j; simp
  calc ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
        expect (fun x => |deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|)
      ≤ ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
          (influence j (hField ε f ℓ) + influence ℓ (hField ε f j)) / 2 :=
        sum_le_sum fun j _ => sum_le_sum fun ℓ _ => hpt j ℓ
    _ = (∑ j : Fin n, ∑ ℓ ∈ univ.erase j, influence j (hField ε f ℓ) +
          ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, influence ℓ (hField ε f j)) / 2 := by
        simp_rw [← sum_div, sum_add_distrib]
    _ = svEnergyOff ε f := by rw [hsum_swap]; unfold svEnergyOff; ring

/-- Helper: `∑_{j ≠ ℓ} 𝔼[M_{ℓ,j}^r M_{j,ℓ}^r] ≤ 4 𝔼[S²]`. -/
lemma sum_offdiag_expect_edgeMax_le {n : ℕ} {r : ℝ} (f : Cube n → ℝ) :
    ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
      expect (fun x => (edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r) ≤
      4 * expect (fun x => (∑ j : Fin n, |deriv j f x| ^ r) ^ 2) := by
  calc ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
        expect (fun x => (edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r)
      ≤ ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
          4 * expect (fun x => |deriv ℓ f x| ^ r * |deriv j f x| ^ r) :=
        sum_le_sum fun j _ => sum_le_sum fun ℓ _ =>
          expect_edgeMax_rpow_mul_le f j ℓ
    _ ≤ ∑ j : Fin n, ∑ ℓ : Fin n,
          4 * expect (fun x => |deriv ℓ f x| ^ r * |deriv j f x| ^ r) :=
        sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun ℓ _ _ => mul_nonneg (by norm_num) (expect_nonneg fun _ =>
            mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (Real.rpow_nonneg (abs_nonneg _) r))
    _ = 4 * expect (fun x => (∑ j : Fin n, |deriv j f x| ^ r) ^ 2) := by
        simp_rw [← mul_sum, ← expect_sum]
        congr 1
        refine expect_congr fun x => ?_
        rw [sq, sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun ℓ _ => mul_comm _ _

/-- **the corresponding analytic bound(b) (Dimension-Free `𝔼[S²]` Bound):**
    For every `f : Q_n → [-1, 1]` and `ε ∈ (0, 1)`, letting `r = 2 - ε` and
    `S(x) = ∑_j |D_j f(x)|^r`:
    `𝔼[S²] ≤ (1 + 2r / (1 - ε))² E(f)`. -/
theorem thm_B3b_grad_r_L2 {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    let r := 2 - ε
    expect (fun x => (∑ j : Fin n, |deriv j f x| ^ r) ^ 2) ≤
      (1 + 2 * r / (1 - ε)) ^ 2 * svEnergy ε f := by
  intro r
  have hr1 : 1 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by linarith
  have h1me : 0 < 1 - ε := by linarith
  let S : Cube n → ℝ := fun x => ∑ j : Fin n, |deriv j f x| ^ r
  have hS_nonneg : ∀ x, 0 ≤ S x := fun x =>
    sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) r
  have hS_eq : ∀ x, S x = ∑ j : Fin n, deriv j f x * hField ε f j x := fun x => by
    dsimp [S]; refine sum_congr rfl fun j _ => ?_
    unfold hField; rw [mul_signedPow h1me]; congr 1; dsimp [r]; ring
  -- Step 1: Integration by parts + exact discrete product rule `D_j(S h_j) = (S - D_j S) h_j`
  have hsplit : expect (fun x => (S x) ^ 2) =
      expect (fun x => f x * S x * ∑ j : Fin n, hField ε f j x) -
      ∑ j : Fin n, expect (fun x => f x * deriv j S x * hField ε f j x) := by
    have h1 : expect (fun x => (S x) ^ 2) =
        ∑ j : Fin n, expect (fun x => deriv j f x * (S x * hField ε f j x)) := by
      rw [← expect_sum]
      refine expect_congr fun x => ?_
      calc (S x) ^ 2 = S x * S x := sq (S x)
        _ = S x * ∑ j : Fin n, deriv j f x * hField ε f j x := by rw [hS_eq x]
        _ = ∑ j : Fin n, deriv j f x * (S x * hField ε f j x) := by
            rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    have h2 : ∀ j : Fin n,
        expect (fun x => deriv j f x * (S x * hField ε f j x)) =
          expect (fun x => f x * (S x * hField ε f j x)) -
          expect (fun x => f x * deriv j S x * hField ε f j x) := by
      intro j
      rw [expect_deriv_mul_eq_mul_deriv]
      have hprod : ∀ x, deriv j (fun y => S y * hField ε f j y) x =
          (S x - deriv j S x) * hField ε f j x := by
        intro x
        change (S x * hField ε f j x - S (flipCoord x j) * hField ε f j (flipCoord x j)) / 2 =
          (S x - (S x - S (flipCoord x j)) / 2) * hField ε f j x
        rw [hField_flipCoord hε1]
        ring
      rw [← expect_sub]
      refine expect_congr fun x => by rw [hprod x]; ring
    rw [h1]
    simp_rw [h2, sum_sub_distrib]
    congr 1
    rw [← expect_sum]
    refine expect_congr fun x => by rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
  -- Step 2: Term 1 via `|f| ≤ 1`, Cauchy–Schwarz, and `thm_B3a_discrete_skorokhod`
  have hT1 : expect (fun x => f x * S x * ∑ j : Fin n, hField ε f j x) ≤
      Real.sqrt (expect (fun x => (S x) ^ 2)) * Real.sqrt (svEnergy ε f) := by
    calc expect (fun x => f x * S x * ∑ j : Fin n, hField ε f j x)
        ≤ expect (fun x => S x * |∑ j : Fin n, hField ε f j x|) := by
          refine expect_mono fun x => ?_
          have h1 : f x * S x * ∑ j : Fin n, hField ε f j x ≤
              |f x * S x * ∑ j : Fin n, hField ε f j x| := le_abs_self _
          rw [abs_mul, abs_mul, abs_of_nonneg (hS_nonneg x)] at h1
          have h2 : |f x| * S x * |∑ j : Fin n, hField ε f j x| ≤
              1 * S x * |∑ j : Fin n, hField ε f j x| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf x) (hS_nonneg x)) (abs_nonneg _)
          linarith
      _ ≤ Real.sqrt (expect (fun x => (S x) ^ 2)) *
          Real.sqrt (expect (fun x => |∑ j : Fin n, hField ε f j x| ^ 2)) :=
          expect_mul_le_sqrt_mul_sqrt _ _
      _ = Real.sqrt (expect (fun x => (S x) ^ 2)) *
          Real.sqrt (expect (fun x => (∑ j : Fin n, hField ε f j x) ^ 2)) := by
          congr 2; exact expect_congr fun x => sq_abs _
      _ ≤ Real.sqrt (expect (fun x => (S x) ^ 2)) * Real.sqrt (svEnergy ε f) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (thm_B3a_discrete_skorokhod hε1 f))
            (Real.sqrt_nonneg _)
  -- Step 3: Term 2 via `abs_rpow_sub_le`, `abs_hessian_le_geom_mean`, and Cauchy–Schwarz
  have hT2 : -(∑ j : Fin n, expect (fun x => f x * deriv j S x * hField ε f j x)) ≤
      (2 * r / (1 - ε)) * Real.sqrt (expect (fun x => (S x) ^ 2)) * Real.sqrt (svEnergy ε f) := by
    -- Pointwise bound on `|deriv j (|D_ℓ f|^r) x| * |h_j x|`
    have hpt_term : ∀ (j ℓ : Fin n) (x : Cube n),
        |deriv j (fun y => |deriv ℓ f y| ^ r) x| * |hField ε f j x| ≤
          (r / (1 - ε)) * ((edgeMax f ℓ j x) ^ (r / 2) * (edgeMax f j ℓ x) ^ (r / 2)) *
            Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) := by
      intro j ℓ x
      have hmvt : |deriv j (fun y => |deriv ℓ f y| ^ r) x| ≤
          r * (edgeMax f ℓ j x) ^ (1 - ε) * |deriv j (deriv ℓ f) x| := by
        have h1 := abs_rpow_sub_le hr1 (deriv ℓ f x) (deriv ℓ f (flipCoord x j))
        have hrm1 : r - 1 = 1 - ε := by dsimp [r]; ring
        rw [hrm1] at h1
        have hL : |deriv j (fun y => |deriv ℓ f y| ^ r) x| =
            abs (|deriv ℓ f x| ^ r - |deriv ℓ f (flipCoord x j)| ^ r) / 2 := by
          change |(|deriv ℓ f x| ^ r - |deriv ℓ f (flipCoord x j)| ^ r) / 2| = _
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hR : |deriv j (deriv ℓ f) x| =
            |deriv ℓ f x - deriv ℓ f (flipCoord x j)| / 2 := by
          change |(deriv ℓ f x - deriv ℓ f (flipCoord x j)) / 2| = _
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hL, hR]; unfold edgeMax; linarith
      have hhj : |hField ε f j x| ≤ (edgeMax f j ℓ x) ^ (1 - ε) := by
        unfold hField; rw [abs_signedPow]
        exact Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) h1me.le
      have hhess := abs_hessian_le_geom_mean hε0 hε1 f j ℓ x
      have hm1 : |deriv j (fun y => |deriv ℓ f y| ^ r) x| * |hField ε f j x| ≤
          (r * (edgeMax f ℓ j x) ^ (1 - ε) * |deriv j (deriv ℓ f) x|) *
            (edgeMax f j ℓ x) ^ (1 - ε) :=
        mul_le_mul hmvt hhj (abs_nonneg _)
          (mul_nonneg (mul_nonneg hr0 (Real.rpow_nonneg (edgeMax_nonneg f ℓ j x) _)) (abs_nonneg _))
      have hm2 : (r * (edgeMax f ℓ j x) ^ (1 - ε) * |deriv j (deriv ℓ f) x|) *
            (edgeMax f j ℓ x) ^ (1 - ε) ≤
          (r * (edgeMax f ℓ j x) ^ (1 - ε) *
            ((1 - ε)⁻¹ * ((edgeMax f ℓ j x) ^ (ε / 2) * (edgeMax f j ℓ x) ^ (ε / 2)) *
              Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|))) *
            (edgeMax f j ℓ x) ^ (1 - ε) := by
        have hcoef_nn : 0 ≤ r * (edgeMax f ℓ j x) ^ (1 - ε) :=
          mul_nonneg hr0 (Real.rpow_nonneg (edgeMax_nonneg f ℓ j x) _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhess hcoef_nn)
          (Real.rpow_nonneg (edgeMax_nonneg f j ℓ x) _)
      have hcomb : ∀ a : ℝ, 0 ≤ a → a ^ (1 - ε) * a ^ (ε / 2) = a ^ (r / 2) := by
        intro a ha
        rcases eq_or_lt_of_le ha with rfl | hapos
        · simp [Real.zero_rpow h1me.ne', Real.zero_rpow (by linarith : ε / 2 ≠ 0),
            Real.zero_rpow (by dsimp [r]; linarith : r / 2 ≠ 0)]
        · rw [← Real.rpow_add hapos]; congr 1; dsimp [r]; ring
      have heq : (r * (edgeMax f ℓ j x) ^ (1 - ε) *
            ((1 - ε)⁻¹ * ((edgeMax f ℓ j x) ^ (ε / 2) * (edgeMax f j ℓ x) ^ (ε / 2)) *
              Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|))) *
            (edgeMax f j ℓ x) ^ (1 - ε) =
          (r / (1 - ε)) * ((edgeMax f ℓ j x) ^ (r / 2) * (edgeMax f j ℓ x) ^ (r / 2)) *
            Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) := by
        calc _ = (r / (1 - ε)) *
            (((edgeMax f ℓ j x) ^ (1 - ε) * (edgeMax f ℓ j x) ^ (ε / 2)) *
              ((edgeMax f j ℓ x) ^ (1 - ε) * (edgeMax f j ℓ x) ^ (ε / 2))) *
            Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) := by
              rw [div_eq_mul_inv]; ring
          _ = _ := by rw [hcomb _ (edgeMax_nonneg f ℓ j x), hcomb _ (edgeMax_nonneg f j ℓ x)]
      linarith
    -- Expand `deriv j S` dropping the vanishing `ℓ = j` term:
    have hderivS : ∀ (j : Fin n) (x : Cube n),
        deriv j S x = ∑ ℓ ∈ univ.erase j, deriv j (fun y => |deriv ℓ f y| ^ r) x := by
      intro j x
      have hlin : deriv j S x = ∑ ℓ : Fin n, deriv j (fun y => |deriv ℓ f y| ^ r) x := by
        change ((∑ ℓ : Fin n, |deriv ℓ f x| ^ r) -
          ∑ ℓ : Fin n, |deriv ℓ f (flipCoord x j)| ^ r) / 2 =
          ∑ ℓ : Fin n, (|deriv ℓ f x| ^ r - |deriv ℓ f (flipCoord x j)| ^ r) / 2
        rw [← sum_sub_distrib, sum_div]
      rw [hlin, ← add_sum_erase univ (fun ℓ => deriv j (fun y => |deriv ℓ f y| ^ r) x) (mem_univ j)]
      have hdiag : deriv j (fun y => |deriv j f y| ^ r) x = 0 :=
        deriv_eq_zero_of_even j (fun y => by rw [deriv_flipCoord, abs_neg]) x
      rw [hdiag, zero_add]
    have hbound1 : -(∑ j : Fin n, expect (fun x => f x * deriv j S x * hField ε f j x)) ≤
        (r / (1 - ε)) * ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
          expect (fun x => ((edgeMax f ℓ j x) ^ (r / 2) * (edgeMax f j ℓ x) ^ (r / 2)) *
            Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|)) := by
      have hstep : -(∑ j : Fin n, expect (fun x => f x * deriv j S x * hField ε f j x)) ≤
          ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
            expect (fun x => |deriv j (fun y => |deriv ℓ f y| ^ r) x| * |hField ε f j x|) := by
        rw [← sum_neg_distrib]
        refine sum_le_sum fun j _ => ?_
        rw [← expect_neg, ← expect_sum]
        refine expect_mono fun x => ?_
        rw [hderivS j x, mul_sum, sum_mul, ← sum_neg_distrib]
        refine sum_le_sum fun ℓ _ => ?_
        have h1 := neg_le_abs (f x * deriv j (fun y => |deriv ℓ f y| ^ r) x * hField ε f j x)
        rw [abs_mul, abs_mul] at h1
        have h2 : |f x| * |deriv j (fun y => |deriv ℓ f y| ^ r) x| * |hField ε f j x| ≤
            1 * |deriv j (fun y => |deriv ℓ f y| ^ r) x| * |hField ε f j x| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)) (abs_nonneg _)
        linarith
      calc -(∑ j : Fin n, expect (fun x => f x * deriv j S x * hField ε f j x))
          ≤ ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
              expect (fun x => |deriv j (fun y => |deriv ℓ f y| ^ r) x| * |hField ε f j x|) := hstep
        _ ≤ ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
              expect (fun x => (r / (1 - ε)) *
                (((edgeMax f ℓ j x) ^ (r / 2) * (edgeMax f j ℓ x) ^ (r / 2)) *
                  Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|))) := by
            refine sum_le_sum fun j _ => sum_le_sum fun ℓ _ => expect_mono fun x => ?_
            linarith [hpt_term j ℓ x]
        _ = (r / (1 - ε)) * ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
              expect (fun x => ((edgeMax f ℓ j x) ^ (r / 2) * (edgeMax f j ℓ x) ^ (r / 2)) *
                Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|)) := by
            simp_rw [expect_const_mul, ← mul_sum]
    -- Apply Cauchy–Schwarz over `(j, ℓ)` and `x`:
    have hcs_sum : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
        expect (fun x => ((edgeMax f ℓ j x) ^ (r / 2) * (edgeMax f j ℓ x) ^ (r / 2)) *
          Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|)) ≤
        Real.sqrt (∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
          expect (fun x => (edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r)) *
        Real.sqrt (∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
          expect (fun x => |deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|)) := by
      let pairs := (univ : Finset (Fin n)).sigma (fun j => univ.erase j)
      have h1 : ∀ j ℓ : Fin n,
          expect (fun x => ((edgeMax f ℓ j x) ^ (r / 2) * (edgeMax f j ℓ x) ^ (r / 2)) *
            Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|)) ≤
          Real.sqrt (expect (fun x => (edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r)) *
          Real.sqrt (expect (fun x => |deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|)) := by
        intro j ℓ
        have hcs := expect_mul_le_sqrt_mul_sqrt
          (fun x => (edgeMax f ℓ j x) ^ (r / 2) * (edgeMax f j ℓ x) ^ (r / 2))
          (fun x => Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|))
        have hsqA : ∀ x, ((edgeMax f ℓ j x) ^ (r / 2) * (edgeMax f j ℓ x) ^ (r / 2)) ^ 2 =
            (edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r := fun x => by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (edgeMax_nonneg f ℓ j x),
            ← Real.rpow_natCast, ← Real.rpow_mul (edgeMax_nonneg f j ℓ x)]
          ring_nf
        have hsqB : ∀ x, (Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|)) ^ 2 =
            |deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x| := fun x =>
          Real.sq_sqrt (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        rw [GrossLSICut.expect_congr hsqA, GrossLSICut.expect_congr hsqB] at hcs
        exact hcs
      calc ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
            expect (fun x => ((edgeMax f ℓ j x) ^ (r / 2) * (edgeMax f j ℓ x) ^ (r / 2)) *
              Real.sqrt (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|))
          ≤ ∑ p ∈ pairs,
              Real.sqrt (expect (fun x => (edgeMax f p.2 p.1 x) ^ r * (edgeMax f p.1 p.2 x) ^ r)) *
              Real.sqrt (expect (fun x => |deriv p.1 (hField ε f p.2) x| * |deriv p.2 (hField ε f p.1) x|)) := by
            rw [sum_sigma]
            exact sum_le_sum fun j _ => sum_le_sum fun ℓ _ => h1 j ℓ
        _ ≤ Real.sqrt (∑ p ∈ pairs,
              (Real.sqrt (expect (fun x => (edgeMax f p.2 p.1 x) ^ r * (edgeMax f p.1 p.2 x) ^ r))) ^ 2) *
            Real.sqrt (∑ p ∈ pairs,
              (Real.sqrt (expect (fun x => |deriv p.1 (hField ε f p.2) x| * |deriv p.2 (hField ε f p.1) x|))) ^ 2) :=
            sum_mul_le_sqrt_mul_sqrt pairs _ _
        _ = Real.sqrt (∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
              expect (fun x => (edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r)) *
            Real.sqrt (∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
              expect (fun x => |deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|)) := by
            congr 2
            · rw [sum_sigma]
              refine sum_congr rfl fun j _ => sum_congr rfl fun ℓ _ =>
                Real.sq_sqrt (expect_nonneg fun _ =>
                  mul_nonneg (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _)
                    (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _))
            · rw [sum_sigma]
              refine sum_congr rfl fun j _ => sum_congr rfl fun ℓ _ =>
                Real.sq_sqrt (expect_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hEoff_le : svEnergyOff ε f ≤ svEnergy ε f := by
      rw [svEnergy_eq_diag_add_off hε1]; linarith [derivEnergy_nonneg (2 - 2 * ε) f]
    have hsqrt_bound : Real.sqrt (∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
          expect (fun x => (edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r)) *
        Real.sqrt (∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
          expect (fun x => |deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|)) ≤
        2 * Real.sqrt (expect (fun x => (S x) ^ 2)) * Real.sqrt (svEnergy ε f) := by
      have hA := Real.sqrt_le_sqrt (sum_offdiag_expect_edgeMax_le (r := r) f)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hA
      have hB := Real.sqrt_le_sqrt ((sum_offdiag_expect_abs_deriv_hField_le ε f).trans hEoff_le)
      calc _ ≤ (2 * Real.sqrt (expect (fun x => (S x) ^ 2))) * Real.sqrt (svEnergy ε f) :=
            mul_le_mul hA hB (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        _ = 2 * Real.sqrt (expect (fun x => (S x) ^ 2)) * Real.sqrt (svEnergy ε f) := by ring
    have hcomb := hbound1.trans (mul_le_mul_of_nonneg_left (hcs_sum.trans hsqrt_bound) (by positivity))
    linarith [show (r / (1 - ε)) * (2 * Real.sqrt (expect (fun x => (S x) ^ 2)) * Real.sqrt (svEnergy ε f)) =
      (2 * r / (1 - ε)) * Real.sqrt (expect (fun x => (S x) ^ 2)) * Real.sqrt (svEnergy ε f) by ring]
  -- Step 4: Combine `T1` and `T2`, then cancel `√𝔼[S²]` and square:
  have hES2_nn : 0 ≤ expect (fun x => (S x) ^ 2) := expect_nonneg fun _ => sq_nonneg _
  have hmain : expect (fun x => (S x) ^ 2) ≤
      (1 + 2 * r / (1 - ε)) * Real.sqrt (expect (fun x => (S x) ^ 2)) * Real.sqrt (svEnergy ε f) := by
    linarith
  rcases eq_or_lt_of_le hES2_nn with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (sq_nonneg _) (svEnergy_nonneg ε f)
  · have hrt_pos : 0 < Real.sqrt (expect (fun x => (S x) ^ 2)) := Real.sqrt_pos.mpr hpos
    have hrt_le : Real.sqrt (expect (fun x => (S x) ^ 2)) ≤
        (1 + 2 * r / (1 - ε)) * Real.sqrt (svEnergy ε f) := by
      nlinarith [Real.mul_self_sqrt hES2_nn]
    have hsq := pow_le_pow_left₀ hrt_pos.le hrt_le 2
    rw [Real.sq_sqrt hES2_nn, mul_pow, Real.sq_sqrt (svEnergy_nonneg ε f)] at hsq
    exact hsq

/-- Explicit dimension-free constant in **the corresponding analytic bound(c)**:
    `A(ε) = (1 - ε)^{-(2 - ε)} * (2 + 4(2 - ε)/(1 - ε))^ε = 1 + (2 + log 10) ε + O(ε²)`. -/
noncomputable def b3Const (ε : ℝ) : ℝ :=
  (1 - ε) ^ (-(2 - ε)) * (2 + 4 * (2 - ε) / (1 - ε)) ^ ε

lemma b3Const_pos {ε : ℝ} (hε1 : ε < 1) : 0 < b3Const ε := by
  unfold b3Const
  have h1me : 0 < 1 - ε := by linarith
  have h2me : 0 < 2 - ε := by linarith
  have h2 : 0 < 2 + 4 * (2 - ε) / (1 - ε) := by positivity
  exact mul_pos (Real.rpow_pos_of_pos h1me _) (Real.rpow_pos_of_pos h2 _)

/-- **the corresponding analytic bound(c) (Off-Diagonal Dimension-Free Hessian `L^r` Bound — Sharp `E_off` Form):**
    For every `f : Q_n → [-1, 1]` and `ε ∈ (0, 1)`, letting `r = 2 - ε`:
    `∑_{j ≠ ℓ} ‖D_j D_ℓ f‖_r^r ≤ A(ε) * E(f)^{ε/2} * E_off(f)^{1 - ε/2}`. -/
theorem thm_B3c_hessian_Lr_offdiag {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    let r := 2 - ε
    ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, lpPow r (deriv j (deriv ℓ f)) ≤
      b3Const ε * (svEnergy ε f) ^ (ε / 2) * (svEnergyOff ε f) ^ (1 - ε / 2) := by
  intro r
  have h1me : 0 < 1 - ε := by linarith
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hθ0 : 0 < ε / 2 := by linarith
  have hθ1 : ε / 2 < 1 := by linarith
  have h1mθ : 1 - ε / 2 = r / 2 := by dsimp [r]; ring
  -- Pointwise bound raised to `r`:
  have hpt : ∀ (j ℓ : Fin n) (x : Cube n),
      |deriv j (deriv ℓ f) x| ^ r ≤
        (1 - ε) ^ (-r) *
          (((edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r) ^ (ε / 2) *
            (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) ^ (1 - ε / 2)) := by
    intro j ℓ x
    have h1 := abs_hessian_le_geom_mean hε0 hε1 f j ℓ x
    have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 hr0.le
    have hnnA : 0 ≤ (edgeMax f ℓ j x) ^ (ε / 2) * (edgeMax f j ℓ x) ^ (ε / 2) :=
      mul_nonneg (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _)
        (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _)
    rw [Real.mul_rpow (mul_nonneg (inv_nonneg.mpr h1me.le) hnnA) (Real.sqrt_nonneg _),
      Real.mul_rpow (inv_nonneg.mpr h1me.le) hnnA,
      Real.inv_rpow h1me.le, ← Real.rpow_neg h1me.le,
      Real.mul_rpow (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _)
        (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _),
      ← Real.rpow_mul (edgeMax_nonneg f ℓ j x), ← Real.rpow_mul (edgeMax_nonneg f j ℓ x),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _))] at h2
    have hA_eq : (edgeMax f ℓ j x) ^ (ε / 2 * r) * (edgeMax f j ℓ x) ^ (ε / 2 * r) =
        ((edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r) ^ (ε / 2) := by
      rw [Real.mul_rpow (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _)
          (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _),
        ← Real.rpow_mul (edgeMax_nonneg f ℓ j x), ← Real.rpow_mul (edgeMax_nonneg f j ℓ x)]
      congr 2 <;> ring
    have hB_eq : (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) ^ (1 / 2 * r) =
        (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) ^ (1 - ε / 2) := by
      congr 1; dsimp [r]; ring
    rw [hA_eq, hB_eq, mul_assoc] at h2
    exact h2
  -- Hölder `(2/ε, 2/r)` over `(j, ℓ, x)` via `finset_holder_rpow`:
  let idx := ((univ : Finset (Fin n)).sigma (fun j => univ.erase j)) ×ˢ (univ : Finset (Cube n))
  have hholder := finset_holder_rpow idx
    (a := fun p => (edgeMax f p.1.2 p.1.1 p.2) ^ r * (edgeMax f p.1.1 p.1.2 p.2) ^ r)
    (b := fun p => |deriv p.1.1 (hField ε f p.1.2) p.2| * |deriv p.1.2 (hField ε f p.1.1) p.2|)
    (fun p _ => mul_nonneg (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _)
      (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _))
    (fun p _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    hθ0 hθ1
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsum_idx : ∀ F : Fin n → Fin n → Cube n → ℝ,
      (∑ p ∈ idx, F p.1.1 p.1.2 p.2) / (2 : ℝ) ^ n =
        ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, expect (fun x => F j ℓ x) := by
    intro F
    dsimp [idx]
    rw [sum_product, sum_sigma]
    unfold GrossLSICut.expect
    simp_rw [sum_div]
  have hdiv_holder : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
      expect (fun x => ((edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r) ^ (ε / 2) *
        (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) ^ (1 - ε / 2)) ≤
      (∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
        expect (fun x => (edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r)) ^ (ε / 2) *
      (∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
        expect (fun x => |deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|)) ^ (1 - ε / 2) := by
    rw [← hsum_idx, ← hsum_idx, ← hsum_idx]
    rw [Real.div_rpow (sum_nonneg fun p _ => mul_nonneg (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _)
          (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _)) h2n.le,
      Real.div_rpow (sum_nonneg fun p _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) h2n.le,
      div_mul_div_comm, ← Real.rpow_add h2n]
    have hexp1 : ε / 2 + (1 - ε / 2) = 1 := by ring
    rw [hexp1, Real.rpow_one]
    exact div_le_div_of_nonneg_right hholder h2n.le
  -- Bound the two factors using `thm_B3b_grad_r_L2` and `sum_offdiag_expect_abs_deriv_hField_le`:
  have hfacA : (∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
      expect (fun x => (edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r)) ^ (ε / 2) ≤
      (2 + 4 * r / (1 - ε)) ^ ε * (svEnergy ε f) ^ (ε / 2) := by
    have h4S := (sum_offdiag_expect_edgeMax_le (r := r) f).trans
      (mul_le_mul_of_nonneg_left (thm_B3b_grad_r_L2 hε0 hε1 hf) (by norm_num))
    have h4eq : 4 * ((1 + 2 * r / (1 - ε)) ^ 2 * svEnergy ε f) =
        (2 + 4 * r / (1 - ε)) ^ 2 * svEnergy ε f := by ring
    rw [h4eq] at h4S
    have hpow := Real.rpow_le_rpow
      (sum_nonneg fun j _ => sum_nonneg fun ℓ _ => expect_nonneg fun _ =>
        mul_nonneg (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _)
          (Real.rpow_nonneg (edgeMax_nonneg _ _ _ _) _))
      h4S hθ0.le
    have h24_nn : (0 : ℝ) ≤ 2 + 4 * r / (1 - ε) := by dsimp [r]; positivity
    rw [Real.mul_rpow (sq_nonneg _) (svEnergy_nonneg ε f),
      ← Real.rpow_natCast, ← Real.rpow_mul h24_nn] at hpow
    simpa [show (2 : ℝ) * (ε / 2) = ε by ring] using hpow
  have hfacB : (∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
      expect (fun x => |deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|)) ^ (1 - ε / 2) ≤
      (svEnergyOff ε f) ^ (1 - ε / 2) :=
    Real.rpow_le_rpow (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      expect_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (sum_offdiag_expect_abs_deriv_hField_le ε f) (by linarith)
  calc ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, lpPow r (deriv j (deriv ℓ f))
      ≤ ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
          (1 - ε) ^ (-r) * expect (fun x =>
            ((edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r) ^ (ε / 2) *
              (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) ^ (1 - ε / 2)) := by
        refine sum_le_sum fun j _ => sum_le_sum fun ℓ _ => ?_
        unfold lpPow; rw [← expect_const_mul]; exact expect_mono (hpt j ℓ)
    _ = (1 - ε) ^ (-r) * ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
          expect (fun x => ((edgeMax f ℓ j x) ^ r * (edgeMax f j ℓ x) ^ r) ^ (ε / 2) *
            (|deriv j (hField ε f ℓ) x| * |deriv ℓ (hField ε f j) x|) ^ (1 - ε / 2)) := by
        simp_rw [← mul_sum]
    _ ≤ (1 - ε) ^ (-r) * (((2 + 4 * r / (1 - ε)) ^ ε * (svEnergy ε f) ^ (ε / 2)) *
          (svEnergyOff ε f) ^ (1 - ε / 2)) := by
        refine mul_le_mul_of_nonneg_left (hdiv_holder.trans ?_) (Real.rpow_nonneg h1me.le _)
        exact mul_le_mul hfacA hfacB
          (Real.rpow_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
            expect_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (svEnergy_nonneg ε f) _))
    _ = b3Const ε * (svEnergy ε f) ^ (ε / 2) * (svEnergyOff ε f) ^ (1 - ε / 2) := by
        unfold b3Const; dsimp [r]; ring

/-- **the corresponding analytic bound(c) (Full Hessian `L^r` Bound):**
    `∑_{j, ℓ} ‖D_j D_ℓ f‖_r^r ≤ A(ε) E(f)` for every `f : Q_n → [-1, 1]` and `ε ∈ (0, 1/2]`. -/
theorem thm_B3c_hessian_Lr {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    let r := 2 - ε
    ∑ j : Fin n, ∑ ℓ : Fin n, lpPow r (deriv j (deriv ℓ f)) ≤ b3Const ε * svEnergy ε f := by
  intro r
  have hεlt1 : ε < 1 := by linarith
  have h1me : 0 < 1 - ε := by linarith
  have hdiag : ∑ j : Fin n, lpPow r (deriv j (deriv j f)) ≤ derivEnergy (2 - 2 * ε) f := by
    unfold derivEnergy lpPow
    refine sum_le_sum fun j _ => expect_mono fun x => ?_
    rw [deriv_idem]
    have hle1 : |deriv j f x| ≤ 1 := by
      change |(f x - f (flipCoord x j)) / 2| ≤ 1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub (f x) (f (flipCoord x j)), hf x, hf (flipCoord x j)]
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hle1 (by linarith) (by dsimp [r]; linarith)
  have hoff := thm_B3c_hessian_Lr_offdiag hε0 hεlt1 hf
  have hyoung : (svEnergy ε f) ^ (ε / 2) * (svEnergyOff ε f) ^ (1 - ε / 2) ≤
      (ε / 2) * derivEnergy (2 - 2 * ε) f + svEnergyOff ε f := by
    have h1 := young_rpow (svEnergy_nonneg ε f) (svEnergyOff_nonneg ε f)
      (by linarith : 0 < ε / 2) (by linarith : ε / 2 < 1)
    have h2 : (ε / 2) * svEnergy ε f + (1 - ε / 2) * svEnergyOff ε f =
        (ε / 2) * derivEnergy (2 - 2 * ε) f + svEnergyOff ε f := by
      rw [svEnergy_eq_diag_add_off hεlt1]; ring
    linarith
  have hA_ge : 1 + (ε / 2) * b3Const ε ≤ b3Const ε := by
    -- Suffices `(1 - ε/2) * b3Const ε ≥ 1`:
    have hpow1 : 1 ≤ (2 + 4 * (2 - ε) / (1 - ε)) ^ ε :=
      Real.one_le_rpow (by linarith [div_nonneg (show 0 ≤ 4 * (2 - ε) by linarith) h1me.le]) hε0.le
    have hpow2 : (1 - ε) ^ (2 - ε) ≤ 1 - ε := by
      calc (1 - ε) ^ (2 - ε) ≤ (1 - ε) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge h1me (by linarith) (by linarith)
        _ = 1 - ε := Real.rpow_one _
    have hinv : 1 / (1 - ε) ≤ (1 - ε) ^ (-(2 - ε)) := by
      rw [Real.rpow_neg h1me.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1me _) hpow2
    have hA_lb : 1 / (1 - ε) ≤ b3Const ε := by
      unfold b3Const
      calc 1 / (1 - ε) = (1 / (1 - ε)) * 1 := (mul_one _).symm
        _ ≤ (1 - ε) ^ (-(2 - ε)) * (2 + 4 * (2 - ε) / (1 - ε)) ^ ε :=
            mul_le_mul hinv hpow1 (by norm_num) (Real.rpow_nonneg h1me.le _)
    have h1 : 1 ≤ (1 - ε / 2) * (1 / (1 - ε)) := by
      rw [mul_one_div, le_div_iff₀ h1me]; linarith
    have h2 : (1 - ε / 2) * (1 / (1 - ε)) ≤ (1 - ε / 2) * b3Const ε :=
      mul_le_mul_of_nonneg_left hA_lb (by linarith)
    linarith
  have hsplit : ∑ j : Fin n, ∑ ℓ : Fin n, lpPow r (deriv j (deriv ℓ f)) =
      ∑ j : Fin n, lpPow r (deriv j (deriv j f)) +
      ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, lpPow r (deriv j (deriv ℓ f)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ =>
      (add_sum_erase univ (fun ℓ => lpPow r (deriv j (deriv ℓ f))) (mem_univ j)).symm
  rw [hsplit, svEnergy_eq_diag_add_off hεlt1]
  have hApos := (b3Const_pos hεlt1).le
  have hoff2 : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, lpPow r (deriv j (deriv ℓ f)) ≤
      b3Const ε * ((ε / 2) * derivEnergy (2 - 2 * ε) f + svEnergyOff ε f) := by
    calc _ ≤ b3Const ε * ((svEnergy ε f) ^ (ε / 2) * (svEnergyOff ε f) ^ (1 - ε / 2)) := by
            linarith [hoff]
      _ ≤ b3Const ε * ((ε / 2) * derivEnergy (2 - 2 * ε) f + svEnergyOff ε f) :=
            mul_le_mul_of_nonneg_left hyoung hApos
  have hdiag_le : (1 + (ε / 2) * b3Const ε) * derivEnergy (2 - 2 * ε) f ≤
      b3Const ε * derivEnergy (2 - 2 * ε) f :=
    mul_le_mul_of_nonneg_right hA_ge (derivEnergy_nonneg (2 - 2 * ε) f)
  linarith

/-- **the corresponding analytic bound(5) (Unconditional Heavy-Spectrum / Laplacian `L²` Bound):**
    `‖L f‖₂² ≤ (1 - ε)^{-2} E(f)` for every `f : Q_n → [-1, 1]` and `ε ∈ (0, 1)`. -/
theorem thm_B3_heavy_spectrum {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    expect (fun x => (laplacian f x) ^ 2) ≤ (1 - ε) ^ (-2 : ℝ) * svEnergy ε f := by
  have h1me : 0 < 1 - ε := by linarith
  have hL2 : expect (fun x => (laplacian f x) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, influence j (deriv i f) := by
    rw [← parseval (laplacian f)]
    simp_rw [fourierCoeff_laplacian]
    have hinf : ∀ i j : Fin n,
        influence j (deriv i f) =
          ∑ S : Finset (Fin n), if j ∈ S ∧ i ∈ S then (fourierCoeff f S) ^ 2 else 0 := by
      intro i j
      rw [influence_eq_sum_fourierCoeff_sq, sum_filter]
      refine sum_congr rfl fun S _ => ?_
      rw [fourierCoeff_deriv]
      by_cases hj : j ∈ S <;> by_cases hi : i ∈ S <;> simp [hj, hi]
    simp_rw [hinf]
    rw [sum_comm]
    calc ∑ S : Finset (Fin n), ((S.card : ℝ) * fourierCoeff f S) ^ 2
        = ∑ S : Finset (Fin n), ∑ j : Fin n, ∑ i : Fin n,
            if j ∈ S ∧ i ∈ S then (fourierCoeff f S) ^ 2 else 0 := by
          refine sum_congr rfl fun S _ => ?_
          have h1 : ∀ j : Fin n,
              (∑ i : Fin n, if j ∈ S ∧ i ∈ S then (fourierCoeff f S) ^ 2 else 0) =
                if j ∈ S then (S.card : ℝ) * (fourierCoeff f S) ^ 2 else 0 := by
            intro j
            by_cases hj : j ∈ S
            · simp only [hj, true_and, if_true]
              rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
            · simp [hj]
          simp_rw [h1]
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
          ring
      _ = ∑ j : Fin n, ∑ i : Fin n, ∑ S : Finset (Fin n),
            if j ∈ S ∧ i ∈ S then (fourierCoeff f S) ^ 2 else 0 := by
          rw [sum_comm]; refine sum_congr rfl fun j _ => sum_comm
  rw [hL2]
  unfold svEnergy totalInfluence
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold influence
  rw [← expect_const_mul]
  refine expect_mono fun x => ?_
  have hle1 : edgeMax f i j x ≤ 1 := by
    unfold edgeMax
    have hD : ∀ y, |deriv i f y| ≤ 1 := fun y => by
      change |(f y - f (flipCoord y i)) / 2| ≤ 1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub (f y) (f (flipCoord y i)), hf y, hf (flipCoord y i)]
    exact max_le (hD x) (hD (flipCoord x j))
  have hpt := diff_le_signedPow_diff hε0 hε1 (deriv i f x) (deriv i f (flipCoord x j))
  have hpow : (edgeMax f i j x) ^ ε ≤ 1 := Real.rpow_le_one (edgeMax_nonneg f i j x) hle1 hε0.le
  have h1 : (1 - ε) * |deriv j (deriv i f) x| ≤ |deriv j (hField ε f i) x| := by
    have hL : |deriv j (deriv i f) x| = |deriv i f x - deriv i f (flipCoord x j)| / 2 := by
      change |(deriv i f x - deriv i f (flipCoord x j)) / 2| = _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hR : |deriv j (hField ε f i) x| =
        |signedPow (1 - ε) (deriv i f x) - signedPow (1 - ε) (deriv i f (flipCoord x j))| / 2 := by
      change |(signedPow (1 - ε) (deriv i f x) -
        signedPow (1 - ε) (deriv i f (flipCoord x j))) / 2| = _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hL, hR]
    have h2 : (edgeMax f i j x) ^ ε *
        |signedPow (1 - ε) (deriv i f x) - signedPow (1 - ε) (deriv i f (flipCoord x j))| ≤
        1 * |signedPow (1 - ε) (deriv i f x) - signedPow (1 - ε) (deriv i f (flipCoord x j))| :=
      mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    unfold edgeMax at h2
    linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg h1me.le (abs_nonneg _)) h1 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  have hinv : (1 - ε) ^ (-2 : ℝ) = ((1 - ε) ^ 2)⁻¹ := by
    rw [Real.rpow_neg h1me.le, Real.rpow_two]
  rw [hinv]
  have hm := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (sq_nonneg (1 - ε)))
  rwa [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos h1me).ne', one_mul] at hm

/-- **the corresponding analytic bound(d) (`k = 1, 2` Shells of Full `Q_n` `SV-HFD`):**
    `∑_{|S|=1} |f̂(S)|^{2 - 2ε} + 2 ∑_{|S|=2} |f̂(S)|^{2 - ε} ≤ (1 + A(ε)) E(f)`
    for every `f : Q_n → [-1, 1]` and `ε ∈ (0, 1/2]`. -/
theorem thm_B3d_k12_sv_hfd {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, |fourierCoeff f S| ^ (2 - 2 * ε)) +
      2 * (∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, |fourierCoeff f S| ^ (2 - ε)) ≤
      (1 + b3Const ε) * svEnergy ε f := by
  have hεlt1 : ε < 1 := by linarith
  have hp1 : 1 ≤ 2 - 2 * ε := by linarith
  have hr1 : 1 ≤ 2 - ε := by linarith
  -- Jensen helper: `|𝔼[g]|^q ≤ 𝔼[|g|^q]` for `q ≥ 1`.
  have hjensen : ∀ {q : ℝ}, 1 ≤ q → ∀ g : Cube n → ℝ, |expect g| ^ q ≤ lpPow q g := by
    intro q hq g
    have h1 : |expect g| ≤ expect (fun x => |g x|) := by
      unfold GrossLSICut.expect
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
    have h2 : (expect (fun x => |g x|)) ^ q ≤ expect (fun x => |g x| ^ q) := by
      rcases eq_or_lt_of_le hq with rfl | hqgt
      · simp [Real.rpow_one]
      · have hhold := finset_holder_rpow (univ : Finset (Cube n))
          (a := fun x => |g x| ^ q) (b := fun _ => (1 : ℝ))
          (fun x _ => Real.rpow_nonneg (abs_nonneg _) q) (fun _ _ => by norm_num)
          (by positivity : 0 < 1 / q) (by rw [div_lt_one (by linarith)]; exact hqgt)
        have hsum_a : ∑ x : Cube n, (|g x| ^ q) ^ (1 / q) * (1 : ℝ) ^ (1 - 1 / q) =
            ∑ x : Cube n, |g x| := by
          refine sum_congr rfl fun x _ => ?_
          rw [Real.one_rpow, mul_one, ← Real.rpow_mul (abs_nonneg _),
            mul_one_div_cancel (by linarith : q ≠ 0), Real.rpow_one]
        rw [hsum_a, sum_const, card_univ, card_cube, nsmul_eq_mul, mul_one] at hhold
        push_cast at hhold
        have hpow := Real.rpow_le_rpow (sum_nonneg fun x _ => abs_nonneg (g x)) hhold (by linarith : 0 ≤ q)
        rw [Real.mul_rpow (Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q) _)
            (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n),
          one_div_mul_cancel (by linarith : q ≠ 0), Real.rpow_one] at hpow
        have h2q : ((2 : ℝ) ^ n) ^ ((1 - 1 / q) * q) = ((2 : ℝ) ^ n) ^ q / (2 : ℝ) ^ n := by
          have hexp : (1 - 1 / q) * q = q - 1 := by field_simp [show q ≠ 0 by linarith]
          rw [hexp, Real.rpow_sub (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), Real.rpow_one]
        rw [h2q] at hpow
        unfold GrossLSICut.expect
        rw [Real.div_rpow (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)]
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) q) (by positivity)]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hmul := mul_le_mul_of_nonneg_right hpow hpos.le
        rw [mul_div_assoc', div_mul_cancel₀ _ hpos.ne'] at hmul
        linarith
    exact (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)).trans h2
  -- Shell `k = 1`:
  have hk1 : ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, |fourierCoeff f S| ^ (2 - 2 * ε) ≤
      derivEnergy (2 - 2 * ε) f := by
    rw [Finset.powersetCard_one, Finset.sum_map]
    unfold derivEnergy
    refine sum_le_sum fun j _ => ?_
    simp only [Function.Embedding.coeFn_mk]
    have hcoeff : fourierCoeff f {j} = expect (fun x => deriv j f x * walsh {j} x) := by
      have := fourierCoeff_deriv j f {j}
      simpa [GrossLSICut.fourierCoeff] using this.symm
    rw [hcoeff]
    have h := hjensen hp1 (fun x => deriv j f x * walsh {j} x)
    have habs : ∀ x, |deriv j f x * walsh {j} x| ^ (2 - 2 * ε) = |deriv j f x| ^ (2 - 2 * ε) := fun x => by
      rw [abs_mul, show |walsh {j} x| = 1 by unfold walsh; simp [abs_bitSign], mul_one]
    unfold lpPow at h ⊢
    rwa [GrossLSICut.expect_congr habs] at h
  -- Shell `k = 2`:
  have hk2 : 2 * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, |fourierCoeff f S| ^ (2 - ε) ≤
      ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, lpPow (2 - ε) (deriv j (deriv ℓ f)) := by
    have hdbl : 2 * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, |fourierCoeff f S| ^ (2 - ε) =
        ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, |fourierCoeff f ({j, ℓ} : Finset (Fin n))| ^ (2 - ε) := by
      have hcard2 : ∀ S ∈ (univ : Finset (Fin n)).powersetCard 2,
          (2 : ℝ) * |fourierCoeff f S| ^ (2 - ε) =
            ∑ j ∈ S, ∑ ℓ ∈ S.erase j, |fourierCoeff f ({j, ℓ} : Finset (Fin n))| ^ (2 - ε) := by
        intro S hS
        have hScard : S.card = 2 := (mem_powersetCard.mp hS).2
        have hpair : ∀ j ∈ S, ∀ ℓ ∈ S.erase j, ({j, ℓ} : Finset (Fin n)) = S := by
          intro j hj ℓ hℓ
          have hne : ℓ ≠ j := (mem_erase.mp hℓ).1
          have hℓS : ℓ ∈ S := (mem_erase.mp hℓ).2
          have hsub : ({j, ℓ} : Finset (Fin n)) ⊆ S := by
            intro a ha; simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl <;> assumption
          exact eq_of_subset_of_card_le hsub (by rw [card_pair hne.symm, hScard])
        calc (2 : ℝ) * |fourierCoeff f S| ^ (2 - ε)
            = ∑ j ∈ S, ∑ ℓ ∈ S.erase j, |fourierCoeff f S| ^ (2 - ε) := by
              have h1 : ∀ j ∈ S, ∑ _ℓ ∈ S.erase j, |fourierCoeff f S| ^ (2 - ε) =
                  |fourierCoeff f S| ^ (2 - ε) := fun j hj => by
                rw [sum_const, card_erase_of_mem hj, hScard]; simp
              rw [sum_congr rfl h1, sum_const, hScard, nsmul_eq_mul]; norm_cast
          _ = ∑ j ∈ S, ∑ ℓ ∈ S.erase j, |fourierCoeff f ({j, ℓ} : Finset (Fin n))| ^ (2 - ε) :=
              sum_congr rfl fun j hj => sum_congr rfl fun ℓ hℓ => by rw [hpair j hj ℓ hℓ]
      rw [mul_sum, sum_congr rfl hcard2]
      have hrewrite : ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
          ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
            (if j ∈ S ∧ ℓ ∈ S then |fourierCoeff f ({j, ℓ} : Finset (Fin n))| ^ (2 - ε) else 0) =
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
            ∑ j ∈ S, ∑ ℓ ∈ S.erase j, |fourierCoeff f ({j, ℓ} : Finset (Fin n))| ^ (2 - ε) := by
        refine sum_congr rfl fun S _ => ?_
        have hinner : ∀ j : Fin n,
            (∑ ℓ ∈ univ.erase j,
              if j ∈ S ∧ ℓ ∈ S then |fourierCoeff f ({j, ℓ} : Finset (Fin n))| ^ (2 - ε) else 0) =
              if j ∈ S then ∑ ℓ ∈ S.erase j, |fourierCoeff f ({j, ℓ} : Finset (Fin n))| ^ (2 - ε)
              else 0 := by
          intro j
          by_cases hj : j ∈ S
          · simp only [hj, true_and, if_true]
            rw [← sum_filter]; congr 1; ext ℓ; simp [and_comm]
          · simp [hj]
        simp_rw [hinner]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [← hrewrite, sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun ℓ hℓ => ?_
      have hne : ℓ ≠ j := (mem_erase.mp hℓ).1
      have hmem : ({j, ℓ} : Finset (Fin n)) ∈ (univ : Finset (Fin n)).powersetCard 2 :=
        mem_powersetCard.mpr ⟨subset_univ _, card_pair hne.symm⟩
      rw [sum_eq_single ({j, ℓ} : Finset (Fin n))]
      · simp
      · intro S hS hSne
        rw [if_neg]
        intro ⟨hjS, hℓS⟩
        apply hSne
        have hsub : ({j, ℓ} : Finset (Fin n)) ⊆ S := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        exact (eq_of_subset_of_card_le hsub (by rw [card_pair hne.symm, (mem_powersetCard.mp hS).2])).symm
      · intro hnot; exact absurd hmem hnot
    rw [hdbl]
    refine sum_le_sum fun j _ => sum_le_sum fun ℓ hℓ => ?_
    have hcoeff : fourierCoeff f ({j, ℓ} : Finset (Fin n)) =
        expect (fun x => deriv j (deriv ℓ f) x * walsh ({j, ℓ} : Finset (Fin n)) x) := by
      have h1 := fourierCoeff_deriv j (deriv ℓ f) ({j, ℓ} : Finset (Fin n))
      have h2 := fourierCoeff_deriv ℓ f ({j, ℓ} : Finset (Fin n))
      simp only [mem_insert, mem_singleton, true_or, or_true, if_true] at h1 h2
      rw [← h2, ← h1]; rfl
    rw [hcoeff]
    have h := hjensen hr1 (fun x => deriv j (deriv ℓ f) x * walsh ({j, ℓ} : Finset (Fin n)) x)
    have habs : ∀ x, |deriv j (deriv ℓ f) x * walsh ({j, ℓ} : Finset (Fin n)) x| ^ (2 - ε) =
        |deriv j (deriv ℓ f) x| ^ (2 - ε) := fun x => by
      rw [abs_mul, show |walsh ({j, ℓ} : Finset (Fin n)) x| = 1 by
        unfold walsh; rw [abs_prod]; exact prod_eq_one fun _ _ => abs_bitSign _, mul_one]
    unfold lpPow at h ⊢
    rwa [GrossLSICut.expect_congr habs] at h
  have hE1 : derivEnergy (2 - 2 * ε) f ≤ svEnergy ε f := by
    rw [svEnergy_eq_diag_add_off hεlt1]; linarith [svEnergyOff_nonneg ε f]
  have hE2 : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, lpPow (2 - ε) (deriv j (deriv ℓ f)) ≤
      b3Const ε * svEnergy ε f := by
    have hsub : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, lpPow (2 - ε) (deriv j (deriv ℓ f)) ≤
        ∑ j : Fin n, ∑ ℓ : Fin n, lpPow (2 - ε) (deriv j (deriv ℓ f)) :=
      sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        fun _ _ _ => lpPow_nonneg _ _
    exact hsub.trans (thm_B3c_hessian_Lr hε0 hε1 hf)
  linarith

/-! ## Part IV: the corresponding analytic bound-m — Exact All-`m` Hypergraph Shearer Inequality (`1 ≤ m ≤ k`) -/

/-- Uniform `|t|`-term Hölder inequality for finite products (by induction on `t`). -/
lemma finset_holder_prod {ι κ : Type*} [DecidableEq κ] (s : Finset ι) {t : Finset κ}
    (ht : t.Nonempty) (a : κ → ι → ℝ) (ha : ∀ j ∈ t, ∀ x ∈ s, 0 ≤ a j x) :
    ∑ x ∈ s, ∏ j ∈ t, (a j x) ^ (1 / (t.card : ℝ)) ≤
      ∏ j ∈ t, (∑ x ∈ s, a j x) ^ (1 / (t.card : ℝ)) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton j₀ =>
    simp [Real.rpow_one]
  | cons j₀ t hj₀ ht ih =>
    set m : ℕ := t.card
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr ht.card_pos
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hcard : ((cons j₀ t hj₀).card : ℝ) = (m : ℝ) + 1 := by
      rw [card_cons]; push_cast; rfl
    rw [hcard]
    have hθ0 : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hθ1 : 1 / ((m : ℝ) + 1) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have h1mθ : 1 - 1 / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) := by
      field_simp [show (m : ℝ) + 1 ≠ 0 by linarith]; ring
    have ha_t : ∀ j ∈ t, ∀ x ∈ s, 0 ≤ a j x := fun j hj => ha j (mem_cons_of_mem hj)
    have ha_j0 : ∀ x ∈ s, 0 ≤ a j₀ x := ha j₀ (mem_cons_self j₀ t)
    have hrew : ∀ x ∈ s,
        ∏ j ∈ cons j₀ t hj₀, (a j x) ^ (1 / ((m : ℝ) + 1)) =
          (a j₀ x) ^ (1 / ((m : ℝ) + 1)) *
            (∏ j ∈ t, (a j x) ^ (1 / (m : ℝ))) ^ (1 - 1 / ((m : ℝ) + 1)) := by
      intro x hx
      rw [prod_cons, h1mθ, ← Real.finsetProd_rpow t _ fun j hj =>
        Real.rpow_nonneg (ha_t j hj x hx) _]
      congr 1
      refine prod_congr rfl fun j hj => ?_
      rw [← Real.rpow_mul (ha_t j hj x hx)]
      congr 1; field_simp [hm_pos.ne', show (m : ℝ) + 1 ≠ 0 by linarith]
    rw [sum_congr rfl hrew]
    have h2 := finset_holder_rpow s
      (a := fun x => a j₀ x)
      (b := fun x => ∏ j ∈ t, (a j x) ^ (1 / (m : ℝ)))
      ha_j0 (fun x hx => prod_nonneg fun j hj => Real.rpow_nonneg (ha_t j hj x hx) _)
      hθ0 hθ1
    have hih := ih ha_t
    have hpow_ih := Real.rpow_le_rpow
      (sum_nonneg fun x hx => prod_nonneg fun j hj => Real.rpow_nonneg (ha_t j hj x hx) _)
      hih (by linarith : 0 ≤ 1 - 1 / ((m : ℝ) + 1))
    rw [h1mθ, ← Real.finsetProd_rpow t _ fun j hj =>
      Real.rpow_nonneg (sum_nonneg fun x hx => ha_t j hj x hx) _] at hpow_ih
    have hsimp_rhs : ∏ j ∈ t, ((∑ x ∈ s, a j x) ^ (1 / (m : ℝ))) ^ ((m : ℝ) / ((m : ℝ) + 1)) =
        ∏ j ∈ t, (∑ x ∈ s, a j x) ^ (1 / ((m : ℝ) + 1)) := by
      refine prod_congr rfl fun j hj => ?_
      rw [← Real.rpow_mul (sum_nonneg fun x hx => ha_t j hj x hx)]
      congr 1; field_simp [hm_pos.ne', show (m : ℝ) + 1 ≠ 0 by linarith]
    rw [hsimp_rhs] at hpow_ih
    rw [h1mθ] at h2 ⊢
    calc _ ≤ (∑ x ∈ s, a j₀ x) ^ (1 / ((m : ℝ) + 1)) *
            (∑ x ∈ s, ∏ j ∈ t, (a j x) ^ (1 / (m : ℝ))) ^ ((m : ℝ) / ((m : ℝ) + 1)) := h2
      _ ≤ (∑ x ∈ s, a j₀ x) ^ (1 / ((m : ℝ) + 1)) *
            ∏ j ∈ t, (∑ x ∈ s, a j x) ^ (1 / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hpow_ih (Real.rpow_nonneg (sum_nonneg ha_j0) _)
      _ = ∏ j ∈ cons j₀ t hj₀, (∑ x ∈ s, a j x) ^ (1 / ((m : ℝ) + 1)) :=
          (prod_cons (f := fun j => (∑ x ∈ s, a j x) ^ (1 / ((m : ℝ) + 1))) hj₀).symm

/-- Double-counting identity on `powersetCard`:
    `(k + 1) ∑_{|S|=k+1} F(S) = ∑_{|T|=k} ∑_{x ∉ T} F(insert x T)`. -/
lemma sum_powersetCard_succ_eq {n k : ℕ} (F : Finset (Fin n) → ℝ) :
    ((k + 1 : ℕ) : ℝ) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k + 1), F S =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ x ∈ (univ : Finset (Fin n)) \ T, F (insert x T) := by
  have hL : ((k + 1 : ℕ) : ℝ) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k + 1), F S =
      ∑ p ∈ ((univ : Finset (Fin n)).powersetCard (k + 1)).sigma (fun S => S), F p.1 := by
    rw [sum_sigma, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    dsimp only
    rw [sum_const, (mem_powersetCard.mp hS).2, nsmul_eq_mul]
  have hR : ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ x ∈ (univ : Finset (Fin n)) \ T, F (insert x T) =
      ∑ p ∈ ((univ : Finset (Fin n)).powersetCard k).sigma (fun T => univ \ T),
        F (insert p.2 p.1) := by
    rw [sum_sigma]
  rw [hL, hR]
  refine Finset.sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun q => ⟨insert q.2 q.1, q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_sdiff, mem_univ,
      mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true] at hp ⊢
    rw [card_erase_of_mem hp.2, hp.1]; simp
  · intro q hq
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_sdiff, mem_univ,
      mem_insert, true_or, and_true] at hq ⊢
    rw [card_insert_of_notMem hq.2, hq.1]
  · intro p hp
    simp only [mem_sigma] at hp
    ext : 1
    · exact insert_erase hp.2
    · rfl
  · intro q hq
    simp only [mem_sigma, mem_sdiff, mem_univ, true_and] at hq
    ext : 1
    · exact erase_insert hq.2
    · rfl
  · intro p hp
    simp only [mem_sigma] at hp
    rw [insert_erase hp.2]

/-- Log-free **Hypergraph Friedgut–Loomis–Whitney / Shearer Inequality** (`1 ≤ m ≤ k`):
    For every `n`, every `1 ≤ m ≤ k`, and every nonnegative `Y : Finset (Fin n) → ℝ`:
    `k! ∑_{|S|=k} ∏_{R ⊆ S, |R|=m} Y(R)^{1 / C(k-1, m-1)} ≤ (m! ∑_{|R|=m} Y(R))^{k / m}`. -/
theorem friedgut_loomis_whitney_hypergraph {n : ℕ} :
    ∀ (k m : ℕ), 1 ≤ m → m ≤ k →
    ∀ (Y : Finset (Fin n) → ℝ), (∀ R, 0 ≤ Y R) →
      (k.factorial : ℝ) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
          ∏ R ∈ S.powersetCard m, (Y R) ^ (1 / ((Nat.choose (k - 1) (m - 1) : ℕ) : ℝ)) ≤
        ((m.factorial : ℝ) *
          ∑ R ∈ (univ : Finset (Fin n)).powersetCard m, Y R) ^ ((k : ℝ) / (m : ℝ))
  | 0, _, hm, hmk, _, _ => by omega
  | k + 1, m, hm, hmk, Y, hY => by
    -- Base case `k + 1 = m`: exact equality!
    rcases eq_or_lt_of_le hmk with heq | hlt
    · have hch : Nat.choose k (m - 1) = 1 := by
        have : m - 1 = k := by omega
        rw [this, Nat.choose_self]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv1 : ((k + 1 : ℕ) : ℝ) / (m : ℝ) = 1 := by
        rw [← heq, div_self hm_pos.ne']
      rw [Nat.add_sub_cancel, hch, Nat.cast_one, div_one, hdiv1, Real.rpow_one, ← heq]
      refine le_of_eq (congrArg _ (sum_congr rfl fun S hS => ?_))
      have hScard : S.card = m := (mem_powersetCard.mp hS).2
      have hps : S.powersetCard m = {S} := by rw [← hScard, Finset.powersetCard_self]
      rw [hps, prod_singleton, Real.rpow_one]
    · -- Inductive step `m ≤ k`:
      have hmk' : m ≤ k := Nat.lt_succ_iff.mp hlt
      have hk_pos : 1 ≤ k := le_trans hm hmk'
      -- Define contraction `(𝒟 Y)(Q) = ∑_{x ∉ Q} Y(insert x Q)`:
      let DY : Finset (Fin n) → ℝ := fun Q => ∑ x ∈ (univ : Finset (Fin n)) \ Q, Y (insert x Q)
      have hDY_nn : ∀ Q, 0 ≤ DY Q := fun Q => sum_nonneg fun _ _ => hY _
      have hDY_sum : ∑ Q ∈ (univ : Finset (Fin n)).powersetCard (m - 1), DY Q =
          (m : ℝ) * ∑ R ∈ (univ : Finset (Fin n)).powersetCard m, Y R := by
        have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
        have h := sum_powersetCard_succ_eq (n := n) (k := m - 1) Y
        rw [hm_eq] at h
        exact h.symm
      -- Rewrite `(k+1)! ∑_{|S|=k+1}` via `sum_powersetCard_succ_eq`:
      have hfact : ((k + 1).factorial : ℝ) = (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hLHS_eq : ((k + 1).factorial : ℝ) *
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k + 1),
            ∏ R ∈ S.powersetCard m, (Y R) ^ (1 / ((Nat.choose k (m - 1) : ℕ) : ℝ)) =
          (k.factorial : ℝ) * ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
            (∏ R ∈ T.powersetCard m, (Y R) ^ (1 / ((Nat.choose k (m - 1) : ℕ) : ℝ))) *
            (∑ x ∈ (univ : Finset (Fin n)) \ T,
              ∏ Q ∈ T.powersetCard (m - 1),
                (Y (insert x Q)) ^ (1 / ((Nat.choose k (m - 1) : ℕ) : ℝ))) := by
        rw [hfact, mul_assoc, sum_powersetCard_succ_eq]
        congr 1
        refine sum_congr rfl fun T _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x hx => ?_
        have hxT : x ∉ T := (mem_sdiff.mp hx).2
        have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
        have hpc : (insert x T).powersetCard m =
            T.powersetCard m ∪ (T.powersetCard (m - 1)).image (insert x) := by
          conv_lhs => rw [← hm_eq]
          rw [Finset.powersetCard_succ_insert hxT, Nat.succ_eq_add_one, hm_eq]
        have hdisj : Disjoint (T.powersetCard m) ((T.powersetCard (m - 1)).image (insert x)) := by
          rw [Finset.disjoint_left]
          intro R hR1 hR2
          rcases mem_image.mp hR2 with ⟨Q, _, rfl⟩
          exact hxT ((mem_powersetCard.mp hR1).1 (mem_insert_self x Q))
        rw [hpc, prod_union hdisj, prod_image]
        intro Q₁ hQ₁ Q₂ hQ₂ heq
        have hx1 : x ∉ Q₁ := fun h => hxT ((mem_powersetCard.mp hQ₁).1 h)
        have hx2 : x ∉ Q₂ := fun h => hxT ((mem_powersetCard.mp hQ₂).1 h)
        have := congrArg (fun s => s.erase x) heq
        rwa [erase_insert hx1, erase_insert hx2] at this
      -- Bound the inner `x`-sum by `∏_{Q ⊂ T, |Q|=m-1} (DY Q)^{1/C(k, m-1)}` via `finset_holder_prod`:
      have hinner : ∀ T ∈ (univ : Finset (Fin n)).powersetCard k,
          ∑ x ∈ (univ : Finset (Fin n)) \ T,
            ∏ Q ∈ T.powersetCard (m - 1),
              (Y (insert x Q)) ^ (1 / ((Nat.choose k (m - 1) : ℕ) : ℝ)) ≤
            ∏ Q ∈ T.powersetCard (m - 1), (DY Q) ^ (1 / ((Nat.choose k (m - 1) : ℕ) : ℝ)) := by
        intro T hT
        have hTcard : T.card = k := (mem_powersetCard.mp hT).2
        have hcardQ : (T.powersetCard (m - 1)).card = Nat.choose k (m - 1) := by
          rw [card_powersetCard, hTcard]
        have hne : (T.powersetCard (m - 1)).Nonempty := by
          rw [← card_pos, hcardQ]
          exact Nat.choose_pos (by omega)
        have hhold := finset_holder_prod ((univ : Finset (Fin n)) \ T) hne
          (fun Q x => Y (insert x Q)) (fun _ _ _ _ => hY _)
        rw [hcardQ] at hhold
        refine hhold.trans (prod_le_prod (fun _ _ => Real.rpow_nonneg (sum_nonneg fun _ _ => hY _) _)
          fun Q hQ => Real.rpow_le_rpow (sum_nonneg fun _ _ => hY _) ?_ (by positivity))
        have hsub : (univ : Finset (Fin n)) \ T ⊆ (univ : Finset (Fin n)) \ Q :=
          sdiff_subset_sdiff Subset.rfl (mem_powersetCard.mp hQ).1
        exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hY _
      have hstep1 : ((k + 1).factorial : ℝ) *
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k + 1),
            ∏ R ∈ S.powersetCard m, (Y R) ^ (1 / ((Nat.choose k (m - 1) : ℕ) : ℝ)) ≤
          (k.factorial : ℝ) * ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
            (∏ R ∈ T.powersetCard m, (Y R) ^ (1 / ((Nat.choose k (m - 1) : ℕ) : ℝ))) *
            (∏ Q ∈ T.powersetCard (m - 1), (DY Q) ^ (1 / ((Nat.choose k (m - 1) : ℕ) : ℝ))) := by
        rw [hLHS_eq]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun T hT =>
          mul_le_mul_of_nonneg_left (hinner T hT)
            (prod_nonneg fun _ _ => Real.rpow_nonneg (hY _) _)) (Nat.cast_nonneg _)
      -- Split `m = 1` vs `m ≥ 2`:
      rcases eq_or_lt_of_le hm with rfl | hm2
      · -- Case `m = 1`: `T.powersetCard 0 = {∅}` factors right out!
        have hih := friedgut_loomis_whitney_hypergraph k 1 le_rfl hmk' Y hY
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, div_one,
          Nat.factorial_one, one_mul, powersetCard_zero, prod_singleton, Real.rpow_one] at hstep1 hih ⊢
        have hDY0 : DY ∅ = ∑ R ∈ (univ : Finset (Fin n)).powersetCard 1, Y R := by
          dsimp [DY]
          rw [sdiff_empty, Finset.powersetCard_one, Finset.sum_map]
          rfl
        simp_rw [hDY0, ← sum_mul] at hstep1
        have hcalc : (k.factorial : ℝ) *
            ((∑ T ∈ (univ : Finset (Fin n)).powersetCard k, ∏ R ∈ T.powersetCard 1, Y R) *
              ∑ R ∈ (univ : Finset (Fin n)).powersetCard 1, Y R) =
            ((k.factorial : ℝ) *
              ∑ T ∈ (univ : Finset (Fin n)).powersetCard k, ∏ R ∈ T.powersetCard 1, Y R) *
              ∑ R ∈ (univ : Finset (Fin n)).powersetCard 1, Y R := by ring
        rw [hcalc] at hstep1
        have hsum_nn : 0 ≤ ∑ R ∈ (univ : Finset (Fin n)).powersetCard 1, Y R :=
          sum_nonneg fun _ _ => hY _
        have hmul := hstep1.trans (mul_le_mul_of_nonneg_right hih hsum_nn)
        rcases eq_or_lt_of_le hsum_nn with hzero | hpos
        · rw [← hzero, mul_zero] at hmul
          rw [← hzero, Real.zero_rpow (by positivity)]
          exact hmul
        · calc _ ≤ (∑ R ∈ (univ : Finset (Fin n)).powersetCard 1, Y R) ^ (k : ℝ) *
                (∑ R ∈ (univ : Finset (Fin n)).powersetCard 1, Y R) ^ (1 : ℝ) := by
                rwa [Real.rpow_one]
            _ = (∑ R ∈ (univ : Finset (Fin n)).powersetCard 1, Y R) ^ ((k + 1 : ℕ) : ℝ) := by
                rw [← Real.rpow_add hpos]; push_cast; rfl
      · -- Case `m ≥ 2`: 2-term Hölder with `θ = (k + 1 - m) / k`, `1 - θ = (m - 1) / k`!
        have hm2_le : 2 ≤ m := hm2
        set θ : ℝ := ((k + 1 - m : ℕ) : ℝ) / (k : ℝ)
        have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        have hθ0 : 0 < θ := div_pos (Nat.cast_pos.mpr (by omega)) hk_real
        have h1mθ : 1 - θ = ((m - 1 : ℕ) : ℝ) / (k : ℝ) := by
          dsimp [θ]
          have hadd : ((k + 1 - m : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) = (k : ℝ) := by
            exact_mod_cast (show (k + 1 - m) + (m - 1) = k by omega)
          field_simp [hk_real.ne']; linarith
        have hθ1 : θ < 1 := by
          have : 0 < 1 - θ := by rw [h1mθ]; exact div_pos (Nat.cast_pos.mpr (by omega)) hk_real
          linarith
        -- Exact binomial identities from `Nat.choose_mul_factorial_mul_factorial`:
        have hbin1 : ((Nat.choose k (m - 1) : ℕ) : ℝ) * ((k + 1 - m : ℕ) : ℝ) =
            (k : ℝ) * ((Nat.choose (k - 1) (m - 1) : ℕ) : ℝ) := by
          have hf1 := Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ k by omega)
          have hf2 := Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ k - 1 by omega)
          have hk_fac : k.factorial = k * (k - 1).factorial := by
            have := Nat.factorial_succ (k - 1); rwa [Nat.sub_add_cancel hk_pos] at this
          have hsub_fac : (k - (m - 1)).factorial = (k + 1 - m) * ((k - 1) - (m - 1)).factorial := by
            have h1 : k - (m - 1) = k + 1 - m := by omega
            have h2 : (k - 1) - (m - 1) = k - m := by omega
            have h3 : k + 1 - m = (k - m) + 1 := by omega
            rw [h1, h2, h3, Nat.factorial_succ]
          have hcast1 : ((Nat.choose k (m - 1) : ℕ) : ℝ) * ((m - 1).factorial : ℝ) *
              (((k + 1 - m : ℕ) : ℝ) * (((k - 1) - (m - 1)).factorial : ℝ)) =
              (k : ℝ) * ((k - 1).factorial : ℝ) := by
            have : Nat.choose k (m - 1) * (m - 1).factorial * ((k + 1 - m) * ((k - 1) - (m - 1)).factorial) =
                k * (k - 1).factorial := by rw [← hsub_fac, ← hk_fac]; exact hf1
            exact_mod_cast this
          have hcast2 : ((Nat.choose (k - 1) (m - 1) : ℕ) : ℝ) * ((m - 1).factorial : ℝ) *
              (((k - 1) - (m - 1)).factorial : ℝ) = ((k - 1).factorial : ℝ) := by
            exact_mod_cast hf2
          have hne1 : ((m - 1).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
          have hne2 : (((k - 1) - (m - 1)).factorial : ℝ) ≠ 0 :=
            (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
          have hprod : ((Nat.choose k (m - 1) : ℕ) : ℝ) * ((k + 1 - m : ℕ) : ℝ) *
              (((m - 1).factorial : ℝ) * (((k - 1) - (m - 1)).factorial : ℝ)) =
              (k : ℝ) * ((Nat.choose (k - 1) (m - 1) : ℕ) : ℝ) *
              (((m - 1).factorial : ℝ) * (((k - 1) - (m - 1)).factorial : ℝ)) := by
            calc _ = ((Nat.choose k (m - 1) : ℕ) : ℝ) * ((m - 1).factorial : ℝ) *
                  (((k + 1 - m : ℕ) : ℝ) * (((k - 1) - (m - 1)).factorial : ℝ)) := by ring
              _ = (k : ℝ) * ((k - 1).factorial : ℝ) := hcast1
              _ = (k : ℝ) * (((Nat.choose (k - 1) (m - 1) : ℕ) : ℝ) * ((m - 1).factorial : ℝ) *
                  (((k - 1) - (m - 1)).factorial : ℝ)) := by rw [← hcast2]
              _ = _ := by ring
          exact mul_right_cancel₀ (mul_ne_zero hne1 hne2) hprod
        have hbin2 : ((Nat.choose k (m - 1) : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) =
            (k : ℝ) * ((Nat.choose (k - 1) (m - 2) : ℕ) : ℝ) := by
          have hf1 := Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ k by omega)
          have hf2 := Nat.choose_mul_factorial_mul_factorial (show m - 2 ≤ k - 1 by omega)
          have hk_fac : k.factorial = k * (k - 1).factorial := by
            have := Nat.factorial_succ (k - 1); rwa [Nat.sub_add_cancel hk_pos] at this
          have hm_fac : (m - 1).factorial = (m - 1) * (m - 2).factorial := by
            have := Nat.factorial_succ (m - 2)
            rwa [show (m - 2) + 1 = m - 1 by omega] at this
          have hsub_eq : (k - 1) - (m - 2) = k - (m - 1) := by omega
          rw [hsub_eq] at hf2
          have hcast1 : ((Nat.choose k (m - 1) : ℕ) : ℝ) *
              (((m - 1 : ℕ) : ℝ) * ((m - 2).factorial : ℝ)) * ((k - (m - 1)).factorial : ℝ) =
              (k : ℝ) * ((k - 1).factorial : ℝ) := by
            have : Nat.choose k (m - 1) * ((m - 1) * (m - 2).factorial) * (k - (m - 1)).factorial =
                k * (k - 1).factorial := by rw [← hm_fac, ← hk_fac]; exact hf1
            exact_mod_cast this
          have hcast2 : ((Nat.choose (k - 1) (m - 2) : ℕ) : ℝ) * ((m - 2).factorial : ℝ) *
              ((k - (m - 1)).factorial : ℝ) = ((k - 1).factorial : ℝ) := by exact_mod_cast hf2
          have hne1 : ((m - 2).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
          have hne2 : ((k - (m - 1)).factorial : ℝ) ≠ 0 :=
            (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
          have hprod : ((Nat.choose k (m - 1) : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) *
              (((m - 2).factorial : ℝ) * ((k - (m - 1)).factorial : ℝ)) =
              (k : ℝ) * ((Nat.choose (k - 1) (m - 2) : ℕ) : ℝ) *
              (((m - 2).factorial : ℝ) * ((k - (m - 1)).factorial : ℝ)) := by
            calc _ = ((Nat.choose k (m - 1) : ℕ) : ℝ) *
                  (((m - 1 : ℕ) : ℝ) * ((m - 2).factorial : ℝ)) * ((k - (m - 1)).factorial : ℝ) := by ring
              _ = (k : ℝ) * ((k - 1).factorial : ℝ) := hcast1
              _ = (k : ℝ) * (((Nat.choose (k - 1) (m - 2) : ℕ) : ℝ) * ((m - 2).factorial : ℝ) *
                  ((k - (m - 1)).factorial : ℝ)) := by rw [← hcast2]
              _ = _ := by ring
          exact mul_right_cancel₀ (mul_ne_zero hne1 hne2) hprod
        have hch_pos : (0 : ℝ) < (Nat.choose k (m - 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hch1_pos : (0 : ℝ) < (Nat.choose (k - 1) (m - 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hch2_pos : (0 : ℝ) < (Nat.choose (k - 1) (m - 2) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hexp1 : 1 / ((Nat.choose k (m - 1) : ℕ) : ℝ) =
            (1 / ((Nat.choose (k - 1) (m - 1) : ℕ) : ℝ)) * θ := by
          dsimp [θ]
          field_simp [hch_pos.ne', hch1_pos.ne', hk_real.ne']
          linarith
        have hexp2 : 1 / ((Nat.choose k (m - 1) : ℕ) : ℝ) =
            (1 / ((Nat.choose (k - 1) (m - 2) : ℕ) : ℝ)) * (1 - θ) := by
          rw [h1mθ]
          field_simp [hch_pos.ne', hch2_pos.ne', hk_real.ne']
          linarith
        -- Rewrite summands as `A(T)^θ * B(T)^{1-θ}` and apply `finset_holder_rpow`:
        let A : Finset (Fin n) → ℝ := fun T =>
          ∏ R ∈ T.powersetCard m, (Y R) ^ (1 / ((Nat.choose (k - 1) (m - 1) : ℕ) : ℝ))
        let B : Finset (Fin n) → ℝ := fun T =>
          ∏ Q ∈ T.powersetCard (m - 1), (DY Q) ^ (1 / ((Nat.choose (k - 1) (m - 2) : ℕ) : ℝ))
        have hA_nn : ∀ T, 0 ≤ A T := fun T => prod_nonneg fun _ _ => Real.rpow_nonneg (hY _) _
        have hB_nn : ∀ T, 0 ≤ B T := fun T => prod_nonneg fun _ _ => Real.rpow_nonneg (hDY_nn _) _
        have hrew : ∀ T ∈ (univ : Finset (Fin n)).powersetCard k,
            (∏ R ∈ T.powersetCard m, (Y R) ^ (1 / ((Nat.choose k (m - 1) : ℕ) : ℝ))) *
            (∏ Q ∈ T.powersetCard (m - 1), (DY Q) ^ (1 / ((Nat.choose k (m - 1) : ℕ) : ℝ))) =
            (A T) ^ θ * (B T) ^ (1 - θ) := by
          intro T _
          dsimp [A, B]
          rw [← Real.finsetProd_rpow _ _ (fun _ _ => Real.rpow_nonneg (hY _) _),
            ← Real.finsetProd_rpow _ _ (fun _ _ => Real.rpow_nonneg (hDY_nn _) _)]
          congr 1
          · refine prod_congr rfl fun R _ => ?_
            rw [← Real.rpow_mul (hY R), hexp1]
          · refine prod_congr rfl fun Q _ => ?_
            rw [← Real.rpow_mul (hDY_nn Q), hexp2]
        have hhold := finset_holder_rpow ((univ : Finset (Fin n)).powersetCard k)
          (fun T _ => hA_nn T) (fun T _ => hB_nn T) hθ0 hθ1
        rw [sum_congr rfl hrew] at hstep1
        have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hkf_split : (k.factorial : ℝ) = (k.factorial : ℝ) ^ θ * (k.factorial : ℝ) ^ (1 - θ) := by
          rw [← Real.rpow_add hkf_pos]; simp
        have hstep2 : ((k + 1).factorial : ℝ) *
            ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k + 1),
              ∏ R ∈ S.powersetCard m, (Y R) ^ (1 / ((Nat.choose k (m - 1) : ℕ) : ℝ)) ≤
            ((k.factorial : ℝ) * ∑ T ∈ (univ : Finset (Fin n)).powersetCard k, A T) ^ θ *
            ((k.factorial : ℝ) * ∑ T ∈ (univ : Finset (Fin n)).powersetCard k, B T) ^ (1 - θ) := by
          calc _ ≤ (k.factorial : ℝ) *
                ((∑ T ∈ (univ : Finset (Fin n)).powersetCard k, A T) ^ θ *
                  (∑ T ∈ (univ : Finset (Fin n)).powersetCard k, B T) ^ (1 - θ)) :=
                hstep1.trans (mul_le_mul_of_nonneg_left hhold hkf_pos.le)
            _ = _ := by
                rw [Real.mul_rpow hkf_pos.le (sum_nonneg fun T _ => hA_nn T),
                  Real.mul_rpow hkf_pos.le (sum_nonneg fun T _ => hB_nn T)]
                conv_lhs => rw [hkf_split]
                ring
        -- Apply IH at `(k, m, Y)` and `(k, m - 1, DY)`:
        have hih1 := friedgut_loomis_whitney_hypergraph k m hm hmk' Y hY
        have hih2 := friedgut_loomis_whitney_hypergraph k (m - 1) (by omega) (by omega) DY hDY_nn
        have hm2_sub : (m - 1) - 1 = m - 2 := by omega
        rw [hm2_sub] at hih2
        set Z : ℝ := (m.factorial : ℝ) * ∑ R ∈ (univ : Finset (Fin n)).powersetCard m, Y R
        have hZ_nn : 0 ≤ Z := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => hY _)
        have hZ_eq : (((m - 1).factorial : ℝ) *
            ∑ Q ∈ (univ : Finset (Fin n)).powersetCard (m - 1), DY Q) = Z := by
          rw [hDY_sum]
          dsimp [Z]
          have hmf : (m.factorial : ℝ) = ((m - 1).factorial : ℝ) * (m : ℝ) := by
            have h := Nat.factorial_succ (m - 1)
            rw [Nat.sub_add_cancel hm] at h
            rw [h]; push_cast; ring
          rw [hmf]; ring
        rw [hZ_eq] at hih2
        have hp1 := Real.rpow_le_rpow
          (mul_nonneg hkf_pos.le (sum_nonneg fun T _ => hA_nn T)) hih1 hθ0.le
        have hp2 := Real.rpow_le_rpow
          (mul_nonneg hkf_pos.le (sum_nonneg fun T _ => hB_nn T)) hih2 (by linarith : 0 ≤ 1 - θ)
        rw [← Real.rpow_mul hZ_nn] at hp1 hp2
        have hcomb := hstep2.trans (mul_le_mul hp1 hp2
          (Real.rpow_nonneg (mul_nonneg hkf_pos.le (sum_nonneg fun T _ => hB_nn T)) _)
          (Real.rpow_nonneg hZ_nn _))
        rcases eq_or_lt_of_le hZ_nn with hZ0 | hZpos
        · have he1 : (k : ℝ) / (m : ℝ) * θ ≠ 0 := by
            have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            positivity
          have he2 : ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≠ 0 := by
            have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            positivity
          rw [← hZ0, Real.zero_rpow he1, zero_mul] at hcomb
          rw [← hZ0, Real.zero_rpow he2]
          exact hcomb
        · rw [← Real.rpow_add hZpos] at hcomb
          have hexp_sum : (k : ℝ) / (m : ℝ) * θ + (k : ℝ) / ((m - 1 : ℕ) : ℝ) * (1 - θ) =
              ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by
            rw [h1mθ]; dsimp [θ]
            have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            have hm1_real : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hsub_cast : ((k + 1 - m : ℕ) : ℝ) = (k : ℝ) + 1 - (m : ℝ) := by
              have hle : m ≤ k + 1 := by omega
              rw [Nat.cast_sub hle]; push_cast; ring
            rw [hsub_cast]
            push_cast
            field_simp [hk_real.ne', hm_real.ne', hm1_real.ne']
            ring
          rw [hexp_sum] at hcomb
          exact hcomb

/-- Level-`k` `m`-subset Fourier marginal `W_R^{(k)} = ∑_{|S|=k, R ⊆ S} f̂(S)^2`. -/
noncomputable def levelMarginal {n : ℕ} (k : ℕ) (f : Cube n → ℝ) (R : Finset (Fin n)) : ℝ :=
  ∑ S ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun S => R ⊆ S), (fourierCoeff f S) ^ 2

/-- Level-`k` Fourier weight `W_k(f) = ∑_{|S|=k} f̂(S)^2 = ‖f^{=k}‖₂²`. -/
noncomputable def levelWeight {n : ℕ} (k : ℕ) (f : Cube n → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, (fourierCoeff f S) ^ 2

lemma levelMarginal_nonneg {n : ℕ} (k : ℕ) (f : Cube n → ℝ) (R : Finset (Fin n)) :
    0 ≤ levelMarginal k f R :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma levelWeight_nonneg {n : ℕ} (k : ℕ) (f : Cube n → ℝ) : 0 ≤ levelWeight k f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma sum_levelMarginal_eq_choose_mul_levelWeight {n k m : ℕ} (f : Cube n → ℝ) :
    ∑ R ∈ (univ : Finset (Fin n)).powersetCard m, levelMarginal k f R =
      (Nat.choose k m : ℝ) * levelWeight k f := by
  unfold levelMarginal levelWeight
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have h1 : (∑ R ∈ (univ : Finset (Fin n)).powersetCard m,
      if R ⊆ S then (fourierCoeff f S) ^ 2 else 0) =
      ∑ _R ∈ S.powersetCard m, (fourierCoeff f S) ^ 2 := by
    rw [← sum_filter]
    congr 1; ext R
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_comm]
  rw [h1, sum_const, card_powersetCard, (mem_powersetCard.mp hS).2, nsmul_eq_mul]

/-- Exact **the corresponding analytic bound-m** constant: `((k! / (k - m)!)^{1/m} / (k!)^{1/k})^ε`. -/
noncomputable def b5mConst (k m : ℕ) (ε : ℝ) : ℝ :=
  (((k.factorial : ℝ) / ((k - m).factorial : ℝ)) ^ (1 / (m : ℝ)) /
    (k.factorial : ℝ) ^ (1 / (k : ℝ))) ^ ε

/-- **the corresponding analytic bound-m (Exact All-`m` Hypergraph Shearer Inequality, `1 ≤ m ≤ k`):**
    For ALL `n`, ALL `1 ≤ m ≤ k`, ALL `f : Q_n → ℝ`, and ALL `ε ∈ (0, m)`:
    `C(k, m) ∑_{|S|=k} |f̂(S)|^{2 - 2ε/k} ≤ b5mConst k m ε * W_k(f)^{(ε/m)(1 - m/k)} * ∑_{|R|=m} (W_R^{(k)})^{1 - ε/m}`. -/
theorem thm_B5m_hypergraph_shearer {n k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hεm : ε < (m : ℝ)) (f : Cube n → ℝ) :
    (Nat.choose k m : ℝ) *
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, |fourierCoeff f S| ^ (2 - 2 * ε / (k : ℝ)) ≤
      b5mConst k m ε * (levelWeight k f) ^ ((ε / (m : ℝ)) * (1 - (m : ℝ) / (k : ℝ))) *
        ∑ R ∈ (univ : Finset (Fin n)).powersetCard m, (levelMarginal k f R) ^ (1 - ε / (m : ℝ)) := by
  have hk_pos : 1 ≤ k := le_trans hm hmk
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hmk_real : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
  have hch_pos : (0 : ℝ) < (Nat.choose k m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmk)
  have hch1_pos : (0 : ℝ) < (Nat.choose (k - 1) (m - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- Case `m = k`: exact equality!
  rcases eq_or_lt_of_le hmk with rfl | hlt
  · have hconst : b5mConst m m ε = 1 := by
      unfold b5mConst
      simp [div_self (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) _).ne']
    have hexp0 : (ε / (m : ℝ)) * (1 - (m : ℝ) / (m : ℝ)) = 0 := by
      rw [div_self hm_real.ne', sub_self, mul_zero]
    rw [hconst, hexp0, Real.rpow_zero, one_mul, one_mul, Nat.choose_self, Nat.cast_one, one_mul]
    refine le_of_eq (sum_congr rfl fun S hS => ?_)
    have hmarg : levelMarginal m f S = (fourierCoeff f S) ^ 2 := by
      unfold levelMarginal
      rw [sum_eq_single S]
      · intro T hT hTS
        exfalso; apply hTS
        have h1 := mem_filter.mp hT
        exact (eq_of_subset_of_card_le h1.2 (by rw [(mem_powersetCard.mp hS).2, (mem_powersetCard.mp h1.1).2])).symm
      · intro hnot
        exfalso; exact hnot (mem_filter.mpr ⟨hS, Subset.rfl⟩)
    rw [hmarg, ← sq_abs (fourierCoeff f S), ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  -- Main case `1 ≤ m < k`:
  have hθ0 : 0 < 1 - ε / (k : ℝ) := by
    have : ε / (k : ℝ) < 1 := (div_lt_one hk_real).mpr (lt_of_lt_of_le hεm hmk_real)
    linarith
  have hθ1 : 1 - ε / (k : ℝ) < 1 := by
    have : 0 < ε / (k : ℝ) := div_pos hε0 hk_real
    linarith
  have h1mθ : 1 - (1 - ε / (k : ℝ)) = ε / (k : ℝ) := by ring
  let a : Finset (Fin n) → ℝ := fun S => (fourierCoeff f S) ^ 2
  let W : Finset (Fin n) → ℝ := fun R => levelMarginal k f R
  let X : Finset (Fin n) → ℝ := fun R => (W R) ^ (1 - ε / (k : ℝ))
  let U : ℝ := ∑ R ∈ (univ : Finset (Fin n)).powersetCard m, (W R) ^ (1 - ε / (m : ℝ))
  have hU_nn : 0 ≤ U := sum_nonneg fun R _ => Real.rpow_nonneg (levelMarginal_nonneg k f R) _
  -- Restrict sum to active `S` where `a S > 0` (so `W R > 0` for all `R ⊂ S`, `|R| = m`):
  let Spos := ((univ : Finset (Fin n)).powersetCard k).filter (fun S => 0 < a S)
  have hLHS_pos : ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
      |fourierCoeff f S| ^ (2 - 2 * ε / (k : ℝ)) =
      ∑ S ∈ Spos, (a S) ^ (1 - ε / (k : ℝ)) := by
    have h1 : ∀ S : Finset (Fin n),
        |fourierCoeff f S| ^ (2 - 2 * ε / (k : ℝ)) = (a S) ^ (1 - ε / (k : ℝ)) := fun S => by
      dsimp [a]; rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; ring
    simp_rw [h1]
    rw [sum_filter]
    refine sum_congr rfl fun S _ => ?_
    rcases eq_or_lt_of_le (sq_nonneg (fourierCoeff f S)) with h0 | hpos
    · have ha0 : a S = 0 := h0.symm
      rw [if_neg (by linarith), ha0, Real.zero_rpow hθ0.ne']
    · rw [if_pos hpos]
  -- Exact factorization on `Spos`:
  set α : ℝ := ε / ((m : ℝ) * (Nat.choose k m : ℝ))
  set β : ℝ := 1 / ((Nat.choose (k - 1) (m - 1) : ℕ) : ℝ)
  have hβ_eq : α * ((k : ℝ) / ε) = β := by
    dsimp [α, β]
    have hbin : (m : ℝ) * (Nat.choose k m : ℝ) = (k : ℝ) * (Nat.choose (k - 1) (m - 1) : ℝ) := by
      have hf1 := Nat.choose_mul_factorial_mul_factorial hmk
      have hf2 := Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ k - 1 by omega)
      have hk_fac : k.factorial = k * (k - 1).factorial := by
        have := Nat.factorial_succ (k - 1); rwa [Nat.sub_add_cancel hk_pos] at this
      have hm_fac : m.factorial = m * (m - 1).factorial := by
        have := Nat.factorial_succ (m - 1); rwa [Nat.sub_add_cancel hm] at this
      have hsub : (k - 1) - (m - 1) = k - m := by omega
      rw [hsub] at hf2
      have hc1 : (Nat.choose k m : ℝ) * ((m : ℝ) * ((m - 1).factorial : ℝ)) *
          ((k - m).factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        have : Nat.choose k m * (m * (m - 1).factorial) * (k - m).factorial =
            k * (k - 1).factorial := by rw [← hm_fac, ← hk_fac]; exact hf1
        exact_mod_cast this
      have hc2 : (Nat.choose (k - 1) (m - 1) : ℝ) * ((m - 1).factorial : ℝ) *
          ((k - m).factorial : ℝ) = ((k - 1).factorial : ℝ) := by exact_mod_cast hf2
      have hne : ((m - 1).factorial : ℝ) * ((k - m).factorial : ℝ) ≠ 0 :=
        mul_ne_zero (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
          (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      have hp : ((m : ℝ) * (Nat.choose k m : ℝ)) * (((m - 1).factorial : ℝ) * ((k - m).factorial : ℝ)) =
          ((k : ℝ) * (Nat.choose (k - 1) (m - 1) : ℝ)) * (((m - 1).factorial : ℝ) * ((k - m).factorial : ℝ)) := by
        calc _ = (Nat.choose k m : ℝ) * ((m : ℝ) * ((m - 1).factorial : ℝ)) * ((k - m).factorial : ℝ) := by ring
          _ = (k : ℝ) * ((k - 1).factorial : ℝ) := hc1
          _ = (k : ℝ) * ((Nat.choose (k - 1) (m - 1) : ℝ) * ((m - 1).factorial : ℝ) * ((k - m).factorial : ℝ)) := by
              rw [← hc2]
          _ = _ := by ring
      exact mul_right_cancel₀ hne hp
    field_simp [hε0.ne', hm_real.ne', hch_pos.ne', hch1_pos.ne']
    linarith
  have hW_pos : ∀ S ∈ Spos, ∀ R ∈ S.powersetCard m, 0 < W R := by
    intro S hS R hR
    have h1 := mem_filter.mp hS
    have hmem : S ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun T => R ⊆ T) :=
      mem_filter.mpr ⟨h1.1, (mem_powersetCard.mp hR).1⟩
    exact lt_of_lt_of_le h1.2 (single_le_sum (fun T _ => sq_nonneg (fourierCoeff f T)) hmem)
  have hfact_S : ∀ S ∈ Spos,
      (a S) ^ (1 - ε / (k : ℝ)) =
        (a S * ∏ R ∈ S.powersetCard m, (W R) ^ (-α)) ^ (1 - ε / (k : ℝ)) *
        (∏ R ∈ S.powersetCard m, (X R) ^ β) ^ (ε / (k : ℝ)) := by
    intro S hS
    rw [Real.mul_rpow (sq_nonneg _) (prod_nonneg fun R _ => Real.rpow_nonneg (levelMarginal_nonneg k f R) _),
      ← Real.finsetProd_rpow _ _ (fun R _ => Real.rpow_nonneg (levelMarginal_nonneg k f R) _),
      ← Real.finsetProd_rpow _ _ (fun R _ => Real.rpow_nonneg (Real.rpow_nonneg (levelMarginal_nonneg k f R) _) _)]
    have hcancel : (∏ R ∈ S.powersetCard m, ((W R) ^ (-α)) ^ (1 - ε / (k : ℝ))) *
        (∏ R ∈ S.powersetCard m, ((X R) ^ β) ^ (ε / (k : ℝ))) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun R hR => ?_
      have hWR := hW_pos S hS R hR
      dsimp [X]
      rw [← Real.rpow_mul hWR.le, ← Real.rpow_mul hWR.le, ← Real.rpow_mul hWR.le, ← Real.rpow_add hWR]
      have hexp0 : -α * (1 - ε / (k : ℝ)) + (1 - ε / (k : ℝ)) * β * (ε / (k : ℝ)) = 0 := by
        rw [← hβ_eq]; field_simp [hε0.ne', hk_real.ne']; ring
      rw [hexp0, Real.rpow_zero]
    calc (a S) ^ (1 - ε / (k : ℝ)) = (a S) ^ (1 - ε / (k : ℝ)) * 1 := (mul_one _).symm
      _ = (a S) ^ (1 - ε / (k : ℝ)) *
          ((∏ R ∈ S.powersetCard m, ((W R) ^ (-α)) ^ (1 - ε / (k : ℝ))) *
            (∏ R ∈ S.powersetCard m, ((X R) ^ β) ^ (ε / (k : ℝ)))) := by rw [hcancel]
      _ = _ := by ring
  -- Step 1: Hölder `(1 / (1 - ε/k), k / ε)` on `Spos`:
  have hstep1 : ∑ S ∈ Spos, (a S) ^ (1 - ε / (k : ℝ)) ≤
      (∑ S ∈ Spos, a S * ∏ R ∈ S.powersetCard m, (W R) ^ (-α)) ^ (1 - ε / (k : ℝ)) *
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∏ R ∈ S.powersetCard m, (X R) ^ β) ^ (ε / (k : ℝ)) := by
    rw [sum_congr rfl hfact_S]
    have hhold := finset_holder_rpow Spos
      (a := fun S => a S * ∏ R ∈ S.powersetCard m, (W R) ^ (-α))
      (b := fun S => ∏ R ∈ S.powersetCard m, (X R) ^ β)
      (fun S _ => mul_nonneg (sq_nonneg _) (prod_nonneg fun R _ => Real.rpow_nonneg (levelMarginal_nonneg k f R) _))
      (fun S _ => prod_nonneg fun R _ => Real.rpow_nonneg (Real.rpow_nonneg (levelMarginal_nonneg k f R) _) _)
      hθ0 hθ1
    rw [h1mθ] at hhold
    refine hhold.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
      (sum_nonneg fun S _ => mul_nonneg (sq_nonneg _)
        (prod_nonneg fun R _ => Real.rpow_nonneg (levelMarginal_nonneg k f R) _)) _))
    exact Real.rpow_le_rpow
      (sum_nonneg fun S _ => prod_nonneg fun R _ => Real.rpow_nonneg (Real.rpow_nonneg (levelMarginal_nonneg k f R) _) _)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun S _ _ => prod_nonneg fun R _ => Real.rpow_nonneg (Real.rpow_nonneg (levelMarginal_nonneg k f R) _) _)
      (by positivity)
  -- Step 2: Factor 1 via `C(k, m)`-term AM–GM (`finset_amgm_rpow`):
  have hfac1 : ∑ S ∈ Spos, a S * ∏ R ∈ S.powersetCard m, (W R) ^ (-α) ≤
      (1 / (Nat.choose k m : ℝ)) * U := by
    have hamgm : ∀ S ∈ Spos, ∏ R ∈ S.powersetCard m, (W R) ^ (-α) ≤
        (1 / (Nat.choose k m : ℝ)) * ∑ R ∈ S.powersetCard m, (W R) ^ (-(ε / (m : ℝ))) := by
      intro S hS
      have hScard : S.card = k := (mem_powersetCard.mp (mem_filter.mp hS).1).2
      have hcardR : (S.powersetCard m).card = Nat.choose k m := by rw [card_powersetCard, hScard]
      have hne : (S.powersetCard m).Nonempty := by rw [← card_pos, hcardR]; exact Nat.choose_pos hmk
      have h1 := finset_amgm_rpow hne (x := fun R => (W R) ^ (-(ε / (m : ℝ))))
        (fun R hR => Real.rpow_pos_of_pos (hW_pos S hS R hR) _)
      rw [hcardR] at h1
      have hL : (∏ R ∈ S.powersetCard m, (W R) ^ (-(ε / (m : ℝ)))) ^ (1 / (Nat.choose k m : ℝ)) =
          ∏ R ∈ S.powersetCard m, (W R) ^ (-α) := by
        rw [← Real.finsetProd_rpow _ _ (fun R _ => Real.rpow_nonneg (levelMarginal_nonneg k f R) _)]
        refine prod_congr rfl fun R _ => ?_
        rw [← Real.rpow_mul (levelMarginal_nonneg k f R)]
        congr 1; dsimp [α]; field_simp [hm_real.ne', hch_pos.ne']
      rwa [hL] at h1
    calc ∑ S ∈ Spos, a S * ∏ R ∈ S.powersetCard m, (W R) ^ (-α)
        ≤ ∑ S ∈ Spos, a S * ((1 / (Nat.choose k m : ℝ)) *
            ∑ R ∈ S.powersetCard m, (W R) ^ (-(ε / (m : ℝ)))) :=
          sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hamgm S hS) (sq_nonneg _)
      _ = (1 / (Nat.choose k m : ℝ)) * ∑ S ∈ Spos, ∑ R ∈ S.powersetCard m,
            a S * (W R) ^ (-(ε / (m : ℝ))) := by
          rw [mul_sum]; refine sum_congr rfl fun S _ => ?_
          rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun R _ => by ring
      _ = (1 / (Nat.choose k m : ℝ)) *
            ∑ R ∈ (univ : Finset (Fin n)).powersetCard m,
              (∑ S ∈ Spos.filter (fun S => R ⊆ S), a S) * (W R) ^ (-(ε / (m : ℝ))) := by
          congr 1
          have hrew : ∀ S ∈ Spos, ∑ R ∈ S.powersetCard m, a S * (W R) ^ (-(ε / (m : ℝ))) =
              ∑ R ∈ (univ : Finset (Fin n)).powersetCard m,
                if R ⊆ S then a S * (W R) ^ (-(ε / (m : ℝ))) else 0 := fun S _ => by
            rw [← sum_filter]; congr 1; ext R
            simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_comm]
          rw [sum_congr rfl hrew, sum_comm]
          refine sum_congr rfl fun R _ => ?_
          rw [← sum_filter, sum_mul]
      _ ≤ (1 / (Nat.choose k m : ℝ)) * U := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun R _ => ?_) (by positivity)
          have hsum_le : ∑ S ∈ Spos.filter (fun S => R ⊆ S), a S ≤ W R := by
            unfold W levelMarginal
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
            intro S hS
            have h1 := mem_filter.mp hS
            exact mem_filter.mpr ⟨(mem_filter.mp h1.1).1, h1.2⟩
          rcases eq_or_lt_of_le (levelMarginal_nonneg k f R) with hW0 | hWpos
          · have hW0' : W R = 0 := hW0.symm
            have hsum0 : ∑ S ∈ Spos.filter (fun S => R ⊆ S), a S = 0 :=
              le_antisymm (hsum_le.trans hW0'.le) (sum_nonneg fun _ _ => sq_nonneg _)
            rw [hsum0, zero_mul, hW0', Real.zero_rpow (by
              have : ε / (m : ℝ) < 1 := (div_lt_one hm_real).mpr hεm; linarith)]
          · calc (∑ S ∈ Spos.filter (fun S => R ⊆ S), a S) * (W R) ^ (-(ε / (m : ℝ)))
                ≤ W R * (W R) ^ (-(ε / (m : ℝ))) :=
                  mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg hWpos.le _)
              _ = (W R) ^ (1 : ℝ) * (W R) ^ (-(ε / (m : ℝ))) := by rw [Real.rpow_one]
              _ = (W R) ^ (1 - ε / (m : ℝ)) := by rw [← Real.rpow_add hWpos]; congr 1
  -- Step 3: Factor 2 via `friedgut_loomis_whitney_hypergraph`:
  have hflw := friedgut_loomis_whitney_hypergraph k m hm hmk X
    (fun R => Real.rpow_nonneg (levelMarginal_nonneg k f R) _)
  have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hmf_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hfac2 : ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∏ R ∈ S.powersetCard m, (X R) ^ β ≤
      ((m.factorial : ℝ) ^ ((k : ℝ) / (m : ℝ)) / (k.factorial : ℝ)) *
        (∑ R ∈ (univ : Finset (Fin n)).powersetCard m, X R) ^ ((k : ℝ) / (m : ℝ)) := by
    have hsumX_nn : 0 ≤ ∑ R ∈ (univ : Finset (Fin n)).powersetCard m, X R :=
      sum_nonneg fun R _ => Real.rpow_nonneg (levelMarginal_nonneg k f R) _
    rw [Real.mul_rpow hmf_pos.le hsumX_nn] at hflw
    have hdiv := div_le_div_of_nonneg_right hflw hkf_pos.le
    rw [mul_div_cancel_left₀ _ hkf_pos.ne'] at hdiv
    dsimp [β]
    simpa [div_mul_eq_mul_div] using hdiv
  -- Step 4: Interpolate `∑_{|R|=m} X R` via `finset_holder_rpow` with `η = m / k`:
  have hη0 : 0 < (m : ℝ) / (k : ℝ) := div_pos hm_real hk_real
  have hη1 : (m : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_real).mpr (Nat.cast_lt.mpr hlt)
  have hsumX : ∑ R ∈ (univ : Finset (Fin n)).powersetCard m, X R ≤
      U ^ ((m : ℝ) / (k : ℝ)) * ((Nat.choose k m : ℝ) * levelWeight k f) ^ (1 - (m : ℝ) / (k : ℝ)) := by
    have hrew : ∀ R ∈ (univ : Finset (Fin n)).powersetCard m,
        X R = ((W R) ^ (1 - ε / (m : ℝ))) ^ ((m : ℝ) / (k : ℝ)) *
          (W R) ^ (1 - (m : ℝ) / (k : ℝ)) := by
      intro R _
      dsimp [X]
      rcases eq_or_lt_of_le (levelMarginal_nonneg k f R) with hW0 | hWpos
      · have hW0' : W R = 0 := hW0.symm
        rw [hW0', Real.zero_rpow hθ0.ne', Real.zero_rpow (by linarith : 1 - (m : ℝ) / (k : ℝ) ≠ 0), mul_zero]
      · rw [← Real.rpow_mul hWpos.le, ← Real.rpow_add hWpos]
        congr 1; field_simp [hm_real.ne', hk_real.ne']; ring
    rw [sum_congr rfl hrew]
    have hhold := finset_holder_rpow ((univ : Finset (Fin n)).powersetCard m)
      (a := fun R => (W R) ^ (1 - ε / (m : ℝ))) (b := fun R => W R)
      (fun R _ => Real.rpow_nonneg (levelMarginal_nonneg k f R) _)
      (fun R _ => levelMarginal_nonneg k f R) hη0 hη1
    rwa [sum_levelMarginal_eq_choose_mul_levelWeight] at hhold
  -- Step 5: Combine Factor 1 and Factor 2 and collect exact exponents!
  have hfac1_pow : (∑ S ∈ Spos, a S * ∏ R ∈ S.powersetCard m, (W R) ^ (-α)) ^ (1 - ε / (k : ℝ)) ≤
      (Nat.choose k m : ℝ) ^ (-(1 - ε / (k : ℝ))) * U ^ (1 - ε / (k : ℝ)) := by
    have h := Real.rpow_le_rpow
      (sum_nonneg fun S _ => mul_nonneg (sq_nonneg _)
        (prod_nonneg fun R _ => Real.rpow_nonneg (levelMarginal_nonneg k f R) _))
      hfac1 hθ0.le
    rw [Real.mul_rpow (by positivity) hU_nn, one_div, Real.inv_rpow hch_pos.le,
      ← Real.rpow_neg hch_pos.le] at h
    exact h
  have hfac2_pow : (∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
      ∏ R ∈ S.powersetCard m, (X R) ^ β) ^ (ε / (k : ℝ)) ≤
      ((m.factorial : ℝ) ^ (1 / (m : ℝ)) / (k.factorial : ℝ) ^ (1 / (k : ℝ))) ^ ε *
        U ^ (ε / (k : ℝ)) *
        ((Nat.choose k m : ℝ) ^ ((ε / (m : ℝ)) * (1 - (m : ℝ) / (k : ℝ))) *
          (levelWeight k f) ^ ((ε / (m : ℝ)) * (1 - (m : ℝ) / (k : ℝ)))) := by
    have hsumX_nn : 0 ≤ ∑ R ∈ (univ : Finset (Fin n)).powersetCard m, X R :=
      sum_nonneg fun R _ => Real.rpow_nonneg (levelMarginal_nonneg k f R) _
    have hstep := hfac2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hsumX_nn hsumX (by positivity)) (by positivity))
    have hpow := Real.rpow_le_rpow
      (sum_nonneg fun S _ => prod_nonneg fun R _ => Real.rpow_nonneg (Real.rpow_nonneg (levelMarginal_nonneg k f R) _) _)
      hstep (by positivity : 0 ≤ ε / (k : ℝ))
    have hkm_εk : ((k : ℝ) / (m : ℝ)) * (ε / (k : ℝ)) = ε / (m : ℝ) := by
      field_simp [hk_real.ne', hm_real.ne']
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hU_nn _)
          (Real.rpow_nonneg (mul_nonneg hch_pos.le (levelWeight_nonneg k f)) _)) _),
      ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hU_nn _)
          (Real.rpow_nonneg (mul_nonneg hch_pos.le (levelWeight_nonneg k f)) _)),
      hkm_εk,
      Real.mul_rpow (Real.rpow_nonneg hU_nn _)
        (Real.rpow_nonneg (mul_nonneg hch_pos.le (levelWeight_nonneg k f)) _),
      ← Real.rpow_mul hU_nn,
      ← Real.rpow_mul (mul_nonneg hch_pos.le (levelWeight_nonneg k f)),
      Real.mul_rpow hch_pos.le (levelWeight_nonneg k f)] at hpow
    have hU_exp : (m : ℝ) / (k : ℝ) * (ε / (m : ℝ)) = ε / (k : ℝ) := by
      field_simp [hm_real.ne', hk_real.ne']
    have hW_exp : (1 - (m : ℝ) / (k : ℝ)) * (ε / (m : ℝ)) = (ε / (m : ℝ)) * (1 - (m : ℝ) / (k : ℝ)) := by
      ring
    have hconst_eq : ((m.factorial : ℝ) ^ ((k : ℝ) / (m : ℝ)) / (k.factorial : ℝ)) ^ (ε / (k : ℝ)) =
        ((m.factorial : ℝ) ^ (1 / (m : ℝ)) / (k.factorial : ℝ) ^ (1 / (k : ℝ))) ^ ε := by
      rw [Real.div_rpow (Real.rpow_nonneg hmf_pos.le _) hkf_pos.le,
        ← Real.rpow_mul hmf_pos.le,
        Real.div_rpow (Real.rpow_nonneg hmf_pos.le _) (Real.rpow_nonneg hkf_pos.le _),
        ← Real.rpow_mul hmf_pos.le, ← Real.rpow_mul hkf_pos.le]
      congr 2 <;> field_simp [hm_real.ne', hk_real.ne']
    rw [hU_exp, hW_exp, hconst_eq, ← mul_assoc] at hpow
    exact hpow
  -- Multiply by `C(k, m)` and cancel exponents:
  rw [hLHS_pos]
  have hprod := hstep1.trans (mul_le_mul hfac1_pow hfac2_pow
    (Real.rpow_nonneg (sum_nonneg fun S _ => prod_nonneg fun R _ =>
      Real.rpow_nonneg (Real.rpow_nonneg (levelMarginal_nonneg k f R) _) _) _)
    (mul_nonneg (Real.rpow_nonneg hch_pos.le _) (Real.rpow_nonneg hU_nn _)))
  have hmul := mul_le_mul_of_nonneg_left hprod hch_pos.le
  refine hmul.trans (le_of_eq ?_)
  -- Combine `U^{1 - ε/k} * U^{ε/k} = U` and all factorial constants into `b5mConst k m ε`!
  have hU_comb : U ^ (1 - ε / (k : ℝ)) * U ^ (ε / (k : ℝ)) = U := by
    rcases eq_or_lt_of_le hU_nn with hU0 | hUpos
    · rw [← hU0, Real.zero_rpow hθ0.ne', zero_mul]
    · rw [← Real.rpow_add hUpos]; ring_nf; exact Real.rpow_one U
  have hch_comb : (Nat.choose k m : ℝ) *
      (Nat.choose k m : ℝ) ^ (-(1 - ε / (k : ℝ))) *
      (Nat.choose k m : ℝ) ^ ((ε / (m : ℝ)) * (1 - (m : ℝ) / (k : ℝ))) =
      (Nat.choose k m : ℝ) ^ (ε / (m : ℝ)) := by
    calc (Nat.choose k m : ℝ) * (Nat.choose k m : ℝ) ^ (-(1 - ε / (k : ℝ))) *
          (Nat.choose k m : ℝ) ^ ((ε / (m : ℝ)) * (1 - (m : ℝ) / (k : ℝ)))
        = (Nat.choose k m : ℝ) ^ (1 : ℝ) * (Nat.choose k m : ℝ) ^ (-(1 - ε / (k : ℝ))) *
          (Nat.choose k m : ℝ) ^ ((ε / (m : ℝ)) * (1 - (m : ℝ) / (k : ℝ))) := by
          rw [Real.rpow_one]
      _ = (Nat.choose k m : ℝ) ^ ((1 : ℝ) + -(1 - ε / (k : ℝ)) +
            (ε / (m : ℝ)) * (1 - (m : ℝ) / (k : ℝ))) := by
          rw [← Real.rpow_add hch_pos, ← Real.rpow_add hch_pos]
      _ = (Nat.choose k m : ℝ) ^ (ε / (m : ℝ)) := by
          congr 1; field_simp [hm_real.ne', hk_real.ne']; ring
  have hb5m_eq : (Nat.choose k m : ℝ) ^ (ε / (m : ℝ)) *
      ((m.factorial : ℝ) ^ (1 / (m : ℝ)) / (k.factorial : ℝ) ^ (1 / (k : ℝ))) ^ ε =
      b5mConst k m ε := by
    unfold b5mConst
    have hch_fac : (Nat.choose k m : ℝ) * (m.factorial : ℝ) =
        (k.factorial : ℝ) / ((k - m).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hmk
      have hkm_pos : (0 : ℝ) < ((k - m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hcast : (Nat.choose k m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) =
          (k.factorial : ℝ) := by exact_mod_cast hnat
      rw [eq_div_iff hkm_pos.ne']; exact hcast
    have h1 : (Nat.choose k m : ℝ) ^ (ε / (m : ℝ)) = ((Nat.choose k m : ℝ) ^ (1 / (m : ℝ))) ^ ε := by
      rw [← Real.rpow_mul hch_pos.le]; congr 1; ring
    rw [h1, ← Real.mul_rpow (Real.rpow_nonneg hch_pos.le _) (by positivity)]
    congr 1
    rw [mul_div_assoc', ← Real.mul_rpow hch_pos.le hmf_pos.le, hch_fac]
  calc (Nat.choose k m : ℝ) *
        ((Nat.choose k m : ℝ) ^ (-(1 - ε / (k : ℝ))) * U ^ (1 - ε / (k : ℝ)) *
          (((m.factorial : ℝ) ^ (1 / (m : ℝ)) / (k.factorial : ℝ) ^ (1 / (k : ℝ))) ^ ε *
            U ^ (ε / (k : ℝ)) *
            ((Nat.choose k m : ℝ) ^ ((ε / (m : ℝ)) * (1 - (m : ℝ) / (k : ℝ))) *
              (levelWeight k f) ^ ((ε / (m : ℝ)) * (1 - (m : ℝ) / (k : ℝ))))))
      = ((Nat.choose k m : ℝ) * (Nat.choose k m : ℝ) ^ (-(1 - ε / (k : ℝ))) *
          (Nat.choose k m : ℝ) ^ ((ε / (m : ℝ)) * (1 - (m : ℝ) / (k : ℝ)))) *
        ((m.factorial : ℝ) ^ (1 / (m : ℝ)) / (k.factorial : ℝ) ^ (1 / (k : ℝ))) ^ ε *
        (levelWeight k f) ^ ((ε / (m : ℝ)) * (1 - (m : ℝ) / (k : ℝ))) *
        (U ^ (1 - ε / (k : ℝ)) * U ^ (ε / (k : ℝ))) := by ring
    _ = b5mConst k m ε * (levelWeight k f) ^ ((ε / (m : ℝ)) * (1 - (m : ℝ) / (k : ℝ))) * U := by
        rw [hch_comb, hb5m_eq, hU_comb]

/-- Universal bound `b5mConst k m ε ≤ exp ε` for ALL `1 ≤ m ≤ k` and `ε ≥ 0`! -/
lemma b5mConst_le_exp {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) {ε : ℝ} (hε0 : 0 ≤ ε) :
    b5mConst k m ε ≤ Real.exp ε := by
  have hk_pos : 1 ≤ k := le_trans hm hmk
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hbase : ((k.factorial : ℝ) / ((k - m).factorial : ℝ)) ^ (1 / (m : ℝ)) /
      (k.factorial : ℝ) ^ (1 / (k : ℝ)) ≤ Real.exp 1 := by
    -- Numerator `= (∏_{j=k-m+1}^k j)^{1/m} ≤ k`:
    have hnum_le : (k.factorial : ℝ) / ((k - m).factorial : ℝ) ≤ (k : ℝ) ^ m := by
      have hdesc : (k.factorial : ℝ) / ((k - m).factorial : ℝ) = (Nat.descFactorial k m : ℝ) := by
        have h := Nat.factorial_mul_descFactorial hmk
        have hkm_pos : (0 : ℝ) < ((k - m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [div_eq_iff hkm_pos.ne']
        have h' : k.factorial = Nat.descFactorial k m * (k - m).factorial := by
          rw [mul_comm]; exact h.symm
        exact_mod_cast h'
      rw [hdesc]
      exact_mod_cast Nat.descFactorial_le_pow k m
    have hnum_rpow : ((k.factorial : ℝ) / ((k - m).factorial : ℝ)) ^ (1 / (m : ℝ)) ≤ (k : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hnum_le (by positivity : 0 ≤ 1 / (m : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_real.le, mul_one_div_cancel hm_real.ne',
        Real.rpow_one] at h
      exact h
    -- Denominator `(k!)^{1/k} ≥ k / e` from `pow_div_factorial_lt_exp` (already in `HomogeneousDerivativeBounds`):
    have hden_ge : (k : ℝ) / Real.exp 1 ≤ (k.factorial : ℝ) ^ (1 / (k : ℝ)) := by
      have hlt := pow_div_factorial_lt_exp hk_pos
      have hle : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
        rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) k)]
        have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have h1 : (k : ℝ) ^ k ≤ (k.factorial : ℝ) * Real.exp (k : ℝ) := by
          have := (div_lt_iff₀ hkf_pos).mp hlt
          linarith
        have h2 : Real.exp 1 ^ k = Real.exp (k : ℝ) := by
          rw [← Real.exp_nat_mul, mul_one]
        rw [h2]; exact h1
      have hpow := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ 1 / (k : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ) / Real.exp 1),
        mul_one_div_cancel hk_real.ne', Real.rpow_one] at hpow
      exact hpow
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) _)]
    calc ((k.factorial : ℝ) / ((k - m).factorial : ℝ)) ^ (1 / (m : ℝ))
        ≤ (k : ℝ) := hnum_rpow
      _ = Real.exp 1 * ((k : ℝ) / Real.exp 1) := by field_simp [(Real.exp_pos 1).ne']
      _ ≤ Real.exp 1 * (k.factorial : ℝ) ^ (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hden_ge (Real.exp_pos 1).le
  unfold b5mConst
  have h := Real.rpow_le_rpow (by positivity) hbase hε0
  rwa [← Real.exp_mul, one_mul] at h

/-- **Singleton Blei (`m = 1` specialization of `the corresponding analytic bound-m`):**
    `k ∑_{|S|=k} |f̂(S)|^{2 - 2ε/k} ≤ e^ε W_k(f)^{(1 - 1/k) ε} ∑_j (W_{j}^{(k)})^{1 - ε}`. -/
theorem thm_B5m_singleton {n k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Cube n → ℝ) :
    (k : ℝ) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, |fourierCoeff f S| ^ (2 - 2 * ε / (k : ℝ)) ≤
      Real.exp ε * (levelWeight k f) ^ (ε * (1 - 1 / (k : ℝ))) *
        ∑ j : Fin n, (levelMarginal k f {j}) ^ (1 - ε) := by
  have h := thm_B5m_hypergraph_shearer (n := n) (k := k) (m := 1) le_rfl hk hε0 (by simpa using hε1) f
  simp only [Nat.choose_one_right, Nat.cast_one, div_one, Finset.powersetCard_one,
    Finset.sum_map, Function.Embedding.coeFn_mk] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (b5mConst_le_exp le_rfl hk hε0.le)
      (Real.rpow_nonneg (levelWeight_nonneg k f) _))
    (sum_nonneg fun j _ => Real.rpow_nonneg (levelMarginal_nonneg k f {j}) _))

/-- **Pairwise Hypergraph Shearer (`m = 2` specialization of `the corresponding analytic bound-m`, exact ordered-pair form):**
    `k(k-1) ∑_{|S|=k} |f̂(S)|^{2 - 2ε/k} ≤ b5mConst k 2 ε * W_k(f)^{(ε/2)(1 - 2/k)} * ∑_{j ≠ ℓ} (W_{{j,ℓ}}^{(k)})^{1 - ε/2}`. -/
theorem thm_B5_pairwise_ordered {n k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (f : Cube n → ℝ) :
    ((k * (k - 1) : ℕ) : ℝ) *
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, |fourierCoeff f S| ^ (2 - 2 * ε / (k : ℝ)) ≤
      b5mConst k 2 ε * (levelWeight k f) ^ ((ε / 2) * (1 - 2 / (k : ℝ))) *
        ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) := by
  have h := thm_B5m_hypergraph_shearer (n := n) (k := k) (m := 2) (by norm_num) hk hε0
    (by simpa using hε2) f
  have hmul := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  have hch2 : (2 : ℝ) * (Nat.choose k 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
    have hnat : 2 * Nat.choose k 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    exact_mod_cast hnat
  have hdbl : (2 : ℝ) * ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
      (levelMarginal k f R) ^ (1 - ε / 2) =
      ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) := by
    let g : Finset (Fin n) → ℝ := fun R => (levelMarginal k f R) ^ (1 - ε / 2)
    have h1 : ∀ R ∈ (univ : Finset (Fin n)).powersetCard 2,
        (2 : ℝ) * g R = ∑ j ∈ R, ∑ ℓ ∈ R.erase j, g ({j, ℓ} : Finset (Fin n)) := by
      intro R hR
      have hRcard : R.card = 2 := (mem_powersetCard.mp hR).2
      have hpair : ∀ j ∈ R, ∀ ℓ ∈ R.erase j, ({j, ℓ} : Finset (Fin n)) = R := by
        intro j hj ℓ hℓ
        have hne : ℓ ≠ j := (mem_erase.mp hℓ).1
        have hsub : ({j, ℓ} : Finset (Fin n)) ⊆ R := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl; exact hj; exact (mem_erase.mp hℓ).2
        exact eq_of_subset_of_card_le hsub (by rw [card_pair hne.symm, hRcard])
      calc (2 : ℝ) * g R = ∑ j ∈ R, ∑ _ℓ ∈ R.erase j, g R := by
            have ha : ∀ j ∈ R, ∑ _ℓ ∈ R.erase j, g R = g R := fun j hj => by
              rw [sum_const, card_erase_of_mem hj, hRcard]; simp
            rw [sum_congr rfl ha, sum_const, hRcard, nsmul_eq_mul]; norm_cast
        _ = ∑ j ∈ R, ∑ ℓ ∈ R.erase j, g ({j, ℓ} : Finset (Fin n)) :=
            sum_congr rfl fun j hj => sum_congr rfl fun ℓ hℓ => by rw [hpair j hj ℓ hℓ]
    rw [mul_sum, sum_congr rfl h1]
    have hrew : ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
        ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, (if j ∈ R ∧ ℓ ∈ R then g ({j, ℓ} : Finset (Fin n)) else 0) =
        ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
          ∑ j ∈ R, ∑ ℓ ∈ R.erase j, g ({j, ℓ} : Finset (Fin n)) := by
      refine sum_congr rfl fun R _ => ?_
      have hin : ∀ j : Fin n,
          (∑ ℓ ∈ univ.erase j, if j ∈ R ∧ ℓ ∈ R then g ({j, ℓ} : Finset (Fin n)) else 0) =
            if j ∈ R then ∑ ℓ ∈ R.erase j, g ({j, ℓ} : Finset (Fin n)) else 0 := fun j => by
        by_cases hj : j ∈ R
        · simp only [hj, true_and, if_true]; rw [← sum_filter]; congr 1; ext ℓ; simp [and_comm]
        · simp [hj]
      simp_rw [hin]; rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [← hrew, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun ℓ hℓ => ?_
    have hne : ℓ ≠ j := (mem_erase.mp hℓ).1
    have hmem : ({j, ℓ} : Finset (Fin n)) ∈ (univ : Finset (Fin n)).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _, card_pair hne.symm⟩
    rw [sum_eq_single ({j, ℓ} : Finset (Fin n))]
    · simp [g]
    · intro R hR hRne
      rw [if_neg]; intro ⟨hjR, hℓR⟩; apply hRne
      have hsub : ({j, ℓ} : Finset (Fin n)) ⊆ R := by
        intro a ha; simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hne.symm, (mem_powersetCard.mp hR).2])).symm
    · intro hnot; exact absurd hmem hnot
  calc ((k * (k - 1) : ℕ) : ℝ) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, |fourierCoeff f S| ^ (2 - 2 * ε / (k : ℝ))
      = 2 * ((Nat.choose k 2 : ℝ) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, |fourierCoeff f S| ^ (2 - 2 * ε / (k : ℝ))) := by
        rw [← mul_assoc, hch2]
    _ ≤ 2 * (b5mConst k 2 ε * (levelWeight k f) ^ ((ε / (2 : ℕ)) * (1 - (2 : ℕ) / (k : ℝ))) *
          ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, (levelMarginal k f R) ^ (1 - ε / (2 : ℕ))) := hmul
    _ = b5mConst k 2 ε * (levelWeight k f) ^ ((ε / 2) * (1 - 2 / (k : ℝ))) *
          ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) := by
        push_cast at *
        rw [← hdbl]; ring

/-! ## Part V: the corresponding analytic bound & the corresponding analytic bound — Zero-Pole `k = 3` `SV-HFD`, Degree-3 & Degree-`d` `Conj 4.3` -/

/-- `uSingle j f(x) = x_j D_j f(x)` (removes bit `j` from Walsh indices while preserving `|D_j f|`). -/
noncomputable def uSingle {n : ℕ} (j : Fin n) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  bitSign (x j) * deriv j f x

/-- `uPair j ℓ f(x) = x_j x_ℓ D_j D_ℓ f(x)` (removes `{j, ℓ}` from Walsh indices while preserving `|D_j D_ℓ f|`). -/
noncomputable def uPair {n : ℕ} (j ℓ : Fin n) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  bitSign (x j) * bitSign (x ℓ) * deriv j (deriv ℓ f) x

lemma lpPow_uSingle {n : ℕ} (p : ℝ) (j : Fin n) (f : Cube n → ℝ) :
    lpPow p (uSingle j f) = lpPow p (deriv j f) := by
  unfold lpPow uSingle
  refine GrossLSICut.expect_congr fun x => ?_
  rw [abs_mul, abs_bitSign, one_mul]

lemma lpPow_uPair {n : ℕ} (r : ℝ) (j ℓ : Fin n) (f : Cube n → ℝ) :
    lpPow r (uPair j ℓ f) = lpPow r (deriv j (deriv ℓ f)) := by
  unfold lpPow uPair
  refine GrossLSICut.expect_congr fun x => ?_
  rw [abs_mul, abs_mul, abs_bitSign, abs_bitSign, one_mul, one_mul]

lemma fourierCoeff_uSingle {n : ℕ} (j : Fin n) (f : Cube n → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (uSingle j f) T = if j ∉ T then fourierCoeff f (insert j T) else 0 := by
  unfold GrossLSICut.fourierCoeff uSingle
  by_cases hj : j ∈ T
  · rw [if_neg (not_not.mpr hj)]
    have hmul : ∀ x : Cube n, bitSign (x j) * deriv j f x * walsh T x =
        deriv j f x * walsh (T.erase j) x := fun x => by
      have hw : walsh T x = bitSign (x j) * walsh (T.erase j) x := by
        have := walsh_insert (notMem_erase j T) x
        rwa [insert_erase hj] at this
      rw [hw]
      calc bitSign (x j) * deriv j f x * (bitSign (x j) * walsh (T.erase j) x)
          = (bitSign (x j) * bitSign (x j)) * (deriv j f x * walsh (T.erase j) x) := by ring
        _ = deriv j f x * walsh (T.erase j) x := by rw [bitSign_mul_self, one_mul]
    rw [GrossLSICut.expect_congr hmul]
    have h := fourierCoeff_deriv j f (T.erase j)
    rw [if_neg (notMem_erase j T)] at h
    exact h
  · rw [if_pos hj]
    have hmul : ∀ x : Cube n, bitSign (x j) * deriv j f x * walsh T x =
        deriv j f x * walsh (insert j T) x := fun x => by
      rw [walsh_insert hj]; ring
    rw [GrossLSICut.expect_congr hmul]
    have h := fourierCoeff_deriv j f (insert j T)
    rw [if_pos (mem_insert_self j T)] at h
    exact h

lemma fourierCoeff_uPair {n : ℕ} {j ℓ : Fin n} (hjl : j ≠ ℓ) (f : Cube n → ℝ)
    (T : Finset (Fin n)) :
    fourierCoeff (uPair j ℓ f) T =
      if j ∉ T ∧ ℓ ∉ T then fourierCoeff f (insert j (insert ℓ T)) else 0 := by
  have hu : uPair j ℓ f = uSingle j (uSingle ℓ f) := by
    funext x
    unfold uPair uSingle
    have hcomm : deriv j (fun y => bitSign (y ℓ) * deriv ℓ f y) x =
        bitSign (x ℓ) * deriv j (deriv ℓ f) x := by
      change (bitSign (x ℓ) * deriv ℓ f x - bitSign (flipCoord x j ℓ) * deriv ℓ f (flipCoord x j)) / 2 =
        bitSign (x ℓ) * ((deriv ℓ f x - deriv ℓ f (flipCoord x j)) / 2)
      rw [flipCoord_apply_ne x hjl.symm]
      ring
    rw [hcomm]; ring
  rw [hu, fourierCoeff_uSingle]
  by_cases hj : j ∈ T
  · simp [hj]
  · rw [if_pos hj, fourierCoeff_uSingle]
    by_cases hℓ : ℓ ∈ T
    · have hℓ' : ℓ ∈ insert j T := mem_insert_of_mem hℓ
      simp [hj, hℓ, hℓ']
    · have hℓ' : ℓ ∉ insert j T := by simp [hjl.symm, hℓ]
      rw [if_pos hℓ', if_pos ⟨hj, hℓ⟩, insert_comm]

lemma sum_sq_fourierCoeff_uSingle {n k : ℕ} (hk : 1 ≤ k) (j : Fin n) (f : Cube n → ℝ) :
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard (k - 1), (fourierCoeff (uSingle j f) T) ^ 2 =
      levelMarginal k f {j} := by
  unfold levelMarginal
  simp_rw [fourierCoeff_uSingle]
  have h1 : ∑ T ∈ (univ : Finset (Fin n)).powersetCard (k - 1),
      (if j ∉ T then fourierCoeff f (insert j T) else 0) ^ 2 =
      ∑ T ∈ ((univ : Finset (Fin n)).powersetCard (k - 1)).filter (fun T => j ∉ T),
        (fourierCoeff f (insert j T)) ^ 2 := by
    rw [sum_filter]; refine sum_congr rfl fun T _ => by split_ifs <;> simp
  rw [h1]
  refine Finset.sum_nbij' (fun T => insert j T) (fun S => S.erase j) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, singleton_subset_iff,
      mem_insert, true_or, and_true] at hT ⊢
    rw [card_insert_of_notMem hT.2, hT.1, Nat.sub_add_cancel hk]
  · intro S hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, singleton_subset_iff,
      mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true] at hS ⊢
    rw [card_erase_of_mem hS.2, hS.1]
  · intro T hT; exact erase_insert (mem_filter.mp hT).2
  · intro S hS; exact insert_erase (singleton_subset_iff.mp (mem_filter.mp hS).2)
  · intro _ _; rfl

lemma sum_sq_fourierCoeff_uPair {n k : ℕ} (hk : 2 ≤ k) {j ℓ : Fin n} (hjl : j ≠ ℓ)
    (f : Cube n → ℝ) :
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard (k - 2), (fourierCoeff (uPair j ℓ f) T) ^ 2 =
      levelMarginal k f ({j, ℓ} : Finset (Fin n)) := by
  unfold levelMarginal
  simp_rw [fourierCoeff_uPair hjl]
  have h1 : ∑ T ∈ (univ : Finset (Fin n)).powersetCard (k - 2),
      (if j ∉ T ∧ ℓ ∉ T then fourierCoeff f (insert j (insert ℓ T)) else 0) ^ 2 =
      ∑ T ∈ ((univ : Finset (Fin n)).powersetCard (k - 2)).filter (fun T => j ∉ T ∧ ℓ ∉ T),
        (fourierCoeff f (insert j (insert ℓ T))) ^ 2 := by
    rw [sum_filter]; refine sum_congr rfl fun T _ => by split_ifs <;> simp
  rw [h1]
  refine Finset.sum_nbij' (fun T => insert j (insert ℓ T)) (fun S => (S.erase j).erase ℓ)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hTm := mem_filter.mp hT
    have hTcard : T.card = k - 2 := (mem_powersetCard.mp hTm.1).2
    have hjT : j ∉ insert ℓ T := by simp [hjl, hTm.2.1]
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [card_insert_of_notMem hjT, card_insert_of_notMem hTm.2.2, hTcard]; omega
    · intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
  · intro S hS
    have hSm := mem_filter.mp hS
    have hScard : S.card = k := (mem_powersetCard.mp hSm.1).2
    have hjS : j ∈ S := hSm.2 (mem_insert_self j {ℓ})
    have hℓS : ℓ ∈ S := hSm.2 (mem_insert_of_mem (mem_singleton_self ℓ))
    have hℓSe : ℓ ∈ S.erase j := mem_erase.mpr ⟨hjl.symm, hℓS⟩
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [card_erase_of_mem hℓSe, card_erase_of_mem hjS, hScard]; omega
    · intro h; exact (mem_erase.mp (erase_subset ℓ (S.erase j) h)).1 rfl
    · exact notMem_erase ℓ (S.erase j)
  · intro T hT
    have hTm := (mem_filter.mp hT).2
    have hjT : j ∉ insert ℓ T := by simp [hjl, hTm.1]
    rw [erase_insert hjT, erase_insert hTm.2]
  · intro S hS
    have hSm := (mem_filter.mp hS).2
    have hjS : j ∈ S := hSm (mem_insert_self j {ℓ})
    have hℓS : ℓ ∈ S := hSm (mem_insert_of_mem (mem_singleton_self ℓ))
    have hℓSe : ℓ ∈ S.erase j := mem_erase.mpr ⟨hjl.symm, hℓS⟩
    rw [insert_erase hℓSe, insert_erase hjS]
  · intro _ _; rfl

/-- Elementary `L^4`-Khintchine projection bound for degree `1` (`ZERO pole at ε = 1/2`):
    For EVERY `u : Q_n → ℝ` and EVERY `ε ∈ (0, 1/2]` (`r = 2 - ε`),
    `(∑_{|S|=1} û(S)^2)^{r/2} ≤ 3^{ε/2} ‖u‖_r^r`. -/
lemma deg1_projection_Lr_khintchine {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (u : Cube n → ℝ) :
    let r := 2 - ε
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, (fourierCoeff u S) ^ 2) ^ (r / 2) ≤
      (3 : ℝ) ^ (ε / 2) * lpPow r u := by
  intro r
  have hr0 : 0 < r := by dsimp [r]; linarith
  -- Degree-1 projection `g(x) = ∑_{|S|=1} û(S) χ_S(x)`:
  let g : Cube n → ℝ := fun x =>
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, fourierCoeff u S * walsh S x
  have hg_coeff : ∀ S : Finset (Fin n),
      fourierCoeff g S = if S.card = 1 then fourierCoeff u S else 0 := by
    intro S
    unfold GrossLSICut.fourierCoeff
    dsimp [g]
    have h1 : expect (fun x =>
        (∑ T ∈ (univ : Finset (Fin n)).powersetCard 1, fourierCoeff u T * walsh T x) * walsh S x) =
        ∑ T ∈ (univ : Finset (Fin n)).powersetCard 1,
          fourierCoeff u T * expect (fun x => walsh T x * walsh S x) := by
      calc _ = expect (fun x => ∑ T ∈ (univ : Finset (Fin n)).powersetCard 1,
              fourierCoeff u T * (walsh T x * walsh S x)) := by
            refine GrossLSICut.expect_congr fun x => ?_
            rw [sum_mul]; refine sum_congr rfl fun T _ => by ring
        _ = ∑ T ∈ (univ : Finset (Fin n)).powersetCard 1,
              expect (fun x => fourierCoeff u T * (walsh T x * walsh S x)) := expect_sum _ _
        _ = _ := sum_congr rfl fun T _ => expect_const_mul _ _
    rw [h1]
    simp_rw [walsh_orthonormal]
    by_cases hS : S.card = 1
    · have hmem : S ∈ (univ : Finset (Fin n)).powersetCard 1 :=
        mem_powersetCard.mpr ⟨subset_univ _, hS⟩
      rw [if_pos hS, sum_eq_single S]
      · simp [GrossLSICut.fourierCoeff]
      · intro T _ hTS; simp [hTS]
      · intro hnot; exact absurd hmem hnot
    · rw [if_neg hS]
      refine sum_eq_zero fun T hT => ?_
      have hne : T ≠ S := fun h => hS (h ▸ (mem_powersetCard.mp hT).2)
      simp [hne]
  have hg_homog : IsHomog 1 g := fun S hS => by rw [hg_coeff, if_neg hS]
  have hEg2 : expect (fun x => (g x) ^ 2) =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, (fourierCoeff u S) ^ 2 := by
    rw [← parseval g]
    simp_rw [hg_coeff]
    have hfilt : ∑ S : Finset (Fin n), (if S.card = 1 then fourierCoeff u S else 0) ^ 2 =
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 1), (fourierCoeff u S) ^ 2 := by
      rw [sum_filter]; refine sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [hfilt]; congr 1; ext S; simp [mem_powersetCard]
  have hinner : expect (fun x => (g x) ^ 2) = expect (fun x => u x * g x) := by
    rw [plancherel u g, hEg2]
    simp_rw [hg_coeff]
    have hfilt : ∑ S : Finset (Fin n), fourierCoeff u S * (if S.card = 1 then fourierCoeff u S else 0) =
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 1), (fourierCoeff u S) ^ 2 := by
      rw [sum_filter]; refine sum_congr rfl fun S _ => by split_ifs <;> ring
    rw [hfilt]; congr 1; ext S; simp [mem_powersetCard]
  have h4 := (deg1_khintchine_fourth_moment hg_homog).1
  rw [← hEg2]
  have hEg2_nn : 0 ≤ expect (fun x => (g x) ^ 2) := expect_nonneg fun _ => sq_nonneg _
  rcases eq_or_lt_of_le hEg2_nn with hzero | hpos
  · rw [← hzero, Real.zero_rpow (by positivity : r / 2 ≠ 0)]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (lpPow_nonneg r u)
  · -- 3-way Hölder via two calls to `finset_holder_rpow`:
    -- `𝔼[|u| * |g|] ≤ (𝔼[|u|^r])^{1/r} * (𝔼[g^2])^{(2 - 3ε)/(2r)} * (𝔼[g^4])^{ε/(2r)}`
    have hθ1_0 : 0 < 1 / r := by positivity
    have hθ1_1 : 1 / r < 1 := by rw [div_lt_one hr0]; dsimp [r]; linarith
    have h1mθ1 : 1 - 1 / r = (1 - ε) / r := by
      dsimp [r]; field_simp [show 2 - ε ≠ 0 by linarith]; ring
    have hθ2_0 : 0 < (2 - 3 * ε) / (2 * (1 - ε)) := by
      have : 0 < 2 - 3 * ε := by linarith
      have : 0 < 1 - ε := by linarith
      positivity
    have hθ2_1 : (2 - 3 * ε) / (2 * (1 - ε)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have h1mθ2 : 1 - (2 - 3 * ε) / (2 * (1 - ε)) = ε / (2 * (1 - ε)) := by
      field_simp [show 1 - ε ≠ 0 by linarith]; ring
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    -- First Hölder `(r, r/(r-1))`: `𝔼[|u|*|g|] ≤ (𝔼[|u|^r])^{1/r} * (𝔼[|g|^{r/(1-ε)}])^{(1-ε)/r}`
    have hhold1 : expect (fun x => |u x| * |g x|) ≤
        (lpPow r u) ^ (1 / r) * (expect (fun x => |g x| ^ (r / (1 - ε)))) ^ ((1 - ε) / r) := by
      have hh := finset_holder_rpow (univ : Finset (Cube n))
        (a := fun x => |u x| ^ r) (b := fun x => |g x| ^ (r / (1 - ε)))
        (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hθ1_0 hθ1_1
      have hrew : ∀ x : Cube n,
          (|u x| ^ r) ^ (1 / r) * (|g x| ^ (r / (1 - ε))) ^ (1 - 1 / r) = |u x| * |g x| := fun x => by
        rw [h1mθ1, ← Real.rpow_mul (abs_nonneg (u x)), ← Real.rpow_mul (abs_nonneg (g x)),
          mul_one_div_cancel hr0.ne',
          show r / (1 - ε) * ((1 - ε) / r) = 1 by field_simp [hr0.ne', show 1 - ε ≠ 0 by linarith],
          Real.rpow_one, Real.rpow_one]
      rw [sum_congr rfl fun x _ => hrew x, h1mθ1] at hh
      unfold lpPow GrossLSICut.expect
      rw [Real.div_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) h2n.le,
        Real.div_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) h2n.le,
        div_mul_div_comm, ← Real.rpow_add h2n,
        show 1 / r + (1 - ε) / r = 1 by dsimp [r]; field_simp [show 2 - ε ≠ 0 by linarith]; ring,
        Real.rpow_one]
      exact div_le_div_of_nonneg_right hh h2n.le
    -- Second Hölder: `𝔼[|g|^{r/(1-ε)}] ≤ (𝔼[g^2])^{(2-3ε)/(2(1-ε))} * (𝔼[g^4])^{ε/(2(1-ε))}`
    have hhold2 : expect (fun x => |g x| ^ (r / (1 - ε))) ≤
        (expect (fun x => (g x) ^ 2)) ^ ((2 - 3 * ε) / (2 * (1 - ε))) *
        (expect (fun x => (g x) ^ 4)) ^ (ε / (2 * (1 - ε))) := by
      have hh := finset_holder_rpow (univ : Finset (Cube n))
        (a := fun x => (g x) ^ 2) (b := fun x => (g x) ^ 4)
        (fun _ _ => sq_nonneg _) (fun _ _ => by positivity) hθ2_0 hθ2_1
      have hrew : ∀ x : Cube n,
          ((g x) ^ 2) ^ ((2 - 3 * ε) / (2 * (1 - ε))) * ((g x) ^ 4) ^ (1 - (2 - 3 * ε) / (2 * (1 - ε))) =
            |g x| ^ (r / (1 - ε)) := fun x => by
        rw [h1mθ2]
        rcases eq_or_lt_of_le (abs_nonneg (g x)) with h0 | hgp
        · have hg0 : g x = 0 := abs_eq_zero.mp h0.symm
          have h1me : 0 < 1 - ε := by linarith
          have hr_div : r / (1 - ε) ≠ 0 := by positivity
          rw [hg0]; simp [Real.zero_rpow hθ2_0.ne', Real.zero_rpow hr_div]
        · have h2 : (g x) ^ 2 = |g x| ^ (2 : ℝ) := by rw [← sq_abs, Real.rpow_two]
          have h4 : (g x) ^ 4 = |g x| ^ (4 : ℝ) := by
            rw [show (g x) ^ 4 = |g x| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
              ← Real.rpow_natCast]; norm_num
          rw [h2, h4, ← Real.rpow_mul hgp.le, ← Real.rpow_mul hgp.le, ← Real.rpow_add hgp]
          congr 1; dsimp [r]; field_simp [show 1 - ε ≠ 0 by linarith]; ring
      rw [sum_congr rfl fun x _ => hrew x, h1mθ2] at hh
      unfold GrossLSICut.expect
      rw [Real.div_rpow (sum_nonneg fun _ _ => sq_nonneg _) h2n.le,
        Real.div_rpow (sum_nonneg fun _ _ => by positivity) h2n.le,
        div_mul_div_comm, ← Real.rpow_add h2n,
        show (2 - 3 * ε) / (2 * (1 - ε)) + ε / (2 * (1 - ε)) = 1 by
          field_simp [show 1 - ε ≠ 0 by linarith]; ring,
        Real.rpow_one]
      exact div_le_div_of_nonneg_right hh h2n.le
    -- Combine `hhold1`, `hhold2`, and `h4`:
    have hstep1 : expect (fun x => (g x) ^ 2) ≤ expect (fun x => |u x| * |g x|) := by
      rw [hinner]; exact expect_mono fun x => by rw [← abs_mul]; exact le_abs_self _
    have hstep2 : (expect (fun x => |g x| ^ (r / (1 - ε)))) ^ ((1 - ε) / r) ≤
        (3 : ℝ) ^ (ε / (2 * r)) * (expect (fun x => (g x) ^ 2)) ^ ((1 : ℝ) / 2) := by
      have h1me : 0 < 1 - ε := by linarith
      have h4p := Real.rpow_le_rpow (expect_nonneg fun _ => by positivity) h4
        (show 0 ≤ ε / (2 * (1 - ε)) by positivity)
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul hEg2_nn] at h4p
      have hcomb := hhold2.trans (mul_le_mul_of_nonneg_left h4p (Real.rpow_nonneg hEg2_nn _))
      have hpow := Real.rpow_le_rpow (expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        hcomb (show 0 ≤ (1 - ε) / r by positivity)
      rw [Real.mul_rpow (Real.rpow_nonneg hEg2_nn _)
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hEg2_nn _)),
        Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hEg2_nn _),
        ← Real.rpow_mul hEg2_nn, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_mul hEg2_nn] at hpow
      refine hpow.trans (le_of_eq ?_)
      have he3 : ε / (2 * (1 - ε)) * ((1 - ε) / r) = ε / (2 * r) := by
        field_simp [hr0.ne', show 1 - ε ≠ 0 by linarith]
      rw [he3]
      calc (expect (fun x => (g x) ^ 2)) ^ ((2 - 3 * ε) / (2 * (1 - ε)) * ((1 - ε) / r)) *
            ((3 : ℝ) ^ (ε / (2 * r)) *
              (expect (fun x => (g x) ^ 2)) ^ ((2 : ℕ) * (ε / (2 * (1 - ε))) * ((1 - ε) / r)))
          = (3 : ℝ) ^ (ε / (2 * r)) *
            ((expect (fun x => (g x) ^ 2)) ^ ((2 - 3 * ε) / (2 * (1 - ε)) * ((1 - ε) / r)) *
              (expect (fun x => (g x) ^ 2)) ^ ((2 : ℕ) * (ε / (2 * (1 - ε))) * ((1 - ε) / r))) := by
            ring
        _ = (3 : ℝ) ^ (ε / (2 * r)) * (expect (fun x => (g x) ^ 2)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hpos]
            congr 2; push_cast; dsimp [r]
            field_simp [show 1 - ε ≠ 0 by linarith, show 2 - ε ≠ 0 by linarith]; ring
    have hmain : expect (fun x => (g x) ^ 2) ≤
        ((3 : ℝ) ^ (ε / (2 * r)) * (lpPow r u) ^ (1 / r)) *
          (expect (fun x => (g x) ^ 2)) ^ ((1 : ℝ) / 2) := by
      calc expect (fun x => (g x) ^ 2)
          ≤ (lpPow r u) ^ (1 / r) * (expect (fun x => |g x| ^ (r / (1 - ε)))) ^ ((1 - ε) / r) :=
            hstep1.trans hhold1
        _ ≤ (lpPow r u) ^ (1 / r) *
              ((3 : ℝ) ^ (ε / (2 * r)) * (expect (fun x => (g x) ^ 2)) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg (lpPow_nonneg r u) _)
        _ = _ := by ring
    -- Divide by `(𝔼[g^2])^{1/2} > 0` and raise to power `r`:
    have hhalf_pos : 0 < (expect (fun x => (g x) ^ 2)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_pos_of_pos hpos _
    have hhalf_sq : (expect (fun x => (g x) ^ 2)) ^ ((1 : ℝ) / 2) *
        (expect (fun x => (g x) ^ 2)) ^ ((1 : ℝ) / 2) = expect (fun x => (g x) ^ 2) := by
      rw [← Real.rpow_add hpos]; norm_num
    have hdiv : (expect (fun x => (g x) ^ 2)) ^ ((1 : ℝ) / 2) ≤
        (3 : ℝ) ^ (ε / (2 * r)) * (lpPow r u) ^ (1 / r) := by nlinarith
    have hrpow := Real.rpow_le_rpow hhalf_pos.le hdiv hr0.le
    rw [← Real.rpow_mul hEg2_nn,
      Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (lpPow_nonneg r u) _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_mul (lpPow_nonneg r u),
      show (1 : ℝ) / 2 * r = r / 2 by ring,
      show ε / (2 * r) * r = ε / 2 by field_simp [hr0.ne'],
      one_div_mul_cancel hr0.ne', Real.rpow_one] at hrpow
    exact hrpow

/-- **the corresponding analytic bound (Zero-Pole Non-Homogeneous `k = 3` `SV-HFD` — Valid All the Way to `ε = 1/2`!):**
    For EVERY `f : Q_n → [-1, 1]` and EVERY `ε ∈ (0, 1/2]`:
    `6(3 - ε) ∑_{|S|=3} |f̂(S)|^{2 - 2ε/3} ≤ (3 - ε) * b5mConst 3 2 ε * 3^{ε/2} * W_3(f)^{ε/6} * A(ε) * E(f)`. -/
theorem thm_B6_k3_zero_pole_sv_hfd {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    6 * (3 - ε) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 3, |fourierCoeff f S| ^ (2 - 2 * ε / 3) ≤
      (3 - ε) * b5mConst 3 2 ε * (3 : ℝ) ^ (ε / 2) * (levelWeight 3 f) ^ (ε / 6) *
        b3Const ε * svEnergy ε f := by
  have hεlt1 : ε < 1 := by linarith
  have hb5 := thm_B5_pairwise_ordered (n := n) (k := 3) (by norm_num) hε0 (by linarith) f
  have hkh : ∀ j : Fin n, ∀ ℓ ∈ univ.erase j,
      (levelMarginal 3 f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) ≤
        (3 : ℝ) ^ (ε / 2) * lpPow (2 - ε) (deriv j (deriv ℓ f)) := by
    intro j ℓ hℓ
    have hjl : j ≠ ℓ := (mem_erase.mp hℓ).1.symm
    have h := deg1_projection_Lr_khintchine hε0 hε1 (uPair j ℓ f)
    dsimp only at h
    rw [lpPow_uPair, sum_sq_fourierCoeff_uPair (k := 3) (by norm_num) hjl f] at h
    simpa [show (2 - ε) / 2 = 1 - ε / 2 by ring] using h
  have hsum_kh : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
      (levelMarginal 3 f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) ≤
      (3 : ℝ) ^ (ε / 2) * (b3Const ε * svEnergy ε f) := by
    have h1 : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
        (levelMarginal 3 f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) ≤
        ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
          (3 : ℝ) ^ (ε / 2) * lpPow (2 - ε) (deriv j (deriv ℓ f)) :=
      sum_le_sum fun j _ => sum_le_sum fun ℓ hℓ => hkh j ℓ hℓ
    simp_rw [← mul_sum] at h1
    have hsub : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, lpPow (2 - ε) (deriv j (deriv ℓ f)) ≤
        b3Const ε * svEnergy ε f := by
      have hle : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, lpPow (2 - ε) (deriv j (deriv ℓ f)) ≤
          ∑ j : Fin n, ∑ ℓ : Fin n, lpPow (2 - ε) (deriv j (deriv ℓ f)) :=
        sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun _ _ _ => lpPow_nonneg _ _
      exact hle.trans (thm_B3c_hessian_Lr hε0 hε1 hf)
    exact h1.trans (mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg (by norm_num) _))
  have hcomb : 6 * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 3, |fourierCoeff f S| ^ (2 - 2 * ε / 3) ≤
      b5mConst 3 2 ε * (3 : ℝ) ^ (ε / 2) * (levelWeight 3 f) ^ (ε / 6) * b3Const ε * svEnergy ε f := by
    have hstep := hb5.trans (mul_le_mul_of_nonneg_left hsum_kh
      (mul_nonneg (by unfold b5mConst; positivity) (Real.rpow_nonneg (levelWeight_nonneg 3 f) _)))
    have hexp : (ε / 2) * (1 - 2 / (3 : ℝ)) = ε / 6 := by ring
    push_cast at hstep
    rw [hexp] at hstep
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 3 - ε by linarith)
  linarith

/-- **the corresponding analytic bound (All-Degree Unconditional `Q_n` `SV-HFD` Shell Bound, `k ≥ 2`):**
    For EVERY `k ≥ 2`, EVERY `f : Q_n → [-1, 1]`, and EVERY `ε ∈ (0, 1/2]`:
    `k(k - 1) ∑_{|S|=k} |f̂(S)|^{2 - 2ε/k} ≤ e^ε * (1 - ε)^{-(2 - ε)(k - 2)/2} * A(ε) * W_k(f)^{(ε/2)(1 - 2/k)} * E(f)`. -/
theorem thm_B4_all_degree_sv_hfd {n k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ((k * (k - 1) : ℕ) : ℝ) *
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, |fourierCoeff f S| ^ (2 - 2 * ε / (k : ℝ)) ≤
      Real.exp ε * (1 - ε) ^ (-((2 - ε) * ((k - 2 : ℕ) : ℝ)) / 2) * b3Const ε *
        (levelWeight k f) ^ ((ε / 2) * (1 - 2 / (k : ℝ))) * svEnergy ε f := by
  have hb5 := thm_B5_pairwise_ordered hk hε0 (by linarith) f
  have hbb : ∀ j : Fin n, ∀ ℓ ∈ univ.erase j,
      (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) ≤
        (1 - ε) ^ (-((2 - ε) * ((k - 2 : ℕ) : ℝ)) / 2) * lpPow (2 - ε) (deriv j (deriv ℓ f)) := by
    intro j ℓ hℓ
    have hjl : j ≠ ℓ := (mem_erase.mp hℓ).1.symm
    have h := bonami_beckner_deg_level (k - 2) (r := 2 - ε) (by linarith) (by linarith) (uPair j ℓ f)
    rw [lpPow_uPair, sum_sq_fourierCoeff_uPair hk hjl f] at h
    simpa [show (2 - ε) / 2 = 1 - ε / 2 by ring, show (2 - ε) - 1 = 1 - ε by ring] using h
  have hsum_bb : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
      (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) ≤
      (1 - ε) ^ (-((2 - ε) * ((k - 2 : ℕ) : ℝ)) / 2) * (b3Const ε * svEnergy ε f) := by
    have h1 : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
        (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) ≤
        ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
          (1 - ε) ^ (-((2 - ε) * ((k - 2 : ℕ) : ℝ)) / 2) * lpPow (2 - ε) (deriv j (deriv ℓ f)) :=
      sum_le_sum fun j _ => sum_le_sum fun ℓ hℓ => hbb j ℓ hℓ
    simp_rw [← mul_sum] at h1
    have hsub : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, lpPow (2 - ε) (deriv j (deriv ℓ f)) ≤
        b3Const ε * svEnergy ε f := by
      have hle : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, lpPow (2 - ε) (deriv j (deriv ℓ f)) ≤
          ∑ j : Fin n, ∑ ℓ : Fin n, lpPow (2 - ε) (deriv j (deriv ℓ f)) :=
        sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun _ _ _ => lpPow_nonneg _ _
      exact hle.trans (thm_B3c_hessian_Lr hε0 hε1 hf)
    exact h1.trans (mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg (by linarith) _))
  have hb5_exp : b5mConst k 2 ε ≤ Real.exp ε := b5mConst_le_exp (by norm_num) hk hε0.le
  have hstep1 := hb5.trans (mul_le_mul_of_nonneg_left hsum_bb
    (mul_nonneg (by unfold b5mConst; positivity) (Real.rpow_nonneg (levelWeight_nonneg k f) _)))
  have hstep2 : b5mConst k 2 ε * (levelWeight k f) ^ ((ε / 2) * (1 - 2 / (k : ℝ))) *
      ((1 - ε) ^ (-((2 - ε) * ((k - 2 : ℕ) : ℝ)) / 2) * (b3Const ε * svEnergy ε f)) ≤
      Real.exp ε * (levelWeight k f) ^ ((ε / 2) * (1 - 2 / (k : ℝ))) *
      ((1 - ε) ^ (-((2 - ε) * ((k - 2 : ℕ) : ℝ)) / 2) * (b3Const ε * svEnergy ε f)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb5_exp
      (Real.rpow_nonneg (levelWeight_nonneg k f) _))
      (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (mul_nonneg (b3Const_pos (by linarith)).le (svEnergy_nonneg ε f)))
  linarith

/-- Conjecture 4.3 functional `ℳ_ε(f) = ∑_{S ≠ ∅} |S| |f̂(S)|^{2 - 2ε/|S|}`. -/
noncomputable def mFunctional {n : ℕ} (ε : ℝ) (f : Cube n → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
    (S.card : ℝ) * |fourierCoeff f S| ^ (2 - 2 * ε / (S.card : ℝ))

/-- Negative heat-flow derivative of `ℳ_ε(f)`:
    `-(d/dt) ℳ_ε(P_t f) = 2 ∑_{S ≠ ∅} |S|(|S| - ε) |f̂_t(S)|^{2 - 2ε/|S|}`. -/
noncomputable def mFunctionalDeriv {n : ℕ} (ε : ℝ) (f : Cube n → ℝ) : ℝ :=
  2 * ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
    (S.card : ℝ) * ((S.card : ℝ) - ε) * |fourierCoeff f S| ^ (2 - 2 * ε / (S.card : ℝ))

lemma fourierCoeff_heatOp_rpow {n : ℕ} {ε : ℝ} (f : Cube n → ℝ)
    {S : Finset (Fin n)} (hS : S ≠ ∅) (t : ℝ) :
    |fourierCoeff (heatOp t f) S| ^ (2 - 2 * ε / (S.card : ℝ)) =
      Real.exp (-2 * ((S.card : ℝ) - ε) * t) * |fourierCoeff f S| ^ (2 - 2 * ε / (S.card : ℝ)) := by
  have hcard : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
  unfold heatOp
  rw [fourierCoeff_noiseOp, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
    ← Real.exp_nat_mul, Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _), ← Real.exp_mul]
  congr 2
  field_simp [hcard.ne']

lemma hasDerivAt_mFunctional_heat {n : ℕ} (ε : ℝ) (f : Cube n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => mFunctional ε (heatOp s f)) (-mFunctionalDeriv ε (heatOp t f)) t := by
  unfold mFunctional mFunctionalDeriv
  have hfun : (fun s => ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
      (S.card : ℝ) * |fourierCoeff (heatOp s f) S| ^ (2 - 2 * ε / (S.card : ℝ))) =
      fun s => ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        ((S.card : ℝ) * |fourierCoeff f S| ^ (2 - 2 * ε / (S.card : ℝ))) *
          Real.exp (-2 * ((S.card : ℝ) - ε) * s) := by
    funext s
    refine sum_congr rfl fun S hS => ?_
    rw [fourierCoeff_heatOp_rpow f (mem_erase.mp hS).1 s]; ring
  rw [hfun]
  have hsum : HasDerivAt
      (fun s => ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        ((S.card : ℝ) * |fourierCoeff f S| ^ (2 - 2 * ε / (S.card : ℝ))) *
          Real.exp (-2 * ((S.card : ℝ) - ε) * s))
      (∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        ((S.card : ℝ) * |fourierCoeff f S| ^ (2 - 2 * ε / (S.card : ℝ))) *
          (Real.exp (-2 * ((S.card : ℝ) - ε) * t) * (-2 * ((S.card : ℝ) - ε)))) t := by
    refine HasDerivAt.fun_sum fun S _ => ?_
    have h1 : HasDerivAt (fun s => -2 * ((S.card : ℝ) - ε) * s) (-2 * ((S.card : ℝ) - ε)) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * ((S.card : ℝ) - ε))
    exact h1.exp.const_mul _
  refine hsum.congr_deriv ?_
  rw [← neg_mul, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [fourierCoeff_heatOp_rpow f (mem_erase.mp hS).1 t]; ring

lemma tendsto_mFunctional_heat {n : ℕ} {ε : ℝ} (hε1 : ε < 1) (f : Cube n → ℝ) :
    Filter.Tendsto (fun t : ℝ => mFunctional ε (heatOp t f)) Filter.atTop (nhds 0) := by
  have hrew : (fun t : ℝ => mFunctional ε (heatOp t f)) =
      fun t => ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        ((S.card : ℝ) * |fourierCoeff f S| ^ (2 - 2 * ε / (S.card : ℝ))) *
          Real.exp (-2 * ((S.card : ℝ) - ε) * t) := by
    funext t; unfold mFunctional
    refine sum_congr rfl fun S hS => ?_
    rw [fourierCoeff_heatOp_rpow f (mem_erase.mp hS).1 t]; ring
  rw [hrew]
  have h0 : (0 : ℝ) = ∑ _S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_finsetSum _ fun S hS => ?_
  have hcard1 : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1))
  have hrate : 0 < 2 * ((S.card : ℝ) - ε) := by linarith
  have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-2 * ((S.card : ℝ) - ε) * t))
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun t : ℝ => -(2 * ((S.card : ℝ) - ε) * t))
        Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hrate Filter.tendsto_id)
    have h := Real.tendsto_exp_atBot.comp hmul
    simpa [Function.comp_def, neg_mul] using h
  simpa using hexp.const_mul ((S.card : ℝ) * |fourierCoeff f S| ^ (2 - 2 * ε / (S.card : ℝ)))

lemma tendsto_derivEnergy_heat {n : ℕ} {ε : ℝ} (hε1 : ε < 1) (f : Cube n → ℝ) (t₀ : ℝ) :
    Filter.Tendsto (fun t : ℝ => derivEnergy (2 - 2 * ε) (heatOp (t - t₀) f)) Filter.atTop (nhds 0) := by
  have hp0 : 0 < 2 - 2 * ε := by linarith
  unfold derivEnergy lpPow GrossLSICut.expect
  have h0 : (0 : ℝ) = ∑ _i : Fin n, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hdiv0 : (0 : ℝ) = (∑ _x : Cube n, (0 : ℝ)) / (2 : ℝ) ^ n := by simp
  rw [hdiv0]
  refine (tendsto_finsetSum _ fun x _ => ?_).div_const _
  -- Show `deriv i (heatOp (t - t₀) f) x → 0` as `t → ∞`:
  have hD0 : Filter.Tendsto (fun t : ℝ => deriv i (heatOp (t - t₀) f) x) Filter.atTop (nhds 0) := by
    have hrew : (fun t : ℝ => deriv i (heatOp (t - t₀) f) x) =
        fun t => ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S),
          (fourierCoeff f S * walsh S x) * Real.exp (-((S.card : ℝ) * (t - t₀))) := by
      funext t
      rw [deriv_heatOp]
      unfold heatOp noiseOp
      simp_rw [fourierCoeff_deriv]
      have hfilt : ∑ S : Finset (Fin n),
          Real.exp (-(t - t₀)) ^ S.card * (if i ∈ S then fourierCoeff f S else 0) * walsh S x =
          ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S),
            Real.exp (-(t - t₀)) ^ S.card * fourierCoeff f S * walsh S x := by
        rw [sum_filter]; refine sum_congr rfl fun S _ => by split_ifs <;> simp
      rw [hfilt]
      refine sum_congr rfl fun S _ => ?_
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hrew]
    have hs0 : (0 : ℝ) = ∑ _S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S), (0 : ℝ) := by simp
    rw [hs0]
    refine tendsto_finsetSum _ fun S hS => ?_
    have hiS : i ∈ S := (mem_filter.mp hS).2
    have hcard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hiS⟩)
    have hsub : Filter.Tendsto (fun t : ℝ => t - t₀) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-t₀) Filter.tendsto_id
    have hbot : Filter.Tendsto (fun t : ℝ => -((S.card : ℝ) * (t - t₀)))
        Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hcard hsub)
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (fourierCoeff f S * walsh S x)
  have hcont : ContinuousAt (fun u : ℝ => |u| ^ (2 - 2 * ε)) 0 :=
    (continuous_abs.rpow_const fun _ => Or.inr hp0.le).continuousAt
  have hcomp := hcont.tendsto.comp hD0
  rw [abs_zero, Real.zero_rpow hp0.ne'] at hcomp
  exact hcomp

/-- Zero-integral heat-flow integration lemma:
    If `g₁'(t) ≥ C * g₂'(t)` for all `t ≥ t₀` and `g₁(t) → 0, g₂(t) → 0` as `t → ∞`,
    then `g₁(t₀) ≤ C * g₂(t₀)`. -/
lemma heat_flow_integrate_bound {g₁ g₂ d₁ d₂ : ℝ → ℝ} {t₀ C : ℝ}
    (hd₁ : ∀ t ≥ t₀, HasDerivAt g₁ (d₁ t) t)
    (hd₂ : ∀ t ≥ t₀, HasDerivAt g₂ (d₂ t) t)
    (hcmp : ∀ t ≥ t₀, C * d₂ t ≤ d₁ t)
    (hlim₁ : Filter.Tendsto g₁ Filter.atTop (nhds 0))
    (hlim₂ : Filter.Tendsto g₂ Filter.atTop (nhds 0)) :
    g₁ t₀ ≤ C * g₂ t₀ := by
  let h : ℝ → ℝ := fun t => g₁ t - C * g₂ t
  have hderiv : ∀ t ≥ t₀, HasDerivAt h (d₁ t - C * d₂ t) t := fun t ht =>
    (hd₁ t ht).fun_sub ((hd₂ t ht).const_mul C)
  have hmono : MonotoneOn h (Set.Ici t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici t₀) ?_ ?_ ?_
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      exact (hderiv t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hderiv t ht.le).deriv]; linarith [hcmp t ht.le]
  have hlim : Filter.Tendsto h Filter.atTop (nhds 0) := by
    simpa [h] using hlim₁.sub (hlim₂.const_mul C)
  have hle0 : h t₀ ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop t₀] with T hT
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT
  dsimp [h] at hle0
  linarith

/-- **Corollary (Non-Homogeneous Degree-3 Conjecture 4.3, `ε ∈ (0, 1/2)`):**
    For EVERY `f : Q_n → [-1, 1]` and EVERY `ε ∈ (0, 1/2)`:
    `3 ∑_{|S|=3} |f̂(S)|^{2 - 2ε/3} ≤ ((1 - ε) / (2(1 - 2ε))) * (3 - ε) * b5mConst 3 2 ε * 3^{ε/2} * A(ε) * E_{2 - 2ε}(f)`. -/
theorem thm_B6_deg3_conj43 {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    3 * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 3, |fourierCoeff f S| ^ (2 - 2 * ε / 3) ≤
      ((1 - ε) / (2 * (1 - 2 * ε))) * (3 - ε) * b5mConst 3 2 ε * (3 : ℝ) ^ (ε / 2) *
        b3Const ε * derivEnergy (2 - 2 * ε) f := by
  have h1me : 0 < 1 - ε := by linarith
  have h1m2e : 0 < 1 - 2 * ε := by linarith
  let g₁ : ℝ → ℝ := fun t =>
    3 * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 3, |fourierCoeff (heatOp t f) S| ^ (2 - 2 * ε / 3)
  let g₂ : ℝ → ℝ := fun t => derivEnergy (2 - 2 * ε) (heatOp t f)
  set C : ℝ := ((1 - ε) / (2 * (1 - 2 * ε))) * (3 - ε) * b5mConst 3 2 ε * (3 : ℝ) ^ (ε / 2) * b3Const ε
  have hd₁ : ∀ t ≥ (0 : ℝ), HasDerivAt g₁
      (-6 * (3 - ε) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 3,
        |fourierCoeff (heatOp t f) S| ^ (2 - 2 * ε / 3)) t := by
    intro t _
    have hfun : g₁ = fun s => ∑ S ∈ (univ : Finset (Fin n)).powersetCard 3,
        (3 * |fourierCoeff f S| ^ (2 - 2 * ε / 3)) * Real.exp (-2 * (3 - ε) * s) := by
      funext s; dsimp [g₁]; rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have hScard : S.card = 3 := (mem_powersetCard.mp hS).2
      have hSne : S ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.nonempty_iff_ne_empty.mp
      have hrw := fourierCoeff_heatOp_rpow (ε := ε) f hSne s
      rw [hScard] at hrw; push_cast at hrw; rw [hrw]; ring
    rw [hfun]
    have hsum : HasDerivAt
        (fun s => ∑ S ∈ (univ : Finset (Fin n)).powersetCard 3,
          (3 * |fourierCoeff f S| ^ (2 - 2 * ε / 3)) * Real.exp (-2 * (3 - ε) * s))
        (∑ S ∈ (univ : Finset (Fin n)).powersetCard 3,
          (3 * |fourierCoeff f S| ^ (2 - 2 * ε / 3)) * (Real.exp (-2 * (3 - ε) * t) * (-2 * (3 - ε)))) t := by
      refine HasDerivAt.fun_sum fun S _ => ?_
      have h1 : HasDerivAt (fun s => -2 * (3 - ε) * s) (-2 * (3 - ε)) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * (3 - ε))
      exact h1.exp.const_mul _
    refine hsum.congr_deriv ?_
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hScard : S.card = 3 := (mem_powersetCard.mp hS).2
    have hSne : S ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.nonempty_iff_ne_empty.mp
    have hrw := fourierCoeff_heatOp_rpow (ε := ε) f hSne t
    rw [hScard] at hrw; push_cast at hrw; rw [hrw]; ring
  have hd₂ : ∀ t ≥ (0 : ℝ), HasDerivAt g₂
      (-(2 - 2 * ε) * ∑ i : Fin n,
        dirichletBilin (deriv i (heatOp t f))
          (fun x => signedPow (1 - 2 * ε) (deriv i (heatOp t f) x))) t := fun t _ =>
    hasDerivAt_derivEnergy_heat hε0 hε1 f t
  have hcmp : ∀ t ≥ (0 : ℝ),
      C * (-(2 - 2 * ε) * ∑ i : Fin n,
        dirichletBilin (deriv i (heatOp t f))
          (fun x => signedPow (1 - 2 * ε) (deriv i (heatOp t f) x))) ≤
      -6 * (3 - ε) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 3,
        |fourierCoeff (heatOp t f) S| ^ (2 - 2 * ε / 3) := by
    intro t ht
    have hft : ∀ x, |heatOp t f x| ≤ 1 := abs_heatOp_le_one ht hf
    have hb6 := thm_B6_k3_zero_pole_sv_hfd hε0 hε1.le hft
    -- `W_3(f_t) ≤ ‖f_t‖₂² ≤ 1`:
    have hW3 : levelWeight 3 (heatOp t f) ≤ 1 := by
      unfold levelWeight
      calc ∑ S ∈ (univ : Finset (Fin n)).powersetCard 3, (fourierCoeff (heatOp t f) S) ^ 2
          ≤ ∑ S : Finset (Fin n), (fourierCoeff (heatOp t f) S) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
        _ = expect (fun x => (heatOp t f x) ^ 2) := parseval _
        _ ≤ expect (fun _ => (1 : ℝ)) := expect_mono fun x => by
            rw [← sq_abs]; nlinarith [hft x, abs_nonneg (heatOp t f x)]
        _ = 1 := expect_const 1
    have hW3p : (levelWeight 3 (heatOp t f)) ^ (ε / 6) ≤ 1 :=
      Real.rpow_le_one (levelWeight_nonneg 3 _) hW3 (by positivity)
    have hB6' : 6 * (3 - ε) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 3,
        |fourierCoeff (heatOp t f) S| ^ (2 - 2 * ε / 3) ≤
        ((3 - ε) * b5mConst 3 2 ε * (3 : ℝ) ^ (ε / 2) * b3Const ε) * svEnergy ε (heatOp t f) := by
      have hnn : 0 ≤ (3 - ε) * b5mConst 3 2 ε * (3 : ℝ) ^ (ε / 2) :=
        mul_nonneg (mul_nonneg (by linarith) (by unfold b5mConst; positivity))
          (Real.rpow_nonneg (by norm_num) _)
      have h1 : (3 - ε) * b5mConst 3 2 ε * (3 : ℝ) ^ (ε / 2) * (levelWeight 3 (heatOp t f)) ^ (ε / 6) *
          b3Const ε * svEnergy ε (heatOp t f) ≤
          (3 - ε) * b5mConst 3 2 ε * (3 : ℝ) ^ (ε / 2) * 1 * b3Const ε * svEnergy ε (heatOp t f) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW3p hnn)
            (b3Const_pos (by linarith)).le) (svEnergy_nonneg ε _)
      linarith
    -- `svEnergy ≤ ((1 - ε) / (2(1 - 2ε))) * dissipation`:
    have hsv := sv_dissipation_sharp hε0 hε1 (heatOp t f)
    have hcoef_le : 2 * (1 - 2 * ε) / (1 - ε) ≤ 2 * (1 - ε) := by
      rw [div_le_iff₀ h1me]; nlinarith [sq_nonneg ε]
    have hsv_tot : (2 * (1 - 2 * ε) / (1 - ε)) * svEnergy ε (heatOp t f) ≤
        (2 - 2 * ε) * ∑ i : Fin n,
          dirichletBilin (deriv i (heatOp t f))
            (fun x => signedPow (1 - 2 * ε) (deriv i (heatOp t f) x)) := by
      rw [svEnergy_eq_diag_add_off (by linarith), mul_add]
      have hdiag_le := mul_le_mul_of_nonneg_right hcoef_le (derivEnergy_nonneg (2 - 2 * ε) (heatOp t f))
      linarith
    have hsv_inv : svEnergy ε (heatOp t f) ≤
        ((1 - ε) / (2 * (1 - 2 * ε))) * ((2 - 2 * ε) * ∑ i : Fin n,
          dirichletBilin (deriv i (heatOp t f))
            (fun x => signedPow (1 - 2 * ε) (deriv i (heatOp t f) x))) := by
      have hm := mul_le_mul_of_nonneg_left hsv_tot (show 0 ≤ (1 - ε) / (2 * (1 - 2 * ε)) by positivity)
      have hc : ((1 - ε) / (2 * (1 - 2 * ε))) * (2 * (1 - 2 * ε) / (1 - ε)) = 1 := by
        rw [div_mul_div_comm, mul_comm (1 - ε),
          div_self (mul_ne_zero (mul_ne_zero two_ne_zero h1m2e.ne') h1me.ne')]
      linarith [show ((1 - ε) / (2 * (1 - 2 * ε))) * ((2 * (1 - 2 * ε) / (1 - ε)) * svEnergy ε (heatOp t f)) =
        svEnergy ε (heatOp t f) by rw [← mul_assoc, hc, one_mul]]
    have hCnn : 0 ≤ (3 - ε) * b5mConst 3 2 ε * (3 : ℝ) ^ (ε / 2) * b3Const ε :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by unfold b5mConst; positivity))
        (Real.rpow_nonneg (by norm_num) _)) (b3Const_pos (by linarith)).le
    have hfinal := hB6'.trans (mul_le_mul_of_nonneg_left hsv_inv hCnn)
    dsimp [C]; linarith
  have hlim₁ : Filter.Tendsto g₁ Filter.atTop (nhds 0) := by
    have hfun : g₁ = fun s => ∑ S ∈ (univ : Finset (Fin n)).powersetCard 3,
        (3 * |fourierCoeff f S| ^ (2 - 2 * ε / 3)) * Real.exp (-2 * (3 - ε) * s) := by
      funext s; dsimp [g₁]; rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have hScard : S.card = 3 := (mem_powersetCard.mp hS).2
      have hSne : S ≠ ∅ := Finset.card_pos.mp (by omega) |> Finset.nonempty_iff_ne_empty.mp
      have hrw := fourierCoeff_heatOp_rpow (ε := ε) f hSne s
      rw [hScard] at hrw; push_cast at hrw; rw [hrw]; ring
    rw [hfun]
    have h0 : (0 : ℝ) = ∑ _S ∈ (univ : Finset (Fin n)).powersetCard 3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun S _ => ?_
    have hbot : Filter.Tendsto (fun s : ℝ => -(2 * (3 - ε) * s)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop (by linarith) Filter.tendsto_id)
    simpa [neg_mul] using (Real.tendsto_exp_atBot.comp hbot).const_mul (3 * |fourierCoeff f S| ^ (2 - 2 * ε / 3))
  have hlim₂ : Filter.Tendsto g₂ Filter.atTop (nhds 0) := by
    simpa [g₂] using tendsto_derivEnergy_heat (by linarith) f 0
  have hint := heat_flow_integrate_bound hd₁ hd₂ hcmp hlim₁ hlim₂
  have h0_eq : heatOp 0 f = f := funext (heatOp_zero f)
  simpa [g₁, g₂, C, h0_eq] using hint

/-- **Corollary (Degree-`d` Conjecture 4.3 on `[-1, 1]^{2^n}`, `ε ∈ (0, 1/2)`):**
    For EVERY `d ≥ 1`, EVERY `f : Q_n → [-1, 1]` of degree `≤ d`, and EVERY `ε ∈ (0, 1/2)`:
    `ℳ_ε(f) ≤ ((1 - ε) / (1 - 2ε)) * (1 + 2 d * e^ε * (1 - ε)^{-d} * A(ε)) * E_{2 - 2ε}(f)`. -/
theorem thm_B4_deg_d_conj43 {n d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → fourierCoeff f S = 0) :
    mFunctional ε f ≤
      ((1 - ε) / (1 - 2 * ε)) * (1 + 2 * (d : ℝ) * Real.exp ε * (1 - ε) ^ (-(d : ℝ)) * b3Const ε) *
        derivEnergy (2 - 2 * ε) f := by
  have h1me : 0 < 1 - ε := by linarith
  have h1m2e : 0 < 1 - 2 * ε := by linarith
  set K : ℝ := 1 + 2 * (d : ℝ) * Real.exp ε * (1 - ε) ^ (-(d : ℝ)) * b3Const ε
  set C : ℝ := ((1 - ε) / (1 - 2 * ε)) * K
  have hdeg_heat : ∀ t : ℝ, ∀ S : Finset (Fin n), d < S.card → fourierCoeff (heatOp t f) S = 0 := by
    intro t S hS; unfold heatOp; rw [fourierCoeff_noiseOp, hdeg S hS, mul_zero]
  have hpoint : ∀ t ≥ (0 : ℝ),
      mFunctionalDeriv ε (heatOp t f) ≤ 2 * K * svEnergy ε (heatOp t f) := by
    intro t ht
    set g := heatOp t f
    have hg : ∀ x, |g x| ≤ 1 := abs_heatOp_le_one ht hf
    have hW_le : ∀ k : ℕ, levelWeight k g ≤ 1 := fun k => by
      unfold levelWeight
      calc _ ≤ ∑ S : Finset (Fin n), (fourierCoeff g S) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
        _ = expect (fun x => (g x) ^ 2) := parseval g
        _ ≤ expect (fun _ => (1 : ℝ)) := expect_mono fun x => by
            rw [← sq_abs]; nlinarith [hg x, abs_nonneg (g x)]
        _ = 1 := expect_const 1
    have hsplit_card : mFunctionalDeriv ε g =
        2 * ∑ k ∈ Icc 1 d, (k : ℝ) * ((k : ℝ) - ε) *
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, |fourierCoeff g S| ^ (2 - 2 * ε / (k : ℝ)) := by
      unfold mFunctionalDeriv
      congr 1
      have hcard_eq : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
          (S.card : ℝ) * ((S.card : ℝ) - ε) * |fourierCoeff g S| ^ (2 - 2 * ε / (S.card : ℝ)) =
          ∑ S ∈ ((univ : Finset (Finset (Fin n))).erase ∅).filter (fun S => S.card ≤ d),
            (S.card : ℝ) * ((S.card : ℝ) - ε) * |fourierCoeff g S| ^ (2 - 2 * ε / (S.card : ℝ)) := by
        rw [sum_filter]
        refine sum_congr rfl fun S hS => ?_
        by_cases hle : S.card ≤ d
        · rw [if_pos hle]
        · rw [if_neg hle, hdeg_heat t S (Nat.lt_of_not_ge hle), abs_zero, Real.zero_rpow (by
            have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
              exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1))
            have : 2 * ε / (S.card : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
            linarith), mul_zero]
      rw [hcard_eq]
      have hbiUnion : ((univ : Finset (Finset (Fin n))).erase ∅).filter (fun S => S.card ≤ d) =
          (Icc 1 d).biUnion (fun k => (univ : Finset (Fin n)).powersetCard k) := by
        ext S
        simp only [mem_filter, mem_erase, mem_univ, and_true, mem_biUnion, mem_Icc, mem_powersetCard,
          subset_univ, true_and]
        constructor
        · intro ⟨hne, hle⟩
          exact ⟨S.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), hle⟩, rfl⟩
        · rintro ⟨k, ⟨hk1, hkd⟩, hcard⟩
          exact ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)), by omega⟩
      rw [hbiUnion, sum_biUnion]
      · refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        exact hne ((mem_powersetCard.mp hS1).2.symm.trans (mem_powersetCard.mp hS2).2)
    rw [hsplit_card]
    have hlevel : ∑ k ∈ Icc 1 d, (k : ℝ) * ((k : ℝ) - ε) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, |fourierCoeff g S| ^ (2 - 2 * ε / (k : ℝ)) ≤
        K * svEnergy ε g := by
      rcases eq_or_ne d 0 with rfl | hd0
      · simp [K]; exact svEnergy_nonneg ε g
      · have h1mem : 1 ∈ Icc 1 d := mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hd0⟩
        rw [← add_sum_erase (Icc 1 d) _ h1mem]
        have hk1 : (1 : ℝ) * ((1 : ℝ) - ε) *
            ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, |fourierCoeff g S| ^ (2 - 2 * ε / (1 : ℝ)) ≤
            1 * svEnergy ε g := by
          have h1le : ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, |fourierCoeff g S| ^ (2 - 2 * ε) ≤
              svEnergy ε g := by
            rw [Finset.powersetCard_one, Finset.sum_map]
            have hE1 : derivEnergy (2 - 2 * ε) g ≤ svEnergy ε g := by
              rw [svEnergy_eq_diag_add_off (by linarith)]; linarith [svEnergyOff_nonneg ε g]
            refine le_trans ?_ hE1
            unfold derivEnergy
            refine sum_le_sum fun j _ => ?_
            simp only [Function.Embedding.coeFn_mk]
            have hcoeff : fourierCoeff g {j} = expect (fun x => deriv j g x * walsh {j} x) := by
              have := fourierCoeff_deriv j g {j}; simpa [GrossLSICut.fourierCoeff] using this.symm
            rw [hcoeff]
            have h1 : |expect (fun x => deriv j g x * walsh {j} x)| ≤ expect (fun x => |deriv j g x|) := by
              unfold GrossLSICut.expect
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
              refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) (by positivity)
              refine sum_congr rfl fun x _ => ?_
              rw [abs_mul, show |walsh {j} x| = 1 by unfold walsh; simp [abs_bitSign], mul_one]
            have h2 : (expect (fun x => |deriv j g x|)) ^ (2 - 2 * ε) ≤ lpPow (2 - 2 * ε) (deriv j g) := by
              have hqgt : 1 < 2 - 2 * ε := by linarith
              have hhold := finset_holder_rpow (univ : Finset (Cube n))
                (a := fun x => |deriv j g x| ^ (2 - 2 * ε)) (b := fun _ => (1 : ℝ))
                (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ => by norm_num)
                (by positivity : 0 < 1 / (2 - 2 * ε)) (by rw [div_lt_one (by linarith)]; exact hqgt)
              have hsa : ∑ x : Cube n, (|deriv j g x| ^ (2 - 2 * ε)) ^ (1 / (2 - 2 * ε)) *
                  (1 : ℝ) ^ (1 - 1 / (2 - 2 * ε)) = ∑ x : Cube n, |deriv j g x| := by
                refine sum_congr rfl fun x _ => ?_
                rw [Real.one_rpow, mul_one, ← Real.rpow_mul (abs_nonneg _),
                  mul_one_div_cancel (by linarith : 2 - 2 * ε ≠ 0), Real.rpow_one]
              rw [hsa, sum_const, card_univ, card_cube, nsmul_eq_mul, mul_one] at hhold
              push_cast at hhold
              have hp := Real.rpow_le_rpow (sum_nonneg fun _ _ => abs_nonneg _) hhold (by linarith : 0 ≤ 2 - 2 * ε)
              rw [Real.mul_rpow (Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
                  (Real.rpow_nonneg (by positivity) _),
                ← Real.rpow_mul (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n),
                one_div_mul_cancel (by linarith : 2 - 2 * ε ≠ 0), Real.rpow_one] at hp
              have h2q : ((2 : ℝ) ^ n) ^ ((1 - 1 / (2 - 2 * ε)) * (2 - 2 * ε)) =
                  ((2 : ℝ) ^ n) ^ (2 - 2 * ε) / (2 : ℝ) ^ n := by
                have hexp : (1 - 1 / (2 - 2 * ε)) * (2 - 2 * ε) = (2 - 2 * ε) - 1 := by
                  field_simp [show 2 - 2 * ε ≠ 0 by linarith]
                rw [hexp, Real.rpow_sub (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), Real.rpow_one]
              rw [h2q] at hp
              unfold lpPow GrossLSICut.expect
              rw [Real.div_rpow (sum_nonneg fun _ _ => abs_nonneg _) (by positivity),
                div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _) (by positivity)]
              have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
              have hm := mul_le_mul_of_nonneg_right hp hpos.le
              rw [mul_div_assoc', div_mul_cancel₀ _ hpos.ne'] at hm
              linarith
            exact (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)).trans h2
          rw [div_one, one_mul]
          have hnn : 0 ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, |fourierCoeff g S| ^ (2 - 2 * ε) :=
            sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
          nlinarith
        have hk2 : ∑ k ∈ (Icc 1 d).erase 1, (k : ℝ) * ((k : ℝ) - ε) *
            ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, |fourierCoeff g S| ^ (2 - 2 * ε / (k : ℝ)) ≤
            (2 * (d : ℝ) * Real.exp ε * (1 - ε) ^ (-(d : ℝ)) * b3Const ε) * svEnergy ε g := by
          have hterm : ∀ k ∈ (Icc 1 d).erase 1,
              (k : ℝ) * ((k : ℝ) - ε) *
                ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, |fourierCoeff g S| ^ (2 - 2 * ε / (k : ℝ)) ≤
              (2 * Real.exp ε * (1 - ε) ^ (-(d : ℝ)) * b3Const ε) * svEnergy ε g := by
            intro k hk
            have hkm := mem_Icc.mp (mem_erase.mp hk).2
            have hk2 : 2 ≤ k := by have := (mem_erase.mp hk).1; omega
            have hb4 := thm_B4_all_degree_sv_hfd hk2 hε0 hε1.le hg
            have hkr : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
            have hke : (k : ℝ) * ((k : ℝ) - ε) ≤ 2 * ((k * (k - 1) : ℕ) : ℝ) := by
              have hcast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
                rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
              rw [hcast]; nlinarith
            have hsum_nn : 0 ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
                |fourierCoeff g S| ^ (2 - 2 * ε / (k : ℝ)) :=
              sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
            have hWkp : (levelWeight k g) ^ ((ε / 2) * (1 - 2 / (k : ℝ))) ≤ 1 := by
              refine Real.rpow_le_one (levelWeight_nonneg k g) (hW_le k) ?_
              have h2k : 2 / (k : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hkr
              nlinarith
            have hpow_le : (1 - ε) ^ (-((2 - ε) * ((k - 2 : ℕ) : ℝ)) / 2) ≤ (1 - ε) ^ (-(d : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_ge h1me (by linarith) ?_
              have hkd : ((k - 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show k - 2 ≤ d by omega)
              nlinarith [Nat.cast_nonneg (α := ℝ) (k - 2)]
            calc (k : ℝ) * ((k : ℝ) - ε) *
                  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, |fourierCoeff g S| ^ (2 - 2 * ε / (k : ℝ))
                ≤ 2 * (((k * (k - 1) : ℕ) : ℝ) *
                    ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, |fourierCoeff g S| ^ (2 - 2 * ε / (k : ℝ))) := by
                  have := mul_le_mul_of_nonneg_right hke hsum_nn; linarith
              _ ≤ 2 * (Real.exp ε * (1 - ε) ^ (-((2 - ε) * ((k - 2 : ℕ) : ℝ)) / 2) * b3Const ε *
                    (levelWeight k g) ^ ((ε / 2) * (1 - 2 / (k : ℝ))) * svEnergy ε g) :=
                  mul_le_mul_of_nonneg_left hb4 (by norm_num)
              _ ≤ 2 * (Real.exp ε * (1 - ε) ^ (-(d : ℝ)) * b3Const ε * 1 * svEnergy ε g) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                  refine mul_le_mul_of_nonneg_right ?_ (svEnergy_nonneg ε g)
                  have h1 := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos ε).le) (b3Const_pos (ε := ε) (by linarith)).le
                  exact mul_le_mul h1 hWkp (Real.rpow_nonneg (levelWeight_nonneg k g) _)
                    (mul_nonneg (mul_nonneg (Real.exp_pos ε).le (Real.rpow_nonneg h1me.le _))
                      (b3Const_pos (ε := ε) (by linarith)).le)
              _ = (2 * Real.exp ε * (1 - ε) ^ (-(d : ℝ)) * b3Const ε) * svEnergy ε g := by ring
          calc ∑ k ∈ (Icc 1 d).erase 1, (k : ℝ) * ((k : ℝ) - ε) *
                ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, |fourierCoeff g S| ^ (2 - 2 * ε / (k : ℝ))
              ≤ ∑ _k ∈ (Icc 1 d).erase 1, (2 * Real.exp ε * (1 - ε) ^ (-(d : ℝ)) * b3Const ε) * svEnergy ε g :=
                sum_le_sum hterm
            _ = (((Icc 1 d).erase 1).card : ℝ) *
                  ((2 * Real.exp ε * (1 - ε) ^ (-(d : ℝ)) * b3Const ε) * svEnergy ε g) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ (d : ℝ) * ((2 * Real.exp ε * (1 - ε) ^ (-(d : ℝ)) * b3Const ε) * svEnergy ε g) := by
                refine mul_le_mul_of_nonneg_right ?_
                  (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos ε).le)
                    (Real.rpow_nonneg h1me.le _)) (b3Const_pos (by linarith)).le) (svEnergy_nonneg ε g))
                have hcard : ((Icc 1 d).erase 1).card ≤ d := by
                  calc ((Icc 1 d).erase 1).card ≤ (Icc 1 d).card := card_erase_le
                    _ = d := by rw [Nat.card_Icc]; omega
                exact_mod_cast hcard
            _ = (2 * (d : ℝ) * Real.exp ε * (1 - ε) ^ (-(d : ℝ)) * b3Const ε) * svEnergy ε g := by ring
        dsimp [K]; linarith
    linarith
  -- Integrate `mFunctional ε (heatOp t f)` against `C * derivEnergy (2 - 2ε) (heatOp t f)`:
  have hcmp : ∀ t ≥ (0 : ℝ),
      C * (-(2 - 2 * ε) * ∑ i : Fin n,
        dirichletBilin (deriv i (heatOp t f))
          (fun x => signedPow (1 - 2 * ε) (deriv i (heatOp t f) x))) ≤
      -mFunctionalDeriv ε (heatOp t f) := by
    intro t ht
    have hpt := hpoint t ht
    have hsv := sv_dissipation_sharp hε0 hε1 (heatOp t f)
    have hcoef_le : 2 * (1 - 2 * ε) / (1 - ε) ≤ 2 * (1 - ε) := by
      rw [div_le_iff₀ h1me]; nlinarith [sq_nonneg ε]
    have hsv_tot : (2 * (1 - 2 * ε) / (1 - ε)) * svEnergy ε (heatOp t f) ≤
        (2 - 2 * ε) * ∑ i : Fin n,
          dirichletBilin (deriv i (heatOp t f))
            (fun x => signedPow (1 - 2 * ε) (deriv i (heatOp t f) x)) := by
      rw [svEnergy_eq_diag_add_off (by linarith), mul_add]
      linarith [mul_le_mul_of_nonneg_right hcoef_le (derivEnergy_nonneg (2 - 2 * ε) (heatOp t f))]
    have hK_nn : 0 ≤ K := by
      dsimp [K]
      have : 0 ≤ 2 * (d : ℝ) * Real.exp ε * (1 - ε) ^ (-(d : ℝ)) * b3Const ε :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d))
          (Real.exp_pos ε).le) (Real.rpow_nonneg h1me.le _)) (b3Const_pos (by linarith)).le
      linarith
    have hm := mul_le_mul_of_nonneg_left hsv_tot (show 0 ≤ C by dsimp [C]; positivity)
    have hC_simp : C * (2 * (1 - 2 * ε) / (1 - ε)) = 2 * K := by
      dsimp [C]
      rw [show ((1 - ε) / (1 - 2 * ε) * K) * (2 * (1 - 2 * ε) / (1 - ε)) =
          2 * K * ((1 - ε) / (1 - ε)) * ((1 - 2 * ε) / (1 - 2 * ε)) by ring,
        div_self h1me.ne', div_self h1m2e.ne', mul_one, mul_one]
    have hL : C * ((2 * (1 - 2 * ε) / (1 - ε)) * svEnergy ε (heatOp t f)) =
        2 * K * svEnergy ε (heatOp t f) := by rw [← mul_assoc, hC_simp]
    linarith
  have hint := heat_flow_integrate_bound (t₀ := 0) (C := C)
    (fun t _ => hasDerivAt_mFunctional_heat ε f t)
    (fun t _ => hasDerivAt_derivEnergy_heat hε0 hε1 f t)
    hcmp
    (tendsto_mFunctional_heat (by linarith) f)
    (by simpa using tendsto_derivEnergy_heat (by linarith) f 0)
  have h0_eq : heatOp 0 f = f := funext (heatOp_zero f)
  simpa [h0_eq, C, K] using hint

/-! ## Part VI: the corresponding analytic bound — Sharp `ε`-Uniform Noise-Smoothed Conjecture 4.3
    & Unconditional Non-Boolean `R11-1` (`H_{≠∅}(f) - E_ent(f) ≤ 4 ‖L f‖₂²`) -/

/-- Elementary exponential bound: `exp (-3ε) ≤ 1 - 2ε` for `ε ∈ [0, 1/4]`. -/
lemma exp_neg_three_mul_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    Real.exp (-3 * ε) ≤ 1 - 2 * ε := by
  have hexp_34 : (2 : ℝ) ≤ Real.exp (3 / 4) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hexp_neg : Real.exp (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp_34
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(3 / 4 : ℝ)))
    (show 0 ≤ 1 - 4 * ε by linarith) (show 0 ≤ 4 * ε by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have heq : 4 * ε * -(3 / 4 : ℝ) = -3 * ε := by ring
  rw [heq] at hconv
  have h2 : 4 * ε * Real.exp (-(3 / 4 : ℝ)) ≤ 4 * ε * (1 / 2) :=
    mul_le_mul_of_nonneg_left hexp_neg (by linarith)
  linarith

/-- Elementary exponential bound: `exp (-2ε) ≤ 1 - ε` for `ε ∈ [0, 1/4]`. -/
lemma exp_neg_two_mul_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    Real.exp (-2 * ε) ≤ 1 - ε := by
  have hexp_12 : (4 / 3 : ℝ) ≤ Real.exp (1 / 2) := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ); linarith
  have hexp_neg : Real.exp (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.exp_neg]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) hexp_12
    norm_num at h; exact h
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(1 / 2 : ℝ)))
    (show 0 ≤ 1 - 4 * ε by linarith) (show 0 ≤ 4 * ε by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have heq : 4 * ε * -(1 / 2 : ℝ) = -2 * ε := by ring
  rw [heq] at hconv
  have h2 : 4 * ε * Real.exp (-(1 / 2 : ℝ)) ≤ 4 * ε * (3 / 4) :=
    mul_le_mul_of_nonneg_left hexp_neg (by linarith)
  linarith

/-- Elementary exponential lower bound: `exp (-6/5 * ε) ≤ 1 - ε` for `ε ∈ [0, 1/4]`. -/
lemma exp_neg_six_fifths_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    Real.exp (-(6 / 5 : ℝ) * ε) ≤ 1 - ε := by
  have hexp : (4 / 3 : ℝ) ≤ Real.exp (3 / 10) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hneg : Real.exp (-(3 / 10 : ℝ)) ≤ 3 / 4 := by
    rw [Real.exp_neg]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) hexp
    norm_num at h; exact h
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(3 / 10 : ℝ)))
    (show 0 ≤ 1 - 4 * ε by linarith) (show 0 ≤ 4 * ε by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have heq : 4 * ε * -(3 / 10 : ℝ) = -(6 / 5 : ℝ) * ε := by ring
  rw [heq] at hconv
  linarith [mul_le_mul_of_nonneg_left hneg (show 0 ≤ 4 * ε by linarith)]

/-- Term-I constant bound: `e^{-3ε + 4ε²} (1 / (1 - e^{-1}))^ε ≤ e^{-ε}` on `(0, 1/4]`. -/
lemma b7_constI_le_exp_neg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    Real.exp (-3 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-1))) ^ ε ≤ Real.exp (-ε) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hem1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he1
  have hden_pos : 0 < 1 - Real.exp (-1) := by linarith
  have hbase : 1 / (1 - Real.exp (-1)) ≤ Real.exp 1 := by
    rw [div_le_iff₀ hden_pos]
    have h1 : (1 - Real.exp (-1)) * Real.exp 1 = Real.exp 1 - 1 := by
      rw [sub_mul, one_mul, ← Real.exp_add]; simp
    linarith
  have hpow : (1 / (1 - Real.exp (-1))) ^ ε ≤ Real.exp ε := by
    have h := Real.rpow_le_rpow (by positivity) hbase hε0
    rwa [← Real.exp_mul, one_mul] at h
  calc Real.exp (-3 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-1))) ^ ε
      ≤ Real.exp (-2 * ε) * Real.exp ε :=
        mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hpow (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-ε) := by rw [← Real.exp_add]; congr 1; ring

/-- Term-II constant bound on `(0, 1/4]`:
    `e^{-7ε + 4ε²} (1 / (1 - e^{-4}))^{ε/2} A(ε) ≤ 1`. -/
lemma b7_constII_le_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    Real.exp (-7 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-4))) ^ (ε / 2) * b3Const ε ≤ 1 := by
  have h1me : 0 < 1 - ε := by linarith
  -- `1 / (1 - e^{-4}) ≤ 13 / 12` since `e^4 ≥ 1 + 4 + 8 = 13`:
  have he4 : (13 : ℝ) ≤ Real.exp 4 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hem4 : Real.exp (-4) ≤ 1 / 13 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he4
  have hden4 : 0 < 1 - Real.exp (-4) := by linarith
  have hgeo_base : 1 / (1 - Real.exp (-4)) ≤ 13 / 12 := by
    rw [div_le_div_iff₀ hden4 (by norm_num)]; linarith
  have hgeo_pow : (1 / (1 - Real.exp (-4))) ^ (ε / 2) ≤ (13 / 12 : ℝ) ^ ε := by
    have h1 : (1 / (1 - Real.exp (-4))) ^ (ε / 2) ≤ (13 / 12 : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) hgeo_base (by linarith)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  -- `(1 - ε)^{-(2 - ε)} ≤ (1 - ε)^{-2} ≤ exp ((12 / 5) * ε)`:
  have hinv_pow : (1 - ε) ^ (-(2 - ε)) ≤ Real.exp ((12 / 5 : ℝ) * ε) := by
    have h1 : (1 - ε) ^ (-(2 - ε)) ≤ (1 - ε) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge h1me (by linarith) (by linarith)
    have h2 := exp_neg_six_fifths_le hε0.le hε1
    have h3 : (1 - ε) ^ (-2 : ℝ) ≤ (Real.exp (-(6 / 5 : ℝ) * ε)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h2 (by norm_num)
    rw [← Real.exp_mul] at h3
    have heq : -(6 / 5 : ℝ) * ε * -2 = (12 / 5 : ℝ) * ε := by ring
    rw [heq] at h3
    exact h1.trans h3
  -- `2 + 4 * (2 - ε) / (1 - ε) ≤ 34 / 3`:
  have h2me : 0 < 2 - ε := by linarith
  have h10_nn : 0 ≤ 2 + 4 * (2 - ε) / (1 - ε) := by positivity
  have h10_base : 2 + 4 * (2 - ε) / (1 - ε) ≤ 34 / 3 := by
    have hdiv : 4 * (2 - ε) / (1 - ε) ≤ 28 / 3 := by
      rw [div_le_div_iff₀ h1me (by norm_num)]; linarith
    linarith
  have h10_pow : (2 + 4 * (2 - ε) / (1 - ε)) ^ ε ≤ (34 / 3 : ℝ) ^ ε :=
    Real.rpow_le_rpow h10_nn h10_base hε0.le
  -- `442 / 36 ≤ exp (18 / 5)`:
  have he18 : (13 / 12 : ℝ) * (34 / 3) ≤ Real.exp (18 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 18 / 5) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hprod_pow : (13 / 12 : ℝ) ^ ε * (34 / 3 : ℝ) ^ ε ≤ Real.exp ((18 / 5 : ℝ) * ε) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    have h := Real.rpow_le_rpow (by norm_num) he18 hε0.le
    rwa [← Real.exp_mul] at h
  unfold b3Const
  calc Real.exp (-7 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-4))) ^ (ε / 2) *
        ((1 - ε) ^ (-(2 - ε)) * (2 + 4 * (2 - ε) / (1 - ε)) ^ ε)
      ≤ Real.exp (-6 * ε) * (13 / 12 : ℝ) ^ ε *
        (Real.exp ((12 / 5 : ℝ) * ε) * (34 / 3 : ℝ) ^ ε) := by
        refine mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hgeo_pow
          (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)
          (mul_le_mul hinv_pow h10_pow (Real.rpow_nonneg h10_nn _) (Real.exp_pos _).le)
          (mul_nonneg (Real.rpow_nonneg h1me.le _) (Real.rpow_nonneg h10_nn _))
          (mul_nonneg (Real.exp_pos _).le (by positivity))
    _ = (Real.exp (-6 * ε) * Real.exp ((12 / 5 : ℝ) * ε)) *
        ((13 / 12 : ℝ) ^ ε * (34 / 3 : ℝ) ^ ε) := by ring
    _ ≤ Real.exp (-(18 / 5 : ℝ) * ε) * Real.exp ((18 / 5 : ℝ) * ε) := by
        rw [← Real.exp_add, show -6 * ε + (12 / 5 : ℝ) * ε = -(18 / 5 : ℝ) * ε by ring]
        exact mul_le_mul_of_nonneg_left hprod_pow (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Sharp off-diagonal ratio bound on `(0, 1/6]`:
    `((1 - ε) / (1 - 2ε)) * Const_II(ε) ≤ 1`! -/
lemma b7_offRat_le_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 6) :
    ((1 - ε) / (1 - 2 * ε)) *
      (Real.exp (-7 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-4))) ^ (ε / 2) * b3Const ε) ≤ 1 := by
  have h1me : 0 < 1 - ε := by linarith
  have h1m2e : 0 < 1 - 2 * ε := by linarith
  -- `1 - ε ≥ exp (-11/10 * ε)` on `[0, 1/6]`:
  have h1me_lb : Real.exp (-(11 / 10 : ℝ) * ε) ≤ 1 - ε := by
    have hexp : (6 / 5 : ℝ) ≤ Real.exp (11 / 60) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 60) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hneg : Real.exp (-(11 / 60 : ℝ)) ≤ 5 / 6 := by
      rw [Real.exp_neg]
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 6 / 5) hexp
      norm_num at h; exact h
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(11 / 60 : ℝ)))
      (show 0 ≤ 1 - 6 * ε by linarith) (show 0 ≤ 6 * ε by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have heq : 6 * ε * -(11 / 60 : ℝ) = -(11 / 10 : ℝ) * ε := by ring
    rw [heq] at hconv
    linarith [mul_le_mul_of_nonneg_left hneg (show 0 ≤ 6 * ε by linarith)]
  -- `1 - 2ε ≥ exp (-5/2 * ε)` on `[0, 1/6]`:
  have h1m2e_lb : Real.exp (-(5 / 2 : ℝ) * ε) ≤ 1 - 2 * ε := by
    have hexp : (3 / 2 : ℝ) ≤ Real.exp (5 / 12) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 12) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hneg : Real.exp (-(5 / 12 : ℝ)) ≤ 2 / 3 := by
      rw [Real.exp_neg]
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) hexp
      norm_num at h; exact h
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(5 / 12 : ℝ)))
      (show 0 ≤ 1 - 6 * ε by linarith) (show 0 ≤ 6 * ε by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have heq : 6 * ε * -(5 / 12 : ℝ) = -(5 / 2 : ℝ) * ε := by ring
    rw [heq] at hconv
    linarith [mul_le_mul_of_nonneg_left hneg (show 0 ≤ 6 * ε by linarith)]
  -- Cancellation: `((1 - ε) / (1 - 2ε)) * (1 - ε)^{-(2 - ε)} ≤ (1 - ε)^{-1} * (1 - 2ε)^{-1} ≤ exp ((18/5) * ε)`:
  have hcancel : ((1 - ε) / (1 - 2 * ε)) * (1 - ε) ^ (-(2 - ε)) ≤ Real.exp ((18 / 5 : ℝ) * ε) := by
    have h1 : (1 - ε) * (1 - ε) ^ (-(2 - ε)) = (1 - ε) ^ (-(1 - ε)) := by
      calc (1 - ε) * (1 - ε) ^ (-(2 - ε))
          = (1 - ε) ^ (1 : ℝ) * (1 - ε) ^ (-(2 - ε)) := by rw [Real.rpow_one]
        _ = (1 - ε) ^ (1 + -(2 - ε)) := (Real.rpow_add h1me _ _).symm
        _ = (1 - ε) ^ (-(1 - ε)) := by congr 1; ring
    have h2 : (1 - ε) ^ (-(1 - ε)) ≤ (1 - ε) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge h1me (by linarith) (by linarith)
    have h3 : (1 - ε) ^ (-1 : ℝ) ≤ Real.exp ((11 / 10 : ℝ) * ε) := by
      rw [Real.rpow_neg_one, show (11 / 10 : ℝ) * ε = -(-(11 / 10 : ℝ) * ε) by ring, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) h1me_lb
    have h4 : (1 - 2 * ε)⁻¹ ≤ Real.exp ((5 / 2 : ℝ) * ε) := by
      rw [show (5 / 2 : ℝ) * ε = -(-(5 / 2 : ℝ) * ε) by ring, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) h1m2e_lb
    calc ((1 - ε) / (1 - 2 * ε)) * (1 - ε) ^ (-(2 - ε))
        = (1 - 2 * ε)⁻¹ * ((1 - ε) * (1 - ε) ^ (-(2 - ε))) := by rw [div_eq_mul_inv]; ring
      _ ≤ Real.exp ((5 / 2 : ℝ) * ε) * Real.exp ((11 / 10 : ℝ) * ε) := by
          rw [h1]
          exact mul_le_mul h4 (h2.trans h3) (Real.rpow_nonneg h1me.le _) (Real.exp_pos _).le
      _ = Real.exp ((18 / 5 : ℝ) * ε) := by rw [← Real.exp_add]; congr 1; ring
  -- Remaining factors: `e^{-7ε + 4ε²} ≤ e^{-19/3 * ε}`, `(1/(1-e^{-4}))^{ε/2} ≤ (13/12)^ε`, `(2 + 4(2-ε)/(1-ε))^ε ≤ (54/5)^ε`:
  have he4 : (13 : ℝ) ≤ Real.exp 4 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hem4 : Real.exp (-4) ≤ 1 / 13 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he4
  have hden4 : 0 < 1 - Real.exp (-4) := by linarith
  have hgeo_pow : (1 / (1 - Real.exp (-4))) ^ (ε / 2) ≤ (13 / 12 : ℝ) ^ ε := by
    have hbase : 1 / (1 - Real.exp (-4)) ≤ 13 / 12 := by
      rw [div_le_div_iff₀ hden4 (by norm_num)]; linarith
    exact (Real.rpow_le_rpow (by positivity) hbase (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have h2me : 0 < 2 - ε := by linarith
  have h10_nn : 0 ≤ 2 + 4 * (2 - ε) / (1 - ε) := by positivity
  have h10_pow : (2 + 4 * (2 - ε) / (1 - ε)) ^ ε ≤ (54 / 5 : ℝ) ^ ε := by
    have hbase : 2 + 4 * (2 - ε) / (1 - ε) ≤ 54 / 5 := by
      have hdiv : 4 * (2 - ε) / (1 - ε) ≤ 44 / 5 := by
        rw [div_le_div_iff₀ h1me (by norm_num)]; linarith
      linarith
    exact Real.rpow_le_rpow h10_nn hbase hε0.le
  -- `(13/12) * (54/5) = 11.7 ≤ exp (41/15)` via 5 Taylor terms (`13.19 > 11.7`):
  have he41 : (13 / 12 : ℝ) * (54 / 5) ≤ Real.exp (41 / 15) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 41 / 15) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hprod_pow : (13 / 12 : ℝ) ^ ε * (54 / 5 : ℝ) ^ ε ≤ Real.exp ((41 / 15 : ℝ) * ε) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    have h := Real.rpow_le_rpow (by norm_num) he41 hε0.le
    rwa [← Real.exp_mul] at h
  unfold b3Const
  calc ((1 - ε) / (1 - 2 * ε)) *
        (Real.exp (-7 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-4))) ^ (ε / 2) *
          ((1 - ε) ^ (-(2 - ε)) * (2 + 4 * (2 - ε) / (1 - ε)) ^ ε))
      = (Real.exp (-7 * ε + 4 * ε ^ 2) * (((1 - ε) / (1 - 2 * ε)) * (1 - ε) ^ (-(2 - ε)))) *
        ((1 / (1 - Real.exp (-4))) ^ (ε / 2) * (2 + 4 * (2 - ε) / (1 - ε)) ^ ε) := by ring
    _ ≤ (Real.exp (-(19 / 3 : ℝ) * ε) * Real.exp ((18 / 5 : ℝ) * ε)) *
        ((13 / 12 : ℝ) ^ ε * (54 / 5 : ℝ) ^ ε) := by
        refine mul_le_mul
          (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hcancel
            (mul_nonneg (by positivity) (Real.rpow_nonneg h1me.le _)) (Real.exp_pos _).le)
          (mul_le_mul hgeo_pow h10_pow (Real.rpow_nonneg h10_nn _) (by positivity))
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg h10_nn _))
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ ≤ Real.exp (-(41 / 15 : ℝ) * ε) * Real.exp ((41 / 15 : ℝ) * ε) := by
        rw [← Real.exp_add, show -(19 / 3 : ℝ) * ε + (18 / 5 : ℝ) * ε = -(41 / 15 : ℝ) * ε by ring]
        exact mul_le_mul_of_nonneg_left hprod_pow (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Helper: finite geometric series bound `∑ k ∈ range m, r^k ≤ 1 / (1 - r)` for `r ∈ [0, 1)`. -/
lemma sum_geom_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ range m, r ^ k ≤ 1 / (1 - r) := by
  have h1 : (1 - r) * ∑ k ∈ range m, r ^ k = 1 - r ^ m := by
    have := geom_sum_mul r m
    linarith
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos]
  linarith [pow_nonneg hr0 m]

/-- **the corresponding analytic bound (Term I — Singleton `m = 1` Sum over ALL `k ≥ 1` before Bonami–Beckner):**
    For ALL `f : Q_n → [-1, 1]` and ALL `ε ∈ (0, 1/4]`:
    `∑_{k=1}^n k ∑_{|S|=k} |f̂_{2ε}(S)|^{2 - 2ε/k} ≤ e^{-ε} E_{2 - 2ε}(f)`. -/
lemma thm_B7_termI_bound {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ∑ k ∈ Icc 1 n, (k : ℝ) *
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
        |fourierCoeff (heatOp (2 * ε) f) S| ^ (2 - 2 * ε / (k : ℝ)) ≤
      Real.exp (-ε) * derivEnergy (2 - 2 * ε) f := by
  have hεlt1 : ε < 1 := by linarith
  have h1m2e : 0 < 1 - 2 * ε := by linarith
  have hW_le : ∀ k : ℕ, levelWeight k f ≤ 1 := fun k => by
    unfold levelWeight
    calc _ ≤ ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = expect (fun x => (f x) ^ 2) := parseval f
      _ ≤ expect (fun _ => (1 : ℝ)) := expect_mono fun x => by
          rw [← sq_abs]; nlinarith [hf x, abs_nonneg (f x)]
      _ = 1 := expect_const 1
  -- Step 1: Apply `thm_B5m_singleton` to `heatOp (2 * ε) f` at every level `k ∈ Icc 1 n`:
  have hlevel : ∀ k ∈ Icc 1 n,
      (k : ℝ) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
        |fourierCoeff (heatOp (2 * ε) f) S| ^ (2 - 2 * ε / (k : ℝ)) ≤
      Real.exp (-3 * ε + 4 * ε ^ 2) *
        ∑ j : Fin n, Real.exp (-4 * ε * ((k - 1 : ℕ) : ℝ)) * (levelMarginal k f {j}) ^ (1 - ε) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hsb := thm_B5m_singleton hk1 hε0 hεlt1 (heatOp (2 * ε) f)
    -- `levelWeight k (heatOp (2ε) f) = exp (-4εk) * levelWeight k f ≤ exp (-4εk)`:
    have hWk_shift : levelWeight k (heatOp (2 * ε) f) = Real.exp (-4 * ε * (k : ℝ)) * levelWeight k f := by
      unfold levelWeight heatOp
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [fourierCoeff_noiseOp, (mem_powersetCard.mp hS).2, mul_pow, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul]
      congr 1; congr 1; push_cast; ring
    have hWm_shift : ∀ j : Fin n,
        levelMarginal k (heatOp (2 * ε) f) {j} = Real.exp (-4 * ε * (k : ℝ)) * levelMarginal k f {j} := by
      intro j; unfold levelMarginal heatOp
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [fourierCoeff_noiseOp, (mem_powersetCard.mp (mem_filter.mp hS).1).2, mul_pow,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; congr 1; push_cast; ring
    have hWkp : (levelWeight k (heatOp (2 * ε) f)) ^ (ε * (1 - 1 / (k : ℝ))) ≤
        Real.exp (-4 * ε ^ 2 * ((k - 1 : ℕ) : ℝ)) := by
      rw [hWk_shift]
      have h1 : Real.exp (-4 * ε * (k : ℝ)) * levelWeight k f ≤ Real.exp (-4 * ε * (k : ℝ)) := by
        nlinarith [hW_le k, Real.exp_pos (-4 * ε * (k : ℝ))]
      have hexp_nn : 0 ≤ ε * (1 - 1 / (k : ℝ)) := by
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have : 1 / (k : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hk_ge1
        nlinarith
      have h2 := Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (levelWeight_nonneg k f)) h1 hexp_nn
      rw [← Real.exp_mul] at h2
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
      have h3 : -4 * ε * (k : ℝ) * (ε * (1 - 1 / (k : ℝ))) = -4 * ε ^ 2 * ((k - 1 : ℕ) : ℝ) := by
        rw [hkm1]; have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        field_simp [hkpos.ne']
      rwa [h3] at h2
    have hsum_shift : ∑ j : Fin n, (levelMarginal k (heatOp (2 * ε) f) {j}) ^ (1 - ε) =
        Real.exp (-4 * ε * (1 - ε) * (k : ℝ)) * ∑ j : Fin n, (levelMarginal k f {j}) ^ (1 - ε) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hWm_shift j, Real.mul_rpow (Real.exp_pos _).le (levelMarginal_nonneg k f {j}), ← Real.exp_mul]
      congr 2; ring
    rw [hsum_shift] at hsb
    have hcomb := hsb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hWkp (Real.exp_pos ε).le)
      (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun j _ => Real.rpow_nonneg (levelMarginal_nonneg k f {j}) _)))
    refine hcomb.trans (le_of_eq ?_)
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
    have hexp_all : Real.exp ε * Real.exp (-4 * ε ^ 2 * ((k - 1 : ℕ) : ℝ)) *
        Real.exp (-4 * ε * (1 - ε) * (k : ℝ)) =
        Real.exp (-3 * ε + 4 * ε ^ 2) * Real.exp (-4 * ε * ((k - 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hkm1]
      congr 1; ring
    calc Real.exp ε * Real.exp (-4 * ε ^ 2 * ((k - 1 : ℕ) : ℝ)) *
          (Real.exp (-4 * ε * (1 - ε) * (k : ℝ)) * ∑ j : Fin n, (levelMarginal k f {j}) ^ (1 - ε))
        = (Real.exp ε * Real.exp (-4 * ε ^ 2 * ((k - 1 : ℕ) : ℝ)) *
            Real.exp (-4 * ε * (1 - ε) * (k : ℝ))) *
          ∑ j : Fin n, (levelMarginal k f {j}) ^ (1 - ε) := by ring
      _ = Real.exp (-3 * ε + 4 * ε ^ 2) *
          (Real.exp (-4 * ε * ((k - 1 : ℕ) : ℝ)) * ∑ j : Fin n, (levelMarginal k f {j}) ^ (1 - ε)) := by
          rw [hexp_all]; ring
      _ = Real.exp (-3 * ε + 4 * ε ^ 2) *
          ∑ j : Fin n, Real.exp (-4 * ε * ((k - 1 : ℕ) : ℝ)) * (levelMarginal k f {j}) ^ (1 - ε) := by
          rw [mul_sum]
  -- Step 2: Swap sums over `k` and `j`, then apply Hölder `(1/(1-ε), 1/ε)` + Bonami–Beckner for each `j`:
  have hj_bound : ∀ j : Fin n,
      ∑ k ∈ Icc 1 n, Real.exp (-4 * ε * ((k - 1 : ℕ) : ℝ)) * (levelMarginal k f {j}) ^ (1 - ε) ≤
        (1 / (1 - Real.exp (-1))) ^ ε * lpPow (2 - 2 * ε) (deriv j f) := by
    intro j
    have hrew : ∀ k ∈ Icc 1 n,
        Real.exp (-4 * ε * ((k - 1 : ℕ) : ℝ)) * (levelMarginal k f {j}) ^ (1 - ε) =
          (Real.exp (-3 * ε * ((k - 1 : ℕ) : ℝ)) * levelMarginal k f {j}) ^ (1 - ε) *
          (Real.exp (-(1 + 3 * ε) * ((k - 1 : ℕ) : ℝ))) ^ (1 - (1 - ε)) := fun k _ => by
      rw [Real.mul_rpow (Real.exp_pos _).le (levelMarginal_nonneg k f {j}),
        ← Real.exp_mul, ← Real.exp_mul]
      calc Real.exp (-4 * ε * ((k - 1 : ℕ) : ℝ)) * (levelMarginal k f {j}) ^ (1 - ε)
          = (Real.exp (-3 * ε * ((k - 1 : ℕ) : ℝ) * (1 - ε)) *
              Real.exp (-(1 + 3 * ε) * ((k - 1 : ℕ) : ℝ) * (1 - (1 - ε)))) *
            (levelMarginal k f {j}) ^ (1 - ε) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = _ := by ring
    rw [sum_congr rfl hrew]
    have hhold := finset_holder_rpow (Icc 1 n)
      (a := fun k => Real.exp (-3 * ε * ((k - 1 : ℕ) : ℝ)) * levelMarginal k f {j})
      (b := fun k => Real.exp (-(1 + 3 * ε) * ((k - 1 : ℕ) : ℝ)))
      (fun k _ => mul_nonneg (Real.exp_pos _).le (levelMarginal_nonneg k f {j}))
      (fun k _ => (Real.exp_pos _).le)
      (by linarith : 0 < 1 - ε) (by linarith : 1 - ε < 1)
    rw [show 1 - (1 - ε) = ε by ring] at hhold ⊢
    -- Bound Factor 1 by Bonami–Beckner on `uSingle j f`:
    have hfac1 : (∑ k ∈ Icc 1 n, Real.exp (-3 * ε * ((k - 1 : ℕ) : ℝ)) * levelMarginal k f {j}) ^ (1 - ε) ≤
        lpPow (2 - 2 * ε) (deriv j f) := by
      have hbb := bonami_beckner_L2_le_Lp (p := 2 - 2 * ε) (by linarith) (by linarith) (uSingle j f)
      rw [show (2 - 2 * ε) / 2 = 1 - ε by ring, show (2 - 2 * ε) - 1 = 1 - 2 * ε by ring] at hbb
      have hparse : expect (fun x => (noiseOp (Real.sqrt (1 - 2 * ε)) (uSingle j f) x) ^ 2) =
          ∑ T : Finset (Fin n), (1 - 2 * ε) ^ T.card * (fourierCoeff (uSingle j f) T) ^ 2 := by
        rw [← parseval]
        refine sum_congr rfl fun T _ => ?_
        rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm T.card 2, pow_mul, Real.sq_sqrt h1m2e.le]
      have hsum_le : ∑ k ∈ Icc 1 n, Real.exp (-3 * ε * ((k - 1 : ℕ) : ℝ)) * levelMarginal k f {j} ≤
          expect (fun x => (noiseOp (Real.sqrt (1 - 2 * ε)) (uSingle j f) x) ^ 2) := by
        rw [hparse]
        have hstep : ∀ k ∈ Icc 1 n,
            Real.exp (-3 * ε * ((k - 1 : ℕ) : ℝ)) * levelMarginal k f {j} ≤
              ∑ T ∈ (univ : Finset (Fin n)).powersetCard (k - 1),
                (1 - 2 * ε) ^ T.card * (fourierCoeff (uSingle j f) T) ^ 2 := by
          intro k hk
          have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
          rw [← sum_sq_fourierCoeff_uSingle hk1 j f, mul_sum]
          refine sum_le_sum fun T hT => ?_
          rw [(mem_powersetCard.mp hT).2]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [show -3 * ε * ((k - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) * (-3 * ε) by ring, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_three_mul_le hε0.le hε1) (k - 1)
        calc ∑ k ∈ Icc 1 n, Real.exp (-3 * ε * ((k - 1 : ℕ) : ℝ)) * levelMarginal k f {j}
            ≤ ∑ k ∈ Icc 1 n, ∑ T ∈ (univ : Finset (Fin n)).powersetCard (k - 1),
                (1 - 2 * ε) ^ T.card * (fourierCoeff (uSingle j f) T) ^ 2 := sum_le_sum hstep
          _ = ∑ T ∈ (Icc 1 n).biUnion (fun k => (univ : Finset (Fin n)).powersetCard (k - 1)),
                (1 - 2 * ε) ^ T.card * (fourierCoeff (uSingle j f) T) ^ 2 := by
              rw [sum_biUnion]
              intro k₁ hk₁ k₂ hk₂ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro T hT1 hT2
              have h1 := (mem_Icc.mp hk₁).1; have h2 := (mem_Icc.mp hk₂).1
              have hc1 := (mem_powersetCard.mp hT1).2; have hc2 := (mem_powersetCard.mp hT2).2
              omega
          _ ≤ ∑ T : Finset (Fin n), (1 - 2 * ε) ^ T.card * (fourierCoeff (uSingle j f) T) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
                mul_nonneg (pow_nonneg h1m2e.le _) (sq_nonneg _)
      have hpow := Real.rpow_le_rpow
        (sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (levelMarginal_nonneg k f {j}))
        hsum_le (by linarith : 0 ≤ 1 - ε)
      exact hpow.trans (by rw [← lpPow_uSingle (2 - 2 * ε) j f]; exact hbb)
    -- Bound Factor 2 by geometric series `≤ (1 / (1 - e^{-1}))^ε`:
    have hfac2 : (∑ k ∈ Icc 1 n, Real.exp (-(1 + 3 * ε) * ((k - 1 : ℕ) : ℝ))) ^ ε ≤
        (1 / (1 - Real.exp (-1))) ^ ε := by
      refine Real.rpow_le_rpow (sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_ hε0.le
      have h1 : ∑ k ∈ Icc 1 n, Real.exp (-(1 + 3 * ε) * ((k - 1 : ℕ) : ℝ)) ≤
          ∑ k ∈ Icc 1 n, (Real.exp (-1)) ^ (k - 1) := by
        refine sum_le_sum fun k _ => ?_
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1)])
      have h2 : ∑ k ∈ Icc 1 n, (Real.exp (-1)) ^ (k - 1) = ∑ m ∈ range n, (Real.exp (-1)) ^ m := by
        refine Finset.sum_nbij' (fun k => k - 1) (fun m => m + 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
        · intro m hm; simp only [mem_Icc, mem_range] at hm ⊢; omega
        · intro k hk; simp only [mem_Icc] at hk; omega
        · intro m _; omega
        · intro _ _; rfl
      rw [h2] at h1
      exact h1.trans (sum_geom_le_inv_one_sub (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num)) n)
    calc _ ≤ _ := hhold
      _ ≤ lpPow (2 - 2 * ε) (deriv j f) * (1 / (1 - Real.exp (-1))) ^ ε :=
          mul_le_mul hfac1 hfac2 (Real.rpow_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) _)
            (lpPow_nonneg _ _)
      _ = (1 / (1 - Real.exp (-1))) ^ ε * lpPow (2 - 2 * ε) (deriv j f) := mul_comm _ _
  -- Combine Step 1 and Step 2:
  calc ∑ k ∈ Icc 1 n, (k : ℝ) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
          |fourierCoeff (heatOp (2 * ε) f) S| ^ (2 - 2 * ε / (k : ℝ))
      ≤ ∑ k ∈ Icc 1 n, Real.exp (-3 * ε + 4 * ε ^ 2) *
          ∑ j : Fin n, Real.exp (-4 * ε * ((k - 1 : ℕ) : ℝ)) * (levelMarginal k f {j}) ^ (1 - ε) :=
        sum_le_sum hlevel
    _ = Real.exp (-3 * ε + 4 * ε ^ 2) *
          ∑ j : Fin n, ∑ k ∈ Icc 1 n,
            Real.exp (-4 * ε * ((k - 1 : ℕ) : ℝ)) * (levelMarginal k f {j}) ^ (1 - ε) := by
        rw [← mul_sum, sum_comm]
    _ ≤ Real.exp (-3 * ε + 4 * ε ^ 2) *
          ∑ j : Fin n, (1 / (1 - Real.exp (-1))) ^ ε * lpPow (2 - 2 * ε) (deriv j f) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hj_bound j) (Real.exp_pos _).le
    _ = (Real.exp (-3 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-1))) ^ ε) *
          derivEnergy (2 - 2 * ε) f := by
        rw [← mul_sum]; unfold derivEnergy; ring
    _ ≤ Real.exp (-ε) * derivEnergy (2 - 2 * ε) f :=
        mul_le_mul_of_nonneg_right (b7_constI_le_exp_neg hε0.le hε1) (derivEnergy_nonneg _ _)

/-- **the corresponding analytic bound (Term II — Pairwise `m = 2` Sum over ALL `k ≥ 2` before Bonami–Beckner):**
    For ALL `f : Q_n → [-1, 1]` and ALL `ε ∈ (0, 1/4]`:
    `∑_{k=2}^n k(k - 1) ∑_{|S|=k} |f̂_{2ε}(S)|^{2 - 2ε/k} ≤ Const_II(ε) * E(f)^{ε/2} * E_off(f)^{1 - ε/2}`. -/
lemma thm_B7_termII_bound {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ∑ k ∈ Icc 2 n, ((k * (k - 1) : ℕ) : ℝ) *
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
        |fourierCoeff (heatOp (2 * ε) f) S| ^ (2 - 2 * ε / (k : ℝ)) ≤
      (Real.exp (-7 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-4))) ^ (ε / 2) * b3Const ε) *
        (svEnergy ε f) ^ (ε / 2) * (svEnergyOff ε f) ^ (1 - ε / 2) := by
  have h1me : 0 < 1 - ε := by linarith
  have hW_le : ∀ k : ℕ, levelWeight k f ≤ 1 := fun k => by
    unfold levelWeight
    calc _ ≤ ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = expect (fun x => (f x) ^ 2) := parseval f
      _ ≤ expect (fun _ => (1 : ℝ)) := expect_mono fun x => by
          rw [← sq_abs]; nlinarith [hf x, abs_nonneg (f x)]
      _ = 1 := expect_const 1
  -- Step 1: Apply `thm_B5_pairwise_ordered` + `b5mConst_le_exp` at every level `k ∈ Icc 2 n`:
  have hlevel : ∀ k ∈ Icc 2 n,
      ((k * (k - 1) : ℕ) : ℝ) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
          |fourierCoeff (heatOp (2 * ε) f) S| ^ (2 - 2 * ε / (k : ℝ)) ≤
      Real.exp (-7 * ε + 4 * ε ^ 2) *
        ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
          Real.exp (-4 * ε * ((k - 2 : ℕ) : ℝ)) *
            (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) := by
    intro k hk
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hb5 := thm_B5_pairwise_ordered hk2 hε0 (by linarith) (heatOp (2 * ε) f)
    have hWk_shift : levelWeight k (heatOp (2 * ε) f) = Real.exp (-4 * ε * (k : ℝ)) * levelWeight k f := by
      unfold levelWeight heatOp
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [fourierCoeff_noiseOp, (mem_powersetCard.mp hS).2, mul_pow, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul]
      congr 1; congr 1; push_cast; ring
    have hWm_shift : ∀ j ℓ : Fin n,
        levelMarginal k (heatOp (2 * ε) f) ({j, ℓ} : Finset (Fin n)) =
          Real.exp (-4 * ε * (k : ℝ)) * levelMarginal k f ({j, ℓ} : Finset (Fin n)) := by
      intro j ℓ; unfold levelMarginal heatOp
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [fourierCoeff_noiseOp, (mem_powersetCard.mp (mem_filter.mp hS).1).2, mul_pow,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; congr 1; push_cast; ring
    have hWkp : (levelWeight k (heatOp (2 * ε) f)) ^ ((ε / 2) * (1 - 2 / (k : ℝ))) ≤
        Real.exp (-2 * ε ^ 2 * ((k - 2 : ℕ) : ℝ)) := by
      rw [hWk_shift]
      have h1 : Real.exp (-4 * ε * (k : ℝ)) * levelWeight k f ≤ Real.exp (-4 * ε * (k : ℝ)) := by
        nlinarith [hW_le k, Real.exp_pos (-4 * ε * (k : ℝ))]
      have hexp_nn : 0 ≤ (ε / 2) * (1 - 2 / (k : ℝ)) := by
        have hkr : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
        have : 2 / (k : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hkr
        nlinarith
      have h2 := Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (levelWeight_nonneg k f)) h1 hexp_nn
      rw [← Real.exp_mul] at h2
      have hkm2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk2]; simp
      have h3 : -4 * ε * (k : ℝ) * ((ε / 2) * (1 - 2 / (k : ℝ))) = -2 * ε ^ 2 * ((k - 2 : ℕ) : ℝ) := by
        rw [hkm2]; have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        field_simp [hkpos.ne']; ring
      rwa [h3] at h2
    have hsum_shift : ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
          (levelMarginal k (heatOp (2 * ε) f) ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) =
        Real.exp (-4 * ε * (1 - ε / 2) * (k : ℝ)) *
          ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
            (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun ℓ _ => ?_
      rw [hWm_shift j ℓ, Real.mul_rpow (Real.exp_pos _).le (levelMarginal_nonneg k f _), ← Real.exp_mul]
      congr 2; ring
    rw [hsum_shift] at hb5
    have hconst : b5mConst k 2 ε ≤ Real.exp ε := b5mConst_le_exp (by norm_num) hk2 hε0.le
    have hcomb := hb5.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hconst hWkp (Real.rpow_nonneg (levelWeight_nonneg k _) _) (Real.exp_pos ε).le)
      (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        Real.rpow_nonneg (levelMarginal_nonneg k f _) _)))
    refine hcomb.trans (le_of_eq ?_)
    have hkm2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk2]; simp
    have hexp_all : Real.exp ε * Real.exp (-2 * ε ^ 2 * ((k - 2 : ℕ) : ℝ)) *
        Real.exp (-4 * ε * (1 - ε / 2) * (k : ℝ)) =
        Real.exp (-7 * ε + 4 * ε ^ 2) * Real.exp (-4 * ε * ((k - 2 : ℕ) : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hkm2]
      congr 1; ring
    calc Real.exp ε * Real.exp (-2 * ε ^ 2 * ((k - 2 : ℕ) : ℝ)) *
          (Real.exp (-4 * ε * (1 - ε / 2) * (k : ℝ)) *
            ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
              (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2))
        = (Real.exp ε * Real.exp (-2 * ε ^ 2 * ((k - 2 : ℕ) : ℝ)) *
            Real.exp (-4 * ε * (1 - ε / 2) * (k : ℝ))) *
          ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
            (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) := by ring
      _ = Real.exp (-7 * ε + 4 * ε ^ 2) *
          (Real.exp (-4 * ε * ((k - 2 : ℕ) : ℝ)) *
            ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
              (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2)) := by
          rw [hexp_all]; ring
      _ = Real.exp (-7 * ε + 4 * ε ^ 2) *
          ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
            Real.exp (-4 * ε * ((k - 2 : ℕ) : ℝ)) *
              (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) := by
          simp_rw [mul_sum]
  -- Step 2: For each ordered pair `j ≠ ℓ`, sum over `k ∈ Icc 2 n` via Hölder `(1/(1-ε/2), 2/ε)` + BB:
  have hpair_bound : ∀ j : Fin n, ∀ ℓ ∈ univ.erase j,
      ∑ k ∈ Icc 2 n, Real.exp (-4 * ε * ((k - 2 : ℕ) : ℝ)) *
          (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) ≤
        (1 / (1 - Real.exp (-4))) ^ (ε / 2) * lpPow (2 - ε) (deriv j (deriv ℓ f)) := by
    intro j ℓ hℓ
    have hjl : j ≠ ℓ := (mem_erase.mp hℓ).1.symm
    have hrew : ∀ k ∈ Icc 2 n,
        Real.exp (-4 * ε * ((k - 2 : ℕ) : ℝ)) *
            (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) =
          (Real.exp (-2 * ε * ((k - 2 : ℕ) : ℝ)) * levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) *
          (Real.exp (-(4 + 2 * ε) * ((k - 2 : ℕ) : ℝ))) ^ (1 - (1 - ε / 2)) := fun k _ => by
      rw [Real.mul_rpow (Real.exp_pos _).le (levelMarginal_nonneg k f _),
        ← Real.exp_mul, ← Real.exp_mul]
      calc Real.exp (-4 * ε * ((k - 2 : ℕ) : ℝ)) *
              (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2)
          = (Real.exp (-2 * ε * ((k - 2 : ℕ) : ℝ) * (1 - ε / 2)) *
              Real.exp (-(4 + 2 * ε) * ((k - 2 : ℕ) : ℝ) * (1 - (1 - ε / 2)))) *
            (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = _ := by ring
    rw [sum_congr rfl hrew]
    have hhold := finset_holder_rpow (Icc 2 n)
      (a := fun k => Real.exp (-2 * ε * ((k - 2 : ℕ) : ℝ)) * levelMarginal k f ({j, ℓ} : Finset (Fin n)))
      (b := fun k => Real.exp (-(4 + 2 * ε) * ((k - 2 : ℕ) : ℝ)))
      (fun k _ => mul_nonneg (Real.exp_pos _).le (levelMarginal_nonneg k f _))
      (fun k _ => (Real.exp_pos _).le)
      (by linarith : 0 < 1 - ε / 2) (by linarith : 1 - ε / 2 < 1)
    rw [show 1 - (1 - ε / 2) = ε / 2 by ring] at hhold ⊢
    -- Bound Factor 1 by Bonami–Beckner on `uPair j ℓ f` (`r = 2 - ε`, `√(r - 1) = √(1 - ε)`):
    have hfac1 : (∑ k ∈ Icc 2 n, Real.exp (-2 * ε * ((k - 2 : ℕ) : ℝ)) *
          levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) ≤
        lpPow (2 - ε) (deriv j (deriv ℓ f)) := by
      have hbb := bonami_beckner_L2_le_Lp (p := 2 - ε) (by linarith) (by linarith) (uPair j ℓ f)
      rw [show (2 - ε) / 2 = 1 - ε / 2 by ring, show (2 - ε) - 1 = 1 - ε by ring] at hbb
      have hparse : expect (fun x => (noiseOp (Real.sqrt (1 - ε)) (uPair j ℓ f) x) ^ 2) =
          ∑ T : Finset (Fin n), (1 - ε) ^ T.card * (fourierCoeff (uPair j ℓ f) T) ^ 2 := by
        rw [← parseval]
        refine sum_congr rfl fun T _ => ?_
        rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm T.card 2, pow_mul, Real.sq_sqrt h1me.le]
      have hsum_le : ∑ k ∈ Icc 2 n, Real.exp (-2 * ε * ((k - 2 : ℕ) : ℝ)) *
            levelMarginal k f ({j, ℓ} : Finset (Fin n)) ≤
          expect (fun x => (noiseOp (Real.sqrt (1 - ε)) (uPair j ℓ f) x) ^ 2) := by
        rw [hparse]
        have hstep : ∀ k ∈ Icc 2 n,
            Real.exp (-2 * ε * ((k - 2 : ℕ) : ℝ)) * levelMarginal k f ({j, ℓ} : Finset (Fin n)) ≤
              ∑ T ∈ (univ : Finset (Fin n)).powersetCard (k - 2),
                (1 - ε) ^ T.card * (fourierCoeff (uPair j ℓ f) T) ^ 2 := by
          intro k hk
          have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
          rw [← sum_sq_fourierCoeff_uPair hk2 hjl f, mul_sum]
          refine sum_le_sum fun T hT => ?_
          rw [(mem_powersetCard.mp hT).2]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [show -2 * ε * ((k - 2 : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) * (-2 * ε) by ring, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le hε0.le hε1) (k - 2)
        calc ∑ k ∈ Icc 2 n, Real.exp (-2 * ε * ((k - 2 : ℕ) : ℝ)) *
                levelMarginal k f ({j, ℓ} : Finset (Fin n))
            ≤ ∑ k ∈ Icc 2 n, ∑ T ∈ (univ : Finset (Fin n)).powersetCard (k - 2),
                (1 - ε) ^ T.card * (fourierCoeff (uPair j ℓ f) T) ^ 2 := sum_le_sum hstep
          _ = ∑ T ∈ (Icc 2 n).biUnion (fun k => (univ : Finset (Fin n)).powersetCard (k - 2)),
                (1 - ε) ^ T.card * (fourierCoeff (uPair j ℓ f) T) ^ 2 := by
              rw [sum_biUnion]
              intro k₁ hk₁ k₂ hk₂ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro T hT1 hT2
              have h1 := (mem_Icc.mp hk₁).1; have h2 := (mem_Icc.mp hk₂).1
              have hc1 := (mem_powersetCard.mp hT1).2; have hc2 := (mem_powersetCard.mp hT2).2
              omega
          _ ≤ ∑ T : Finset (Fin n), (1 - ε) ^ T.card * (fourierCoeff (uPair j ℓ f) T) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
                mul_nonneg (pow_nonneg h1me.le _) (sq_nonneg _)
      have hpow := Real.rpow_le_rpow
        (sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (levelMarginal_nonneg k f _))
        hsum_le (by linarith : 0 ≤ 1 - ε / 2)
      exact hpow.trans (by rw [← lpPow_uPair (2 - ε) j ℓ f]; exact hbb)
    -- Bound Factor 2 by geometric series `≤ (1 / (1 - e^{-4}))^{ε/2}`:
    have hfac2 : (∑ k ∈ Icc 2 n, Real.exp (-(4 + 2 * ε) * ((k - 2 : ℕ) : ℝ))) ^ (ε / 2) ≤
        (1 / (1 - Real.exp (-4))) ^ (ε / 2) := by
      refine Real.rpow_le_rpow (sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_ (by linarith)
      have h1 : ∑ k ∈ Icc 2 n, Real.exp (-(4 + 2 * ε) * ((k - 2 : ℕ) : ℝ)) ≤
          ∑ k ∈ Icc 2 n, (Real.exp (-4)) ^ (k - 2) := by
        refine sum_le_sum fun k _ => ?_
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (k - 2)])
      have h2 : ∑ k ∈ Icc 2 n, (Real.exp (-4)) ^ (k - 2) = ∑ m ∈ range (n - 1), (Real.exp (-4)) ^ m := by
        rcases lt_or_ge n 2 with hn | hn
        · have hIcc : Icc 2 n = ∅ := Icc_eq_empty (by omega)
          have hrg : n - 1 = 0 ∨ n = 1 := by omega
          rw [hIcc, sum_empty]
          rcases hrg with h0 | rfl
          · rw [h0, range_zero, sum_empty]
          · simp
        · refine Finset.sum_nbij' (fun k => k - 2) (fun m => m + 2) ?_ ?_ ?_ ?_ ?_
          · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
          · intro m hm; simp only [mem_Icc, mem_range] at hm ⊢; omega
          · intro k hk; simp only [mem_Icc] at hk; omega
          · intro m _; omega
          · intro _ _; rfl
      rw [h2] at h1
      exact h1.trans (sum_geom_le_inv_one_sub (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num)) (n - 1))
    calc _ ≤ _ := hhold
      _ ≤ lpPow (2 - ε) (deriv j (deriv ℓ f)) * (1 / (1 - Real.exp (-4))) ^ (ε / 2) :=
          mul_le_mul hfac1 hfac2 (Real.rpow_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) _)
            (lpPow_nonneg _ _)
      _ = (1 / (1 - Real.exp (-4))) ^ (ε / 2) * lpPow (2 - ε) (deriv j (deriv ℓ f)) := mul_comm _ _
  -- Step 3: Combine via `thm_B3c_hessian_Lr_offdiag`:
  have hswap : ∑ k ∈ Icc 2 n, ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
        Real.exp (-4 * ε * ((k - 2 : ℕ) : ℝ)) *
          (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) =
      ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, ∑ k ∈ Icc 2 n,
        Real.exp (-4 * ε * ((k - 2 : ℕ) : ℝ)) *
          (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) := by
    rw [sum_comm]; refine sum_congr rfl fun j _ => sum_comm
  calc ∑ k ∈ Icc 2 n, ((k * (k - 1) : ℕ) : ℝ) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
          |fourierCoeff (heatOp (2 * ε) f) S| ^ (2 - 2 * ε / (k : ℝ))
      ≤ ∑ k ∈ Icc 2 n, Real.exp (-7 * ε + 4 * ε ^ 2) *
          ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
            Real.exp (-4 * ε * ((k - 2 : ℕ) : ℝ)) *
              (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) := sum_le_sum hlevel
    _ = Real.exp (-7 * ε + 4 * ε ^ 2) *
          ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, ∑ k ∈ Icc 2 n,
            Real.exp (-4 * ε * ((k - 2 : ℕ) : ℝ)) *
              (levelMarginal k f ({j, ℓ} : Finset (Fin n))) ^ (1 - ε / 2) := by
        rw [← mul_sum, hswap]
    _ ≤ Real.exp (-7 * ε + 4 * ε ^ 2) *
          ∑ j : Fin n, ∑ ℓ ∈ univ.erase j,
            (1 / (1 - Real.exp (-4))) ^ (ε / 2) * lpPow (2 - ε) (deriv j (deriv ℓ f)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => sum_le_sum fun ℓ hℓ => hpair_bound j ℓ hℓ)
          (Real.exp_pos _).le
    _ = (Real.exp (-7 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-4))) ^ (ε / 2)) *
          ∑ j : Fin n, ∑ ℓ ∈ univ.erase j, lpPow (2 - ε) (deriv j (deriv ℓ f)) := by
        simp_rw [← mul_sum]; ring
    _ ≤ (Real.exp (-7 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-4))) ^ (ε / 2)) *
          (b3Const ε * (svEnergy ε f) ^ (ε / 2) * (svEnergyOff ε f) ^ (1 - ε / 2)) := by
        have hden4 : 0 < 1 - Real.exp (-4) := by
          have he4 : (13 : ℝ) ≤ Real.exp 4 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
          have hem4 : Real.exp (-4) ≤ 1 / 13 := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he4
          linarith
        exact mul_le_mul_of_nonneg_left (thm_B3c_hessian_Lr_offdiag hε0 (by linarith) hf) (by positivity)
    _ = (Real.exp (-7 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-4))) ^ (ε / 2) * b3Const ε) *
          (svEnergy ε f) ^ (ε / 2) * (svEnergyOff ε f) ^ (1 - ε / 2) := by ring

/-- **the corresponding analytic bound (Time-Shifted `SV-HFD` at `t₀ = 2ε` — Exact Diagonal + Off-Diagonal Form):**
    For ALL `f : Q_n → [-1, 1]` and ALL `ε ∈ (0, 1/4]`:
    `mFunctionalDeriv ε (heatOp (2ε) f) ≤ 2(1 - ε) E_{2 - 2ε}(f) + 2 Const_II(ε) E_off(f)`. -/
lemma thm_B7_shifted_deriv_split {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    mFunctionalDeriv ε (heatOp (2 * ε) f) ≤
      2 * (1 - ε) * derivEnergy (2 - 2 * ε) f +
      2 * (Real.exp (-7 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-4))) ^ (ε / 2) * b3Const ε) *
        svEnergyOff ε f := by
  have hden4 : 0 < 1 - Real.exp (-4) := by
    have he4 : (13 : ℝ) ≤ Real.exp 4 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hem4 : Real.exp (-4) ≤ 1 / 13 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he4
    linarith
  set C2 := Real.exp (-7 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-4))) ^ (ε / 2) * b3Const ε
  have hC2_nn : 0 ≤ C2 := mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
    (b3Const_pos (by linarith)).le
  have hC2_le1 : C2 ≤ 1 := b7_constII_le_one hε0 hε1
  -- Split `mFunctionalDeriv` using `k(k - ε) = k(1 - ε) + k(k - 1)`:
  have hsplit : mFunctionalDeriv ε (heatOp (2 * ε) f) =
      2 * (1 - ε) * ∑ k ∈ Icc 1 n, (k : ℝ) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
          |fourierCoeff (heatOp (2 * ε) f) S| ^ (2 - 2 * ε / (k : ℝ)) +
      2 * ∑ k ∈ Icc 2 n, ((k * (k - 1) : ℕ) : ℝ) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
          |fourierCoeff (heatOp (2 * ε) f) S| ^ (2 - 2 * ε / (k : ℝ)) := by
    unfold mFunctionalDeriv
    have hbiU : (univ : Finset (Finset (Fin n))).erase ∅ =
        (Icc 1 n).biUnion (fun k => (univ : Finset (Fin n)).powersetCard k) := by
      ext S
      simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_Icc, mem_powersetCard,
        subset_univ, true_and]
      constructor
      · intro hne
        exact ⟨S.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
          by simpa using card_le_univ S⟩, rfl⟩
      · rintro ⟨k, ⟨hk1, _⟩, hcard⟩
        exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
    have hdisj : ∀ k₁ ∈ Icc 1 n, ∀ k₂ ∈ Icc 1 n, k₁ ≠ k₂ →
        Disjoint ((univ : Finset (Fin n)).powersetCard k₁) ((univ : Finset (Fin n)).powersetCard k₂) := by
      intro k₁ _ k₂ _ hne
      rw [Finset.disjoint_left]; intro S hS1 hS2
      exact hne ((mem_powersetCard.mp hS1).2.symm.trans (mem_powersetCard.mp hS2).2)
    rw [hbiU, sum_biUnion hdisj]
    have hsum_eq : ∑ k ∈ Icc 1 n, ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
          (S.card : ℝ) * ((S.card : ℝ) - ε) *
            |fourierCoeff (heatOp (2 * ε) f) S| ^ (2 - 2 * ε / (S.card : ℝ)) =
        (1 - ε) * ∑ k ∈ Icc 1 n, (k : ℝ) *
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
            |fourierCoeff (heatOp (2 * ε) f) S| ^ (2 - 2 * ε / (k : ℝ)) +
        ∑ k ∈ Icc 1 n, ((k * (k - 1) : ℕ) : ℝ) *
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
            |fourierCoeff (heatOp (2 * ε) f) S| ^ (2 - 2 * ε / (k : ℝ)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      rw [← mul_assoc, ← add_mul, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [(mem_powersetCard.mp hS).2]
      have hcast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hk1]; push_cast; ring
      rw [hcast]; ring
    have hdrop1 : ∑ k ∈ Icc 1 n, ((k * (k - 1) : ℕ) : ℝ) *
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
            |fourierCoeff (heatOp (2 * ε) f) S| ^ (2 - 2 * ε / (k : ℝ)) =
        ∑ k ∈ Icc 2 n, ((k * (k - 1) : ℕ) : ℝ) *
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
            |fourierCoeff (heatOp (2 * ε) f) S| ^ (2 - 2 * ε / (k : ℝ)) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have h1m : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hn0⟩
        have hIcc : (Icc 1 n).erase 1 = Icc 2 n := by
          ext k; simp only [mem_erase, mem_Icc]; omega
        rw [← add_sum_erase (Icc 1 n) _ h1m, hIcc]
        simp
    rw [hsum_eq, hdrop1]; ring
  rw [hsplit]
  have hT1 := thm_B7_termI_bound hε0 hε1 hf
  have hT2 := thm_B7_termII_bound hε0 hε1 hf
  -- Young: `E^{ε/2} * E_off^{1 - ε/2} ≤ (ε / 2) * E_diag + E_off`:
  have hyoung : (svEnergy ε f) ^ (ε / 2) * (svEnergyOff ε f) ^ (1 - ε / 2) ≤
      (ε / 2) * derivEnergy (2 - 2 * ε) f + svEnergyOff ε f := by
    have h1 := young_rpow (svEnergy_nonneg ε f) (svEnergyOff_nonneg ε f)
      (by linarith : 0 < ε / 2) (by linarith : ε / 2 < 1)
    have h2 : (ε / 2) * svEnergy ε f + (1 - ε / 2) * svEnergyOff ε f =
        (ε / 2) * derivEnergy (2 - 2 * ε) f + svEnergyOff ε f := by
      rw [svEnergy_eq_diag_add_off (by linarith)]; ring
    linarith
  -- Diagonal coefficient check: `2(1 - ε) e^{-ε} + ε C2 ≤ 2(1 - ε)` since `e^{-ε} ≤ 1 - (4/5)ε` on `[0, 1/4]`!
  have hdiag_coef : 2 * (1 - ε) * Real.exp (-ε) + ε * C2 ≤ 2 * (1 - ε) := by
    have hexp_le : Real.exp (-ε) ≤ 1 - (4 / 5 : ℝ) * ε := by
      rw [Real.exp_neg]
      have h1 : (Real.exp ε)⁻¹ ≤ (1 + ε)⁻¹ :=
        inv_anti₀ (show (0 : ℝ) < 1 + ε by linarith) (by linarith [Real.add_one_le_exp ε])
      have h2 : (1 + ε)⁻¹ ≤ 1 - (4 / 5 : ℝ) * ε := by
        rw [inv_eq_one_div, div_le_iff₀ (show (0 : ℝ) < 1 + ε by linarith)]; nlinarith
      exact h1.trans h2
    have h1 : 2 * (1 - ε) * Real.exp (-ε) ≤ 2 * (1 - ε) * (1 - (4 / 5 : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left hexp_le (by linarith)
    nlinarith
  have hT2_y : 2 * (C2 * (svEnergy ε f) ^ (ε / 2) * (svEnergyOff ε f) ^ (1 - ε / 2)) ≤
      ε * C2 * derivEnergy (2 - 2 * ε) f + 2 * C2 * svEnergyOff ε f := by
    have h1 := mul_le_mul_of_nonneg_left hyoung (show 0 ≤ 2 * C2 by linarith)
    linarith
  have hT1_m := mul_le_mul_of_nonneg_left hT1 (show 0 ≤ 2 * (1 - ε) by linarith)
  have hT2_m := mul_le_mul_of_nonneg_left hT2 (by norm_num : (0 : ℝ) ≤ 2)
  have hdiag_m := mul_le_mul_of_nonneg_right hdiag_coef (derivEnergy_nonneg (2 - 2 * ε) f)
  linarith

/-- **the corresponding analytic bound (Part A — `ε`-Uniform Noise-Smoothed Full Conjecture 4.3 on `(0, 1/4]`):**
    For EVERY `n`, EVERY `f : Q_n → [-1, 1]` (arbitrary degree!), and EVERY `ε ∈ (0, 1/4]`:
    `ℳ_ε(T_{e^{-2ε}} f) ≤ ((1 - ε) / (1 - 2ε)) * E_{2 - 2ε}(f)`. -/
theorem thm_B7_noise_smoothed_conj43 {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    mFunctional ε (noiseOp (Real.exp (-2 * ε)) f) ≤
      ((1 - ε) / (1 - 2 * ε)) * derivEnergy (2 - 2 * ε) f := by
  have h1me : 0 < 1 - ε := by linarith
  have h1m2e : 0 < 1 - 2 * ε := by linarith
  set C : ℝ := (1 - ε) / (1 - 2 * ε)
  have hC_ge1 : 1 ≤ C := by dsimp [C]; rw [one_le_div h1m2e]; linarith
  let g₁ : ℝ → ℝ := fun t => mFunctional ε (heatOp t f)
  let g₂ : ℝ → ℝ := fun t => derivEnergy (2 - 2 * ε) (heatOp (t - 2 * ε) f)
  have hd₂ : ∀ t ≥ 2 * ε, HasDerivAt g₂
      (-(2 - 2 * ε) * ∑ i : Fin n,
        dirichletBilin (deriv i (heatOp (t - 2 * ε) f))
          (fun x => signedPow (1 - 2 * ε) (deriv i (heatOp (t - 2 * ε) f) x))) t := by
    intro t _
    have hshift : HasDerivAt (fun s => s - 2 * ε) 1 t := (hasDerivAt_id t).sub_const (2 * ε)
    have hcomp := (hasDerivAt_derivEnergy_heat hε0 (by linarith) f (t - 2 * ε)).comp t hshift
    simpa only [g₂, Function.comp_def, mul_one] using hcomp
  have hcmp : ∀ t ≥ 2 * ε,
      C * (-(2 - 2 * ε) * ∑ i : Fin n,
        dirichletBilin (deriv i (heatOp (t - 2 * ε) f))
          (fun x => signedPow (1 - 2 * ε) (deriv i (heatOp (t - 2 * ε) f) x))) ≤
      -mFunctionalDeriv ε (heatOp t f) := by
    intro t ht
    set g := heatOp (t - 2 * ε) f
    have hg : ∀ x, |g x| ≤ 1 := abs_heatOp_le_one (by linarith) hf
    have hgt : heatOp t f = heatOp (2 * ε) g := by
      funext x; dsimp [g]; rw [← heatOp_add]; congr 1; ring
    rw [hgt]
    have hsp := thm_B7_shifted_deriv_split hε0 hε1 hg
    have hC2 := b7_constII_le_one hε0 hε1
    have hsp1 : mFunctionalDeriv ε (heatOp (2 * ε) g) ≤
        2 * (1 - ε) * derivEnergy (2 - 2 * ε) g + 2 * svEnergyOff ε g := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2 (by norm_num : (0 : ℝ) ≤ 2))
        (svEnergyOff_nonneg ε g)
      linarith
    have hsv := sv_dissipation_sharp hε0 (by linarith) g
    have hm := mul_le_mul_of_nonneg_left hsv (show 0 ≤ C by dsimp [C]; positivity)
    have hcoef_off : C * (2 * (1 - 2 * ε) / (1 - ε)) = 2 := by
      dsimp [C]
      rw [show ((1 - ε) / (1 - 2 * ε)) * (2 * (1 - 2 * ε) / (1 - ε)) =
          2 * ((1 - ε) / (1 - ε)) * ((1 - 2 * ε) / (1 - 2 * ε)) by ring,
        div_self h1me.ne', div_self h1m2e.ne', mul_one, mul_one]
    have hdiag_le : 2 * (1 - ε) * derivEnergy (2 - 2 * ε) g ≤
        C * (2 * (1 - ε) * derivEnergy (2 - 2 * ε) g) := by
      have := mul_le_mul_of_nonneg_right hC_ge1 (mul_nonneg (by linarith : 0 ≤ 2 * (1 - ε))
        (derivEnergy_nonneg (2 - 2 * ε) g))
      linarith
    have hL : C * (2 * (1 - ε) * derivEnergy (2 - 2 * ε) g +
        (2 * (1 - 2 * ε) / (1 - ε)) * svEnergyOff ε g) =
        C * (2 * (1 - ε) * derivEnergy (2 - 2 * ε) g) + 2 * svEnergyOff ε g := by
      calc C * (2 * (1 - ε) * derivEnergy (2 - 2 * ε) g +
            (2 * (1 - 2 * ε) / (1 - ε)) * svEnergyOff ε g)
          = C * (2 * (1 - ε) * derivEnergy (2 - 2 * ε) g) +
            (C * (2 * (1 - 2 * ε) / (1 - ε))) * svEnergyOff ε g := by ring
        _ = C * (2 * (1 - ε) * derivEnergy (2 - 2 * ε) g) + 2 * svEnergyOff ε g := by
            rw [hcoef_off]
    linarith
  have hint := heat_flow_integrate_bound (t₀ := 2 * ε) (C := C)
    (fun t _ => hasDerivAt_mFunctional_heat ε f t)
    hd₂ hcmp
    (tendsto_mFunctional_heat (by linarith) f)
    (tendsto_derivEnergy_heat (by linarith) f (2 * ε))
  have h0_eq : heatOp (2 * ε - 2 * ε) f = f := by rw [sub_self]; exact funext (heatOp_zero f)
  have h2e_eq : heatOp (2 * ε) f = noiseOp (Real.exp (-2 * ε)) f := by
    funext x; unfold heatOp; congr 2; ring
  dsimp [g₁, g₂, C] at hint
  rwa [h0_eq, h2e_eq] at hint

/-- **the corresponding analytic bound (Part B — SHARP Exact-Constant-`1` Noise-Smoothed Full Conjecture 4.3 on `(0, 1/6]`):**
    For EVERY `n`, EVERY `f : Q_n → [-1, 1]` (arbitrary degree!), and EVERY `ε ∈ (0, 1/6]`:
    `ℳ_ε(T_{e^{-2ε}} f) ≤ E_{2 - 2ε}(f)` (EXACT CONSTANT `1`!). -/
theorem thm_B7_noise_smoothed_conj43_sharp {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 6)
    {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    mFunctional ε (noiseOp (Real.exp (-2 * ε)) f) ≤ derivEnergy (2 - 2 * ε) f := by
  have h1me : 0 < 1 - ε := by linarith
  have h1m2e : 0 < 1 - 2 * ε := by linarith
  let g₁ : ℝ → ℝ := fun t => mFunctional ε (heatOp t f)
  let g₂ : ℝ → ℝ := fun t => derivEnergy (2 - 2 * ε) (heatOp (t - 2 * ε) f)
  have hd₂ : ∀ t ≥ 2 * ε, HasDerivAt g₂
      (-(2 - 2 * ε) * ∑ i : Fin n,
        dirichletBilin (deriv i (heatOp (t - 2 * ε) f))
          (fun x => signedPow (1 - 2 * ε) (deriv i (heatOp (t - 2 * ε) f) x))) t := by
    intro t _
    have hshift : HasDerivAt (fun s => s - 2 * ε) 1 t := (hasDerivAt_id t).sub_const (2 * ε)
    have hcomp := (hasDerivAt_derivEnergy_heat hε0 (by linarith) f (t - 2 * ε)).comp t hshift
    simpa only [g₂, Function.comp_def, mul_one] using hcomp
  have hcmp : ∀ t ≥ 2 * ε,
      (1 : ℝ) * (-(2 - 2 * ε) * ∑ i : Fin n,
        dirichletBilin (deriv i (heatOp (t - 2 * ε) f))
          (fun x => signedPow (1 - 2 * ε) (deriv i (heatOp (t - 2 * ε) f) x))) ≤
      -mFunctionalDeriv ε (heatOp t f) := by
    intro t ht
    set g := heatOp (t - 2 * ε) f
    have hg : ∀ x, |g x| ≤ 1 := abs_heatOp_le_one (by linarith) hf
    have hgt : heatOp t f = heatOp (2 * ε) g := by
      funext x; dsimp [g]; rw [← heatOp_add]; congr 1; ring
    rw [hgt]
    have hsp := thm_B7_shifted_deriv_split hε0 (by linarith) hg
    have hoff := b7_offRat_le_one hε0 hε1
    have h2C2 : 2 * (Real.exp (-7 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-4))) ^ (ε / 2) * b3Const ε) ≤
        2 * (1 - 2 * ε) / (1 - ε) := by
      have hm := mul_le_mul_of_nonneg_left hoff (show 0 ≤ 2 * (1 - 2 * ε) / (1 - ε) by positivity)
      have hc : (2 * (1 - 2 * ε) / (1 - ε)) * ((1 - ε) / (1 - 2 * ε)) = 2 := by
        rw [show (2 * (1 - 2 * ε) / (1 - ε)) * ((1 - ε) / (1 - 2 * ε)) =
            2 * ((1 - ε) / (1 - ε)) * ((1 - 2 * ε) / (1 - 2 * ε)) by ring,
          div_self h1me.ne', div_self h1m2e.ne', mul_one, mul_one]
      linarith [show (2 * (1 - 2 * ε) / (1 - ε)) *
        (((1 - ε) / (1 - 2 * ε)) *
          (Real.exp (-7 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-4))) ^ (ε / 2) * b3Const ε)) =
        2 * (Real.exp (-7 * ε + 4 * ε ^ 2) * (1 / (1 - Real.exp (-4))) ^ (ε / 2) * b3Const ε) by
          rw [← mul_assoc, hc]]
    have hsv := sv_dissipation_sharp hε0 (by linarith) g
    have hm := mul_le_mul_of_nonneg_right h2C2 (svEnergyOff_nonneg ε g)
    linarith
  have hint := heat_flow_integrate_bound (t₀ := 2 * ε) (C := 1)
    (fun t _ => hasDerivAt_mFunctional_heat ε f t)
    hd₂ hcmp
    (tendsto_mFunctional_heat (by linarith) f)
    (tendsto_derivEnergy_heat (by linarith) f (2 * ε))
  have h0_eq : heatOp (2 * ε - 2 * ε) f = f := by rw [sub_self]; exact funext (heatOp_zero f)
  have h2e_eq : heatOp (2 * ε) f = noiseOp (Real.exp (-2 * ε)) f := by
    funext x; unfold heatOp; congr 2; ring
  dsimp [g₁, g₂] at hint
  rw [h0_eq, h2e_eq, one_mul] at hint
  exact hint

/-- Non-empty Fourier entropy `H_{≠∅}(f) = ∑_{S ≠ ∅} η(f̂(S)²)` (in nats). -/
noncomputable def nonEmptyFourierEntropy {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, eta ((fourierCoeff f S) ^ 2)

/-- Coordinate-derivative entropy `E_ent(f) = ∑_j 𝔼[η((D_j f)²)]` (in nats). -/
noncomputable def derivEntropy {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ j : Fin n, expect (fun x => eta ((deriv j f x) ^ 2))

/-- **the corresponding analytic bound (Part C — SHARPENED Unconditional Non-Boolean `R11-1` on ALL of `[-1, 1]^{2^n}`):**
    Differentiating `thm_B7_noise_smoothed_the convex L1-gradient inequality_sharp` at `ε = 0+` proves,
    WITHOUT Booleanity or Clifford algebra, for EVERY `n` and EVERY `f : Q_n → [-1, 1]`:
    `H_{≠∅}(f) - E_ent(f) ≤ 4 ‖L f‖₂²`. -/
theorem thm_B7_nonboolean_R11_sharp {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    nonEmptyFourierEntropy f - derivEntropy f ≤ 4 * expect (fun x => (laplacian f x) ^ 2) := by
  let L : ℝ → ℝ := fun ε =>
    ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
      if fourierCoeff f S = 0 then 0
      else (S.card : ℝ) * Real.exp (-4 * ε * ((S.card : ℝ) - ε)) *
        |fourierCoeff f S| ^ (2 - 2 * ε / (S.card : ℝ))
  let R : ℝ → ℝ := fun ε =>
    ∑ j : Fin n, (∑ x : Cube n,
      if deriv j f x = 0 then 0 else |deriv j f x| ^ (2 - 2 * ε)) / (2 : ℝ) ^ n
  -- Check `L 0 = totalInfluence f = R 0`:
  have hL0 : L 0 = totalInfluence f := by
    rw [totalInfluence_eq_sum_card_mul_sq, ← add_sum_erase univ _ (mem_univ (∅ : Finset (Fin n)))]
    simp only [card_empty, Nat.cast_zero, zero_mul, zero_add]
    dsimp [L]
    refine sum_congr rfl fun S _ => ?_
    by_cases h0 : fourierCoeff f S = 0
    · simp [h0]
    · simp [h0]
  have hR0 : R 0 = totalInfluence f := by
    unfold totalInfluence influence GrossLSICut.expect
    dsimp [R]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    refine sum_congr rfl fun x _ => ?_
    by_cases h0 : deriv j f x = 0
    · simp [h0]
    · simp [h0]
  -- Check `L ε ≤ R ε` for all `ε ∈ (0, 1/6]` via `thm_B7_noise_smoothed_the convex L1-gradient inequality_sharp`:
  have hLR : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 6 → L ε ≤ R ε := by
    intro ε hε0 hε1
    have hsharp := thm_B7_noise_smoothed_conj43_sharp hε0 hε1 hf
    have hLeq : L ε = mFunctional ε (noiseOp (Real.exp (-2 * ε)) f) := by
      dsimp [L]; unfold mFunctional
      refine sum_congr rfl fun S hS => ?_
      have hSne : S ≠ ∅ := (mem_erase.mp hS).1
      have hcard : (0 : ℝ) < (S.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne))
      have hexp_pos : 0 < 2 - 2 * ε / (S.card : ℝ) := by
        have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne))
        have : 2 * ε / (S.card : ℝ) < 1 := by rw [div_lt_one hcard]; linarith
        linarith
      have hrew : |fourierCoeff (noiseOp (Real.exp (-2 * ε)) f) S| ^ (2 - 2 * ε / (S.card : ℝ)) =
          Real.exp (-4 * ε * ((S.card : ℝ) - ε)) * |fourierCoeff f S| ^ (2 - 2 * ε / (S.card : ℝ)) := by
        have h := fourierCoeff_heatOp_rpow (ε := ε) f hSne (2 * ε)
        unfold heatOp at h
        rw [show -(2 * ε) = -2 * ε by ring] at h
        rw [h]; congr 2; ring
      rw [hrew]
      by_cases h0 : fourierCoeff f S = 0
      · simp [h0, Real.zero_rpow hexp_pos.ne']
      · simp only [if_neg h0]; ring
    have hReq : R ε = derivEnergy (2 - 2 * ε) f := by
      dsimp [R]; unfold derivEnergy lpPow GrossLSICut.expect
      refine sum_congr rfl fun j _ => ?_
      congr 1
      refine sum_congr rfl fun x _ => ?_
      by_cases h0 : deriv j f x = 0
      · simp [h0, Real.zero_rpow (show 2 - 2 * ε ≠ 0 by linarith)]
      · simp [h0]
    rw [hLeq, hReq]
    exact hsharp
  -- Compute `HasDerivAt L (nonEmptyFourierEntropy f - 4 * ‖L f‖₂²) 0`:
  have hL2 : expect (fun x => (laplacian f x) ^ 2) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (S.card : ℝ) ^ 2 * (fourierCoeff f S) ^ 2 := by
    rw [← parseval (laplacian f), ← add_sum_erase univ _ (mem_univ (∅ : Finset (Fin n)))]
    simp_rw [fourierCoeff_laplacian]
    simp only [card_empty, Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    refine sum_congr rfl fun S _ => by ring
  have hdL : HasDerivAt L (nonEmptyFourierEntropy f - 4 * expect (fun x => (laplacian f x) ^ 2)) 0 := by
    rw [hL2]; unfold nonEmptyFourierEntropy
    rw [mul_sum, ← sum_sub_distrib]
    refine HasDerivAt.fun_sum fun S hS => ?_
    have hSne : S ≠ ∅ := (mem_erase.mp hS).1
    have hcard : (0 : ℝ) < (S.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne))
    by_cases h0 : fourierCoeff f S = 0
    · simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        eta_zero, mul_zero, sub_zero, if_true]
      exact hasDerivAt_const 0 0
    · simp only [if_neg h0]
      have habs_pos : 0 < |fourierCoeff f S| := abs_pos.mpr h0
      have h1 : HasDerivAt (fun ε : ℝ => -4 * ε * ((S.card : ℝ) - ε)) (-4 * (S.card : ℝ)) 0 := by
        have ha : HasDerivAt (fun ε : ℝ => -4 * ε) (-4) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-4)
        have hb : HasDerivAt (fun ε : ℝ => (S.card : ℝ) - ε) (-1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (S.card : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
        refine (ha.fun_mul hb).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun ε : ℝ => (S.card : ℝ) * Real.exp (-4 * ε * ((S.card : ℝ) - ε)))
          ((S.card : ℝ) * (-4 * (S.card : ℝ))) 0 := by
        simpa using h1.exp.const_mul (S.card : ℝ)
      have h3 : HasDerivAt (fun ε : ℝ => |fourierCoeff f S| ^ (2 - 2 * ε / (S.card : ℝ)))
          ((fourierCoeff f S) ^ 2 * Real.log |fourierCoeff f S| * (-2 / (S.card : ℝ))) 0 := by
        have hexp : HasDerivAt (fun ε : ℝ => 2 - 2 * ε / (S.card : ℝ)) (-2 / (S.card : ℝ)) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).const_mul 2).div_const (S.card : ℝ)
          have hsub := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_sub this
          refine hsub.congr_deriv ?_; ring
        have hrp := (hasDerivAt_const (0 : ℝ) |fourierCoeff f S|).rpow hexp habs_pos
        refine hrp.congr_deriv ?_
        simp only [mul_zero, zero_div, sub_zero, Real.rpow_two, sq_abs, zero_mul, zero_add]
        ring
      have hmul := h2.mul h3
      refine hmul.congr_deriv ?_
      simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, zero_div, sub_zero, Real.rpow_two, sq_abs]
      have hlog : Real.log ((fourierCoeff f S) ^ 2) = 2 * Real.log |fourierCoeff f S| := by
        rw [← sq_abs, Real.log_pow]; push_cast; ring
      unfold eta
      rw [hlog]
      field_simp [hcard.ne']
      ring
  -- Compute `HasDerivAt R (derivEntropy f) 0`:
  have hdR : HasDerivAt R (derivEntropy f) 0 := by
    unfold derivEntropy GrossLSICut.expect
    refine HasDerivAt.fun_sum fun j _ => ?_
    refine (HasDerivAt.fun_sum fun x _ => ?_).div_const _
    by_cases h0 : deriv j f x = 0
    · simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, eta_zero, if_true]
      exact hasDerivAt_const 0 0
    · simp only [if_neg h0]
      have habs_pos : 0 < |deriv j f x| := abs_pos.mpr h0
      have hexp : HasDerivAt (fun ε : ℝ => 2 - 2 * ε) (-2) 0 := by
        have := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul 2)
        refine this.congr_deriv ?_; ring
      have hrp := (hasDerivAt_const (0 : ℝ) |deriv j f x|).rpow hexp habs_pos
      refine hrp.congr_deriv ?_
      simp only [mul_zero, sub_zero, Real.rpow_two, sq_abs, zero_mul, zero_add]
      have hlog : Real.log ((deriv j f x) ^ 2) = 2 * Real.log |deriv j f x| := by
        rw [← sq_abs, Real.log_pow]; push_cast; ring
      unfold eta; rw [hlog]; ring
  -- Take right-hand slope limit `(R ε - L ε) / ε ≥ 0` as `ε → 0+`:
  have hdDiff := hdR.fun_sub hdL
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdDiff
  have hslope_right : Filter.Tendsto (fun t : ℝ => t⁻¹ * ((R t - L t) - (R 0 - L 0)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (derivEntropy f - (nonEmptyFourierEntropy f - 4 * expect (fun x => (laplacian f x) ^ 2)))) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun t ht => ne_of_gt ht
    simpa [smul_eq_mul, zero_add] using hslope.mono_left (nhdsWithin_mono 0 hsub)
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ t⁻¹ * ((R t - L t) - (R 0 - L 0)) := by
    have hmem : Set.Ioo (0 : ℝ) (1 / 6) ∈ nhdsWithin 0 (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 6)
    filter_upwards [hmem] with t ht
    rw [hR0, hL0, sub_self, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hLR t ht.1 ht.2.le))
  have hge0 : 0 ≤ derivEntropy f - (nonEmptyFourierEntropy f - 4 * expect (fun x => (laplacian f x) ^ 2)) :=
    ge_of_tendsto hslope_right hev
  linarith

/-- **the corresponding analytic bound (Part D — Unconditional Non-Boolean `R11-1` in `#57` Form):**
    For EVERY `n` and EVERY `f : Q_n → [-1, 1]`:
    `H_{≠∅}(f) - E_ent(f) ≤ I₂(f) + 4 ‖L f‖₂²`. -/
theorem thm_B7_nonboolean_R11 {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    nonEmptyFourierEntropy f - derivEntropy f ≤
      totalInfluence f + 4 * expect (fun x => (laplacian f x) ^ 2) := by
  linarith [thm_B7_nonboolean_R11_sharp hf, totalInfluence_nonneg f]

end Standalone.NoiseSmoothedConj43AndNonBooleanR11

#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.bonami_beckner_L2_le_Lp
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B3a_discrete_skorokhod
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B3b_grad_r_L2
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B3c_hessian_Lr_offdiag
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B3c_hessian_Lr
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B3_heavy_spectrum
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B3d_k12_sv_hfd
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B5m_hypergraph_shearer
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B6_k3_zero_pole_sv_hfd
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B6_deg3_conj43
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B4_all_degree_sv_hfd
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B4_deg_d_conj43
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B7_noise_smoothed_conj43
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B7_noise_smoothed_conj43_sharp
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B7_nonboolean_R11_sharp
#print axioms Standalone.NoiseSmoothedConj43AndNonBooleanR11.thm_B7_nonboolean_R11
