import Standalone.GrossLSICut

/-!
# Singularity-Free Homogeneous Derivative Bounds All the Way to `p = 1`

Self-contained, zero-external-hypothesis Lean 4 formalization of homogeneous derivative inequalities on the hypercube:
1. **Part I (homogeneous L2-derivative bounds):**
   - `homog_l2_deriv_bound`: 5-line zero-hypercontractivity Maclaurin–Hölder–AM–GM bound for
     every unbounded homogeneous degree-`d` polynomial and every `ε ∈ (0, 1/2]`.
   - `bh_1931_from_l2_deriv`: `ε = 1/2` specialization recovering the exact 1931
     Bohnenblust–Hille exponent `2d / (d + 1)`.
   - `deg1_khintchine_fourth_moment`: elementary induction proving `𝔼[h^4] ≤ 3 (𝔼[h^2])^2`
     and `‖h‖₂^p ≤ 3^ε ‖h‖_p^p` for all degree-1 `h` and all `p = 2 - 2ε ∈ [1, 2]`.
   - `deg2_singularity_free_p1`: singularity-free degree-2 homogeneous `(**)` all the way to `p = 1`.
2. **Part II (primal AM-GM and unbounded marginal refutation):**
   - `primal_amgm_general_d`: general-degree Case 1 / Case 2 primal AM–GM bound.
   - `deg2_polarization_deriv_l1`: multilinear polarization proving `∑ i, 𝔼[|D_i g|] ≤ 4` for
     `‖g‖_∞ ≤ 1` homogeneous degree-2 `g`.
   - `deg2_spikiness_amgm`: unconditional proof of `Conjecture R8-1` at `d = 2` for all
     `ε ∈ (0, 1/2]` with explicit constant `(1 + 4 * √3) * 3^ε`.
   - `star_leaf_clique_unbounded_refutation`: explicit finite-`m` `Ω_{d,α}(m^{α²})` divergence
     proving `‖g‖_∞ ≤ 1` is load-bearing.
3. **Part III (weighted elementary symmetric bounds):**
   - `newton_elemSymm_logConcave`: elementary induction on `m` proving `e_k^2 ≥ e_{k-1} e_{k+1}`.
   - `rayleigh_elemSymm_antitone`: 1D `HasDerivAt` proof of `e_d(a) e_d(a u v) ≤ e_d(a u) e_d(a v)`.
   - `weighted_elemSymm_homog_p1`: 12-line singularity-free homogeneous `(**)` all the way to
     `p = 1` for every weighted elementary symmetric polynomial `λ e_d(a₁ x₁, ..., a_m x_m)`.
   - `disjoint_sum_prod_closure`: zero-loss preservation under disjoint-variable direct sums
     and disjoint-variable products.
-/

open Finset BigOperators

namespace Standalone.HomogeneousDerivativeBounds

open Standalone.GrossLSICut

/-! ## Shared Definitions & Elementary Inequalities -/

/-- Homogeneous degree-`d` predicate: all Fourier coefficients of cardinality `≠ d` vanish. -/
def IsHomog {n : ℕ} (d : ℕ) (g : Cube n → ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≠ d → GrossLSICut.fourierCoeff g S = 0

/-- Hypercube `L²` norm `‖h‖₂ = √𝔼[h²]`. -/
noncomputable def l2Norm {n : ℕ} (h : Cube n → ℝ) : ℝ :=
  Real.sqrt (GrossLSICut.expect (fun x : Cube n => (h x) ^ 2))

/-- Hypercube `p`-th moment `‖h‖_p^p = 𝔼[|h|^p]`. -/
noncomputable def lpPow {n : ℕ} (p : ℝ) (h : Cube n → ℝ) : ℝ :=
  GrossLSICut.expect (fun x : Cube n => |h x| ^ p)

/-- Coordinate derivative `L^p` energy `ℰ_p(g) = ∑ i, 𝔼[|D_i g|^p]`. -/
noncomputable def derivEnergy {n : ℕ} (p : ℝ) (g : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, lpPow p (GrossLSICut.deriv i g)

/-- Degree-`k` elementary symmetric polynomial `e_k(a) = ∑_{|S|=k} ∏_{i∈S} a_i`. -/
def elemSymm {m : ℕ} (k : ℕ) (a : Fin m → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin m)).powersetCard k, ∏ i ∈ S, a i

lemma l2Norm_nonneg {n : ℕ} (h : Cube n → ℝ) : 0 ≤ l2Norm h :=
  Real.sqrt_nonneg _

lemma l2Norm_sq {n : ℕ} (h : Cube n → ℝ) :
    (l2Norm h) ^ 2 = GrossLSICut.expect (fun x : Cube n => (h x) ^ 2) :=
  Real.sq_sqrt (expect_nonneg fun _ => sq_nonneg _)

lemma l2Norm_deriv_sq_eq_influence {n : ℕ} (i : Fin n) (g : Cube n → ℝ) :
    (l2Norm (GrossLSICut.deriv i g)) ^ 2 = influence i g :=
  l2Norm_sq (GrossLSICut.deriv i g)

lemma l2Norm_deriv_sq_eq_sum_homog {n d : ℕ} {g : Cube n → ℝ} (hg : IsHomog d g) (i : Fin n) :
    (l2Norm (GrossLSICut.deriv i g)) ^ 2 =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard d,
        if i ∈ S then (GrossLSICut.fourierCoeff g S) ^ 2 else 0 := by
  rw [l2Norm_deriv_sq_eq_influence, influence_eq_sum_fourierCoeff_sq, sum_filter]
  symm
  refine sum_subset (subset_univ _) fun S _ hS => ?_
  have hne : S.card ≠ d := by
    intro heq
    exact hS (mem_powersetCard.mpr ⟨subset_univ S, heq⟩)
  rw [hg S hne]; simp

lemma l2Norm_sq_eq_sum_homog {n d : ℕ} {g : Cube n → ℝ} (hg : IsHomog d g) :
    (l2Norm g) ^ 2 = ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, (GrossLSICut.fourierCoeff g S) ^ 2 := by
  rw [l2Norm_sq, ← parseval g]
  symm
  refine sum_subset (subset_univ _) fun S _ hS => ?_
  have hne : S.card ≠ d := fun heq => hS (mem_powersetCard.mpr ⟨subset_univ S, heq⟩)
  rw [hg S hne]; simp

lemma sum_l2Norm_deriv_sq_homog {n d : ℕ} {g : Cube n → ℝ} (hg : IsHomog d g) :
    ∑ i : Fin n, (l2Norm (GrossLSICut.deriv i g)) ^ 2 = (d : ℝ) * (l2Norm g) ^ 2 := by
  simp_rw [l2Norm_deriv_sq_eq_sum_homog hg]
  rw [sum_comm, l2Norm_sq_eq_sum_homog hg, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hcard : S.card = d := (mem_powersetCard.mp hS).2
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hfilt : univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
  rw [hfilt, hcard]

lemma lpPow_nonneg {n : ℕ} (p : ℝ) (h : Cube n → ℝ) : 0 ≤ lpPow p h :=
  expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

lemma derivEnergy_nonneg {n : ℕ} (p : ℝ) (g : Cube n → ℝ) : 0 ≤ derivEnergy p g :=
  sum_nonneg fun _ _ => lpPow_nonneg p _

/-- Elementary weighted Young's inequality: for `u, v ≥ 0` and `θ ∈ (0, 1)`,
    `u^θ * v^(1 - θ) ≤ θ * u + (1 - θ) * v`. -/
lemma young_rpow {u v θ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    u ^ θ * v ^ (1 - θ) ≤ θ * u + (1 - θ) * v := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · rw [Real.zero_rpow hθ0.ne', zero_mul]
    nlinarith
  · rcases eq_or_lt_of_le hv with rfl | hvpos
    · rw [Real.zero_rpow (by linarith : 1 - θ ≠ 0), mul_zero]
      nlinarith
    · set M := θ * u + (1 - θ) * v
      have hMpos : 0 < M := by dsimp [M]; nlinarith
      have h1 := Real.log_le_sub_one_of_pos (div_pos hupos hMpos)
      have h2 := Real.log_le_sub_one_of_pos (div_pos hvpos hMpos)
      rw [Real.log_div hupos.ne' hMpos.ne'] at h1
      rw [Real.log_div hvpos.ne' hMpos.ne'] at h2
      have hcomb : θ * Real.log u + (1 - θ) * Real.log v - Real.log M ≤ 0 := by
        have hm1 := mul_le_mul_of_nonneg_left h1 hθ0.le
        have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - θ)
        have hsum : θ * (u / M - 1) + (1 - θ) * (v / M - 1) = 0 := by
          have hM : θ * u + (1 - θ) * v = M := rfl
          field_simp [hMpos.ne']; linarith
        linarith
      have hexp := Real.exp_le_exp.mpr (by linarith : θ * Real.log u + (1 - θ) * Real.log v ≤ Real.log M)
      rw [Real.exp_log hMpos, Real.exp_add, mul_comm θ, mul_comm (1 - θ),
        ← Real.rpow_def_of_pos hupos, ← Real.rpow_def_of_pos hvpos] at hexp
      exact hexp

/-- Finite Hölder inequality with weights `(θ, 1 - θ)` (`0 < θ < 1`):
    `∑ i ∈ S, (a i)^θ * (b i)^(1 - θ) ≤ (∑ i ∈ S, a i)^θ * (∑ i ∈ S, b i)^(1 - θ)`. -/
lemma finset_holder_rpow {ι : Type*} (S : Finset ι) {a b : ι → ℝ} {θ : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∑ i ∈ S, (a i) ^ θ * (b i) ^ (1 - θ) ≤
      (∑ i ∈ S, a i) ^ θ * (∑ i ∈ S, b i) ^ (1 - θ) := by
  set A := ∑ i ∈ S, a i
  set B := ∑ i ∈ S, b i
  have hA0 : 0 ≤ A := sum_nonneg ha
  have hB0 : 0 ≤ B := sum_nonneg hb
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · have ha0 : ∀ i ∈ S, a i = 0 := fun i hi =>
      le_antisymm (by have h := single_le_sum ha hi; linarith) (ha i hi)
    have hlhs : ∑ i ∈ S, (a i) ^ θ * (b i) ^ (1 - θ) = 0 :=
      sum_eq_zero fun i hi => by rw [ha0 i hi, Real.zero_rpow hθ0.ne', zero_mul]
    rw [hlhs, ← hAeq, Real.zero_rpow hθ0.ne', zero_mul]
  · rcases eq_or_lt_of_le hB0 with hBeq | hBpos
    · have hb0 : ∀ i ∈ S, b i = 0 := fun i hi =>
        le_antisymm (by have h := single_le_sum hb hi; linarith) (hb i hi)
      have hlhs : ∑ i ∈ S, (a i) ^ θ * (b i) ^ (1 - θ) = 0 :=
        sum_eq_zero fun i hi => by rw [hb0 i hi, Real.zero_rpow (by linarith : 1 - θ ≠ 0), mul_zero]
      rw [hlhs, ← hBeq, Real.zero_rpow (by linarith : 1 - θ ≠ 0), mul_zero]
    · have hpt : ∀ i ∈ S, (a i / A) ^ θ * (b i / B) ^ (1 - θ) ≤ θ * (a i / A) + (1 - θ) * (b i / B) :=
        fun i hi => young_rpow (div_nonneg (ha i hi) hApos.le) (div_nonneg (hb i hi) hBpos.le) hθ0 hθ1
      have hsum := sum_le_sum hpt
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div,
        div_self hApos.ne', div_self hBpos.ne'] at hsum
      have hlhs : ∑ i ∈ S, (a i / A) ^ θ * (b i / B) ^ (1 - θ) =
          (∑ i ∈ S, (a i) ^ θ * (b i) ^ (1 - θ)) / (A ^ θ * B ^ (1 - θ)) := by
        rw [sum_div]
        refine sum_congr rfl fun i hi => ?_
        rw [Real.div_rpow (ha i hi) hApos.le, Real.div_rpow (hb i hi) hBpos.le]
        ring
      rw [hlhs] at hsum
      have hden_pos : 0 < A ^ θ * B ^ (1 - θ) := mul_pos (Real.rpow_pos_of_pos hApos _) (Real.rpow_pos_of_pos hBpos _)
      have h1 : θ * 1 + (1 - θ) * 1 = 1 := by ring
      rw [h1, div_le_one hden_pos] at hsum
      exact hsum

/-- Elementary finite AM–GM inequality: for nonempty `S` and `x i > 0` on `S`,
    `(∏ i ∈ S, x i) ^ (1 / |S|) ≤ (1 / |S|) * ∑ i ∈ S, x i`. -/
lemma finset_amgm_rpow {α : Type*} {S : Finset α} (hS : S.Nonempty) {x : α → ℝ}
    (hx : ∀ i ∈ S, 0 < x i) :
    (∏ i ∈ S, x i) ^ (1 / (S.card : ℝ)) ≤ (1 / (S.card : ℝ)) * ∑ i ∈ S, x i := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  set A := (1 / (S.card : ℝ)) * ∑ i ∈ S, x i
  have hApos : 0 < A := by
    obtain ⟨i₀, hi₀⟩ := hS
    have hsum_pos : 0 < ∑ i ∈ S, x i :=
      lt_of_lt_of_le (hx i₀ hi₀) (single_le_sum (fun i hi => (hx i hi).le) hi₀)
    exact mul_pos (by positivity) hsum_pos
  have hpt : ∀ i ∈ S, Real.log (x i) - Real.log A ≤ x i / A - 1 := by
    intro i hi
    have h := Real.log_le_sub_one_of_pos (div_pos (hx i hi) hApos)
    rwa [Real.log_div (hx i hi).ne' hApos.ne'] at h
  have hsum := sum_le_sum hpt
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul,
    ← sum_div, mul_one] at hsum
  have hdiv : (∑ i ∈ S, x i) / A = (S.card : ℝ) := by
    dsimp [A]; field_simp [hcard_pos.ne']
    have hsum_ne : ∑ i ∈ S, x i ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hS
      exact (lt_of_lt_of_le (hx i₀ hi₀) (single_le_sum (fun i hi => (hx i hi).le) hi₀)).ne'
    field_simp [hsum_ne]
  rw [hdiv, sub_self] at hsum
  have hprod_pos : 0 < ∏ i ∈ S, x i := Finset.prod_pos hx
  have hlog_prod : Real.log (∏ i ∈ S, x i) = ∑ i ∈ S, Real.log (x i) :=
    Real.log_prod fun i hi => (hx i hi).ne'
  have hlog_le : (1 / (S.card : ℝ)) * Real.log (∏ i ∈ S, x i) ≤ Real.log A := by
    rw [hlog_prod, one_div_mul_eq_div, div_le_iff₀ hcard_pos]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hApos, mul_comm, ← Real.rpow_def_of_pos hprod_pos] at hexp
  exact hexp

/-- Maclaurin's inequality for elementary symmetric polynomials:
    for all `a : Fin m → ℝ` with `∀ i, 0 ≤ a i` and all `d : ℕ`,
    `elemSymm d a ≤ (∑ i, a i) ^ d / (d.factorial : ℝ)`. -/
lemma maclaurin_elemSymm {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∀ d : ℕ, elemSymm d a ≤ (∑ i : Fin m, a i) ^ d / (d.factorial : ℝ)
  | 0 => by simp [elemSymm]
  | d + 1 => by
      have hstep : ((d + 1 : ℕ) : ℝ) * elemSymm (d + 1) a ≤ (∑ i : Fin m, a i) * elemSymm d a := by
        -- Expand (d + 1) * e_{d+1}(a) = ∑_{|S|=d+1} ∑_{i ∈ S} a_i * ∏_{j ∈ S.erase i} a_j
        have hlhs : ((d + 1 : ℕ) : ℝ) * elemSymm (d + 1) a =
            ∑ S ∈ (univ : Finset (Fin m)).powersetCard (d + 1),
              ∑ i ∈ S, a i * ∏ j ∈ S.erase i, a j := by
          unfold elemSymm
          rw [mul_sum]
          refine sum_congr rfl fun S hS => ?_
          have hcard : S.card = d + 1 := (mem_powersetCard.mp hS).2
          have hterm : ∀ i ∈ S, a i * ∏ j ∈ S.erase i, a j = ∏ j ∈ S, a j :=
            fun i hi => Finset.mul_prod_erase S a hi
          rw [sum_congr rfl hterm, sum_const, hcard, nsmul_eq_mul]
        -- Re-index (S, i ∈ S) ↔ (T = S.erase i, i ∉ T)
        have hreindex :
            ∑ S ∈ (univ : Finset (Fin m)).powersetCard (d + 1),
              ∑ i ∈ S, a i * ∏ j ∈ S.erase i, a j =
            ∑ T ∈ (univ : Finset (Fin m)).powersetCard d,
              ∑ i ∈ univ \ T, a i * ∏ j ∈ T, a j := by
          have h1 : ∀ S ∈ (univ : Finset (Fin m)).powersetCard (d + 1),
              ∑ i ∈ S, a i * ∏ j ∈ S.erase i, a j =
              ∑ i : Fin m, if i ∈ S then a i * ∏ j ∈ S.erase i, a j else 0 := by
            intro S _; rw [← sum_filter]; congr 1; ext i; simp
          have h2 : ∀ T ∈ (univ : Finset (Fin m)).powersetCard d,
              ∑ i ∈ univ \ T, a i * ∏ j ∈ T, a j =
              ∑ i : Fin m, if i ∉ T then a i * ∏ j ∈ T, a j else 0 := by
            intro T _; rw [← sum_filter]; congr 1; ext i; simp
          rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm]
          conv_rhs => rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_filter, ← sum_filter]
          refine sum_nbij' (fun S => S.erase i) (fun T => insert i T) ?_ ?_ ?_ ?_ ?_
          · intro S hS
            rw [mem_filter, mem_powersetCard] at hS ⊢
            refine ⟨⟨subset_univ _, ?_⟩, notMem_erase i S⟩
            rw [card_erase_of_mem hS.2, hS.1.2]; omega
          · intro T hT
            rw [mem_filter, mem_powersetCard] at hT ⊢
            refine ⟨⟨subset_univ _, ?_⟩, mem_insert_self i T⟩
            rw [card_insert_of_notMem hT.2, hT.1.2]
          · intro S hS; exact insert_erase (mem_filter.mp hS).2
          · intro T hT; exact erase_insert (mem_filter.mp hT).2
          · intro S _; rfl
        rw [hlhs, hreindex]
        calc ∑ T ∈ (univ : Finset (Fin m)).powersetCard d, ∑ i ∈ univ \ T, a i * ∏ j ∈ T, a j
            ≤ ∑ T ∈ (univ : Finset (Fin m)).powersetCard d, ∑ i : Fin m, a i * ∏ j ∈ T, a j :=
              sum_le_sum fun T _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
                (fun i _ _ => mul_nonneg (ha i) (Finset.prod_nonneg fun j _ => ha j))
          _ = (∑ i : Fin m, a i) * elemSymm d a := by
              unfold elemSymm
              simp_rw [← sum_mul, ← mul_sum]
      have hih := maclaurin_elemSymm ha d
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
      have hS0 : 0 ≤ ∑ i : Fin m, a i := sum_nonneg fun i _ => ha i
      have hmul := mul_le_mul_of_nonneg_left hih hS0
      have hle : ((d + 1 : ℕ) : ℝ) * elemSymm (d + 1) a ≤
          (∑ i : Fin m, a i) * ((∑ i : Fin m, a i) ^ d / (d.factorial : ℝ)) := le_trans hstep hmul
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (d + 1)))]
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
      have h1 := mul_le_mul_of_nonneg_right hle hfac_pos.le
      rw [mul_div_assoc', div_mul_cancel₀ _ hfac_pos.ne'] at h1
      linarith

/-- Strict factorial bound `d^d / d! < exp(d)` for every `d ≥ 1`. -/
lemma pow_div_factorial_lt_exp {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ d / (d.factorial : ℝ) < Real.exp (d : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (d + 2)
  have hsplit : ∑ i ∈ range (d + 2), (d : ℝ) ^ i / (i.factorial : ℝ) =
      (∑ i ∈ range d, (d : ℝ) ^ i / (i.factorial : ℝ)) +
        (d : ℝ) ^ d / (d.factorial : ℝ) +
        (d : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  rw [hsplit] at hsum
  have h1 : 0 ≤ ∑ i ∈ range d, (d : ℝ) ^ i / (i.factorial : ℝ) :=
    sum_nonneg fun i _ => div_nonneg (pow_nonneg (Nat.cast_nonneg d) i) (Nat.cast_nonneg _)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : 0 < (d : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) :=
    div_pos (pow_pos hd_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  linarith

/-! ## Part I: Sharp `L²`-Derivative Homogeneous Bound, 1931 BH Exponent, & Degree-2 Endpoint -/

/-- Core `r_*`-norm form of the homogeneous L2-derivative bound:
    for `1 ≤ d`, homogeneous degree-`d` `g`, `ε ∈ (0, 1/2]`, `p = 2 - 2ε`, `r_* = 2dp / (dp + 2ε)`:
    `(∑_{|S|=d} |ĝ S|^{r_*})^{(dp + 2ε)/(2d)} ≤ (1 / (d^{p/2} (d!)^{ε/d})) * ∑ i, ‖D_i g‖₂^p`. -/
theorem homog_l2_deriv_rstar {n d : ℕ} (hd : 1 ≤ d) {g : Cube n → ℝ} (hg : IsHomog d g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let p := 2 - 2 * ε
    let r_star := 2 * (d : ℝ) * p / ((d : ℝ) * p + 2 * ε)
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard d, |GrossLSICut.fourierCoeff g S| ^ r_star) ^
      (((d : ℝ) * p + 2 * ε) / (2 * (d : ℝ))) ≤
      (1 / ((d : ℝ) ^ (p / 2) * (d.factorial : ℝ) ^ (ε / (d : ℝ)))) *
        ∑ i : Fin n, (l2Norm (GrossLSICut.deriv i g)) ^ p := by
  intro p r_star
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hdp_pos : 0 < (d : ℝ) * p + 2 * ε := by positivity
  have hr_pos : 0 < r_star := by dsimp [r_star]; positivity
  set γ : ℝ := 2 * ε / p
  set α : ℝ := γ / (d : ℝ)
  have hγ_pos : 0 < γ := div_pos (by linarith) hp_pos
  have hα_pos : 0 < α := div_pos hγ_pos hd_pos
  set θ : ℝ := 1 / (1 + α)
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by dsimp [θ]; rw [div_lt_one (by linarith)]; linarith
  have h1mθ : 1 - θ = α / (1 + α) := by dsimp [θ]; field_simp [show (1 + α : ℝ) ≠ 0 by linarith]; ring
  let x : Fin n → ℝ := fun i => (l2Norm (GrossLSICut.deriv i g)) ^ p
  have hx0 : ∀ i, 0 ≤ x i := fun i => Real.rpow_nonneg (l2Norm_nonneg _) _
  set S1 : ℝ := ∑ i : Fin n, x i
  have hS1_0 : 0 ≤ S1 := sum_nonneg fun i _ => hx0 i
  let q : Finset (Fin n) → ℝ := fun S => ∏ i ∈ S, x i
  have hq0 : ∀ S, 0 ≤ q S := fun S => Finset.prod_nonneg fun i _ => hx0 i
  -- Step 1: Maclaurin ∑_{|S|=d} q S ≤ S1^d / d!
  have hmac : ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, q S ≤ S1 ^ d / (d.factorial : ℝ) :=
    maclaurin_elemSymm hx0 d
  -- Step 2: Pointwise identity |ĝ S|^{r_star} = (ĝ S^2 * (q S)^{-α})^θ * (q S)^{1 - θ}
  let a : Finset (Fin n) → ℝ := fun S => (GrossLSICut.fourierCoeff g S) ^ 2 * (q S) ^ (-α)
  have ha0 : ∀ S ∈ (univ : Finset (Fin n)).powersetCard d, 0 ≤ a S :=
    fun S _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hq0 S) _)
  have hpt : ∀ S ∈ (univ : Finset (Fin n)).powersetCard d,
      |GrossLSICut.fourierCoeff g S| ^ r_star = (a S) ^ θ * (q S) ^ (1 - θ) := by
    intro S hS
    by_cases hfc : GrossLSICut.fourierCoeff g S = 0
    · simp [hfc, a, Real.zero_rpow hr_pos.ne', Real.zero_rpow hθ0.ne']
    · -- Since ĝ S ≠ 0, every i ∈ S has l2Norm (deriv i g) > 0, hence q S > 0!
      have hq_pos : 0 < q S := by
        refine Finset.prod_pos fun i hi => Real.rpow_pos_of_pos ?_ p
        have hsq_pos : 0 < (l2Norm (GrossLSICut.deriv i g)) ^ 2 := by
          rw [l2Norm_deriv_sq_eq_sum_homog hg i]
          calc (0 : ℝ) < (GrossLSICut.fourierCoeff g S) ^ 2 := sq_pos_of_ne_zero hfc
            _ = if i ∈ S then (GrossLSICut.fourierCoeff g S) ^ 2 else 0 := by rw [if_pos hi]
            _ ≤ ∑ T ∈ (univ : Finset (Fin n)).powersetCard d,
                  if i ∈ T then (GrossLSICut.fourierCoeff g T) ^ 2 else 0 :=
                single_le_sum (f := fun T => if i ∈ T then (GrossLSICut.fourierCoeff g T) ^ 2 else 0)
                  (fun _ _ => by split_ifs <;> positivity) hS
        exact Real.sqrt_pos.mpr (by rw [← l2Norm_sq]; exact hsq_pos)
      have h2θ : 2 * θ = r_star := by
        dsimp [θ, α, γ, r_star]; field_simp [hd_pos.ne', hp_pos.ne', hdp_pos.ne']
      have hq_cancel : ((q S) ^ (-α)) ^ θ * (q S) ^ (1 - θ) = 1 := by
        rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
        have hexp : -α * θ + (1 - θ) = 0 := by
          rw [h1mθ]; dsimp [θ]; field_simp [show (1 + α : ℝ) ≠ 0 by linarith]; ring
        rw [hexp, Real.rpow_zero]
      dsimp [a]
      rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hq_pos.le _), mul_assoc, hq_cancel, mul_one]
      have habs : (GrossLSICut.fourierCoeff g S) ^ 2 = |GrossLSICut.fourierCoeff g S| ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq_abs]
      rw [habs, ← Real.rpow_mul (abs_nonneg _), h2θ]
  -- Step 3: AM-GM over i ∈ S + Parseval: ∑_{|S|=d} a S ≤ (1 / d) * S1
  have hAMGM : ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, a S ≤ (1 / (d : ℝ)) * S1 := by
    have hpt_amgm : ∀ S ∈ (univ : Finset (Fin n)).powersetCard d,
        a S ≤ (GrossLSICut.fourierCoeff g S) ^ 2 * ((1 / (d : ℝ)) * ∑ i ∈ S, (x i) ^ (-γ)) := by
      intro S hS
      by_cases hfc : GrossLSICut.fourierCoeff g S = 0
      · simp [a, hfc]
      · have hx_pos : ∀ i ∈ S, 0 < x i := fun i hi => by
          refine Real.rpow_pos_of_pos ?_ p
          have hsq_pos : 0 < (l2Norm (GrossLSICut.deriv i g)) ^ 2 := by
            rw [l2Norm_deriv_sq_eq_sum_homog hg i]
            calc (0 : ℝ) < (GrossLSICut.fourierCoeff g S) ^ 2 := sq_pos_of_ne_zero hfc
              _ = if i ∈ S then (GrossLSICut.fourierCoeff g S) ^ 2 else 0 := by rw [if_pos hi]
              _ ≤ ∑ T ∈ (univ : Finset (Fin n)).powersetCard d,
                    if i ∈ T then (GrossLSICut.fourierCoeff g T) ^ 2 else 0 :=
                  single_le_sum (f := fun T => if i ∈ T then (GrossLSICut.fourierCoeff g T) ^ 2 else 0)
                    (fun _ _ => by split_ifs <;> positivity) hS
          exact Real.sqrt_pos.mpr (by rw [← l2Norm_sq]; exact hsq_pos)
        have hSne : S.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hS).2]; omega)
        have hcard : (S.card : ℝ) = (d : ℝ) := by exact_mod_cast (mem_powersetCard.mp hS).2
        have ham := finset_amgm_rpow hSne (x := fun i => (x i) ^ (-γ))
          (fun i hi => Real.rpow_pos_of_pos (hx_pos i hi) _)
        rw [hcard] at ham
        have hprod_eq : (∏ i ∈ S, (x i) ^ (-γ)) ^ (1 / (d : ℝ)) = (q S) ^ (-α) := by
          dsimp [q]
          rw [Real.finsetProd_rpow S x (fun i hi => (hx_pos i hi).le) (-γ),
            ← Real.rpow_mul (Finset.prod_nonneg fun i hi => (hx_pos i hi).le)]
          congr 1; dsimp [α]; ring
        rw [hprod_eq] at ham
        exact mul_le_mul_of_nonneg_left ham (sq_nonneg _)
    calc ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, a S
        ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard d,
            (GrossLSICut.fourierCoeff g S) ^ 2 * ((1 / (d : ℝ)) * ∑ i ∈ S, (x i) ^ (-γ)) :=
          sum_le_sum hpt_amgm
      _ = (1 / (d : ℝ)) * ∑ i : Fin n, (x i) ^ (-γ) * (l2Norm (GrossLSICut.deriv i g)) ^ 2 := by
          have h1 : ∀ S ∈ (univ : Finset (Fin n)).powersetCard d,
              (GrossLSICut.fourierCoeff g S) ^ 2 * ((1 / (d : ℝ)) * ∑ i ∈ S, (x i) ^ (-γ)) =
              (1 / (d : ℝ)) * ∑ i : Fin n,
                (x i) ^ (-γ) * (if i ∈ S then (GrossLSICut.fourierCoeff g S) ^ 2 else 0) := by
            intro S _
            rw [← mul_assoc, mul_comm ((GrossLSICut.fourierCoeff g S) ^ 2), mul_assoc]
            congr 1
            have hfilt : univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
            have hsum_eq : ∑ i ∈ S, (x i) ^ (-γ) = ∑ i : Fin n, if i ∈ S then (x i) ^ (-γ) else 0 := by
              rw [← sum_filter, hfilt]
            rw [hsum_eq, mul_sum]
            refine sum_congr rfl fun i _ => by split_ifs <;> ring
          rw [sum_congr rfl h1, ← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_sum, l2Norm_deriv_sq_eq_sum_homog hg i]
      _ = (1 / (d : ℝ)) * S1 := by
          congr 1
          refine sum_congr rfl fun i _ => ?_
          dsimp [x]
          rcases eq_or_lt_of_le (l2Norm_nonneg (GrossLSICut.deriv i g)) with h0 | hpos
          · rw [← h0]; simp [Real.zero_rpow hp_pos.ne']
          · rw [← Real.rpow_mul hpos.le, ← Real.rpow_two (l2Norm (GrossLSICut.deriv i g)),
              ← Real.rpow_add hpos]
            congr 1
            have h1mε : (1 - ε : ℝ) ≠ 0 := by linarith
            dsimp [γ, p]; field_simp [h1mε]; ring
  -- Step 4: Combine via Hölder and raise to exponent E = (d * p + 2 * ε) / (2 * d) = (p / 2) * (1 + α)
  have hholder := finset_holder_rpow ((univ : Finset (Fin n)).powersetCard d) ha0 (fun S _ => hq0 S) hθ0 hθ1
  rw [← sum_congr rfl hpt] at hholder
  set E : ℝ := ((d : ℝ) * p + 2 * ε) / (2 * (d : ℝ))
  have hE_pos : 0 < E := by dsimp [E]; positivity
  have hE_eq : E = (p / 2) * (1 + α) := by
    dsimp [E, α, γ]; field_simp [hd_pos.ne', hp_pos.ne']
  have hθE : θ * E = p / 2 := by
    rw [hE_eq]; dsimp [θ]; field_simp [show (1 + α : ℝ) ≠ 0 by linarith]
  have h1mθE : (1 - θ) * E = ε / (d : ℝ) := by
    rw [hE_eq, h1mθ]; dsimp [α, γ]
    field_simp [show (1 + 2 * ε / p / (d : ℝ)) ≠ 0 by positivity, hd_pos.ne', hp_pos.ne']
  have hpow := Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hholder hE_pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg (sum_nonneg ha0) _) (Real.rpow_nonneg (sum_nonneg fun S _ => hq0 S) _),
    ← Real.rpow_mul (sum_nonneg ha0), ← Real.rpow_mul (sum_nonneg fun S _ => hq0 S), hθE, h1mθE] at hpow
  have h1_le : (∑ S ∈ (univ : Finset (Fin n)).powersetCard d, a S) ^ (p / 2) ≤ ((1 / (d : ℝ)) * S1) ^ (p / 2) :=
    Real.rpow_le_rpow (sum_nonneg ha0) hAMGM (by positivity)
  have h2_le : (∑ S ∈ (univ : Finset (Fin n)).powersetCard d, q S) ^ (ε / (d : ℝ)) ≤
      (S1 ^ d / (d.factorial : ℝ)) ^ (ε / (d : ℝ)) :=
    Real.rpow_le_rpow (sum_nonneg fun S _ => hq0 S) hmac (by positivity)
  have hcomb := le_trans hpow (mul_le_mul h1_le h2_le (Real.rpow_nonneg (sum_nonneg fun S _ => hq0 S) _)
    (Real.rpow_nonneg (by positivity) _))
  refine le_trans hcomb (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) hS1_0, Real.div_rpow (pow_nonneg hS1_0 d) (Nat.cast_nonneg _)]
  rw [Real.div_rpow zero_le_one hd_pos.le, Real.one_rpow, ← Real.rpow_natCast S1 d, ← Real.rpow_mul hS1_0]
  have hS1_exp : S1 ^ (p / 2) * S1 ^ ((d : ℝ) * (ε / (d : ℝ))) = S1 := by
    rcases eq_or_lt_of_le hS1_0 with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity), zero_mul]
    · rw [← Real.rpow_add hpos]
      have hexp : p / 2 + (d : ℝ) * (ε / (d : ℝ)) = 1 := by
        dsimp [p]; field_simp [hd_pos.ne']; ring
      rw [hexp, Real.rpow_one]
  calc (1 / (d : ℝ) ^ (p / 2)) * S1 ^ (p / 2) * (S1 ^ ((d : ℝ) * (ε / (d : ℝ))) / (d.factorial : ℝ) ^ (ε / (d : ℝ)))
      = (1 / ((d : ℝ) ^ (p / 2) * (d.factorial : ℝ) ^ (ε / (d : ℝ)))) * (S1 ^ (p / 2) * S1 ^ ((d : ℝ) * (ε / (d : ℝ)))) := by
        ring
    _ = (1 / ((d : ℝ) ^ (p / 2) * (d.factorial : ℝ) ^ (ε / (d : ℝ)))) * S1 := by rw [hS1_exp]

/-- **Homogeneous L2-Derivative Bound (`homog_l2_deriv_bound`):**
    For EVERY `n d : ℕ` (`1 ≤ d`), EVERY unbounded homogeneous degree-`d` `g : Cube n → ℝ`,
    and EVERY `ε ∈ (0, 1/2]`:
    `∑_{|S|=d} |ĝ S|^{2 - 2ε/d} ≤ (d^d / d!)^{ε/d} * ‖g‖₂^{2ε(d-1)/d} * (1/d) * ∑ i, ‖D_i g‖₂^{2-2ε}`. -/
theorem homog_l2_deriv_bound {n d : ℕ} (hd : 1 ≤ d) {g : Cube n → ℝ} (hg : IsHomog d g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, |GrossLSICut.fourierCoeff g S| ^ (2 - 2 * ε / (d : ℝ)) ≤
      ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (ε / (d : ℝ)) *
        (l2Norm g) ^ (2 * ε * ((d : ℝ) - 1) / (d : ℝ)) *
        (1 / (d : ℝ)) * ∑ i : Fin n, (l2Norm (GrossLSICut.deriv i g)) ^ (2 - 2 * ε) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  set p := 2 - 2 * ε
  set r_star := 2 * (d : ℝ) * p / ((d : ℝ) * p + 2 * ε)
  set θ := ((d : ℝ) * p + 2 * ε) / (2 * (d : ℝ))
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hbase := homog_l2_deriv_rstar hd hg hε0 hε1
  have hconst_eq : (1 / ((d : ℝ) ^ (p / 2) * (d.factorial : ℝ) ^ (ε / (d : ℝ)))) =
      ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (ε / (d : ℝ)) * (1 / (d : ℝ)) := by
    rw [Real.div_rpow (pow_nonneg hd_pos.le d) hfac_pos.le,
      ← Real.rpow_natCast (d : ℝ) d, ← Real.rpow_mul hd_pos.le]
    have hd_exp : (d : ℝ) ^ ((d : ℝ) * (ε / (d : ℝ))) / (d : ℝ) = 1 / (d : ℝ) ^ (p / 2) := by
      have h1 : (d : ℝ) * (ε / (d : ℝ)) = ε := by field_simp [hd_pos.ne']
      rw [h1]
      have h2 : (d : ℝ) ^ (p / 2) * (d : ℝ) ^ ε = (d : ℝ) := by
        rw [← Real.rpow_add hd_pos]
        have : p / 2 + ε = 1 := by dsimp [p]; ring
        rw [this, Real.rpow_one]
      have hdp : (d : ℝ) ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
      field_simp [hd_pos.ne', hdp]; linarith
    calc 1 / ((d : ℝ) ^ (p / 2) * (d.factorial : ℝ) ^ (ε / (d : ℝ)))
        = (1 / (d : ℝ) ^ (p / 2)) / (d.factorial : ℝ) ^ (ε / (d : ℝ)) := by ring
      _ = ((d : ℝ) ^ ((d : ℝ) * (ε / (d : ℝ))) / (d : ℝ)) / (d.factorial : ℝ) ^ (ε / (d : ℝ)) := by rw [hd_exp]
      _ = (d : ℝ) ^ ((d : ℝ) * (ε / (d : ℝ))) / (d.factorial : ℝ) ^ (ε / (d : ℝ)) * (1 / (d : ℝ)) := by ring
  rcases eq_or_lt_of_le hd with rfl | hd_gt1
  · -- d = 1: θ = 1, r_star = 2 - 2ε directly!
    have hθ1 : ((1 : ℝ) * (2 - 2 * ε) + 2 * ε) / (2 * (1 : ℝ)) = 1 := by ring
    have hr1 : 2 * (1 : ℝ) * (2 - 2 * ε) / ((1 : ℝ) * (2 - 2 * ε) + 2 * ε) = 2 - 2 * ε := by ring
    dsimp only at hbase
    rw [Nat.cast_one] at hbase hconst_eq ⊢
    rw [hθ1, Real.rpow_one, hr1, hconst_eq] at hbase
    simpa [mul_assoc] using hbase
  · -- d ≥ 2: 0 < θ < 1, interpolate with L² norm!
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_gt1
    have hθ0 : 0 < θ := by dsimp [θ]; positivity
    have hθ1 : θ < 1 := by
      dsimp [θ, p]
      rw [div_lt_one (by positivity)]
      nlinarith
    have h1mθ : 1 - θ = ε * ((d : ℝ) - 1) / (d : ℝ) := by
      dsimp [θ, p]; field_simp [hd_pos.ne']; ring
    have hpt : ∀ S ∈ (univ : Finset (Fin n)).powersetCard d,
        |GrossLSICut.fourierCoeff g S| ^ (2 - 2 * ε / (d : ℝ)) =
        (|GrossLSICut.fourierCoeff g S| ^ r_star) ^ θ * ((GrossLSICut.fourierCoeff g S) ^ 2) ^ (1 - θ) := by
      intro S _
      have habs : (GrossLSICut.fourierCoeff g S) ^ 2 = |GrossLSICut.fourierCoeff g S| ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq_abs]
      rw [habs, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
      rcases eq_or_lt_of_le (abs_nonneg (GrossLSICut.fourierCoeff g S)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by
          have : 0 < 2 - 2 * ε / (d : ℝ) := by
            have : 2 * ε / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
            linarith
          exact this.ne'), Real.zero_rpow (by positivity), zero_mul]
      · rw [← Real.rpow_add hpos]
        congr 1
        have hdp_ne : (d : ℝ) * p + 2 * ε ≠ 0 := by dsimp [p]; positivity
        have h1 : r_star * θ = p := by
          dsimp [r_star, θ]; field_simp [hd_pos.ne', hdp_ne]
        rw [h1, h1mθ]
        dsimp [p]; field_simp [hd_pos.ne']; ring
    have hholder := finset_holder_rpow ((univ : Finset (Fin n)).powersetCard d)
      (a := fun S => |GrossLSICut.fourierCoeff g S| ^ r_star)
      (b := fun S => (GrossLSICut.fourierCoeff g S) ^ 2)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ => sq_nonneg _) hθ0 hθ1
    rw [← sum_congr rfl hpt, ← l2Norm_sq_eq_sum_homog hg, h1mθ] at hholder
    have hl2_pow : ((l2Norm g) ^ 2) ^ (ε * ((d : ℝ) - 1) / (d : ℝ)) =
        (l2Norm g) ^ (2 * ε * ((d : ℝ) - 1) / (d : ℝ)) := by
      rw [← Real.rpow_two (l2Norm g), ← Real.rpow_mul (l2Norm_nonneg g)]
      congr 1; ring
    rw [hl2_pow] at hholder
    have hmul := mul_le_mul_of_nonneg_right hbase
      (Real.rpow_nonneg (l2Norm_nonneg g) (2 * ε * ((d : ℝ) - 1) / (d : ℝ)))
    have hle := le_trans hholder hmul
    rw [hconst_eq] at hle
    calc ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, |GrossLSICut.fourierCoeff g S| ^ (2 - 2 * ε / (d : ℝ))
        ≤ ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (ε / (d : ℝ)) * (1 / (d : ℝ)) *
            (∑ i : Fin n, (l2Norm (GrossLSICut.deriv i g)) ^ p) *
            (l2Norm g) ^ (2 * ε * ((d : ℝ) - 1) / (d : ℝ)) := hle
      _ = ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (ε / (d : ℝ)) *
            (l2Norm g) ^ (2 * ε * ((d : ℝ) - 1) / (d : ℝ)) *
            (1 / (d : ℝ)) * ∑ i : Fin n, (l2Norm (GrossLSICut.deriv i g)) ^ p := by ring

/-- Exponential-constant form of the homogeneous L2-derivative bound: `(d^d / d!)^{ε/d} ≤ exp(ε)`. -/
theorem homog_l2_deriv_bound_exp {n d : ℕ} (hd : 1 ≤ d) {g : Cube n → ℝ} (hg : IsHomog d g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, |GrossLSICut.fourierCoeff g S| ^ (2 - 2 * ε / (d : ℝ)) ≤
      Real.exp ε * (l2Norm g) ^ (2 * ε * ((d : ℝ) - 1) / (d : ℝ)) *
        (1 / (d : ℝ)) * ∑ i : Fin n, (l2Norm (GrossLSICut.deriv i g)) ^ (2 - 2 * ε) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hconst : ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (ε / (d : ℝ)) ≤ Real.exp ε := by
    have hlt := pow_div_factorial_lt_exp hd
    have hpow := Real.rpow_le_rpow (by positivity) hlt.le (div_nonneg hε0.le hd_pos.le)
    rw [← Real.exp_mul] at hpow
    have hexp : (d : ℝ) * (ε / (d : ℝ)) = ε := by field_simp [hd_pos.ne']
    rwa [hexp] at hpow
  have h := homog_l2_deriv_bound hd hg hε0 hε1
  refine le_trans h ?_
  have hnonneg : 0 ≤ (l2Norm g) ^ (2 * ε * ((d : ℝ) - 1) / (d : ℝ)) * (1 / (d : ℝ)) *
      ∑ i : Fin n, (l2Norm (GrossLSICut.deriv i g)) ^ (2 - 2 * ε) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (l2Norm_nonneg g) _) (by positivity))
      (sum_nonneg fun _ _ => Real.rpow_nonneg (l2Norm_nonneg _) _)
  have h1 := mul_le_mul_of_nonneg_right hconst hnonneg
  linarith

/-- **Corollary R8-1b (`bh_1931_from_l2_deriv`)**:
    4-line zero-hypercontractivity recovery of the exact 1931 Bohnenblust–Hille exponent
    `2d / (d + 1)` at `ε = 1 / 2`:
    `‖ĝ‖_{ℓ^{2d/(d+1)}} ≤ ((d^d / d!)^{1/(2d)} / d) * ∑ i, ‖D_i g‖₂ ≤ (exp(1/2) / d) * ∑ i, ‖D_i g‖₂`. -/
theorem bh_1931_from_l2_deriv {n d : ℕ} (hd : 1 ≤ d) {g : Cube n → ℝ} (hg : IsHomog d g) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard d,
        |GrossLSICut.fourierCoeff g S| ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) ^
      (((d : ℝ) + 1) / (2 * (d : ℝ))) ≤
      (((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (1 / (2 * (d : ℝ))) / (d : ℝ)) *
        ∑ i : Fin n, l2Norm (GrossLSICut.deriv i g) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have h := homog_l2_deriv_rstar hd hg (ε := 1 / 2) (by norm_num) le_rfl
  have hp : (2 : ℝ) - 2 * (1 / 2 : ℝ) = 1 := by norm_num
  have h1 : 2 * (d : ℝ) * ((2 : ℝ) - 2 * (1 / 2)) / ((d : ℝ) * ((2 : ℝ) - 2 * (1 / 2)) + 2 * (1 / 2)) =
      2 * (d : ℝ) / ((d : ℝ) + 1) := by rw [hp]; ring
  have h2 : ((d : ℝ) * ((2 : ℝ) - 2 * (1 / 2)) + 2 * (1 / 2)) / (2 * (d : ℝ)) =
      ((d : ℝ) + 1) / (2 * (d : ℝ)) := by rw [hp]; ring
  have h3 : (1 / 2 : ℝ) / (d : ℝ) = 1 / (2 * (d : ℝ)) := by ring
  dsimp only at h
  rw [h1, h2, hp, h3] at h
  simp_rw [Real.rpow_one] at h
  refine le_trans h (le_of_eq ?_)
  congr 1
  rw [Real.div_rpow (pow_nonneg hd_pos.le d) hfac_pos.le,
    ← Real.rpow_natCast (d : ℝ) d, ← Real.rpow_mul hd_pos.le]
  have hd_exp : (d : ℝ) ^ ((d : ℝ) * (1 / (2 * (d : ℝ)))) / (d : ℝ) = 1 / (d : ℝ) ^ (1 / 2 : ℝ) := by
    have hex : (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 := by field_simp [hd_pos.ne']
    rw [hex]
    have hmul : (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) := by
      rw [← Real.rpow_add hd_pos]; norm_num
    have hne : (d : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
    field_simp [hd_pos.ne', hne]; linarith
  calc 1 / ((d : ℝ) ^ (1 / 2 : ℝ) * (d.factorial : ℝ) ^ (1 / (2 * (d : ℝ))))
      = (1 / (d : ℝ) ^ (1 / 2 : ℝ)) / (d.factorial : ℝ) ^ (1 / (2 * (d : ℝ))) := by ring
    _ = ((d : ℝ) ^ ((d : ℝ) * (1 / (2 * (d : ℝ)))) / (d : ℝ)) / (d.factorial : ℝ) ^ (1 / (2 * (d : ℝ))) := by
        rw [hd_exp]
    _ = (d : ℝ) ^ ((d : ℝ) * (1 / (2 * (d : ℝ)))) / (d.factorial : ℝ) ^ (1 / (2 * (d : ℝ))) / (d : ℝ) := by ring

/-- Elementary 4th-moment Khintchine inequality on Rademacher linear forms:
    `𝔼[(∑ i, c_i x_i)^4] ≤ 3 * (∑ i, c_i^2)^2`. -/
lemma rademacher_fourth_moment :
    ∀ {n : ℕ} (c : Fin n → ℝ),
      GrossLSICut.expect (fun x : Cube n => (∑ i : Fin n, c i * bitSign (x i)) ^ 4) ≤
        3 * (∑ i : Fin n, (c i) ^ 2) ^ 2
  | 0, _ => by simp [GrossLSICut.expect_const]
  | n + 1, c => by
      let c' : Fin n → ℝ := fun j => c j.succ
      have hsplit := expect_split 0 (fun x : Cube (n + 1) => (∑ i : Fin (n + 1), c i * bitSign (x i)) ^ 4)
      have hpt : ∀ (b : Bool) (y : Cube n),
          restrictBit 0 b (fun x : Cube (n + 1) => (∑ i : Fin (n + 1), c i * bitSign (x i)) ^ 4) y =
          (c 0 * bitSign b + ∑ j : Fin n, c' j * bitSign (y j)) ^ 4 := by
        intro b y; unfold restrictBit; dsimp only; rw [Fin.sum_univ_succ]; simp [c', Fin.insertNth_apply_same]
      have havg : GrossLSICut.expect (fun x : Cube (n + 1) => (∑ i : Fin (n + 1), c i * bitSign (x i)) ^ 4) =
          (c 0) ^ 4 + 6 * (c 0) ^ 2 * GrossLSICut.expect (fun y : Cube n => (∑ j : Fin n, c' j * bitSign (y j)) ^ 2) +
            GrossLSICut.expect (fun y : Cube n => (∑ j : Fin n, c' j * bitSign (y j)) ^ 4) := by
        rw [hsplit, GrossLSICut.expect_congr (hpt false), GrossLSICut.expect_congr (hpt true),
          ← expect_add, ← expect_div_const]
        have halg : ∀ y : Cube n,
            ((c 0 * bitSign false + ∑ j : Fin n, c' j * bitSign (y j)) ^ 4 +
             (c 0 * bitSign true + ∑ j : Fin n, c' j * bitSign (y j)) ^ 4) / 2 =
            (c 0) ^ 4 + 6 * (c 0) ^ 2 * (∑ j : Fin n, c' j * bitSign (y j)) ^ 2 +
              (∑ j : Fin n, c' j * bitSign (y j)) ^ 4 := by
          intro y; simp only [bitSign, Bool.false_eq_true, ↓reduceIte]; ring
        rw [GrossLSICut.expect_congr halg, expect_add, expect_add, GrossLSICut.expect_const, expect_const_mul]
      have h2nd : GrossLSICut.expect (fun y : Cube n => (∑ j : Fin n, c' j * bitSign (y j)) ^ 2) =
          ∑ j : Fin n, (c' j) ^ 2 := by
        have hlin : ∀ {m : ℕ} (d : Fin m → ℝ),
            GrossLSICut.expect (fun y : Cube m => (∑ j : Fin m, d j * bitSign (y j)) ^ 2) =
              ∑ j : Fin m, (d j) ^ 2 := by
          intro m
          induction m with
          | zero => intro _; simp [GrossLSICut.expect_const]
          | succ m ih =>
              intro d
              rw [expect_split 0]
              have hb : ∀ (b : Bool) (y : Cube m),
                  restrictBit 0 b (fun z => (∑ j : Fin (m + 1), d j * bitSign (z j)) ^ 2) y =
                  (d 0 * bitSign b + ∑ j : Fin m, d j.succ * bitSign (y j)) ^ 2 := by
                intro b y; unfold restrictBit; dsimp only; rw [Fin.sum_univ_succ]; simp [Fin.insertNth_apply_same]
              rw [GrossLSICut.expect_congr (hb false), GrossLSICut.expect_congr (hb true),
                ← expect_add, ← expect_div_const]
              have halg : ∀ y : Cube m,
                  ((d 0 * bitSign false + ∑ j : Fin m, d j.succ * bitSign (y j)) ^ 2 +
                   (d 0 * bitSign true + ∑ j : Fin m, d j.succ * bitSign (y j)) ^ 2) / 2 =
                  (d 0) ^ 2 + (∑ j : Fin m, d j.succ * bitSign (y j)) ^ 2 := by
                intro y; simp only [bitSign, Bool.false_eq_true, ↓reduceIte]; ring
              rw [GrossLSICut.expect_congr halg, expect_add, GrossLSICut.expect_const, ih, Fin.sum_univ_succ]
        exact hlin c'
      have hih := rademacher_fourth_moment c'
      rw [havg, h2nd, Fin.sum_univ_succ]
      change (c 0) ^ 4 + 6 * (c 0) ^ 2 * ∑ j : Fin n, (c' j) ^ 2 + _ ≤
        3 * ((c 0) ^ 2 + ∑ j : Fin n, (c' j) ^ 2) ^ 2
      nlinarith [sq_nonneg ((c 0) ^ 2)]

lemma homog_deg1_repr {n : ℕ} {h : Cube n → ℝ} (hh : IsHomog 1 h) (x : Cube n) :
    h x = ∑ i : Fin n, GrossLSICut.fourierCoeff h {i} * bitSign (x i) := by
  rw [← walsh_inversion h x]
  have hsub : ∑ S : Finset (Fin n), GrossLSICut.fourierCoeff h S * walsh S x =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, GrossLSICut.fourierCoeff h S * walsh S x := by
    symm
    refine sum_subset (subset_univ _) fun S _ hS => ?_
    have hne : S.card ≠ 1 := fun heq => hS (mem_powersetCard.mpr ⟨subset_univ S, heq⟩)
    rw [hh S hne, zero_mul]
  rw [hsub, Finset.powersetCard_one, Finset.sum_map]
  refine sum_congr rfl fun i _ => ?_
  simp [walsh]

/-- **Degree-1 4th-Moment Khintchine Inequality (`deg1_khintchine_fourth_moment`)**:
    For every homogeneous degree-1 `h : Cube n → ℝ` and every `ε ∈ (0, 1/2]` (`p = 2 - 2ε ∈ [1, 2)`):
    1. `𝔼[h^4] ≤ 3 * (𝔼[h^2])^2`, and
    2. `‖h‖₂^(2 - 2ε) ≤ 3^ε * 𝔼[|h|^(2 - 2ε)]` (singularity-free all the way to `p = 1`!). -/
theorem deg1_khintchine_fourth_moment {n : ℕ} {h : Cube n → ℝ} (hh : IsHomog 1 h) :
    GrossLSICut.expect (fun x : Cube n => (h x) ^ 4) ≤
      3 * (GrossLSICut.expect (fun x : Cube n => (h x) ^ 2)) ^ 2 ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      (l2Norm h) ^ (2 - 2 * ε) ≤ (3 : ℝ) ^ ε * lpPow (2 - 2 * ε) h := by
  have h4 : GrossLSICut.expect (fun x : Cube n => (h x) ^ 4) ≤
      3 * (GrossLSICut.expect (fun x : Cube n => (h x) ^ 2)) ^ 2 := by
    let c : Fin n → ℝ := fun i => GrossLSICut.fourierCoeff h {i}
    have hfun : ∀ x : Cube n, h x = ∑ i : Fin n, c i * bitSign (x i) := homog_deg1_repr hh
    have h2 : GrossLSICut.expect (fun x : Cube n => (h x) ^ 2) = ∑ i : Fin n, (c i) ^ 2 := by
      rw [← l2Norm_sq, l2Norm_sq_eq_sum_homog hh, Finset.powersetCard_one, Finset.sum_map]
      refine sum_congr rfl fun i _ => rfl
    rw [h2, GrossLSICut.expect_congr (fun x => by rw [hfun x])]
    exact rademacher_fourth_moment c
  refine ⟨h4, ?_⟩
  intro ε hε0 hε1
  set p := 2 - 2 * ε
  have hp_pos : 0 < p := by dsimp [p]; linarith
  set E2 := GrossLSICut.expect (fun x : Cube n => (h x) ^ 2)
  have hE2_nonneg : 0 ≤ E2 := expect_nonneg fun _ => sq_nonneg _
  rcases eq_or_lt_of_le hE2_nonneg with hE2_0 | hE2_pos
  · have hl2_0 : l2Norm h = 0 := by unfold l2Norm; change Real.sqrt E2 = 0; rw [← hE2_0, Real.sqrt_zero]
    rw [hl2_0, Real.zero_rpow hp_pos.ne']
    exact mul_nonneg (by positivity) (lpPow_nonneg p h)
  · set θ : ℝ := 1 / (1 + ε)
    have hθ0 : 0 < θ := by dsimp [θ]; positivity
    have hθ1 : θ < 1 := by dsimp [θ]; rw [div_lt_one (by linarith)]; linarith
    have h1mθ : 1 - θ = ε / (1 + ε) := by dsimp [θ]; field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]; ring
    -- Apply Hölder over Cube n: 𝔼[h^2] ≤ (𝔼[|h|^p])^θ * (𝔼[h^4])^(1 - θ)
    have hholder_sum := finset_holder_rpow (univ : Finset (Cube n))
      (a := fun x => |h x| ^ p) (b := fun x => (h x) ^ 4)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ => by positivity) hθ0 hθ1
    have hpt : ∀ x : Cube n, (h x) ^ 2 = (|h x| ^ p) ^ θ * ((h x) ^ 4) ^ (1 - θ) := by
      intro x
      rcases eq_or_lt_of_le (abs_nonneg (h x)) with h0 | hpos
      · have hx0 : h x = 0 := abs_eq_zero.mp h0.symm
        rw [hx0]; simp [Real.zero_rpow hp_pos.ne', Real.zero_rpow hθ0.ne']
      · have h2eq : (h x) ^ 2 = |h x| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
        have h4eq : (h x) ^ 4 = |h x| ^ (4 : ℝ) := by
          have : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
          rw [this, Real.rpow_natCast]
          have : |h x| ^ 4 = (|h x| ^ 2) ^ 2 := by ring
          rw [this, sq_abs]; ring
        rw [h2eq, h4eq, ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
        congr 1
        rw [h1mθ]; dsimp [θ, p]
        field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]; ring
    rw [← sum_congr rfl (fun x _ => hpt x)] at hholder_sum
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hholder_exp : E2 ≤ (lpPow p h) ^ θ * (GrossLSICut.expect (fun x : Cube n => (h x) ^ 4)) ^ (1 - θ) := by
      unfold E2 lpPow GrossLSICut.expect
      rw [Real.div_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) h2n_pos.le,
        Real.div_rpow (sum_nonneg fun _ _ => by positivity) h2n_pos.le,
        div_mul_div_comm, ← Real.rpow_add h2n_pos, add_sub_cancel, Real.rpow_one]
      exact div_le_div_of_nonneg_right hholder_sum h2n_pos.le
    have hstep1 : E2 ≤ (lpPow p h) ^ θ * (3 * E2 ^ 2) ^ (1 - θ) :=
      le_trans hholder_exp (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (expect_nonneg fun _ => by positivity) h4 (by linarith))
        (Real.rpow_nonneg (lpPow_nonneg p h) _))
    have hpow := Real.rpow_le_rpow hE2_pos.le hstep1 (by linarith : (0 : ℝ) ≤ 1 + ε)
    rw [Real.mul_rpow (Real.rpow_nonneg (lpPow_nonneg p h) _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (lpPow_nonneg p h), ← Real.rpow_mul (by positivity)] at hpow
    have hθ_cancel : θ * (1 + ε) = 1 := by dsimp [θ]; field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]
    have h1mθ_cancel : (1 - θ) * (1 + ε) = ε := by rw [h1mθ]; field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]
    rw [hθ_cancel, h1mθ_cancel, Real.rpow_one,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg E2),
      ← Real.rpow_two E2, ← Real.rpow_mul hE2_pos.le] at hpow
    have hE2_2ε_pos : 0 < E2 ^ (2 * ε) := Real.rpow_pos_of_pos hE2_pos _
    have hE2_split : E2 ^ (1 + ε) = E2 ^ (1 - ε) * E2 ^ (2 * ε) := by
      rw [← Real.rpow_add hE2_pos]; congr 1; ring
    rw [hE2_split] at hpow
    have hE2_le : E2 ^ (1 - ε) ≤ (3 : ℝ) ^ ε * lpPow p h := by
      have h1 : E2 ^ (1 - ε) * E2 ^ (2 * ε) ≤ ((3 : ℝ) ^ ε * lpPow p h) * E2 ^ (2 * ε) := by
        linarith
      exact le_of_mul_le_mul_right h1 hE2_2ε_pos
    have hl2_eq : (l2Norm h) ^ p = E2 ^ (1 - ε) := by
      unfold l2Norm
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hE2_pos.le]
      congr 1; dsimp [p]; ring
    rw [hl2_eq]
    exact hE2_le

/-- Partial derivative `∂_i g(x) = x_i D_i g(x)` (independent of `x_i`, degree `d - 1`). -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (g : Cube n → ℝ) (x : Cube n) : ℝ :=
  bitSign (x i) * GrossLSICut.deriv i g x

lemma abs_partialDeriv {n : ℕ} (i : Fin n) (g : Cube n → ℝ) (x : Cube n) :
    |partialDeriv i g x| = |GrossLSICut.deriv i g x| := by
  unfold partialDeriv
  rw [abs_mul]
  cases x i <;> simp [bitSign]

lemma sq_partialDeriv {n : ℕ} (i : Fin n) (g : Cube n → ℝ) (x : Cube n) :
    (partialDeriv i g x) ^ 2 = (GrossLSICut.deriv i g x) ^ 2 := by
  rw [← sq_abs, abs_partialDeriv, sq_abs]

lemma l2Norm_partialDeriv {n : ℕ} (i : Fin n) (g : Cube n → ℝ) :
    l2Norm (partialDeriv i g) = l2Norm (GrossLSICut.deriv i g) := by
  unfold l2Norm; congr 1; exact GrossLSICut.expect_congr (sq_partialDeriv i g)

lemma lpPow_partialDeriv {n : ℕ} (p : ℝ) (i : Fin n) (g : Cube n → ℝ) :
    lpPow p (partialDeriv i g) = lpPow p (GrossLSICut.deriv i g) := by
  unfold lpPow; exact GrossLSICut.expect_congr fun x => by rw [abs_partialDeriv]

lemma walsh_flipCoord_mem {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (x : Cube n) :
    walsh S (flipCoord x i) = -walsh S x := by
  unfold walsh
  rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S (fun j => bitSign (x j)) hi]
  have hbit : bitSign (flipCoord x i i) = -bitSign (x i) := by
    simp only [flipCoord]; cases x i <;> simp [bitSign]
  have hrest : ∏ j ∈ S.erase i, bitSign (flipCoord x i j) = ∏ j ∈ S.erase i, bitSign (x j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [flipCoord, hne]
  rw [hbit, hrest]; ring

lemma fourierCoeff_partialDeriv {n : ℕ} (i : Fin n) (g : Cube n → ℝ) (S : Finset (Fin n)) :
    GrossLSICut.fourierCoeff (partialDeriv i g) S =
      if i ∈ S then 0 else GrossLSICut.fourierCoeff g (insert i S) := by
  have hflip_eval : ∀ x : Cube n, partialDeriv i g (flipCoord x i) = partialDeriv i g x := by
    intro x; unfold partialDeriv GrossLSICut.deriv
    rw [flipCoord_involutive]
    have hbit : bitSign (flipCoord x i i) = -bitSign (x i) := by
      simp only [flipCoord]; cases x i <;> simp [bitSign]
    rw [hbit]; ring
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    -- Under x ↦ flipCoord x i, partialDeriv i g is invariant while walsh S flips sign
    have hneg : GrossLSICut.fourierCoeff (partialDeriv i g) S = -GrossLSICut.fourierCoeff (partialDeriv i g) S := by
      unfold GrossLSICut.fourierCoeff
      conv_lhs => rw [← expect_flipCoord i]
      rw [← expect_neg]
      refine GrossLSICut.expect_congr fun x => ?_
      rw [hflip_eval x, walsh_flipCoord_mem hi]; ring
    linarith
  · rw [if_neg hi]
    -- partialDeriv i g x * walsh S x = deriv i g x * walsh (insert i S) x
    have hpt : ∀ x : Cube n, partialDeriv i g x * walsh S x = GrossLSICut.deriv i g x * walsh (insert i S) x := by
      intro x; unfold partialDeriv walsh
      rw [Finset.prod_insert hi]; ring
    unfold GrossLSICut.fourierCoeff
    rw [GrossLSICut.expect_congr hpt]
    have hderiv_fc : GrossLSICut.expect (fun x : Cube n => GrossLSICut.deriv i g x * walsh (insert i S) x) =
        GrossLSICut.expect (fun x : Cube n => g x * walsh (insert i S) x) := by
      have h1 : ∀ x : Cube n, GrossLSICut.deriv i g x * walsh (insert i S) x =
          (g x * walsh (insert i S) x - g (flipCoord x i) * walsh (insert i S) x) / 2 := by
        intro x; unfold GrossLSICut.deriv; ring
      rw [GrossLSICut.expect_congr h1, expect_div_const, expect_sub]
      have h2 : GrossLSICut.expect (fun x : Cube n => g (flipCoord x i) * walsh (insert i S) x) =
          -GrossLSICut.expect (fun x : Cube n => g x * walsh (insert i S) x) := by
        conv_lhs => rw [← expect_flipCoord i]
        rw [← expect_neg]
        refine GrossLSICut.expect_congr fun x => ?_
        rw [flipCoord_involutive, walsh_flipCoord_mem (mem_insert_self i S)]; ring
      rw [h2]; ring
    exact hderiv_fc

lemma isHomog_partialDeriv {n d : ℕ} (hd : 1 ≤ d) {g : Cube n → ℝ} (hg : IsHomog d g) (i : Fin n) :
    IsHomog (d - 1) (partialDeriv i g) := by
  intro S hS
  rw [fourierCoeff_partialDeriv]
  split_ifs with hi
  · rfl
  · refine hg (insert i S) ?_
    rw [card_insert_of_notMem hi]; omega

/-- **Corollary R8-1a (`deg2_singularity_free_p1`)**:
    For EVERY homogeneous degree-2 `g : Cube n → ℝ` and ALL `ε ∈ (0, 1/2]` (including `p = 1`!):
    `∑_{|S|=2} |ĝ S|^{2 - ε} ≤ 2^{ε/2} * 3^ε * ‖g‖₂^ε * (1 / 2) * derivEnergy (2 - 2ε) g`. -/
theorem deg2_singularity_free_p1 {n : ℕ} {g : Cube n → ℝ} (hg : IsHomog 2 g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, |GrossLSICut.fourierCoeff g S| ^ (2 - ε) ≤
      (2 : ℝ) ^ (ε / 2) * (3 : ℝ) ^ ε * (l2Norm g) ^ ε * (1 / 2) * derivEnergy (2 - 2 * ε) g := by
  have h1 := homog_l2_deriv_bound (d := 2) (by norm_num) hg hε0 hε1
  have hkh : ∑ i : Fin n, (l2Norm (GrossLSICut.deriv i g)) ^ (2 - 2 * ε) ≤
      (3 : ℝ) ^ ε * derivEnergy (2 - 2 * ε) g := by
    unfold derivEnergy
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← l2Norm_partialDeriv i g, ← lpPow_partialDeriv]
    exact (deg1_khintchine_fourth_moment (isHomog_partialDeriv (by norm_num) hg i)).2 hε0 hε1
  have h2_2 : (2 : ℝ) - 2 * ε / (2 : ℝ) = 2 - ε := by ring
  have hconst : ((2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) ^ (ε / (2 : ℝ)) = (2 : ℝ) ^ (ε / 2) := by
    norm_num [Nat.factorial]
  have hl2_exp : 2 * ε * ((2 : ℝ) - 1) / (2 : ℝ) = ε := by ring
  simp only [Nat.cast_ofNat] at h1
  rw [h2_2, hconst, hl2_exp] at h1
  have hcoeff_nonneg : 0 ≤ (2 : ℝ) ^ (ε / 2) * (l2Norm g) ^ ε * (1 / 2) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) (ε / 2)) (Real.rpow_nonneg (l2Norm_nonneg g) ε))
      (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hkh hcoeff_nonneg
  calc ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, |GrossLSICut.fourierCoeff g S| ^ (2 - ε)
      ≤ (2 : ℝ) ^ (ε / 2) * (l2Norm g) ^ ε * (1 / 2) *
          ∑ i : Fin n, (l2Norm (GrossLSICut.deriv i g)) ^ (2 - 2 * ε) := h1
    _ ≤ (2 : ℝ) ^ (ε / 2) * (l2Norm g) ^ ε * (1 / 2) * ((3 : ℝ) ^ ε * derivEnergy (2 - 2 * ε) g) := hmul
    _ = (2 : ℝ) ^ (ε / 2) * (3 : ℝ) ^ ε * (l2Norm g) ^ ε * (1 / 2) * derivEnergy (2 - 2 * ε) g := by ring

/-!
## Part II: Primal AM–GM (primal AM-GM) and Unbounded $L^2$-Marginal Refutation (unbounded marginal refutation)
-/

/-- Maximum `L²` derivative norm `r_max(g) = max_i ‖D_i g‖₂` (0 when `n = 0`). -/
noncomputable def maxDerivL2 {n : ℕ} (g : Cube n → ℝ) : ℝ :=
  if h : (univ : Finset (Fin n)).Nonempty then
    univ.sup' h (fun i => l2Norm (GrossLSICut.deriv i g))
  else 0

lemma maxDerivL2_nonneg {n : ℕ} (g : Cube n → ℝ) : 0 ≤ maxDerivL2 g := by
  unfold maxDerivL2
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (l2Norm_nonneg _) (Finset.le_sup' (f := fun i => l2Norm (GrossLSICut.deriv i g)) hi)
  · exact le_rfl

lemma l2Norm_deriv_le_maxDerivL2 {n : ℕ} (g : Cube n → ℝ) (i : Fin n) :
    l2Norm (GrossLSICut.deriv i g) ≤ maxDerivL2 g := by
  unfold maxDerivL2
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  rw [dif_pos hne]
  exact Finset.le_sup' (f := fun j => l2Norm (GrossLSICut.deriv j g)) (mem_univ i)

lemma l2Norm_deriv_le_one_of_abs_le_one {n : ℕ} {g : Cube n → ℝ} (hinf : ∀ x : Cube n, |g x| ≤ 1)
    (i : Fin n) : l2Norm (GrossLSICut.deriv i g) ≤ 1 := by
  have hpt : ∀ x : Cube n, (GrossLSICut.deriv i g x) ^ 2 ≤ 1 := by
    intro x
    have habs : |GrossLSICut.deriv i g x| ≤ 1 := by
      unfold GrossLSICut.deriv
      have h1 := hinf x
      have h2 := hinf (flipCoord x i)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    have hsq : |GrossLSICut.deriv i g x| ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [sq_abs] using hsq
  unfold l2Norm
  calc Real.sqrt (GrossLSICut.expect (fun x => (GrossLSICut.deriv i g x) ^ 2))
      ≤ Real.sqrt (GrossLSICut.expect (fun _ : Cube n => (1 : ℝ))) :=
        Real.sqrt_le_sqrt (expect_mono hpt)
    _ = 1 := by rw [GrossLSICut.expect_const, Real.sqrt_one]

lemma maxDerivL2_le_one_of_abs_le_one {n : ℕ} {g : Cube n → ℝ} (hinf : ∀ x : Cube n, |g x| ≤ 1) :
    maxDerivL2 g ≤ 1 := by
  unfold maxDerivL2
  split_ifs with h
  · exact Finset.sup'_le h _ fun i _ => l2Norm_deriv_le_one_of_abs_le_one hinf i
  · norm_num

/-- **General-Degree Primal AM–GM Bound (`primal_amgm_general_d`)**:
    For every `d ≥ 2`, every homogeneous degree-`d` `g : Cube n → ℝ`, and every `ε ∈ (0, 1/2]`
    (`r i := ‖D_i g‖₂`, `r_max := max_i r_i`):
    `∑_{|S|=d} |ĝ S|^{2 - 2ε/d} ≤ (1 + (r_max * ∑ i, r i)^{d - 1} / (d - 1)!) * ∑_{|S|=d} (ĝ S)^2 * (∏_{i ∈ S} r_i)^{-2ε/d}`. -/
theorem primal_amgm_general_d {n d : ℕ} (hd : 2 ≤ d) {g : Cube n → ℝ} (hg : IsHomog d g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, |GrossLSICut.fourierCoeff g S| ^ (2 - 2 * ε / (d : ℝ)) ≤
      (1 + ((maxDerivL2 g * ∑ i : Fin n, l2Norm (GrossLSICut.deriv i g)) ^ (d - 1)) /
          ((d - 1).factorial : ℝ)) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard d,
          (GrossLSICut.fourierCoeff g S) ^ 2 *
            (∏ i ∈ S, l2Norm (GrossLSICut.deriv i g)) ^ (-(2 * ε / (d : ℝ))) := by
  set r : Fin n → ℝ := fun i => l2Norm (GrossLSICut.deriv i g)
  set rmax : ℝ := maxDerivL2 g
  set α : ℝ := 2 * ε / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 1 / 2 := by
    dsimp [α]; rw [div_le_iff₀ hd_pos]; nlinarith
  have h1mα_pos : 0 < 1 - α := by linarith
  have h2mα_pos : 0 < 2 - α := by linarith
  have hr_nonneg : ∀ i : Fin n, 0 ≤ r i := fun i => l2Norm_nonneg _
  have hrmax_nonneg : 0 ≤ rmax := maxDerivL2_nonneg g
  have hr_le_max : ∀ i : Fin n, r i ≤ rmax := fun i => l2Norm_deriv_le_maxDerivL2 g i
  set RHS : ℝ := ∑ S ∈ (univ : Finset (Fin n)).powersetCard d,
    (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, r i) ^ (-α)
  have hRHS_nonneg : 0 ≤ RHS := sum_nonneg fun S _ =>
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hr_nonneg i) _)
  -- Degenerate case rmax = 0: every r i = 0, so every ĝ S = 0
  rcases eq_or_lt_of_le hrmax_nonneg with hrmax0 | hrmax_pos
  · have hfc0 : ∀ S ∈ (univ : Finset (Fin n)).powersetCard d, GrossLSICut.fourierCoeff g S = 0 := by
      intro S hS
      have hSne : S.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hS).2]; omega)
      obtain ⟨i, hi⟩ := hSne
      have hri0 : r i = 0 := le_antisymm (le_trans (hr_le_max i) hrmax0.symm.le) (hr_nonneg i)
      have hsq0 : (r i) ^ 2 = 0 := by rw [hri0]; ring
      rw [l2Norm_deriv_sq_eq_sum_homog hg i] at hsq0
      have hle : (GrossLSICut.fourierCoeff g S) ^ 2 ≤ 0 := by
        calc (GrossLSICut.fourierCoeff g S) ^ 2
            = if i ∈ S then (GrossLSICut.fourierCoeff g S) ^ 2 else 0 := by rw [if_pos hi]
          _ ≤ ∑ T ∈ (univ : Finset (Fin n)).powersetCard d,
                if i ∈ T then (GrossLSICut.fourierCoeff g T) ^ 2 else 0 :=
              single_le_sum (f := fun T => if i ∈ T then (GrossLSICut.fourierCoeff g T) ^ 2 else 0)
                (fun _ _ => by split_ifs <;> positivity) hS
          _ = 0 := hsq0
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hLHS0 : ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, |GrossLSICut.fourierCoeff g S| ^ (2 - α) = 0 :=
      sum_eq_zero fun S hS => by rw [hfc0 S hS, abs_zero, Real.zero_rpow h2mα_pos.ne']
    rw [hLHS0]
    exact mul_nonneg
      (add_nonneg zero_le_one
        (div_nonneg (pow_nonneg (mul_nonneg hrmax_nonneg (sum_nonneg fun i _ => hr_nonneg i)) _)
          (Nat.cast_nonneg _)))
      hRHS_nonneg
  -- Main case: rmax > 0. Split powersetCard d univ into Case 1 and Case 2
  have hsplit :
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, |GrossLSICut.fourierCoeff g S| ^ (2 - α) =
      (∑ S ∈ ((univ : Finset (Fin n)).powersetCard d).filter
          (fun S => ∏ i ∈ S, r i ≤ |GrossLSICut.fourierCoeff g S|),
        |GrossLSICut.fourierCoeff g S| ^ (2 - α)) +
      (∑ S ∈ ((univ : Finset (Fin n)).powersetCard d).filter
          (fun S => ¬(∏ i ∈ S, r i ≤ |GrossLSICut.fourierCoeff g S|)),
        |GrossLSICut.fourierCoeff g S| ^ (2 - α)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Helper: if ĝ S ≠ 0 and S ∈ powersetCard d univ, then ∀ i ∈ S, 0 < r i
  have hri_pos_of_fc : ∀ S ∈ (univ : Finset (Fin n)).powersetCard d,
      GrossLSICut.fourierCoeff g S ≠ 0 → ∀ i ∈ S, 0 < r i := by
    intro S hS hfc i hi
    have hsq_pos : 0 < (r i) ^ 2 := by
      rw [l2Norm_deriv_sq_eq_sum_homog hg i]
      calc (0 : ℝ) < (GrossLSICut.fourierCoeff g S) ^ 2 := sq_pos_of_ne_zero hfc
        _ = if i ∈ S then (GrossLSICut.fourierCoeff g S) ^ 2 else 0 := by rw [if_pos hi]
        _ ≤ ∑ T ∈ (univ : Finset (Fin n)).powersetCard d,
              if i ∈ T then (GrossLSICut.fourierCoeff g T) ^ 2 else 0 :=
            single_le_sum (f := fun T => if i ∈ T then (GrossLSICut.fourierCoeff g T) ^ 2 else 0)
              (fun _ _ => by split_ifs <;> positivity) hS
    exact Real.sqrt_pos.mpr (by rw [← l2Norm_sq]; exact hsq_pos)
  -- Case 1: ∏ r_i ≤ |ĝ S|
  have hcase1 :
      ∑ S ∈ ((univ : Finset (Fin n)).powersetCard d).filter
          (fun S => ∏ i ∈ S, r i ≤ |GrossLSICut.fourierCoeff g S|),
        |GrossLSICut.fourierCoeff g S| ^ (2 - α) ≤ RHS := by
    calc ∑ S ∈ ((univ : Finset (Fin n)).powersetCard d).filter
            (fun S => ∏ i ∈ S, r i ≤ |GrossLSICut.fourierCoeff g S|),
          |GrossLSICut.fourierCoeff g S| ^ (2 - α)
        ≤ ∑ S ∈ ((univ : Finset (Fin n)).powersetCard d).filter
            (fun S => ∏ i ∈ S, r i ≤ |GrossLSICut.fourierCoeff g S|),
          (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, r i) ^ (-α) := by
          refine sum_le_sum fun S hS => ?_
          obtain ⟨hSd, hle⟩ := mem_filter.mp hS
          by_cases hfc : GrossLSICut.fourierCoeff g S = 0
          · simp [hfc, Real.zero_rpow h2mα_pos.ne']
          · have hprod_pos : 0 < ∏ i ∈ S, r i :=
              Finset.prod_pos (hri_pos_of_fc S hSd hfc)
            have habs_pos : 0 < |GrossLSICut.fourierCoeff g S| := abs_pos.mpr hfc
            have hpow_le : |GrossLSICut.fourierCoeff g S| ^ (-α) ≤ (∏ i ∈ S, r i) ^ (-α) :=
              Real.rpow_le_rpow_of_nonpos hprod_pos hle (by linarith)
            have heq : |GrossLSICut.fourierCoeff g S| ^ (2 - α) =
                (GrossLSICut.fourierCoeff g S) ^ 2 * |GrossLSICut.fourierCoeff g S| ^ (-α) := by
              have h2 : (GrossLSICut.fourierCoeff g S) ^ 2 = |GrossLSICut.fourierCoeff g S| ^ (2 : ℝ) := by
                rw [Real.rpow_two, sq_abs]
              rw [h2, ← Real.rpow_add habs_pos]; congr 1
            rw [heq]
            exact mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
      _ ≤ RHS := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun S _ _ => mul_nonneg (sq_nonneg _)
            (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hr_nonneg i) _))
  -- Case 2: |ĝ S| < ∏ r_i
  have hcase2 :
      ∑ S ∈ ((univ : Finset (Fin n)).powersetCard d).filter
          (fun S => ¬(∏ i ∈ S, r i ≤ |GrossLSICut.fourierCoeff g S|)),
        |GrossLSICut.fourierCoeff g S| ^ (2 - α) ≤
      ((rmax * ∑ i : Fin n, r i) ^ (d - 1) / ((d - 1).factorial : ℝ)) * RHS := by
    set R := ∑ i : Fin n, (r i) ^ (2 - α)
    have hR_nonneg : 0 ≤ R := sum_nonneg fun i _ => Real.rpow_nonneg (hr_nonneg i) _
    have hstep1 :
        ∑ S ∈ ((univ : Finset (Fin n)).powersetCard d).filter
            (fun S => ¬(∏ i ∈ S, r i ≤ |GrossLSICut.fourierCoeff g S|)),
          |GrossLSICut.fourierCoeff g S| ^ (2 - α) ≤ elemSymm d (fun i => (r i) ^ (2 - α)) := by
      unfold elemSymm
      calc ∑ S ∈ ((univ : Finset (Fin n)).powersetCard d).filter
              (fun S => ¬(∏ i ∈ S, r i ≤ |GrossLSICut.fourierCoeff g S|)),
            |GrossLSICut.fourierCoeff g S| ^ (2 - α)
          ≤ ∑ S ∈ ((univ : Finset (Fin n)).powersetCard d).filter
              (fun S => ¬(∏ i ∈ S, r i ≤ |GrossLSICut.fourierCoeff g S|)),
            ∏ i ∈ S, (r i) ^ (2 - α) := by
            refine sum_le_sum fun S hS => ?_
            have hlt : |GrossLSICut.fourierCoeff g S| < ∏ i ∈ S, r i := not_le.mp (mem_filter.mp hS).2
            rw [Real.finsetProd_rpow S r (fun i _ => hr_nonneg i) (2 - α)]
            exact Real.rpow_le_rpow (abs_nonneg _) hlt.le h2mα_pos.le
        _ ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, ∏ i ∈ S, (r i) ^ (2 - α) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun S _ _ => Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hr_nonneg i) _)
    have hstep2 : elemSymm d (fun i => (r i) ^ (2 - α)) ≤ R ^ d / (d.factorial : ℝ) :=
      maclaurin_elemSymm (d := d) (fun i => Real.rpow_nonneg (hr_nonneg i) _)
    -- Bound R ≤ rmax^{1 - α} * ∑ r_i
    have hR_bound1 : R ≤ rmax ^ (1 - α) * ∑ i : Fin n, r i := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rcases eq_or_lt_of_le (hr_nonneg i) with h0 | hpos
      · rw [← h0, Real.zero_rpow h2mα_pos.ne', mul_zero]
      · have hsplit_i : (r i) ^ (2 - α) = (r i) ^ (1 - α) * r i := by
          conv_rhs => arg 2; rw [← Real.rpow_one (r i)]
          rw [← Real.rpow_add hpos]; congr 1; ring
        rw [hsplit_i]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hpos.le (hr_le_max i) h1mα_pos.le) hpos.le
    -- Bound R ≤ d * rmax^{α * (d - 1)} * RHS
    have hR_bound2 : R ≤ (d : ℝ) * rmax ^ (α * ((d : ℝ) - 1)) * RHS := by
      have hterm : ∀ i : Fin n, (r i) ^ (2 - α) ≤
          rmax ^ (α * ((d : ℝ) - 1)) *
            ∑ S ∈ (univ : Finset (Fin n)).powersetCard d,
              if i ∈ S then (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ k ∈ S, r k) ^ (-α) else 0 := by
        intro i
        rcases eq_or_lt_of_le (hr_nonneg i) with h0 | hpos
        · rw [← h0, Real.zero_rpow h2mα_pos.ne']
          refine mul_nonneg (Real.rpow_nonneg hrmax_nonneg _) (sum_nonneg fun S _ => ?_)
          split_ifs
          · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Finset.prod_nonneg fun k _ => hr_nonneg k) _)
          · exact le_rfl
        · have hri_split : (r i) ^ (2 - α) = (r i) ^ (-α) * (r i) ^ 2 := by
            rw [← Real.rpow_two (r i), ← Real.rpow_add hpos]; congr 1; ring
          rw [hri_split, l2Norm_deriv_sq_eq_sum_homog hg i, mul_sum, mul_sum]
          refine sum_le_sum fun S hS => ?_
          split_ifs with hi
          · by_cases hfc : GrossLSICut.fourierCoeff g S = 0
            · simp [hfc]
            · have hprod_pos : 0 < ∏ k ∈ S, r k := Finset.prod_pos (hri_pos_of_fc S hS hfc)
              have hprod_le : ∏ k ∈ S, r k ≤ r i * rmax ^ (d - 1) := by
                rw [← Finset.mul_prod_erase S r hi]
                refine mul_le_mul_of_nonneg_left ?_ hpos.le
                have hcard_erase : (S.erase i).card = d - 1 := by
                  rw [Finset.card_erase_of_mem hi, (mem_powersetCard.mp hS).2]
                calc ∏ k ∈ S.erase i, r k
                    ≤ ∏ _k ∈ S.erase i, rmax :=
                      Finset.prod_le_prod (fun k _ => hr_nonneg k) (fun k _ => hr_le_max k)
                  _ = rmax ^ (d - 1) := by rw [Finset.prod_const, hcard_erase]
              have hneg_pow : (r i * rmax ^ (d - 1)) ^ (-α) ≤ (∏ k ∈ S, r k) ^ (-α) :=
                Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le (by linarith)
              rw [Real.mul_rpow hpos.le (pow_nonneg hrmax_nonneg _),
                ← Real.rpow_natCast rmax (d - 1), ← Real.rpow_mul hrmax_nonneg] at hneg_pow
              have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
              rw [hcast] at hneg_pow
              have hri_le : (r i) ^ (-α) ≤ rmax ^ (α * ((d : ℝ) - 1)) * (∏ k ∈ S, r k) ^ (-α) := by
                have hm := mul_le_mul_of_nonneg_left hneg_pow (Real.rpow_nonneg hrmax_nonneg (α * ((d : ℝ) - 1)))
                have hcancel : rmax ^ (α * ((d : ℝ) - 1)) * (rmax ^ (((d : ℝ) - 1) * (-α))) = 1 := by
                  rw [← Real.rpow_add hrmax_pos]
                  have : α * ((d : ℝ) - 1) + ((d : ℝ) - 1) * (-α) = 0 := by ring
                  rw [this, Real.rpow_zero]
                calc (r i) ^ (-α)
                    = (r i) ^ (-α) * (rmax ^ (α * ((d : ℝ) - 1)) * rmax ^ (((d : ℝ) - 1) * (-α))) := by
                      rw [hcancel, mul_one]
                  _ = rmax ^ (α * ((d : ℝ) - 1)) * ((r i) ^ (-α) * rmax ^ (((d : ℝ) - 1) * (-α))) := by ring
                  _ ≤ rmax ^ (α * ((d : ℝ) - 1)) * (∏ k ∈ S, r k) ^ (-α) := hm
              have hm2 := mul_le_mul_of_nonneg_right hri_le (sq_nonneg (GrossLSICut.fourierCoeff g S))
              calc (r i) ^ (-α) * (GrossLSICut.fourierCoeff g S) ^ 2
                  ≤ rmax ^ (α * ((d : ℝ) - 1)) * (∏ k ∈ S, r k) ^ (-α) * (GrossLSICut.fourierCoeff g S) ^ 2 := hm2
                _ = rmax ^ (α * ((d : ℝ) - 1)) * ((GrossLSICut.fourierCoeff g S) ^ 2 * (∏ k ∈ S, r k) ^ (-α)) := by ring
          · simp
      calc R = ∑ i : Fin n, (r i) ^ (2 - α) := rfl
        _ ≤ ∑ i : Fin n, rmax ^ (α * ((d : ℝ) - 1)) *
              ∑ S ∈ (univ : Finset (Fin n)).powersetCard d,
                if i ∈ S then (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ k ∈ S, r k) ^ (-α) else 0 :=
            sum_le_sum fun i _ => hterm i
        _ = rmax ^ (α * ((d : ℝ) - 1)) *
              ∑ S ∈ (univ : Finset (Fin n)).powersetCard d,
                ∑ i : Fin n, if i ∈ S then (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ k ∈ S, r k) ^ (-α) else 0 := by
            rw [← mul_sum, sum_comm]
        _ = rmax ^ (α * ((d : ℝ) - 1)) *
              ∑ S ∈ (univ : Finset (Fin n)).powersetCard d,
                (d : ℝ) * ((GrossLSICut.fourierCoeff g S) ^ 2 * (∏ k ∈ S, r k) ^ (-α)) := by
            congr 1
            refine sum_congr rfl fun S hS => ?_
            rw [← sum_filter]
            have hfilt : univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
            rw [hfilt, Finset.sum_const, nsmul_eq_mul, (mem_powersetCard.mp hS).2]
        _ = (d : ℝ) * rmax ^ (α * ((d : ℝ) - 1)) * RHS := by rw [← mul_sum]; ring
    -- Multiply R^{d-1} * R and cancel rmax^{± α*(d-1)}
    have hRd : R ^ d = R ^ (d - 1) * R := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      rw [pow_succ]
    have hpow1 : R ^ (d - 1) ≤ (rmax ^ (1 - α) * ∑ i : Fin n, r i) ^ (d - 1) :=
      pow_le_pow_left₀ hR_nonneg hR_bound1 (d - 1)
    have hmul_R : R ^ d ≤
        (rmax ^ (1 - α) * ∑ i : Fin n, r i) ^ (d - 1) * ((d : ℝ) * rmax ^ (α * ((d : ℝ) - 1)) * RHS) := by
      rw [hRd]
      exact mul_le_mul hpow1 hR_bound2 hR_nonneg (pow_nonneg (mul_nonneg (Real.rpow_nonneg hrmax_nonneg _)
        (sum_nonneg fun i _ => hr_nonneg i)) _)
    have hrmax_cancel : (rmax ^ (1 - α)) ^ (d - 1) * rmax ^ (α * ((d : ℝ) - 1)) = rmax ^ (d - 1) := by
      rw [← Real.rpow_natCast (rmax ^ (1 - α)) (d - 1), ← Real.rpow_mul hrmax_nonneg,
        ← Real.rpow_add hrmax_pos, ← Real.rpow_natCast rmax (d - 1)]
      congr 1
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hcast]; ring
    have hfac_eq : (d : ℝ) / (d.factorial : ℝ) = 1 / ((d - 1).factorial : ℝ) := by
      have hfac : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : d ≠ 0)).symm
      have hfpos : (0 : ℝ) < ((d - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [hfac]; field_simp [hd_pos.ne', hfpos.ne']
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    calc ∑ S ∈ ((univ : Finset (Fin n)).powersetCard d).filter
            (fun S => ¬(∏ i ∈ S, r i ≤ |GrossLSICut.fourierCoeff g S|)),
          |GrossLSICut.fourierCoeff g S| ^ (2 - α)
        ≤ R ^ d / (d.factorial : ℝ) := le_trans hstep1 hstep2
      _ ≤ ((rmax ^ (1 - α) * ∑ i : Fin n, r i) ^ (d - 1) *
            ((d : ℝ) * rmax ^ (α * ((d : ℝ) - 1)) * RHS)) / (d.factorial : ℝ) :=
          div_le_div_of_nonneg_right hmul_R hfac_pos.le
      _ = ((rmax ^ (1 - α)) ^ (d - 1) * rmax ^ (α * ((d : ℝ) - 1))) *
            (∑ i : Fin n, r i) ^ (d - 1) * ((d : ℝ) / (d.factorial : ℝ)) * RHS := by
          rw [mul_pow]; ring
      _ = rmax ^ (d - 1) * (∑ i : Fin n, r i) ^ (d - 1) * (1 / ((d - 1).factorial : ℝ)) * RHS := by
          rw [hrmax_cancel, hfac_eq]
      _ = ((rmax * ∑ i : Fin n, r i) ^ (d - 1) / ((d - 1).factorial : ℝ)) * RHS := by
          rw [mul_pow]; ring
  rw [hsplit]
  calc (∑ S ∈ ((univ : Finset (Fin n)).powersetCard d).filter
          (fun S => ∏ i ∈ S, r i ≤ |GrossLSICut.fourierCoeff g S|),
        |GrossLSICut.fourierCoeff g S| ^ (2 - α)) +
      (∑ S ∈ ((univ : Finset (Fin n)).powersetCard d).filter
          (fun S => ¬(∏ i ∈ S, r i ≤ |GrossLSICut.fourierCoeff g S|)),
        |GrossLSICut.fourierCoeff g S| ^ (2 - α))
      ≤ RHS + ((rmax * ∑ i : Fin n, r i) ^ (d - 1) / ((d - 1).factorial : ℝ)) * RHS :=
        add_le_add hcase1 hcase2
    _ = (1 + ((rmax * ∑ i : Fin n, r i) ^ (d - 1)) / ((d - 1).factorial : ℝ)) * RHS := by ring

/-- Exact Fourier expansion of `partialDeriv i g` for any homogeneous degree-`d` `g`. -/
lemma partialDeriv_eq_sum_homog {n d : ℕ} {g : Cube n → ℝ} (hg : IsHomog d g) (i : Fin n) (z : Cube n) :
    partialDeriv i g z =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard d,
        if i ∈ S then GrossLSICut.fourierCoeff g S * walsh (S.erase i) z else 0 := by
  have hg_repr : ∀ x : Cube n, g x =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, GrossLSICut.fourierCoeff g S * walsh S x := by
    intro x
    rw [← walsh_inversion g x]
    symm
    refine sum_subset (subset_univ _) fun S _ hS => ?_
    have hne : S.card ≠ d := fun heq => hS (mem_powersetCard.mpr ⟨subset_univ S, heq⟩)
    rw [hg S hne, zero_mul]
  unfold partialDeriv GrossLSICut.deriv
  rw [hg_repr z, hg_repr (flipCoord z i), ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · rw [if_pos hi, walsh_flipCoord_mem hi z]
    have hwalsh : walsh S z = bitSign (z i) * walsh (S.erase i) z := by
      unfold walsh; exact (Finset.mul_prod_erase S (fun j => bitSign (z j)) hi).symm
    have hbit2 : bitSign (z i) * bitSign (z i) = 1 := by cases z i <;> simp [bitSign]
    rw [hwalsh]
    calc bitSign (z i) *
          ((GrossLSICut.fourierCoeff g S * (bitSign (z i) * walsh (S.erase i) z) -
            GrossLSICut.fourierCoeff g S * -(bitSign (z i) * walsh (S.erase i) z)) / 2)
        = (bitSign (z i) * bitSign (z i)) * (GrossLSICut.fourierCoeff g S * walsh (S.erase i) z) := by ring
      _ = GrossLSICut.fourierCoeff g S * walsh (S.erase i) z := by rw [hbit2, one_mul]
  · rw [if_neg hi]
    have hwalsh_eq : walsh S (flipCoord z i) = walsh S z := by
      unfold walsh
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun heq => hi (heq ▸ hj)
      simp [flipCoord, hne]
    rw [hwalsh_eq]; ring

/-- Expectation of `bitSign (w i)` over uniform `w : Cube n` is `0`. -/
lemma expect_bitSign_zero {n : ℕ} (i : Fin n) :
    GrossLSICut.expect (fun w : Cube n => bitSign (w i)) = 0 := by
  have hneg : GrossLSICut.expect (fun w : Cube n => bitSign (w i)) =
      -GrossLSICut.expect (fun w : Cube n => bitSign (w i)) := by
    conv_lhs => rw [← expect_flipCoord i]
    rw [← expect_neg]
    refine GrossLSICut.expect_congr fun w => ?_
    simp only [flipCoord]; cases w i <;> simp [bitSign]
  linarith

/-- Expectation of `bitSign (w i) * bitSign (w j)` (`i ≠ j`) over uniform `w : Cube n` is `0`. -/
lemma expect_bitSign_mul_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    GrossLSICut.expect (fun w : Cube n => bitSign (w i) * bitSign (w j)) = 0 := by
  have hneg : GrossLSICut.expect (fun w : Cube n => bitSign (w i) * bitSign (w j)) =
      -GrossLSICut.expect (fun w : Cube n => bitSign (w i) * bitSign (w j)) := by
    conv_lhs => rw [← expect_flipCoord i]
    rw [← expect_neg]
    refine GrossLSICut.expect_congr fun w => ?_
    have hne : j ≠ i := hij.symm
    simp only [flipCoord, Function.update_of_ne hne, Function.update_self]
    cases w i <;> cases w j <;> simp [bitSign]
  linarith

lemma expect_finset_sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → Cube n → ℝ) :
    GrossLSICut.expect (fun x : Cube n => ∑ i ∈ s, f i x) =
      ∑ i ∈ s, GrossLSICut.expect (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GrossLSICut.expect_const]
  | @insert a t ha ih =>
      have hpt : ∀ x : Cube n, ∑ i ∈ insert a t, f i x = f a x + ∑ i ∈ t, f i x :=
        fun x => Finset.sum_insert ha
      rw [GrossLSICut.expect_congr hpt, expect_add, ih, Finset.sum_insert ha]

/-- **Discrete Polarization Derivative $L^1$ Bound (`deg2_polarization_deriv_l1`)**:
    For every homogeneous degree-2 `g : Cube n → ℝ` with `‖g‖_∞ ≤ 1`:
    `∑ i, 𝔼[|D_i g|] ≤ 4` (in fact `∑ i, |D_i g(z)| ≤ 4` pointwise for every `z : Cube n`!). -/
theorem deg2_polarization_deriv_l1 {n : ℕ} {g : Cube n → ℝ} (hg : IsHomog 2 g)
    (hinf : ∀ x : Cube n, |g x| ≤ 1) :
    derivEnergy 1 g ≤ 4 := by
  have hg_repr : ∀ x : Cube n, g x =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, GrossLSICut.fourierCoeff g S * walsh S x := by
    intro x
    rw [← walsh_inversion g x]
    symm
    refine sum_subset (subset_univ _) fun S _ hS => ?_
    have hne : S.card ≠ 2 := fun heq => hS (mem_powersetCard.mpr ⟨subset_univ S, heq⟩)
    rw [hg S hne, zero_mul]
  -- Pointwise polarization bound: for every z, ∑ i, |D_i g(z)| ≤ 4
  have hpt : ∀ z : Cube n, ∑ i : Fin n, |GrossLSICut.deriv i g z| ≤ 4 := by
    intro z
    let y : Cube n := fun i => decide (partialDeriv i g z < 0)
    let uPlus : Cube n → Cube n := fun w i => if y i = z i then y i else w i
    let uMinus : Cube n → Cube n := fun w i => if y i ≠ z i then y i else w i
    -- For every pair S = {a, b} (a ≠ b), 2 * 𝔼_w[walsh S (uPlus w) - walsh S (uMinus w)]
    --   = bitSign (y a) * bitSign (z b) + bitSign (y b) * bitSign (z a)
    have hpair : ∀ S ∈ (univ : Finset (Fin n)).powersetCard 2,
        2 * GrossLSICut.expect (fun w : Cube n => walsh S (uPlus w) - walsh S (uMinus w)) =
          ∑ i ∈ S, bitSign (y i) * walsh (S.erase i) z := by
      intro S hS
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp hS).2
      have hwalsh_pair : ∀ x : Cube n, walsh {a, b} x = bitSign (x a) * bitSign (x b) := by
        intro x; unfold walsh; rw [Finset.prod_pair hab]
      have hsum_pair : ∑ i ∈ ({a, b} : Finset (Fin n)), bitSign (y i) * walsh (({a, b} : Finset (Fin n)).erase i) z =
          bitSign (y a) * bitSign (z b) + bitSign (y b) * bitSign (z a) := by
        rw [Finset.sum_pair hab]
        have he1 : ({a, b} : Finset (Fin n)).erase a = {b} := by
          ext k; simp only [mem_erase, mem_insert, mem_singleton]
          exact ⟨fun ⟨hka, h⟩ => h.resolve_left hka, fun hkb => ⟨hkb ▸ hab.symm, Or.inr hkb⟩⟩
        have he2 : ({a, b} : Finset (Fin n)).erase b = {a} := by
          ext k; simp only [mem_erase, mem_insert, mem_singleton]
          exact ⟨fun ⟨hkb, h⟩ => h.resolve_right hkb, fun hka => ⟨hka ▸ hab, Or.inl hka⟩⟩
        rw [he1, he2]; simp [walsh]
      rw [hsum_pair]
      have hexp_eq : GrossLSICut.expect (fun w : Cube n => walsh {a, b} (uPlus w) - walsh {a, b} (uMinus w)) =
          GrossLSICut.expect (fun w : Cube n => bitSign (uPlus w a) * bitSign (uPlus w b)) -
          GrossLSICut.expect (fun w : Cube n => bitSign (uMinus w a) * bitSign (uMinus w b)) := by
        rw [← expect_sub]
        exact GrossLSICut.expect_congr fun w => by rw [hwalsh_pair, hwalsh_pair]
      rw [hexp_eq]
      have hbit_neq : ∀ {p q : Bool}, p ≠ q → bitSign q = -bitSign p := by
        intro p q hpq; cases p <;> cases q <;> simp_all [bitSign]
      by_cases ha : y a = z a <;> by_cases hb : y b = z b
      · -- Both agree
        have h1 : GrossLSICut.expect (fun w : Cube n => bitSign (uPlus w a) * bitSign (uPlus w b)) =
            bitSign (y a) * bitSign (y b) := by
          simp only [uPlus, ha, hb, ↓reduceIte, GrossLSICut.expect_const]
        have h2 : GrossLSICut.expect (fun w : Cube n => bitSign (uMinus w a) * bitSign (uMinus w b)) = 0 := by
          simp only [uMinus, ha, hb, ne_eq, not_true_eq_false, ↓reduceIte]
          exact expect_bitSign_mul_zero hab
        rw [h1, h2, ← ha, ← hb]; ring
      · -- a agrees, b disagrees
        have h1 : GrossLSICut.expect (fun w : Cube n => bitSign (uPlus w a) * bitSign (uPlus w b)) = 0 := by
          simp only [uPlus, ha, hb, ↓reduceIte, expect_const_mul, expect_bitSign_zero b, mul_zero]
        have h2 : GrossLSICut.expect (fun w : Cube n => bitSign (uMinus w a) * bitSign (uMinus w b)) = 0 := by
          simp only [uMinus, ha, hb, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
          rw [GrossLSICut.expect_congr (fun w => mul_comm (bitSign (w a)) (bitSign (y b))),
            expect_const_mul, expect_bitSign_zero a, mul_zero]
        rw [h1, h2, ← ha, hbit_neq hb]; ring
      · -- a disagrees, b agrees
        have h1 : GrossLSICut.expect (fun w : Cube n => bitSign (uPlus w a) * bitSign (uPlus w b)) = 0 := by
          simp only [uPlus, ha, hb, ↓reduceIte]
          rw [GrossLSICut.expect_congr (fun w => mul_comm (bitSign (w a)) (bitSign (z b))),
            expect_const_mul, expect_bitSign_zero a, mul_zero]
        have h2 : GrossLSICut.expect (fun w : Cube n => bitSign (uMinus w a) * bitSign (uMinus w b)) = 0 := by
          simp only [uMinus, ha, hb, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            expect_const_mul, expect_bitSign_zero b, mul_zero]
        rw [h1, h2, ← hb, hbit_neq ha]; ring
      · -- Both disagree
        have h1 : GrossLSICut.expect (fun w : Cube n => bitSign (uPlus w a) * bitSign (uPlus w b)) = 0 := by
          simp only [uPlus, ha, hb, ↓reduceIte]
          exact expect_bitSign_mul_zero hab
        have h2 : GrossLSICut.expect (fun w : Cube n => bitSign (uMinus w a) * bitSign (uMinus w b)) =
            bitSign (y a) * bitSign (y b) := by
          simp only [uMinus, ha, hb, ne_eq, not_false_eq_true, ↓reduceIte, GrossLSICut.expect_const]
        rw [h1, h2, hbit_neq ha, hbit_neq hb]; ring
    -- Sum polarization identity over all S ∈ powersetCard 2 univ
    have hpol : ∑ i : Fin n, bitSign (y i) * partialDeriv i g z =
        2 * GrossLSICut.expect (fun w : Cube n => g (uPlus w) - g (uMinus w)) := by
      have hLHS : ∑ i : Fin n, bitSign (y i) * partialDeriv i g z =
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
            GrossLSICut.fourierCoeff g S * ∑ i ∈ S, bitSign (y i) * walsh (S.erase i) z := by
        calc ∑ i : Fin n, bitSign (y i) * partialDeriv i g z
            = ∑ i : Fin n, ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
                if i ∈ S then GrossLSICut.fourierCoeff g S * (bitSign (y i) * walsh (S.erase i) z) else 0 := by
              refine sum_congr rfl fun i _ => ?_
              rw [partialDeriv_eq_sum_homog hg i z, Finset.mul_sum]
              refine sum_congr rfl fun S _ => by split_ifs <;> ring
          _ = ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
                ∑ i : Fin n, if i ∈ S then GrossLSICut.fourierCoeff g S * (bitSign (y i) * walsh (S.erase i) z) else 0 :=
              sum_comm
          _ = ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
                GrossLSICut.fourierCoeff g S * ∑ i ∈ S, bitSign (y i) * walsh (S.erase i) z := by
              refine sum_congr rfl fun S _ => ?_
              rw [← sum_filter]
              have hfilt : univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
              rw [hfilt, Finset.mul_sum]
      have hRHS : 2 * GrossLSICut.expect (fun w : Cube n => g (uPlus w) - g (uMinus w)) =
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
            GrossLSICut.fourierCoeff g S *
              (2 * GrossLSICut.expect (fun w : Cube n => walsh S (uPlus w) - walsh S (uMinus w))) := by
        have hdiff : ∀ w : Cube n, g (uPlus w) - g (uMinus w) =
            ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
              GrossLSICut.fourierCoeff g S * (walsh S (uPlus w) - walsh S (uMinus w)) := by
          intro w
          rw [hg_repr (uPlus w), hg_repr (uMinus w), ← Finset.sum_sub_distrib]
          refine sum_congr rfl fun S _ => by ring
        rw [GrossLSICut.expect_congr hdiff, expect_finset_sum, Finset.mul_sum]
        refine sum_congr rfl fun S _ => ?_
        rw [expect_const_mul]; ring
      rw [hLHS, hRHS]
      exact sum_congr rfl fun S hS => by rw [hpair S hS]
    -- Choose y_i = sign(∂_i g(z)): bitSign (y i) * partialDeriv i g z = |deriv i g z|
    have hsign : ∀ i : Fin n, bitSign (y i) * partialDeriv i g z = |GrossLSICut.deriv i g z| := by
      intro i
      rw [← abs_partialDeriv i g z]
      dsimp [y]
      by_cases hneg : partialDeriv i g z < 0
      · simp [hneg, bitSign, abs_of_neg hneg]
      · simp [hneg, bitSign, abs_of_nonneg (not_lt.mp hneg)]
    rw [← sum_congr rfl (fun i _ => hsign i), hpol]
    have hbound : GrossLSICut.expect (fun w : Cube n => g (uPlus w) - g (uMinus w)) ≤ 2 := by
      calc GrossLSICut.expect (fun w : Cube n => g (uPlus w) - g (uMinus w))
          ≤ GrossLSICut.expect (fun _ : Cube n => (2 : ℝ)) := by
            refine expect_mono fun w => ?_
            have h1 := (abs_le.mp (hinf (uPlus w))).2
            have h2 := (abs_le.mp (hinf (uMinus w))).1
            linarith
        _ = 2 := GrossLSICut.expect_const 2
    linarith
  -- Average pointwise bound over z : Cube n
  unfold derivEnergy lpPow
  have h1 : ∑ i : Fin n, GrossLSICut.expect (fun z : Cube n => |GrossLSICut.deriv i g z| ^ (1 : ℝ)) =
      GrossLSICut.expect (fun z : Cube n => ∑ i : Fin n, |GrossLSICut.deriv i g z|) := by
    rw [expect_finset_sum]
    refine sum_congr rfl fun i _ => GrossLSICut.expect_congr fun z => Real.rpow_one _
  rw [h1]
  calc GrossLSICut.expect (fun z : Cube n => ∑ i : Fin n, |GrossLSICut.deriv i g z|)
      ≤ GrossLSICut.expect (fun _ : Cube n => (4 : ℝ)) := expect_mono hpt
    _ = 4 := GrossLSICut.expect_const 4

/-- Spikiness-aware effective marginal `μ̃_i(g, ε) := (‖D_i g‖₂^2 / 𝔼[|D_i g|^{2 - 2ε}])^{1 / (2ε)}`. -/
noncomputable def spikinessMarginal {n : ℕ} (g : Cube n → ℝ) (ε : ℝ) (i : Fin n) : ℝ :=
  ((l2Norm (GrossLSICut.deriv i g)) ^ 2 / lpPow (2 - 2 * ε) (GrossLSICut.deriv i g)) ^ (1 / (2 * ε))

/-- **Degree-2 Spikiness AM-GM (`deg2_spikiness_amgm`):**
    Unconditional resolution of `Conjecture R8-1` at degree `d = 2`, singularity-free all the way
    to `p = 1` (`ε = 1/2`), with 0 external hypotheses:
    For EVERY homogeneous degree-2 `g : Cube n → ℝ` with `‖g‖_∞ ≤ 1` and EVERY `ε ∈ (0, 1/2]`:
    1. `∑_{|S|=2} |ĝ S|^{2 - ε} ≤ (1 + 4 * √3 * r_max) * ∑_{|S|=2} (ĝ S)^2 * (∏_{i ∈ S} r_i)^{-ε}`,
    2. `≤ (1 + 4 * √3) * 3^ε * ∑_{|S|=2} (ĝ S)^2 * (∏_{i ∈ S} μ̃_i)^{-ε}`, and
    3. `≤ (1 + 4 * √3) * 3^ε * (1 / 2) * derivEnergy (2 - 2 * ε) g`. -/
theorem deg2_spikiness_amgm {n : ℕ} {g : Cube n → ℝ} (hg : IsHomog 2 g)
    (hinf : ∀ x : Cube n, |g x| ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, |GrossLSICut.fourierCoeff g S| ^ (2 - ε) ≤
      (1 + 4 * Real.sqrt 3 * maxDerivL2 g) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
          (GrossLSICut.fourierCoeff g S) ^ 2 *
            (∏ i ∈ S, l2Norm (GrossLSICut.deriv i g)) ^ (-ε)) ∧
    ((1 + 4 * Real.sqrt 3 * maxDerivL2 g) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
          (GrossLSICut.fourierCoeff g S) ^ 2 *
            (∏ i ∈ S, l2Norm (GrossLSICut.deriv i g)) ^ (-ε) ≤
      (1 + 4 * Real.sqrt 3) * (3 : ℝ) ^ ε *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
          (GrossLSICut.fourierCoeff g S) ^ 2 *
            (∏ i ∈ S, spikinessMarginal g ε i) ^ (-ε)) ∧
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
          (GrossLSICut.fourierCoeff g S) ^ 2 *
            (∏ i ∈ S, spikinessMarginal g ε i) ^ (-ε) ≤
      (1 / 2) * derivEnergy (2 - 2 * ε) g) := by
  set r : Fin n → ℝ := fun i => l2Norm (GrossLSICut.deriv i g)
  set μ : Fin n → ℝ := spikinessMarginal g ε
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i => l2Norm_nonneg _
  have hrmax_nonneg : 0 ≤ maxDerivL2 g := maxDerivL2_nonneg g
  have hrmax_le1 : maxDerivL2 g ≤ 1 := maxDerivL2_le_one_of_abs_le_one hinf
  -- Step 1: ∑ r_i ≤ 4 * √3 via polarization + degree-1 4th-moment Khintchine at ε = 1/2
  have hsum_r : ∑ i : Fin n, r i ≤ 4 * Real.sqrt 3 := by
    have hkh1 : ∀ i : Fin n, r i ≤ Real.sqrt 3 * lpPow 1 (GrossLSICut.deriv i g) := by
      intro i
      have h := (deg1_khintchine_fourth_moment (isHomog_partialDeriv (by norm_num) hg i)).2
        (ε := 1 / 2) (by norm_num) le_rfl
      rw [l2Norm_partialDeriv, lpPow_partialDeriv] at h
      have h1 : (2 : ℝ) - 2 * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1, Real.rpow_one, ← Real.sqrt_eq_rpow] at h
      exact h
    calc ∑ i : Fin n, r i
        ≤ ∑ i : Fin n, Real.sqrt 3 * lpPow 1 (GrossLSICut.deriv i g) := sum_le_sum fun i _ => hkh1 i
      _ = Real.sqrt 3 * derivEnergy 1 g := by rw [← mul_sum]; rfl
      _ ≤ Real.sqrt 3 * 4 := mul_le_mul_of_nonneg_left (deg2_polarization_deriv_l1 hg hinf) (Real.sqrt_nonneg 3)
      _ = 4 * Real.sqrt 3 := by ring
  -- Part 1: instantiate primal_amgm_general_d at d = 2
  have hpart1 :
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, |GrossLSICut.fourierCoeff g S| ^ (2 - ε) ≤
      (1 + 4 * Real.sqrt 3 * maxDerivL2 g) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
          (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, r i) ^ (-ε) := by
    have hgen := primal_amgm_general_d (d := 2) le_rfl hg hε0 hε1
    have h2ε : 2 * ε / ((2 : ℕ) : ℝ) = ε := by norm_num
    simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, pow_one, div_one, h2ε] at hgen
    have hcoeff : 1 + maxDerivL2 g * ∑ i : Fin n, r i ≤ 1 + 4 * Real.sqrt 3 * maxDerivL2 g := by
      have hm := mul_le_mul_of_nonneg_left hsum_r hrmax_nonneg
      linarith
    have hRHS_nn : 0 ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
        (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, r i) ^ (-ε) :=
      sum_nonneg fun S _ => mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hr_nonneg i) _)
    exact le_trans hgen (mul_le_mul_of_nonneg_right hcoeff hRHS_nn)
  -- Helper: for any i with r i > 0, 0 < lpPow (2 - 2ε) (deriv i g) and 0 < μ i ≤ √3 * r i
  have hlp_pos : ∀ i : Fin n, 0 < r i → 0 < lpPow (2 - 2 * ε) (GrossLSICut.deriv i g) := by
    intro i hri
    have hkh := (deg1_khintchine_fourth_moment (isHomog_partialDeriv (by norm_num) hg i)).2 hε0 hε1
    rw [l2Norm_partialDeriv, lpPow_partialDeriv] at hkh
    have hlhs : 0 < (r i) ^ (2 - 2 * ε) := Real.rpow_pos_of_pos hri _
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) _
    nlinarith
  have hμ_pos_le : ∀ i : Fin n, 0 < r i → 0 < μ i ∧ μ i ≤ Real.sqrt 3 * r i := by
    intro i hri
    have hlp := hlp_pos i hri
    have hkh := (deg1_khintchine_fourth_moment (isHomog_partialDeriv (by norm_num) hg i)).2 hε0 hε1
    rw [l2Norm_partialDeriv, lpPow_partialDeriv] at hkh
    have h2ε_pos : 0 < 2 * ε := by linarith
    have hμ_pos : 0 < μ i := Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hri) hlp) _
    have hdiv_le : (r i) ^ 2 / lpPow (2 - 2 * ε) (GrossLSICut.deriv i g) ≤ (3 : ℝ) ^ ε * (r i) ^ (2 * ε) := by
      rw [div_le_iff₀ hlp]
      have hsplit_r : (r i) ^ 2 = (r i) ^ (2 - 2 * ε) * (r i) ^ (2 * ε) := by
        rw [← Real.rpow_add hri, ← Real.rpow_two (r i)]; congr 1; ring
      rw [hsplit_r]
      have hm := mul_le_mul_of_nonneg_right hkh (Real.rpow_nonneg hri.le (2 * ε))
      calc (r i) ^ (2 - 2 * ε) * (r i) ^ (2 * ε)
          ≤ (3 : ℝ) ^ ε * lpPow (2 - 2 * ε) (GrossLSICut.deriv i g) * (r i) ^ (2 * ε) := hm
        _ = (3 : ℝ) ^ ε * (r i) ^ (2 * ε) * lpPow (2 - 2 * ε) (GrossLSICut.deriv i g) := by ring
    have hpow_le := Real.rpow_le_rpow (div_nonneg (sq_nonneg _) hlp.le) hdiv_le (by positivity : (0 : ℝ) ≤ 1 / (2 * ε))
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hri.le _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_mul hri.le] at hpow_le
    have he1 : ε * (1 / (2 * ε)) = 1 / 2 := by field_simp [hε0.ne']
    have he2 : 2 * ε * (1 / (2 * ε)) = 1 := by field_simp [hε0.ne']
    rw [he1, he2, ← Real.sqrt_eq_rpow, Real.rpow_one] at hpow_le
    exact ⟨hμ_pos, hpow_le⟩
  have hri_pos_of_fc : ∀ S ∈ (univ : Finset (Fin n)).powersetCard 2,
      GrossLSICut.fourierCoeff g S ≠ 0 → ∀ i ∈ S, 0 < r i := by
    intro S hS hfc i hi
    have hsq_pos : 0 < (r i) ^ 2 := by
      rw [l2Norm_deriv_sq_eq_sum_homog hg i]
      calc (0 : ℝ) < (GrossLSICut.fourierCoeff g S) ^ 2 := sq_pos_of_ne_zero hfc
        _ = if i ∈ S then (GrossLSICut.fourierCoeff g S) ^ 2 else 0 := by rw [if_pos hi]
        _ ≤ ∑ T ∈ (univ : Finset (Fin n)).powersetCard 2,
              if i ∈ T then (GrossLSICut.fourierCoeff g T) ^ 2 else 0 :=
            single_le_sum (f := fun T => if i ∈ T then (GrossLSICut.fourierCoeff g T) ^ 2 else 0)
              (fun _ _ => by split_ifs <;> positivity) hS
    exact Real.sqrt_pos.mpr (by rw [← l2Norm_sq]; exact hsq_pos)
  -- Part 2: r_i^{-ε} ≤ 3^{ε/2} * μ_i^{-ε}, so (r_i r_j)^{-ε} ≤ 3^ε * (μ_i μ_j)^{-ε}
  have hpart2 :
      (1 + 4 * Real.sqrt 3 * maxDerivL2 g) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
          (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, r i) ^ (-ε) ≤
      (1 + 4 * Real.sqrt 3) * (3 : ℝ) ^ ε *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
          (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, μ i) ^ (-ε) := by
    have hsum_le :
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
          (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, r i) ^ (-ε) ≤
        (3 : ℝ) ^ ε *
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
            (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, μ i) ^ (-ε) := by
      rw [mul_sum]
      refine sum_le_sum fun S hS => ?_
      by_cases hfc : GrossLSICut.fourierCoeff g S = 0
      · simp [hfc]
      · have hri_pos := hri_pos_of_fc S hS hfc
        have hμ_pos : ∀ i ∈ S, 0 < μ i := fun i hi => (hμ_pos_le i (hri_pos i hi)).1
        have hprod_μ_pos : 0 < ∏ i ∈ S, μ i := Finset.prod_pos hμ_pos
        have hprod_le : ∏ i ∈ S, μ i ≤ 3 * ∏ i ∈ S, r i := by
          calc ∏ i ∈ S, μ i
              ≤ ∏ i ∈ S, (Real.sqrt 3 * r i) :=
                Finset.prod_le_prod (fun i hi => (hμ_pos i hi).le)
                  (fun i hi => (hμ_pos_le i (hri_pos i hi)).2)
            _ = (∏ _i ∈ S, Real.sqrt 3) * ∏ i ∈ S, r i := Finset.prod_mul_distrib
            _ = (Real.sqrt 3) ^ 2 * ∏ i ∈ S, r i := by
                rw [Finset.prod_const, (mem_powersetCard.mp hS).2]
            _ = 3 * ∏ i ∈ S, r i := by rw [Real.sq_sqrt (by norm_num)]
        have hneg_pow : (3 * ∏ i ∈ S, r i) ^ (-ε) ≤ (∏ i ∈ S, μ i) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos hprod_μ_pos hprod_le (by linarith)
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Finset.prod_nonneg fun i hi => (hri_pos i hi).le)] at hneg_pow
        have hr_le : (∏ i ∈ S, r i) ^ (-ε) ≤ (3 : ℝ) ^ ε * (∏ i ∈ S, μ i) ^ (-ε) := by
          have hm := mul_le_mul_of_nonneg_left hneg_pow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ε)
          have hcancel : (3 : ℝ) ^ ε * (3 : ℝ) ^ (-ε) = 1 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero]
          calc (∏ i ∈ S, r i) ^ (-ε)
              = ((3 : ℝ) ^ ε * (3 : ℝ) ^ (-ε)) * (∏ i ∈ S, r i) ^ (-ε) := by rw [hcancel, one_mul]
            _ = (3 : ℝ) ^ ε * ((3 : ℝ) ^ (-ε) * (∏ i ∈ S, r i) ^ (-ε)) := by ring
            _ ≤ (3 : ℝ) ^ ε * (∏ i ∈ S, μ i) ^ (-ε) := hm
        have hm2 := mul_le_mul_of_nonneg_left hr_le (sq_nonneg (GrossLSICut.fourierCoeff g S))
        calc (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, r i) ^ (-ε)
            ≤ (GrossLSICut.fourierCoeff g S) ^ 2 * ((3 : ℝ) ^ ε * (∏ i ∈ S, μ i) ^ (-ε)) := hm2
          _ = (3 : ℝ) ^ ε * ((GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, μ i) ^ (-ε)) := by ring
    have hcoeff1 : 1 + 4 * Real.sqrt 3 * maxDerivL2 g ≤ 1 + 4 * Real.sqrt 3 := by
      have hm := mul_le_mul_of_nonneg_left hrmax_le1 (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt 3)
      linarith
    have hRHS_nn : 0 ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
        (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, r i) ^ (-ε) :=
      sum_nonneg fun S _ => mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hr_nonneg i) _)
    calc (1 + 4 * Real.sqrt 3 * maxDerivL2 g) *
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
            (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, r i) ^ (-ε)
        ≤ (1 + 4 * Real.sqrt 3) *
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
            (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, r i) ^ (-ε) :=
          mul_le_mul_of_nonneg_right hcoeff1 hRHS_nn
      _ ≤ (1 + 4 * Real.sqrt 3) * ((3 : ℝ) ^ ε *
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
            (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, μ i) ^ (-ε)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 + 4 * Real.sqrt 3) * (3 : ℝ) ^ ε *
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
            (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, μ i) ^ (-ε) := by ring
  -- Part 3: AM-GM over S ∈ powersetCard 2 univ yields ≤ (1/2) * derivEnergy (2 - 2ε) g
  have hpart3 :
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
        (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, μ i) ^ (-ε) ≤
      (1 / 2) * derivEnergy (2 - 2 * ε) g := by
    have hpt_amgm : ∀ S ∈ (univ : Finset (Fin n)).powersetCard 2,
        (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, μ i) ^ (-ε) ≤
        (GrossLSICut.fourierCoeff g S) ^ 2 * ((1 / 2) * ∑ i ∈ S, (μ i) ^ (-(2 * ε))) := by
      intro S hS
      by_cases hfc : GrossLSICut.fourierCoeff g S = 0
      · simp [hfc]
      · have hμ_pos : ∀ i ∈ S, 0 < μ i := fun i hi => (hμ_pos_le i (hri_pos_of_fc S hS hfc i hi)).1
        have hSne : S.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hS).2]; norm_num)
        have ham := finset_amgm_rpow hSne (x := fun i => (μ i) ^ (-(2 * ε)))
          (fun i hi => Real.rpow_pos_of_pos (hμ_pos i hi) _)
        have hcard : (S.card : ℝ) = 2 := by exact_mod_cast (mem_powersetCard.mp hS).2
        rw [hcard] at ham
        have hprod_eq : (∏ i ∈ S, (μ i) ^ (-(2 * ε))) ^ (1 / (2 : ℝ)) = (∏ i ∈ S, μ i) ^ (-ε) := by
          rw [Real.finsetProd_rpow S μ (fun i hi => (hμ_pos i hi).le) (-(2 * ε)),
            ← Real.rpow_mul (Finset.prod_nonneg fun i hi => (hμ_pos i hi).le)]
          congr 1; ring
        rw [hprod_eq] at ham
        exact mul_le_mul_of_nonneg_left ham (sq_nonneg _)
    calc ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
            (GrossLSICut.fourierCoeff g S) ^ 2 * (∏ i ∈ S, μ i) ^ (-ε)
        ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
            (GrossLSICut.fourierCoeff g S) ^ 2 * ((1 / 2) * ∑ i ∈ S, (μ i) ^ (-(2 * ε))) :=
          sum_le_sum hpt_amgm
      _ = (1 / 2) * ∑ i : Fin n, (μ i) ^ (-(2 * ε)) * (r i) ^ 2 := by
          have h1 : ∀ S ∈ (univ : Finset (Fin n)).powersetCard 2,
              (GrossLSICut.fourierCoeff g S) ^ 2 * ((1 / 2) * ∑ i ∈ S, (μ i) ^ (-(2 * ε))) =
              (1 / 2) * ∑ i : Fin n,
                (μ i) ^ (-(2 * ε)) * (if i ∈ S then (GrossLSICut.fourierCoeff g S) ^ 2 else 0) := by
            intro S _
            rw [← mul_assoc, mul_comm ((GrossLSICut.fourierCoeff g S) ^ 2), mul_assoc]
            congr 1
            have hfilt : univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
            have hsum_eq : ∑ i ∈ S, (μ i) ^ (-(2 * ε)) =
                ∑ i : Fin n, if i ∈ S then (μ i) ^ (-(2 * ε)) else 0 := by
              rw [← sum_filter, hfilt]
            rw [hsum_eq, mul_sum]
            refine sum_congr rfl fun i _ => by split_ifs <;> ring
          rw [sum_congr rfl h1, ← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_sum, l2Norm_deriv_sq_eq_sum_homog hg i]
      _ ≤ (1 / 2) * derivEnergy (2 - 2 * ε) g := by
          unfold derivEnergy
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
          rcases eq_or_lt_of_le (hr_nonneg i) with h0 | hpos
          · rw [← h0]; simp [lpPow_nonneg]
          · have hlp := hlp_pos i hpos
            have hμ_id : (μ i) ^ (-(2 * ε)) * (r i) ^ 2 = lpPow (2 - 2 * ε) (GrossLSICut.deriv i g) := by
              dsimp [μ, r, spikinessMarginal]
              rw [← Real.rpow_mul (div_nonneg (sq_nonneg _) hlp.le)]
              have hexp : 1 / (2 * ε) * -(2 * ε) = -1 := by field_simp [hε0.ne']
              rw [hexp, Real.rpow_neg_one, inv_div]
              have hr_ne : l2Norm (GrossLSICut.deriv i g) ≠ 0 := hpos.ne'
              field_simp [hr_ne]
            exact le_of_eq hμ_id
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Star + Leaf-Clique probability weights on `d`-subsets of `Fin (m + 1)` (unbounded marginal refutation). -/
noncomputable def starLeafWeight (m d : ℕ) (α : ℝ) (S : Finset (Fin (m + 1))) : ℝ :=
  if (0 : Fin (m + 1)) ∈ S then
    (1 - (m : ℝ) ^ (-α)) / (Nat.choose m (d - 1) : ℝ)
  else
    (m : ℝ) ^ (-α) / (Nat.choose m d : ℝ)

/-- Marginal weight `ν_i = ∑_{|S|=d, i ∈ S} w_S` for Star + Leaf-Clique. -/
noncomputable def starLeafMarginal (m d : ℕ) (α : ℝ) (i : Fin (m + 1)) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d,
    if i ∈ S then starLeafWeight m d α S else 0

lemma descFactorial_ge_pow_sub {m d : ℕ} (hdm : d ≤ m) : ∀ k ≤ d, (m - d + 1) ^ k ≤ m.descFactorial k
  | 0, _ => by simp
  | k + 1, hk => by
      rw [pow_succ, Nat.descFactorial_succ, mul_comm (m - k)]
      exact Nat.mul_le_mul (descFactorial_ge_pow_sub hdm k (by omega)) (by omega)

lemma factorial_le_pow_self (d : ℕ) : d.factorial ≤ d ^ d := by
  have h : ∀ k ≤ d, k.factorial ≤ d ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [Nat.factorial_succ, pow_succ, mul_comm (d ^ k)]
        exact Nat.mul_le_mul hk (ih (by omega))
  exact h d le_rfl

/-- Elementary lower bound `(m / (2 d))^d ≤ Nat.choose m d` for all `2 * d ≤ m` (`1 ≤ d`). -/
lemma choose_ge_div_two_mul_pow {m d : ℕ} (hd : 1 ≤ d) (hm : 2 * d ≤ m) :
    ((m : ℝ) / (2 * (d : ℝ))) ^ d ≤ (Nat.choose m d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hdesc_eq : (d.factorial : ℝ) * (Nat.choose m d : ℝ) = (m.descFactorial d : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m d).symm
  have hdesc_ge : ((m - d + 1 : ℕ) : ℝ) ^ d ≤ (m.descFactorial d : ℝ) := by
    exact_mod_cast descFactorial_ge_pow_sub (by omega : d ≤ m) d le_rfl
  have hhalf : (m : ℝ) / 2 ≤ ((m - d + 1 : ℕ) : ℝ) := by
    have hnat : m ≤ 2 * (m - d + 1) := by omega
    have hreal : (m : ℝ) ≤ 2 * ((m - d + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hfac_le : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast factorial_le_pow_self d
  have h1 : ((m : ℝ) / 2) ^ d ≤ (d.factorial : ℝ) * (Nat.choose m d : ℝ) := by
    rw [hdesc_eq]
    exact le_trans (pow_le_pow_left₀ (by positivity) hhalf d) hdesc_ge
  have h2 : ((m : ℝ) / 2) ^ d ≤ (d : ℝ) ^ d * (Nat.choose m d : ℝ) :=
    le_trans h1 (mul_le_mul_of_nonneg_right hfac_le (Nat.cast_nonneg _))
  rw [div_eq_mul_inv, show (2 * (d : ℝ))⁻¹ = 2⁻¹ * (d : ℝ)⁻¹ by ring, ← mul_assoc, mul_pow,
    ← div_eq_mul_inv, inv_pow]
  have hd_pow_pos : (0 : ℝ) < (d : ℝ) ^ d := pow_pos hd_pos d
  calc ((m : ℝ) / 2) ^ d * ((d : ℝ) ^ d)⁻¹
      ≤ ((d : ℝ) ^ d * (Nat.choose m d : ℝ)) * ((d : ℝ) ^ d)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hd_pow_pos.le)
    _ = (Nat.choose m d : ℝ) := by field_simp [hd_pow_pos.ne']

lemma starLeaf_card_star {m d : ℕ} (hd : 1 ≤ d) :
    (((univ : Finset (Fin (m + 1))).powersetCard d).filter (fun S => (0 : Fin (m + 1)) ∈ S)).card =
      Nat.choose m (d - 1) := by
  have hbij : (((univ : Finset (Fin (m + 1))).powersetCard d).filter (fun S => (0 : Fin (m + 1)) ∈ S)) =
      ((univ : Finset (Fin m)).powersetCard (d - 1)).image
        (fun T => insert (0 : Fin (m + 1)) (T.map (Fin.succEmb m))) := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨hcard, h0⟩
      let T : Finset (Fin m) := univ.filter (fun y : Fin m => y.succ ∈ S)
      have hmap : T.map (Fin.succEmb m) = S.erase 0 := by
        ext x
        simp only [T, mem_map, mem_filter, mem_univ, true_and, mem_erase,
          Fin.succEmb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨Fin.succ_ne_zero y, hy⟩
        · rintro ⟨hx0, hxS⟩
          obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr hx0
          exact ⟨y, hxS, rfl⟩
      refine ⟨T, ?_, ?_⟩
      · have hc : T.card = (S.erase 0).card := by rw [← Finset.card_map (Fin.succEmb m), hmap]
        rw [hc, Finset.card_erase_of_mem h0, hcard]
      · rw [hmap, Finset.insert_erase h0]
    · rintro ⟨T, hT, rfl⟩
      have h0not : (0 : Fin (m + 1)) ∉ T.map (Fin.succEmb m) := by
        simp [Fin.succEmb, Fin.succ_ne_zero]
      refine ⟨?_, mem_insert_self _ _⟩
      rw [card_insert_of_notMem h0not, Finset.card_map, hT]; omega
  rw [hbij, Finset.card_image_of_injective]
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro T₁ T₂ hEq
    dsimp only at hEq
    ext y
    have hmem : y.succ ∈ insert (0 : Fin (m + 1)) (T₁.map (Fin.succEmb m)) ↔
        y.succ ∈ insert (0 : Fin (m + 1)) (T₂.map (Fin.succEmb m)) := by rw [hEq]
    simpa [Fin.succEmb, Fin.succ_ne_zero] using hmem

lemma starLeaf_card_clique (m d : ℕ) :
    (((univ : Finset (Fin (m + 1))).powersetCard d).filter (fun S => (0 : Fin (m + 1)) ∉ S)).card =
      Nat.choose m d := by
  have hbij : (((univ : Finset (Fin (m + 1))).powersetCard d).filter (fun S => (0 : Fin (m + 1)) ∉ S)) =
      ((univ : Finset (Fin m)).powersetCard d).image (fun T => T.map (Fin.succEmb m)) := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨hcard, h0⟩
      let T : Finset (Fin m) := univ.filter (fun y : Fin m => y.succ ∈ S)
      have hmap : T.map (Fin.succEmb m) = S := by
        ext x
        simp only [T, mem_map, mem_filter, mem_univ, true_and,
          Fin.succEmb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hxS
          obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr (fun heq => h0 (heq ▸ hxS))
          exact ⟨y, hxS, rfl⟩
      refine ⟨T, ?_, hmap⟩
      rw [← Finset.card_map (Fin.succEmb m), hmap, hcard]
    · rintro ⟨T, hT, rfl⟩
      refine ⟨by rw [Finset.card_map, hT], by simp [Fin.succEmb, Fin.succ_ne_zero]⟩
  rw [hbij, Finset.card_image_of_injective]
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro T₁ T₂ hEq
    dsimp only at hEq
    ext y
    have hmem : y.succ ∈ T₁.map (Fin.succEmb m) ↔ y.succ ∈ T₂.map (Fin.succEmb m) := by rw [hEq]
    simpa [Fin.succEmb] using hmem

lemma starLeaf_marginals {m d : ℕ} (hd : 2 ≤ d) (hm : 2 * d ≤ m) (α : ℝ) :
    (∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d, starLeafWeight m d α S = 1) ∧
    (starLeafMarginal m d α 0 = 1 - (m : ℝ) ^ (-α)) ∧
    (∀ j : Fin m, starLeafMarginal m d α j.succ = ((d : ℝ) - 1 + (m : ℝ) ^ (-α)) / (m : ℝ)) := by
  set δ : ℝ := (m : ℝ) ^ (-α)
  set E_star := ((univ : Finset (Fin (m + 1))).powersetCard d).filter (fun S => (0 : Fin (m + 1)) ∈ S)
  set E_clique := ((univ : Finset (Fin (m + 1))).powersetCard d).filter (fun S => (0 : Fin (m + 1)) ∉ S)
  have hch1_pos : (0 : ℝ) < (Nat.choose m (d - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch2_pos : (0 : ℝ) < (Nat.choose m d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_star : ∑ S ∈ E_star, starLeafWeight m d α S = 1 - δ := by
    have hconst : ∀ S ∈ E_star, starLeafWeight m d α S = (1 - δ) / (Nat.choose m (d - 1) : ℝ) := by
      intro S hS; unfold starLeafWeight; rw [if_pos (mem_filter.mp hS).2]
    rw [sum_congr rfl hconst, Finset.sum_const, starLeaf_card_star (by omega), nsmul_eq_mul]
    field_simp [hch1_pos.ne']
  have hsum_clique : ∑ S ∈ E_clique, starLeafWeight m d α S = δ := by
    have hconst : ∀ S ∈ E_clique, starLeafWeight m d α S = δ / (Nat.choose m d : ℝ) := by
      intro S hS; unfold starLeafWeight; rw [if_neg (mem_filter.mp hS).2]
    rw [sum_congr rfl hconst, Finset.sum_const, starLeaf_card_clique m d, nsmul_eq_mul]
    field_simp [hch2_pos.ne']
  have hsum_w : ∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d, starLeafWeight m d α S = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun S => (0 : Fin (m + 1)) ∈ S)]
    change (∑ S ∈ E_star, starLeafWeight m d α S) + (∑ S ∈ E_clique, starLeafWeight m d α S) = 1
    rw [hsum_star, hsum_clique]; ring
  have hν0 : starLeafMarginal m d α 0 = 1 - δ := by
    unfold starLeafMarginal; rw [← sum_filter]; exact hsum_star
  have hν_symm : ∀ j₁ j₂ : Fin m, starLeafMarginal m d α j₁.succ = starLeafMarginal m d α j₂.succ := by
    intro j₁ j₂
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j₁.succ j₂.succ
    have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j₁).symm (Fin.succ_ne_zero j₂).symm
    have hσ1 : σ j₁.succ = j₂.succ := Equiv.swap_apply_left _ _
    unfold starLeafMarginal
    refine Finset.sum_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_powersetCard] at hS ⊢
      exact ⟨subset_univ _, by rw [Finset.card_map, hS.2]⟩
    · intro S₁ _ S₂ _ hEq
      ext x
      have hm' : σ x ∈ S₁.map σ.toEmbedding ↔ σ x ∈ S₂.map σ.toEmbedding := by rw [hEq]
      simpa using hm'
    · intro T hT
      refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
      · rw [mem_powersetCard] at hT ⊢
        exact ⟨subset_univ _, by rw [Finset.card_map, hT.2]⟩
      · ext x; simp
    · intro S _
      have h0iff : (0 : Fin (m + 1)) ∈ S.map σ.toEmbedding ↔ (0 : Fin (m + 1)) ∈ S := by
        simp only [mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, hx0⟩; exact (σ.injective (hx0.trans hσ0.symm)) ▸ hx
        · intro h0; exact ⟨0, h0, hσ0⟩
      have hjiff : j₂.succ ∈ S.map σ.toEmbedding ↔ j₁.succ ∈ S := by
        simp only [mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, hxj⟩; exact (σ.injective (hxj.trans hσ1.symm)) ▸ hx
        · intro hj; exact ⟨j₁.succ, hj, hσ1⟩
      have hw : starLeafWeight m d α (S.map σ.toEmbedding) = starLeafWeight m d α S := by
        unfold starLeafWeight; simp only [h0iff]
      rw [hw]
      by_cases hj : j₁.succ ∈ S
      · rw [if_pos hj, if_pos (hjiff.mpr hj)]
      · rw [if_neg hj, if_neg (mt hjiff.mp hj)]
  have hsum_ν : ∑ i : Fin (m + 1), starLeafMarginal m d α i = (d : ℝ) := by
    unfold starLeafMarginal
    rw [sum_comm]
    have hinner : ∀ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d,
        ∑ i : Fin (m + 1), (if i ∈ S then starLeafWeight m d α S else 0) =
          (d : ℝ) * starLeafWeight m d α S := by
      intro S hS
      rw [← sum_filter]
      have hfilt : univ.filter (fun i : Fin (m + 1) => i ∈ S) = S := by ext i; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, (mem_powersetCard.mp hS).2]
    rw [sum_congr rfl hinner, ← mul_sum, hsum_w, mul_one]
  refine ⟨hsum_w, hν0, ?_⟩
  intro j
  have htot := hsum_ν
  rw [Fin.sum_univ_succ, hν0] at htot
  have hconst : ∑ k : Fin m, starLeafMarginal m d α k.succ = (m : ℝ) * starLeafMarginal m d α j.succ := by
    rw [sum_congr rfl (fun k _ => hν_symm k j), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst] at htot
  field_simp [hm_pos.ne']
  linarith

lemma starLeaf_ratio_lower_bound {m d : ℕ} (hd : 2 ≤ d) (hm : 2 * d ≤ m)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < (∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d,
          starLeafWeight m d α S * (∏ i ∈ S, starLeafMarginal m d α i) ^ (-α)) ∧
    (((2 * (d : ℝ)) ^ (-(d : ℝ) * α)) /
        (((d : ℝ) - 1) ^ (-((d : ℝ) - 1) * α) + ((d : ℝ) - 1) ^ (-(d : ℝ) * α))) *
        (m : ℝ) ^ (α ^ 2) ≤
      (∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d, (starLeafWeight m d α S) ^ (1 - α)) /
      (∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d,
        starLeafWeight m d α S * (∏ i ∈ S, starLeafMarginal m d α i) ^ (-α)) := by
  obtain ⟨_, hν0, hν_leaf⟩ := starLeaf_marginals hd hm α
  set δ : ℝ := (m : ℝ) ^ (-α)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hm_pos (-α)
  have hδ_lt1 : δ < 1 := by
    dsimp [δ]; rw [← Real.rpow_zero (m : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt hm_gt1 (by linarith)
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hch1_pos : (0 : ℝ) < (Nat.choose m (d - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch2_pos : (0 : ℝ) < (Nat.choose m d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  set E_star := ((univ : Finset (Fin (m + 1))).powersetCard d).filter (fun S => (0 : Fin (m + 1)) ∈ S)
  set E_clique := ((univ : Finset (Fin (m + 1))).powersetCard d).filter (fun S => (0 : Fin (m + 1)) ∉ S)
  have hsum_star : ∑ S ∈ E_star, starLeafWeight m d α S = 1 - δ := by
    have hconst : ∀ S ∈ E_star, starLeafWeight m d α S = (1 - δ) / (Nat.choose m (d - 1) : ℝ) := by
      intro S hS; unfold starLeafWeight; rw [if_pos (mem_filter.mp hS).2]
    rw [sum_congr rfl hconst, Finset.sum_const, starLeaf_card_star (by omega), nsmul_eq_mul]
    field_simp [hch1_pos.ne']
  have hsum_clique : ∑ S ∈ E_clique, starLeafWeight m d α S = δ := by
    have hconst : ∀ S ∈ E_clique, starLeafWeight m d α S = δ / (Nat.choose m d : ℝ) := by
      intro S hS; unfold starLeafWeight; rw [if_neg (mem_filter.mp hS).2]
    rw [sum_congr rfl hconst, Finset.sum_const, starLeaf_card_clique m d, nsmul_eq_mul]
    field_simp [hch2_pos.ne']
  set νL : ℝ := ((d : ℝ) - 1 + δ) / (m : ℝ)
  have hνL_pos : 0 < νL := by dsimp [νL]; positivity
  have hνL_ge : ((d : ℝ) - 1) / (m : ℝ) ≤ νL :=
    div_le_div_of_nonneg_right (by linarith) hm_pos.le
  have hprod_star : ∀ S ∈ E_star, ∏ i ∈ S, starLeafMarginal m d α i = (1 - δ) * νL ^ (d - 1) := by
    intro S hS
    obtain ⟨hSd, h0⟩ := mem_filter.mp hS
    rw [← Finset.mul_prod_erase S _ h0, hν0]
    congr 1
    have hrest : ∀ i ∈ S.erase 0, starLeafMarginal m d α i = νL := fun i hi => by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (mem_erase.mp hi).1
      exact hν_leaf j
    rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem h0,
      (mem_powersetCard.mp hSd).2]
  have hprod_clique : ∀ S ∈ E_clique, ∏ i ∈ S, starLeafMarginal m d α i = νL ^ d := by
    intro S hS
    obtain ⟨hSd, h0⟩ := mem_filter.mp hS
    have hrest : ∀ i ∈ S, starLeafMarginal m d α i = νL := fun i hi => by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (fun heq => h0 (heq ▸ hi))
      exact hν_leaf j
    rw [Finset.prod_congr rfl hrest, Finset.prod_const, (mem_powersetCard.mp hSd).2]
  set RHS_val := ∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d,
    starLeafWeight m d α S * (∏ i ∈ S, starLeafMarginal m d α i) ^ (-α)
  have hRHS_eq : RHS_val = (1 - δ) ^ (1 - α) * νL ^ (-((d : ℝ) - 1) * α) + δ * νL ^ (-(d : ℝ) * α) := by
    dsimp [RHS_val]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun S => (0 : Fin (m + 1)) ∈ S)]
    change (∑ S ∈ E_star, starLeafWeight m d α S * (∏ i ∈ S, starLeafMarginal m d α i) ^ (-α)) +
      (∑ S ∈ E_clique, starLeafWeight m d α S * (∏ i ∈ S, starLeafMarginal m d α i) ^ (-α)) = _
    have hS1 : ∑ S ∈ E_star, starLeafWeight m d α S * (∏ i ∈ S, starLeafMarginal m d α i) ^ (-α) =
        (1 - δ) ^ (1 - α) * νL ^ (-((d : ℝ) - 1) * α) := by
      rw [sum_congr rfl (fun S hS => by rw [hprod_star S hS]), ← sum_mul, hsum_star,
        Real.mul_rpow h1mδ_pos.le (pow_nonneg hνL_pos.le _),
        ← Real.rpow_natCast νL (d - 1), ← Real.rpow_mul hνL_pos.le]
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hcast]
      have h1mδ_comb : (1 - δ) * (1 - δ) ^ (-α) = (1 - δ) ^ (1 - α) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (1 - δ)]
        rw [← Real.rpow_add h1mδ_pos]; congr 1
      have hexp : ((d : ℝ) - 1) * (-α) = -((d : ℝ) - 1) * α := by ring
      rw [hexp, ← mul_assoc, h1mδ_comb]
    have hS2 : ∑ S ∈ E_clique, starLeafWeight m d α S * (∏ i ∈ S, starLeafMarginal m d α i) ^ (-α) =
        δ * νL ^ (-(d : ℝ) * α) := by
      rw [sum_congr rfl (fun S hS => by rw [hprod_clique S hS]), ← sum_mul, hsum_clique,
        ← Real.rpow_natCast νL d, ← Real.rpow_mul hνL_pos.le]
      have hexp : (d : ℝ) * (-α) = -(d : ℝ) * α := by ring
      rw [hexp]
    rw [hS1, hS2]
  have hRHS_pos : 0 < RHS_val := by
    rw [hRHS_eq]
    exact add_pos (mul_pos (Real.rpow_pos_of_pos h1mδ_pos _) (Real.rpow_pos_of_pos hνL_pos _))
      (mul_pos hδ_pos (Real.rpow_pos_of_pos hνL_pos _))
  have hRHS_ub : RHS_val ≤
      (((d : ℝ) - 1) ^ (-((d : ℝ) - 1) * α) + ((d : ℝ) - 1) ^ (-(d : ℝ) * α)) *
        (m : ℝ) ^ (((d : ℝ) - 1) * α) := by
    rw [hRHS_eq]
    have h1mδ_le1 : (1 - δ) ^ (1 - α) ≤ 1 := Real.rpow_le_one h1mδ_pos.le (by linarith) (by linarith)
    have hneg1 : -((d : ℝ) - 1) * α ≤ 0 := by nlinarith
    have hneg2 : -(d : ℝ) * α ≤ 0 := by nlinarith
    have hν1 : νL ^ (-((d : ℝ) - 1) * α) ≤ (((d : ℝ) - 1) / (m : ℝ)) ^ (-((d : ℝ) - 1) * α) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hdm1_pos hm_pos) hνL_ge hneg1
    have hν2 : νL ^ (-(d : ℝ) * α) ≤ (((d : ℝ) - 1) / (m : ℝ)) ^ (-(d : ℝ) * α) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hdm1_pos hm_pos) hνL_ge hneg2
    rw [Real.div_rpow hdm1_pos.le hm_pos.le] at hν1 hν2
    have hm_inv1 : (((d : ℝ) - 1) ^ (-((d : ℝ) - 1) * α)) / (m : ℝ) ^ (-((d : ℝ) - 1) * α) =
        ((d : ℝ) - 1) ^ (-((d : ℝ) - 1) * α) * (m : ℝ) ^ (((d : ℝ) - 1) * α) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]; congr 2; ring
    have hm_inv2 : (((d : ℝ) - 1) ^ (-(d : ℝ) * α)) / (m : ℝ) ^ (-(d : ℝ) * α) =
        ((d : ℝ) - 1) ^ (-(d : ℝ) * α) * (m : ℝ) ^ ((d : ℝ) * α) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]; congr 2; ring
    rw [hm_inv1] at hν1; rw [hm_inv2] at hν2
    have ht1 : (1 - δ) ^ (1 - α) * νL ^ (-((d : ℝ) - 1) * α) ≤
        ((d : ℝ) - 1) ^ (-((d : ℝ) - 1) * α) * (m : ℝ) ^ (((d : ℝ) - 1) * α) :=
      le_trans (le_trans (mul_le_mul_of_nonneg_right h1mδ_le1 (Real.rpow_nonneg hνL_pos.le _)) (by rw [one_mul])) hν1
    have ht2 : δ * νL ^ (-(d : ℝ) * α) ≤
        ((d : ℝ) - 1) ^ (-(d : ℝ) * α) * (m : ℝ) ^ (((d : ℝ) - 1) * α) := by
      have hm_comb : δ * (m : ℝ) ^ ((d : ℝ) * α) = (m : ℝ) ^ (((d : ℝ) - 1) * α) := by
        dsimp [δ]; rw [← Real.rpow_add hm_pos]; congr 1; ring
      calc δ * νL ^ (-(d : ℝ) * α)
          ≤ δ * (((d : ℝ) - 1) ^ (-(d : ℝ) * α) * (m : ℝ) ^ ((d : ℝ) * α)) :=
            mul_le_mul_of_nonneg_left hν2 hδ_pos.le
        _ = ((d : ℝ) - 1) ^ (-(d : ℝ) * α) * (δ * (m : ℝ) ^ ((d : ℝ) * α)) := by ring
        _ = ((d : ℝ) - 1) ^ (-(d : ℝ) * α) * (m : ℝ) ^ (((d : ℝ) - 1) * α) := by rw [hm_comb]
    linarith
  set LHS_val := ∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d, (starLeafWeight m d α S) ^ (1 - α)
  have hLHS_lb : (2 * (d : ℝ)) ^ (-(d : ℝ) * α) * (m : ℝ) ^ (((d : ℝ) - 1) * α + α ^ 2) ≤ LHS_val := by
    have hclique_le : ∑ S ∈ E_clique, (starLeafWeight m d α S) ^ (1 - α) ≤ LHS_val :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => by
        unfold starLeafWeight
        split_ifs
        · exact Real.rpow_nonneg (div_nonneg h1mδ_pos.le hch1_pos.le) _
        · exact Real.rpow_nonneg (div_nonneg hδ_pos.le hch2_pos.le) _
    have hclique_eq : ∑ S ∈ E_clique, (starLeafWeight m d α S) ^ (1 - α) =
        δ ^ (1 - α) * (Nat.choose m d : ℝ) ^ α := by
      have hconst : ∀ S ∈ E_clique, (starLeafWeight m d α S) ^ (1 - α) =
          (δ / (Nat.choose m d : ℝ)) ^ (1 - α) := by
        intro S hS; unfold starLeafWeight; rw [if_neg (mem_filter.mp hS).2]
      rw [sum_congr rfl hconst, Finset.sum_const, starLeaf_card_clique m d, nsmul_eq_mul,
        Real.div_rpow hδ_pos.le hch2_pos.le]
      have hch_comb : (Nat.choose m d : ℝ) / (Nat.choose m d : ℝ) ^ (1 - α) = (Nat.choose m d : ℝ) ^ α := by
        conv_lhs => arg 1; rw [← Real.rpow_one (Nat.choose m d : ℝ)]
        rw [← Real.rpow_sub hch2_pos]; congr 1; ring
      calc (Nat.choose m d : ℝ) * (δ ^ (1 - α) / (Nat.choose m d : ℝ) ^ (1 - α))
          = δ ^ (1 - α) * ((Nat.choose m d : ℝ) / (Nat.choose m d : ℝ) ^ (1 - α)) := by ring
        _ = δ ^ (1 - α) * (Nat.choose m d : ℝ) ^ α := by rw [hch_comb]
    have hch_lb := Real.rpow_le_rpow (pow_nonneg (by positivity) d)
      (choose_ge_div_two_mul_pow (by omega : 1 ≤ d) hm) hα0.le
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
      Real.div_rpow hm_pos.le (by positivity)] at hch_lb
    have hmul_lb : (2 * (d : ℝ)) ^ (-(d : ℝ) * α) * (m : ℝ) ^ (((d : ℝ) - 1) * α + α ^ 2) ≤
        δ ^ (1 - α) * (Nat.choose m d : ℝ) ^ α := by
      have h1 := mul_le_mul_of_nonneg_left hch_lb (Real.rpow_nonneg hδ_pos.le (1 - α))
      refine le_trans (le_of_eq ?_) h1
      dsimp [δ]
      rw [← Real.rpow_mul hm_pos.le, div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))]
      have hm_comb : (m : ℝ) ^ (-α * (1 - α)) * (m : ℝ) ^ ((d : ℝ) * α) =
          (m : ℝ) ^ (((d : ℝ) - 1) * α + α ^ 2) := by
        rw [← Real.rpow_add hm_pos]; congr 1; ring
      have heq2 : (-(d : ℝ) * α) = -((d : ℝ) * α) := by ring
      rw [heq2, ← hm_comb]; ring
    exact le_trans hmul_lb (hclique_eq ▸ hclique_le)
  refine ⟨hRHS_pos, ?_⟩
  have hden_pos : 0 < ((d : ℝ) - 1) ^ (-((d : ℝ) - 1) * α) + ((d : ℝ) - 1) ^ (-(d : ℝ) * α) :=
    add_pos (Real.rpow_pos_of_pos hdm1_pos _) (Real.rpow_pos_of_pos hdm1_pos _)
  rw [le_div_iff₀ hRHS_pos]
  calc (((2 * (d : ℝ)) ^ (-(d : ℝ) * α)) /
          (((d : ℝ) - 1) ^ (-((d : ℝ) - 1) * α) + ((d : ℝ) - 1) ^ (-(d : ℝ) * α))) *
          (m : ℝ) ^ (α ^ 2) * RHS_val
      ≤ (((2 * (d : ℝ)) ^ (-(d : ℝ) * α)) /
          (((d : ℝ) - 1) ^ (-((d : ℝ) - 1) * α) + ((d : ℝ) - 1) ^ (-(d : ℝ) * α))) *
          (m : ℝ) ^ (α ^ 2) *
          ((((d : ℝ) - 1) ^ (-((d : ℝ) - 1) * α) + ((d : ℝ) - 1) ^ (-(d : ℝ) * α)) *
            (m : ℝ) ^ (((d : ℝ) - 1) * α)) :=
        mul_le_mul_of_nonneg_left hRHS_ub
          (mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) hden_pos.le)
            (Real.rpow_nonneg hm_pos.le _))
    _ = (2 * (d : ℝ)) ^ (-(d : ℝ) * α) * ((m : ℝ) ^ (((d : ℝ) - 1) * α) * (m : ℝ) ^ (α ^ 2)) := by
        field_simp [hden_pos.ne']
    _ = (2 * (d : ℝ)) ^ (-(d : ℝ) * α) * (m : ℝ) ^ (((d : ℝ) - 1) * α + α ^ 2) := by
        rw [← Real.rpow_add hm_pos]
    _ ≤ LHS_val := hLHS_lb

/-- **Star + Leaf-Clique Unbounded Refutation (`star_leaf_clique_unbounded_refutation`):**
    Sharpness of `homog_l2_deriv_bound` and load-bearing role of `‖g‖_∞ ≤ 1`:
    For every `d ≥ 2` and every `α ∈ (0, 1)`, on `Star + Leaf-Clique` (`m ≥ 2 d`):
    1. `∑_{|S|=d} w_S = 1` (probability distribution on `d`-subsets of `Fin (m + 1)`),
    2. Explicit polynomial divergence
       `(LHS / RHS) ≥ ((2 d)^{-d α} / ((d - 1)^{-(d - 1) α} + (d - 1)^{-d α})) * m^{α^2}`, and
    3. Hence NO universal constant `C` can satisfy `∑ w_S^{1 - α} ≤ C ∑ w_S (∏_{i ∈ S} ν_i)^{-α}`. -/
theorem star_leaf_clique_unbounded_refutation {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ m : ℕ, 2 * d ≤ m →
      (∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d, starLeafWeight m d α S = 1) ∧
      0 < (∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d,
            starLeafWeight m d α S * (∏ i ∈ S, starLeafMarginal m d α i) ^ (-α)) ∧
      (((2 * (d : ℝ)) ^ (-(d : ℝ) * α)) /
          (((d : ℝ) - 1) ^ (-((d : ℝ) - 1) * α) + ((d : ℝ) - 1) ^ (-(d : ℝ) * α))) *
          (m : ℝ) ^ (α ^ 2) ≤
        (∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d, (starLeafWeight m d α S) ^ (1 - α)) /
        (∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d,
          starLeafWeight m d α S * (∏ i ∈ S, starLeafMarginal m d α i) ^ (-α))) ∧
    (∀ C : ℝ, ∃ m : ℕ, 2 * d ≤ m ∧
      C * (∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d,
            starLeafWeight m d α S * (∏ i ∈ S, starLeafMarginal m d α i) ^ (-α)) <
      ∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d, (starLeafWeight m d α S) ^ (1 - α)) := by
  have hmain : ∀ m : ℕ, 2 * d ≤ m →
      (∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d, starLeafWeight m d α S = 1) ∧
      0 < (∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d,
            starLeafWeight m d α S * (∏ i ∈ S, starLeafMarginal m d α i) ^ (-α)) ∧
      (((2 * (d : ℝ)) ^ (-(d : ℝ) * α)) /
          (((d : ℝ) - 1) ^ (-((d : ℝ) - 1) * α) + ((d : ℝ) - 1) ^ (-(d : ℝ) * α))) *
          (m : ℝ) ^ (α ^ 2) ≤
        (∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d, (starLeafWeight m d α S) ^ (1 - α)) /
        (∑ S ∈ (univ : Finset (Fin (m + 1))).powersetCard d,
          starLeafWeight m d α S * (∏ i ∈ S, starLeafMarginal m d α i) ^ (-α)) := fun m hm => by
    obtain ⟨hsum, _, _⟩ := starLeaf_marginals hd hm α
    obtain ⟨hpos, hrat⟩ := starLeaf_ratio_lower_bound hd hm hα0 hα1
    exact ⟨hsum, hpos, hrat⟩
  refine ⟨hmain, ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set c0 := ((2 * (d : ℝ)) ^ (-(d : ℝ) * α)) /
    (((d : ℝ) - 1) ^ (-((d : ℝ) - 1) * α) + ((d : ℝ) - 1) ^ (-(d : ℝ) * α))
  have hc0_pos : 0 < c0 := div_pos (Real.rpow_pos_of_pos (by positivity) _)
    (add_pos (Real.rpow_pos_of_pos hdm1_pos _) (Real.rpow_pos_of_pos hdm1_pos _))
  intro C
  set T : ℝ := max (C / c0) 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨m, hm_gt_max⟩ := exists_nat_gt (max ((2 * d : ℕ) : ℝ) (T ^ (1 / α ^ 2)))
  have hm_ge : 2 * d ≤ m :=
    Nat.le_of_lt (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) hm_gt_max))
  have hm_gt : T ^ (1 / α ^ 2) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_gt_max
  obtain ⟨_, hRHS_pos, hratio⟩ := hmain m hm_ge
  refine ⟨m, hm_ge, ?_⟩
  have hpow_gt : T < (m : ℝ) ^ (α ^ 2) := by
    have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα0
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hT_pos.le _) hm_gt hα2_pos
    rw [← Real.rpow_mul hT_pos.le] at h
    have hexp : 1 / α ^ 2 * α ^ 2 = 1 := by field_simp [hα2_pos.ne']
    rw [hexp, Real.rpow_one] at h
    exact h
  have hC_lt : C < c0 * (m : ℝ) ^ (α ^ 2) := by
    rw [mul_comm c0]
    exact (div_lt_iff₀ hc0_pos).mp (lt_of_le_of_lt (le_max_left _ _) hpow_gt)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hC_lt hRHS_pos) ((le_div_iff₀ hRHS_pos).mp hratio)

/-!
## Part III: Newton Log-Concavity, Rayleigh Anti-Monotone Correlation, Weighted $e_d$ (weighted elementary symmetric bound), and Disjoint Sum-Product Closure (`this corollary`)
-/

/-- Elementary symmetric sum of degree `k` restricted to an arbitrary index finset `S`. -/
def elemSymmOn {ι : Type*} [DecidableEq ι] (S : Finset ι) (k : ℕ) (a : ι → ℝ) : ℝ :=
  ∑ T ∈ S.powersetCard k, ∏ i ∈ T, a i

lemma elemSymmOn_univ {m : ℕ} (k : ℕ) (a : Fin m → ℝ) :
    elemSymmOn (univ : Finset (Fin m)) k a = elemSymm k a := rfl

lemma elemSymmOn_zero {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℝ) :
    elemSymmOn S 0 a = 1 := by
  simp [elemSymmOn]

lemma elemSymmOn_nonneg {ι : Type*} [DecidableEq ι] {S : Finset ι} {k : ℕ} {a : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) : 0 ≤ elemSymmOn S k a := by
  unfold elemSymmOn
  exact sum_nonneg fun T hT => Finset.prod_nonneg fun i hi => ha i ((mem_powersetCard.mp hT).1 hi)

lemma elemSymmOn_pos {ι : Type*} [DecidableEq ι] {S : Finset ι} {k : ℕ} {a : ι → ℝ}
    (hk : k ≤ S.card) (ha : ∀ i ∈ S, 0 < a i) : 0 < elemSymmOn S k a := by
  unfold elemSymmOn
  obtain ⟨T, hT⟩ := Finset.exists_subset_card_eq hk
  have hTmem : T ∈ S.powersetCard k := mem_powersetCard.mpr hT
  calc (0 : ℝ) < ∏ i ∈ T, a i := Finset.prod_pos fun i hi => ha i (hT.1 hi)
    _ ≤ ∑ U ∈ S.powersetCard k, ∏ i ∈ U, a i :=
        single_le_sum (fun U hU => Finset.prod_nonneg fun i hi => (ha i ((mem_powersetCard.mp hU).1 hi)).le) hTmem

lemma elemSymmOn_empty_succ {ι : Type*} [DecidableEq ι] (k : ℕ) (a : ι → ℝ) :
    elemSymmOn (∅ : Finset ι) (k + 1) a = 0 := by
  unfold elemSymmOn
  have h : (∅ : Finset ι).powersetCard (k + 1) = ∅ := by
    ext T; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, hc⟩; simp at hc
  rw [h, Finset.sum_empty]

/-- Pascal-type recursion for `elemSymmOn`: for `x ∉ S`,
    `e_{k+1}(insert x S) = e_{k+1}(S) + a x * e_k(S)`. -/
lemma elemSymmOn_insert_succ {ι : Type*} [DecidableEq ι] {S : Finset ι} {x : ι} (hx : x ∉ S)
    (k : ℕ) (a : ι → ℝ) :
    elemSymmOn (insert x S) (k + 1) a = elemSymmOn S (k + 1) a + a x * elemSymmOn S k a := by
  unfold elemSymmOn
  rw [← Finset.sum_filter_add_sum_filter_not ((insert x S).powersetCard (k + 1)) (fun T => x ∈ T),
    add_comm]
  congr 1
  · have hfilt : ((insert x S).powersetCard (k + 1)).filter (fun T => x ∉ T) = S.powersetCard (k + 1) := by
      ext T
      simp only [mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, hcard⟩, hxT⟩
        refine ⟨fun y hy => ?_, hcard⟩
        rcases mem_insert.mp (hsub hy) with rfl | hyS
        · exact absurd hy hxT
        · exact hyS
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨subset_trans hsub (subset_insert x S), hcard⟩, fun hxT => hx (hsub hxT)⟩
    rw [hfilt]
  · have hfilt : ((insert x S).powersetCard (k + 1)).filter (fun T => x ∈ T) =
        (S.powersetCard k).image (insert x) := by
      ext T
      simp only [mem_filter, mem_powersetCard, mem_image]
      constructor
      · rintro ⟨⟨hsub, hcard⟩, hxT⟩
        refine ⟨T.erase x, ⟨fun y hy => ?_, ?_⟩, Finset.insert_erase hxT⟩
        · have hy' := mem_erase.mp hy
          rcases mem_insert.mp (hsub hy'.2) with rfl | hyS
          · exact absurd rfl hy'.1
          · exact hyS
        · rw [Finset.card_erase_of_mem hxT, hcard]; omega
      · rintro ⟨U, ⟨hsub, hcard⟩, rfl⟩
        have hxU : x ∉ U := fun h => hx (hsub h)
        refine ⟨⟨Finset.insert_subset_insert x hsub, ?_⟩, mem_insert_self x U⟩
        rw [card_insert_of_notMem hxU, hcard]
    rw [hfilt, Finset.sum_image, Finset.mul_sum]
    · refine sum_congr rfl fun U hU => ?_
      have hxU : x ∉ U := fun h => hx ((mem_powersetCard.mp hU).1 h)
      rw [Finset.prod_insert hxU]
    · intro U₁ hU₁ U₂ hU₂ hEq
      have hx1 : x ∉ U₁ := fun h => hx ((mem_powersetCard.mp hU₁).1 h)
      have hx2 : x ∉ U₂ := fun h => hx ((mem_powersetCard.mp hU₂).1 h)
      have hEr : (insert x U₁).erase x = (insert x U₂).erase x := by rw [hEq]
      rwa [Finset.erase_insert hx1, Finset.erase_insert hx2] at hEr

lemma elemSymmOn_eq_zero_succ {ι : Type*} [DecidableEq ι] {S : Finset ι} {k : ℕ} {a : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (h0 : elemSymmOn S k a = 0) :
    elemSymmOn S (k + 1) a = 0 := by
  unfold elemSymmOn at h0 ⊢
  have hall : ∀ T ∈ S.powersetCard k, ∏ i ∈ T, a i = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun T hT =>
      Finset.prod_nonneg fun i hi => ha i ((mem_powersetCard.mp hT).1 hi)).mp h0
    exact this
  refine sum_eq_zero fun U hU => ?_
  have hUne : U.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hU).2]; omega)
  obtain ⟨x, hx⟩ := hUne
  have hEr : U.erase x ∈ S.powersetCard k := by
    rw [mem_powersetCard]
    refine ⟨subset_trans (erase_subset x U) (mem_powersetCard.mp hU).1, ?_⟩
    rw [card_erase_of_mem hx, (mem_powersetCard.mp hU).2]; omega
  rw [← Finset.mul_prod_erase U a hx, hall (U.erase x) hEr, mul_zero]

/-- Elementary induction on `S` proving Newton's log-concavity inequality
    `e_k(a)^2 ≥ e_{k-1}(a) * e_{k+1}(a)` for all non-negative weights. -/
lemma newton_elemSymmOn_logConcave {ι : Type*} [DecidableEq ι] (S : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) :
    ∀ k : ℕ, 1 ≤ k → elemSymmOn S (k - 1) a * elemSymmOn S (k + 1) a ≤ (elemSymmOn S k a) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
      intro k hk
      have hk' : k + 1 = (k) + 1 := rfl
      rw [elemSymmOn_empty_succ k a, mul_zero]
      exact sq_nonneg _
  | @insert x S hx ih =>
      have haS : ∀ i ∈ S, 0 ≤ a i := fun i hi => ha i (mem_insert_of_mem hi)
      have hax : 0 ≤ a x := ha x (mem_insert_self x S)
      have hih := ih haS
      intro k hk
      cases k with
      | zero => omega
      | succ j =>
          cases j with
          | zero =>
              -- k = 1: e_0 * e_2 ≤ e_1^2
              simp only [Nat.reduceSub, Nat.reduceAdd, elemSymmOn_zero, one_mul]
              rw [elemSymmOn_insert_succ hx 0 a, elemSymmOn_insert_succ hx 1 a, elemSymmOn_zero, mul_one]
              have h1 := hih 1 le_rfl
              simp only [Nat.reduceSub, Nat.reduceAdd, elemSymmOn_zero, one_mul] at h1
              have he1 : 0 ≤ elemSymmOn S 1 a := elemSymmOn_nonneg haS
              nlinarith [sq_nonneg (a x)]
          | succ r =>
              -- k = r + 2
              set e0 := elemSymmOn S r a
              set e1 := elemSymmOn S (r + 1) a
              set e2 := elemSymmOn S (r + 2) a
              set e3 := elemSymmOn S (r + 3) a
              have h1 : elemSymmOn (insert x S) (r + 1) a = e1 + a x * e0 :=
                elemSymmOn_insert_succ hx r a
              have h2 : elemSymmOn (insert x S) (r + 2) a = e2 + a x * e1 :=
                elemSymmOn_insert_succ hx (r + 1) a
              have h3 : elemSymmOn (insert x S) (r + 3) a = e3 + a x * e2 :=
                elemSymmOn_insert_succ hx (r + 2) a
              have hsub : r + 2 - 1 = r + 1 := by omega
              rw [hsub, h1, h2, h3]
              have hih1 : e0 * e2 ≤ e1 ^ 2 := by simpa using hih (r + 1) (by omega)
              have hih2 : e1 * e3 ≤ e2 ^ 2 := by simpa using hih (r + 2) (by omega)
              have he0_nn : 0 ≤ e0 := elemSymmOn_nonneg haS
              have he1_nn : 0 ≤ e1 := elemSymmOn_nonneg haS
              have he2_nn : 0 ≤ e2 := elemSymmOn_nonneg haS
              have he3_nn : 0 ≤ e3 := elemSymmOn_nonneg haS
              have hmid : e0 * e3 ≤ e2 * e1 := by
                rcases eq_or_lt_of_le he1_nn with he1_0 | he1_pos
                · have he2_0 : e2 = 0 := elemSymmOn_eq_zero_succ haS he1_0.symm
                  have he3_0 : e3 = 0 := elemSymmOn_eq_zero_succ haS he2_0
                  rw [he3_0, mul_zero]; exact mul_nonneg he2_nn he1_nn
                · rcases eq_or_lt_of_le he2_nn with he2_0 | he2_pos
                  · have he3_0 : e3 = 0 := elemSymmOn_eq_zero_succ haS he2_0.symm
                    rw [he3_0, mul_zero]; exact mul_nonneg he2_nn he1_nn
                  · have hmul : (e1 * e2) * (e0 * e3) ≤ (e1 * e2) * (e2 * e1) := by
                      calc (e1 * e2) * (e0 * e3) = (e0 * e2) * (e1 * e3) := by ring
                        _ ≤ e1 ^ 2 * e2 ^ 2 := mul_le_mul hih1 hih2 (mul_nonneg he1_nn he3_nn) (sq_nonneg e1)
                        _ = (e1 * e2) * (e2 * e1) := by ring
                    exact le_of_mul_le_mul_left hmul (mul_pos he1_pos he2_pos)
              nlinarith [sq_nonneg (a x)]

/-- **Newton's Log-Concavity Inequality (`newton_elemSymm_logConcave`)**:
    For all `m : ℕ`, non-negative `a : Fin m → ℝ`, and `1 ≤ k`:
    `e_{k-1}(a) * e_{k+1}(a) ≤ e_k(a)^2`. -/
theorem newton_elemSymm_logConcave {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i)
    {k : ℕ} (hk : 1 ≤ k) :
    elemSymm (k - 1) a * elemSymm (k + 1) a ≤ (elemSymm k a) ^ 2 :=
  newton_elemSymmOn_logConcave univ (fun i _ => ha i) k hk

/-- **Covariance Non-Positivity for Fixed-Size Subset Measures (Rayleigh / Newton Key Step)**:
    For any `m d : ℕ` (`1 ≤ d`, `d ≤ m`), strictly positive weights `w : Fin m → ℝ`,
    antitone `x : Fin m → ℝ`, and monotone `y : Fin m → ℝ`, the `d`-subset covariance
    `(∑_S W_S X_S Y_S) * (∑_T W_T) - (∑_S W_S X_S) * (∑_T W_T Y_T)` is `≤ 0`. -/
lemma elemSymm_cov_nonpos {m d : ℕ} (hd : 1 ≤ d) {w x y : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hx : Antitone x) (hy : Monotone y) :
    (∑ S ∈ (univ : Finset (Fin m)).powersetCard d,
        (∏ k ∈ S, w k) * (∑ i ∈ S, x i) * (∑ j ∈ S, y j)) *
      elemSymm d w -
    (∑ S ∈ (univ : Finset (Fin m)).powersetCard d, (∏ k ∈ S, w k) * (∑ i ∈ S, x i)) *
      (∑ T ∈ (univ : Finset (Fin m)).powersetCard d, (∏ k ∈ T, w k) * (∑ j ∈ T, y j)) ≤ 0 := by
  let W : Finset (Fin m) → ℝ := fun S => ∏ k ∈ S, w k
  let E : ℝ := elemSymm d w
  let P1 : Fin m → ℝ := fun i => ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, if i ∈ S then W S else 0
  let P2 : Fin m → Fin m → ℝ := fun i j =>
    ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, if i ∈ S ∧ j ∈ S then W S else 0
  let K : Fin m → Fin m → ℝ := fun i j => P2 i j * E - P1 i * P1 j
  -- Step 1: Expand the covariance as ∑ i, ∑ j, K i j * x i * y j
  have hexpand :
      (∑ S ∈ (univ : Finset (Fin m)).powersetCard d, W S * (∑ i ∈ S, x i) * (∑ j ∈ S, y j)) * E -
      (∑ S ∈ (univ : Finset (Fin m)).powersetCard d, W S * (∑ i ∈ S, x i)) *
        (∑ T ∈ (univ : Finset (Fin m)).powersetCard d, W T * (∑ j ∈ T, y j)) =
      ∑ i : Fin m, ∑ j : Fin m, K i j * x i * y j := by
    have hsum1 : ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, W S * (∑ i ∈ S, x i) =
        ∑ i : Fin m, P1 i * x i := by
      have hpt : ∀ S ∈ (univ : Finset (Fin m)).powersetCard d,
          W S * (∑ i ∈ S, x i) = ∑ i : Fin m, (if i ∈ S then W S else 0) * x i := by
        intro S _
        have hfilt : univ.filter (fun i : Fin m => i ∈ S) = S := by ext i; simp
        have hxS : ∑ i ∈ S, x i = ∑ i : Fin m, if i ∈ S then x i else 0 := by rw [← sum_filter, hfilt]
        rw [hxS, mul_sum]
        exact sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [sum_congr rfl hpt, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
    have hsum1y : ∑ T ∈ (univ : Finset (Fin m)).powersetCard d, W T * (∑ j ∈ T, y j) =
        ∑ j : Fin m, P1 j * y j := by
      have hpt : ∀ T ∈ (univ : Finset (Fin m)).powersetCard d,
          W T * (∑ j ∈ T, y j) = ∑ j : Fin m, (if j ∈ T then W T else 0) * y j := by
        intro T _
        have hfilt : univ.filter (fun j : Fin m => j ∈ T) = T := by ext j; simp
        have hyT : ∑ j ∈ T, y j = ∑ j : Fin m, if j ∈ T then y j else 0 := by rw [← sum_filter, hfilt]
        rw [hyT, mul_sum]
        exact sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [sum_congr rfl hpt, sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]
    have hsum2 : ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, W S * (∑ i ∈ S, x i) * (∑ j ∈ S, y j) =
        ∑ i : Fin m, ∑ j : Fin m, P2 i j * x i * y j := by
      have hpt : ∀ S ∈ (univ : Finset (Fin m)).powersetCard d,
          W S * (∑ i ∈ S, x i) * (∑ j ∈ S, y j) =
            ∑ i : Fin m, ∑ j : Fin m, (if i ∈ S ∧ j ∈ S then W S else 0) * x i * y j := by
        intro S _
        have hfilt : univ.filter (fun i : Fin m => i ∈ S) = S := by ext i; simp
        have hxS : ∑ i ∈ S, x i = ∑ i : Fin m, if i ∈ S then x i else 0 := by rw [← sum_filter, hfilt]
        have hyS : ∑ j ∈ S, y j = ∑ j : Fin m, if j ∈ S then y j else 0 := by rw [← sum_filter, hfilt]
        have h1 : W S * (∑ i ∈ S, x i) = ∑ i : Fin m, if i ∈ S then W S * x i else 0 := by
          rw [hxS, mul_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> ring
        rw [h1, hyS, Finset.sum_mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
      rw [sum_congr rfl hpt, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      dsimp [P2]; rw [sum_mul, sum_mul]
    rw [hsum2, hsum1, hsum1y, sum_mul, sum_mul]
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul, mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun j _ => by dsimp [K]; ring
  -- Step 2: Symmetry and zero row/column sums of K
  have hK_symm : ∀ i j : Fin m, K i j = K j i := by
    intro i j
    have hP2_symm : P2 i j = P2 j i := by
      dsimp [P2]
      refine sum_congr rfl fun S _ => by simp only [and_comm]
    dsimp [K]; rw [hP2_symm]; ring
  have hK_row0 : ∀ i : Fin m, ∑ j : Fin m, K i j = 0 := by
    intro i
    have hP2_row : ∑ j : Fin m, P2 i j = (d : ℝ) * P1 i := by
      dsimp [P2, P1]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        have hfilt : univ.filter (fun j : Fin m => j ∈ S) = S := by ext j; simp
        have heq : ∑ j : Fin m, (if i ∈ S ∧ j ∈ S then W S else 0) =
            ∑ j : Fin m, (if j ∈ S then W S else 0) :=
          sum_congr rfl fun j _ => by simp [hi]
        rw [heq, ← sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, (mem_powersetCard.mp hS).2]
      · simp [hi]
    have hP1_sum : ∑ j : Fin m, P1 j = (d : ℝ) * E := by
      dsimp [P1, E, elemSymm]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have hfilt : univ.filter (fun j : Fin m => j ∈ S) = S := by ext j; simp
      rw [← sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, (mem_powersetCard.mp hS).2]
    dsimp [K]
    rw [Finset.sum_sub_distrib, ← sum_mul, ← mul_sum, hP2_row, hP1_sum]; ring
  have hK_col0 : ∀ j : Fin m, ∑ i : Fin m, K i j = 0 := fun j => by
    rw [sum_congr rfl (fun i _ => hK_symm i j)]; exact hK_row0 j
  -- Step 3: Off-diagonal non-positivity K i j ≤ 0 for i ≠ j via Newton's inequality
  have hK_offdiag : ∀ i j : Fin m, i ≠ j → K i j ≤ 0 := by
    intro i j hij
    rcases eq_or_lt_of_le hd with rfl | hd_gt1
    · -- d = 1: P2 i j = 0 since no singleton contains both i and j
      have hP2_0 : P2 i j = 0 := by
        dsimp [P2]
        refine sum_eq_zero fun S hS => ?_
        split_ifs with h
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (mem_powersetCard.mp hS).2
          have hi := mem_singleton.mp h.1
          have hj := mem_singleton.mp h.2
          exact absurd (hi.trans hj.symm) hij
        · rfl
      dsimp [K]
      rw [hP2_0, zero_mul, zero_sub, neg_nonpos]
      have hP1_nn : ∀ k : Fin m, 0 ≤ P1 k := fun k => sum_nonneg fun S _ => by
        split_ifs
        · exact Finset.prod_nonneg fun r _ => (hw r).le
        · exact le_rfl
      exact mul_nonneg (hP1_nn i) (hP1_nn j)
    · -- d ≥ 2: write E, P1 i, P1 j, P2 i j in terms of U := (univ.erase i).erase j
      set U : Finset (Fin m) := (univ.erase i).erase j
      have hiU : i ∉ U := by simp [U]
      have hjU : j ∉ U := by simp [U]
      have hj_er : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
      have hU_j : insert j U = univ.erase i := Finset.insert_erase hj_er
      have hU_ij : insert i (univ.erase i) = univ := Finset.insert_erase (mem_univ i)
      have hi_er : i ∉ univ.erase i := notMem_erase i univ
      -- Helper: for any A with a ∉ A, ∑_{|S|=r+1, S ⊆ insert a A, a ∈ S} W S = w a * elemSymmOn A r w
      have hsum_mem : ∀ (A : Finset (Fin m)) (a : Fin m), a ∉ A → ∀ r : ℕ,
          ∑ S ∈ (insert a A).powersetCard (r + 1), (if a ∈ S then W S else 0) =
            w a * elemSymmOn A r w := by
        intro A a haA r
        have h1 : elemSymmOn (insert a A) (r + 1) w = elemSymmOn A (r + 1) w + w a * elemSymmOn A r w :=
          elemSymmOn_insert_succ haA r w
        have h2 : elemSymmOn (insert a A) (r + 1) w =
            (∑ S ∈ (insert a A).powersetCard (r + 1), if a ∈ S then W S else 0) +
            (∑ S ∈ (insert a A).powersetCard (r + 1), if a ∉ S then W S else 0) := by
          unfold elemSymmOn
          rw [← Finset.sum_add_distrib]
          exact sum_congr rfl fun S _ => by split_ifs <;> ring
        have h3 : (∑ S ∈ (insert a A).powersetCard (r + 1), if a ∉ S then W S else 0) =
            elemSymmOn A (r + 1) w := by
          rw [← sum_filter]
          have hfilt : ((insert a A).powersetCard (r + 1)).filter (fun S => a ∉ S) = A.powersetCard (r + 1) := by
            ext S
            simp only [mem_filter, mem_powersetCard]
            constructor
            · rintro ⟨⟨hsub, hcard⟩, haS⟩
              refine ⟨fun y hy => ?_, hcard⟩
              rcases mem_insert.mp (hsub hy) with rfl | hyA
              · exact absurd hy haS
              · exact hyA
            · rintro ⟨hsub, hcard⟩
              exact ⟨⟨subset_trans hsub (subset_insert a A), hcard⟩, fun haS => haA (hsub haS)⟩
          rw [hfilt]; rfl
        linarith
      -- Express E, P1 i, P1 j, P2 i j via e0 := e_{d-2}(U), e1 := e_{d-1}(U), e2 := e_d(U)
      set r := d - 2
      have hd_eq : d = r + 2 := by omega
      set e0 := elemSymmOn U r w
      set e1 := elemSymmOn U (r + 1) w
      set e2 := elemSymmOn U (r + 2) w
      have hP1i : P1 i = w i * (e1 + w j * e0) := by
        dsimp [P1]
        rw [hd_eq, ← hU_ij, hsum_mem (univ.erase i) i hi_er (r + 1), ← hU_j,
          elemSymmOn_insert_succ hjU r w]
      have hP1j : P1 j = w j * (e1 + w i * e0) := by
        have hU_i : insert i U = univ.erase j := by
          ext k; simp only [U, mem_insert, mem_erase, mem_univ, and_true]
          constructor
          · rintro (rfl | ⟨hkj, _⟩); exact hij; exact hkj
          · intro hkj; by_cases hki : k = i; exact Or.inl hki; exact Or.inr ⟨hkj, hki⟩
        have hU_ji : insert j (univ.erase j) = univ := Finset.insert_erase (mem_univ j)
        dsimp [P1]
        rw [hd_eq, ← hU_ji, hsum_mem (univ.erase j) j (notMem_erase j univ) (r + 1), ← hU_i,
          elemSymmOn_insert_succ hiU r w]
      have hE : E = e2 + (w i + w j) * e1 + w i * w j * e0 := by
        change elemSymmOn univ d w = _
        rw [hd_eq, ← hU_ij, elemSymmOn_insert_succ hi_er (r + 1) w, ← hU_j,
          elemSymmOn_insert_succ hjU (r + 1) w, elemSymmOn_insert_succ hjU r w]
        ring
      have hP2ij : P2 i j = w i * w j * e0 := by
        dsimp [P2]
        rw [hd_eq, ← sum_filter]
        have hfilt : ((univ : Finset (Fin m)).powersetCard (r + 2)).filter (fun S => i ∈ S ∧ j ∈ S) =
            (U.powersetCard r).image (fun T => insert i (insert j T)) := by
          ext S
          simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
          constructor
          · rintro ⟨hcard, hiS, hjS⟩
            refine ⟨(S.erase i).erase j, ⟨fun k hk => ?_, ?_⟩, ?_⟩
            · simp only [U, mem_erase, mem_univ, and_true] at hk ⊢
              exact ⟨hk.1, hk.2.1⟩
            · have hj_erS : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm, hjS⟩
              rw [Finset.card_erase_of_mem hj_erS, Finset.card_erase_of_mem hiS, hcard]; omega
            · have hj_erS : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm, hjS⟩
              rw [Finset.insert_erase hj_erS, Finset.insert_erase hiS]
          · rintro ⟨T, ⟨hsub, hcard⟩, rfl⟩
            have hiT : i ∉ T := fun h => hiU (hsub h)
            have hjT : j ∉ T := fun h => hjU (hsub h)
            have hi_jT : i ∉ insert j T := by simp [hij, hiT]
            refine ⟨?_, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
            rw [card_insert_of_notMem hi_jT, card_insert_of_notMem hjT, hcard]
        rw [hfilt, Finset.sum_image]
        · dsimp [e0, elemSymmOn]; rw [Finset.mul_sum]
          refine sum_congr rfl fun T hT => ?_
          have hiT : i ∉ T := fun h => hiU ((mem_powersetCard.mp hT).1 h)
          have hjT : j ∉ T := fun h => hjU ((mem_powersetCard.mp hT).1 h)
          have hi_jT : i ∉ insert j T := by simp [hij, hiT]
          dsimp [W]
          rw [Finset.prod_insert hi_jT, Finset.prod_insert hjT]; ring
        · intro T₁ hT₁ T₂ hT₂ hEq
          dsimp only at hEq
          have hi1 : i ∉ T₁ := fun h => hiU ((mem_powersetCard.mp hT₁).1 h)
          have hj1 : j ∉ T₁ := fun h => hjU ((mem_powersetCard.mp hT₁).1 h)
          have hi2 : i ∉ T₂ := fun h => hiU ((mem_powersetCard.mp hT₂).1 h)
          have hj2 : j ∉ T₂ := fun h => hjU ((mem_powersetCard.mp hT₂).1 h)
          have hi_j1 : i ∉ insert j T₁ := by simp [hij, hi1]
          have hi_j2 : i ∉ insert j T₂ := by simp [hij, hi2]
          have h1 : (insert i (insert j T₁)).erase i = (insert i (insert j T₂)).erase i := by rw [hEq]
          rw [Finset.erase_insert hi_j1, Finset.erase_insert hi_j2] at h1
          have h2 : (insert j T₁).erase j = (insert j T₂).erase j := by rw [h1]
          rwa [Finset.erase_insert hj1, Finset.erase_insert hj2] at h2
      have hK_eq : K i j = w i * w j * (e0 * e2 - e1 ^ 2) := by
        dsimp [K]; rw [hP2ij, hE, hP1i, hP1j]; ring
      rw [hK_eq]
      have hnewt : e0 * e2 ≤ e1 ^ 2 := by
        simpa [e0, e1, e2] using newton_elemSymmOn_logConcave U (fun k _ => (hw k).le) (r + 1) (by omega)
      have hwi_wj : 0 ≤ w i * w j := mul_nonneg (hw i).le (hw j).le
      nlinarith
  -- Step 4: Laplacian identity ∑ i, ∑ j, K i j * x i * y j = (1/2) * ∑ i, ∑ j, (-K i j) * (x i - x j) * (y i - y j) ≤ 0
  rw [hexpand]
  have hlap : ∑ i : Fin m, ∑ j : Fin m, K i j * x i * y j =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (-K i j) * (x i - x j) * (y i - y j) := by
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, (-K i j) * (x i - x j) * (y i - y j) =
        -(∑ i : Fin m, (∑ j : Fin m, K i j) * (x i * y i)) +
        (∑ i : Fin m, ∑ j : Fin m, K i j * x i * y j) +
        (∑ i : Fin m, ∑ j : Fin m, K i j * x j * y i) -
        (∑ j : Fin m, (∑ i : Fin m, K i j) * (x j * y j)) := by
      have hterm : ∀ i j : Fin m, (-K i j) * (x i - x j) * (y i - y j) =
          -(K i j * (x i * y i)) + K i j * x i * y j + K i j * x j * y i - K i j * (x j * y j) :=
        fun _ _ => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have ha1 : ∑ i : Fin m, ∑ j : Fin m, K i j * (x i * y i) =
          ∑ i : Fin m, (∑ j : Fin m, K i j) * (x i * y i) :=
        sum_congr rfl fun i _ => (sum_mul _ _ _).symm
      have ha2 : ∑ i : Fin m, ∑ j : Fin m, K i j * (x j * y j) =
          ∑ j : Fin m, (∑ i : Fin m, K i j) * (x j * y j) := by
        rw [sum_comm]; exact sum_congr rfl fun j _ => (sum_mul _ _ _).symm
      rw [ha1, ha2]
    have hsym_sum : ∑ i : Fin m, ∑ j : Fin m, K i j * x j * y i =
        ∑ i : Fin m, ∑ j : Fin m, K i j * x i * y j := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hK_symm j i]
    have hz1 : ∑ i : Fin m, (∑ j : Fin m, K i j) * (x i * y i) = 0 :=
      sum_eq_zero fun i _ => by rw [hK_row0 i, zero_mul]
    have hz2 : ∑ j : Fin m, (∑ i : Fin m, K i j) * (x j * y j) = 0 :=
      sum_eq_zero fun j _ => by rw [hK_col0 j, zero_mul]
    rw [hsplit, hz1, hz2, hsym_sum]; ring
  rw [hlap]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hnegK : 0 ≤ -K i j := neg_nonneg.mpr (hK_offdiag i j hij)
    have hxy : (x i - x j) * (y i - y j) ≤ 0 := by
      rcases le_total i j with hle | hle
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx hle)) (sub_nonpos.mpr (hy hle))
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx hle)) (sub_nonneg.mpr (hy hle))
    nlinarith

/-- **Rayleigh / Newton Anti-Monotone Correlation Inequality (`rayleigh_elemSymm_antitone`)**:
    For all `m d : ℕ` (`1 ≤ d`, `d ≤ m`), strictly positive `a u v : Fin m → ℝ` with
    `u` antitone and `v` monotone:
    `e_d(a) * e_d(a * u * v) ≤ e_d(a * u) * e_d(a * v)`. -/
theorem rayleigh_elemSymm_antitone {m d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m)
    {a u v : Fin m → ℝ} (ha : ∀ i, 0 < a i) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hu_anti : Antitone u) (hv_mono : Monotone v) :
    elemSymm d a * elemSymm d (fun i => a i * u i * v i) ≤
      elemSymm d (fun i => a i * u i) * elemSymm d (fun i => a i * v i) := by
  let x : Fin m → ℝ := fun i => Real.log (u i)
  let y : Fin m → ℝ := fun i => Real.log (v i)
  have hx_anti : Antitone x := fun i j hij => Real.log_le_log (hu j) (hu_anti hij)
  have hy_mono : Monotone y := fun i j hij => Real.log_le_log (hv i) (hv_mono hij)
  let pS : Finset (Fin m) → ℝ := fun S => ∏ i ∈ S, a i
  let XS : Finset (Fin m) → ℝ := fun S => ∑ i ∈ S, x i
  let YS : Finset (Fin m) → ℝ := fun S => ∑ i ∈ S, y i
  let w : ℝ → ℝ → Fin m → ℝ := fun t s i => a i * Real.exp (t * x i + s * y i)
  have hw_pos : ∀ t s i, 0 < w t s i := fun t s i => mul_pos (ha i) (Real.exp_pos _)
  have hw_prod : ∀ t s (S : Finset (Fin m)),
      ∏ i ∈ S, w t s i = pS S * Real.exp (t * XS S + s * YS S) := by
    intro t s S
    dsimp [w, pS, XS, YS]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  let E : ℝ → ℝ → ℝ := fun t s => elemSymm d (w t s)
  have hE_pos : ∀ t s, 0 < E t s := fun t s =>
    elemSymmOn_pos (by simpa using hdm) (fun i _ => hw_pos t s i)
  let N : ℝ → ℝ → ℝ := fun t s =>
    ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ S, w t s i) * XS S
  let Φ : ℝ → ℝ → ℝ := fun t s => Real.log (E t s)
  let D1 : ℝ → ℝ → ℝ := fun t s => N t s / E t s
  -- 1D HasDerivAt of t ↦ Φ t s
  have hderiv_Φ : ∀ t s, HasDerivAt (fun τ => Φ τ s) (D1 t s) t := by
    intro t s
    have hE_deriv : HasDerivAt (fun τ => E τ s) (N t s) t := by
      have hterm : ∀ S ∈ (univ : Finset (Fin m)).powersetCard d,
          HasDerivAt (fun τ => ∏ i ∈ S, w τ s i) ((∏ i ∈ S, w t s i) * XS S) t := by
        intro S _
        have hfun : (fun τ => ∏ i ∈ S, w τ s i) = (fun τ => pS S * Real.exp (τ * XS S + s * YS S)) :=
          funext fun τ => hw_prod τ s S
        rw [hfun, hw_prod t s S]
        have hlin : HasDerivAt (fun τ => τ * XS S + s * YS S) (XS S) t := by
          simpa using ((hasDerivAt_id t).mul_const (XS S)).add_const (s * YS S)
        simpa [mul_assoc] using (hlin.exp).const_mul (pS S)
      exact HasDerivAt.fun_sum hterm
    exact hE_deriv.log (hE_pos t s).ne'
  -- 1D HasDerivAt of s ↦ D1 t s, and its derivative is ≤ 0 by elemSymm_cov_nonpos
  have hD1_anti : ∀ t, Antitone (fun s => D1 t s) := by
    intro t
    have hderiv_D1 : ∀ s, HasDerivAt (fun σ => D1 t σ)
        (((∑ S ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ S, w t s i) * XS S * YS S) * E t s -
          N t s * (∑ T ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ T, w t s i) * YS T)) /
          (E t s) ^ 2) s := by
      intro s
      have hN_deriv : HasDerivAt (fun σ => N t σ)
          (∑ S ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ S, w t s i) * XS S * YS S) s := by
        refine HasDerivAt.fun_sum fun S _ => ?_
        have hfun : (fun σ => (∏ i ∈ S, w t σ i) * XS S) =
            (fun σ => (pS S * XS S) * Real.exp (t * XS S + σ * YS S)) :=
          funext fun σ => by rw [hw_prod t σ S]; ring
        rw [hfun, hw_prod t s S]
        have hlin : HasDerivAt (fun σ => t * XS S + σ * YS S) (YS S) s := by
          simpa using ((hasDerivAt_id s).mul_const (YS S)).const_add (t * XS S)
        have h1 := (hlin.exp).const_mul (pS S * XS S)
        exact h1.congr_deriv (by ring)
      have hE_deriv : HasDerivAt (fun σ => E t σ)
          (∑ T ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ T, w t s i) * YS T) s := by
        refine HasDerivAt.fun_sum fun T _ => ?_
        have hfun : (fun σ => ∏ i ∈ T, w t σ i) = (fun σ => pS T * Real.exp (t * XS T + σ * YS T)) :=
          funext fun σ => hw_prod t σ T
        rw [hfun, hw_prod t s T]
        have hlin : HasDerivAt (fun σ => t * XS T + σ * YS T) (YS T) s := by
          simpa using ((hasDerivAt_id s).mul_const (YS T)).const_add (t * XS T)
        simpa [mul_assoc] using (hlin.exp).const_mul (pS T)
      exact hN_deriv.div hE_deriv (hE_pos t s).ne'
    refine antitone_of_deriv_nonpos (fun s => (hderiv_D1 s).differentiableAt) fun s => ?_
    rw [(hderiv_D1 s).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (elemSymm_cov_nonpos hd (hw_pos t s) hx_anti hy_mono) (sq_nonneg _)
  -- Hence t ↦ Φ t 1 - Φ t 0 is antitone on ℝ
  have hΦ_diff_anti : Antitone (fun t => Φ t 1 - Φ t 0) := by
    have hderiv_diff : ∀ t, HasDerivAt (fun τ => Φ τ 1 - Φ τ 0) (D1 t 1 - D1 t 0) t :=
      fun t => (hderiv_Φ t 1).sub (hderiv_Φ t 0)
    refine antitone_of_deriv_nonpos (fun t => (hderiv_diff t).differentiableAt) fun t => ?_
    rw [(hderiv_diff t).deriv]
    exact sub_nonpos.mpr (hD1_anti t (zero_le_one : (0 : ℝ) ≤ 1))
  have hlog_ineq : Φ 0 0 + Φ 1 1 ≤ Φ 1 0 + Φ 0 1 := by
    have h := hΦ_diff_anti (zero_le_one : (0 : ℝ) ≤ 1)
    linarith
  have hexp_ineq := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_add, Real.exp_add] at hexp_ineq
  dsimp [Φ] at hexp_ineq
  rw [Real.exp_log (hE_pos 0 0), Real.exp_log (hE_pos 1 1),
    Real.exp_log (hE_pos 1 0), Real.exp_log (hE_pos 0 1)] at hexp_ineq
  have hw00 : w 0 0 = a := funext fun i => by simp [w]
  have hw10 : w 1 0 = fun i => a i * u i := funext fun i => by simp [w, x, Real.exp_log (hu i)]
  have hw01 : w 0 1 = fun i => a i * v i := funext fun i => by simp [w, y, Real.exp_log (hv i)]
  have hw11 : w 1 1 = fun i => a i * u i * v i := funext fun i => by
    simp [w, x, y, Real.exp_add, Real.exp_log (hu i), Real.exp_log (hv i), mul_assoc]
  simpa [E, hw00, hw10, hw01, hw11] using hexp_ineq

/-- 3-line zero-calculus tangent-line convexity of `t ↦ t ^ (-c)` (`c > 0`, `t > 0`, `M > 0`). -/
lemma rpow_neg_tangent_ge {t M c : ℝ} (ht : 0 < t) (hM : 0 < M) (hc : 0 < c) :
    M ^ (-c) - c * M ^ (-c - 1) * (t - M) ≤ t ^ (-c) := by
  have hr : 0 < t / M := div_pos ht hM
  have hlog : Real.log (t / M) ≤ t / M - 1 := Real.log_le_sub_one_of_pos hr
  have h1 : 1 - c * (t / M - 1) ≤ (t / M) ^ (-c) := by
    have hlin : -c * (t / M - 1) ≤ Real.log (t / M) * (-c) := by nlinarith
    have hexp : 1 + Real.log (t / M) * (-c) ≤ Real.exp (Real.log (t / M) * (-c)) := by
      linarith [Real.add_one_le_exp (Real.log (t / M) * (-c))]
    rw [← Real.rpow_def_of_pos hr] at hexp
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hM.le (-c))
  have hrhs : M ^ (-c) * (t / M) ^ (-c) = t ^ (-c) := by
    rw [← Real.mul_rpow hM.le hr.le, mul_div_cancel₀ t hM.ne']
  have hlhs : M ^ (-c) * (1 - c * (t / M - 1)) = M ^ (-c) - c * M ^ (-c - 1) * (t - M) := by
    have hMsub : M ^ (-c - 1) = M ^ (-c) / M := by
      rw [Real.rpow_sub hM, Real.rpow_one]
    rw [hMsub]; field_simp [hM.ne']
  linarith

/-- Core positive-weight combinatorial bound powering `weighted_elemSymm_homog_p1` (Steps 2–4):
    Jensen for `t ↦ t^{-2ε/d}` + `rayleigh_elemSymm_antitone` + `maclaurin_elemSymm`. -/
lemma weightedElemSymm_combinatorial_bound {k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k)
    {b : Fin k → ℝ} (hb_pos : ∀ j, 0 < b j) (hb_anti : Antitone b)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let β : ℝ := 2 - 2 * ε / (d : ℝ)
    let Ed : ℝ := elemSymm d b
    let Esub : Fin k → ℝ := fun j => elemSymmOn (univ.erase j) (d - 1) b
    (Ed ^ (d - 1)) ^ (-(2 * ε / (d : ℝ))) *
      ∑ S ∈ (univ : Finset (Fin k)).powersetCard d, (∏ j ∈ S, b j) ^ β ≤
    ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (2 * ε / (d : ℝ)) *
      ∑ S ∈ (univ : Finset (Fin k)).powersetCard d,
        (∏ j ∈ S, b j) ^ β * (∏ j ∈ S, Esub j) ^ (-(2 * ε / (d : ℝ))) := by
  intro β Ed Esub
  set c : ℝ := 2 * ε / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le1 : c ≤ 1 := by
    dsimp [c]; rw [div_le_one hd_pos]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hβ_ge1 : 1 ≤ β := by dsimp [β]; linarith
  have hEd_pos : 0 < Ed := elemSymmOn_pos (by simpa using hdk) (fun j _ => hb_pos j)
  have hEsub_pos : ∀ j : Fin k, 0 < Esub j := fun j => by
    refine elemSymmOn_pos ?_ (fun r _ => hb_pos r)
    rw [Finset.card_erase_of_mem (mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
  -- Monotonicity of Esub: i ≤ j → Esub i ≤ Esub j
  have hEsub_mono : Monotone Esub := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hne : i ≠ j := ne_of_lt hlt
      rcases eq_or_lt_of_le hd with rfl | hd_gt1
      · simp [Esub, elemSymmOn_zero]
      · set U : Finset (Fin k) := (univ.erase i).erase j
        have hiU : i ∉ U := by simp [U]
        have hjU : j ∉ U := by simp [U]
        have hUi : insert i U = univ.erase j := by
          ext r; simp only [U, mem_insert, mem_erase, mem_univ, and_true]
          constructor
          · rintro (rfl | ⟨hrj, _⟩); exact hne; exact hrj
          · intro hrj; by_cases hri : r = i; exact Or.inl hri; exact Or.inr ⟨hrj, hri⟩
        have hUj : insert j U = univ.erase i := Finset.insert_erase (mem_erase.mpr ⟨hne.symm, mem_univ j⟩)
        set r := d - 2
        have hdr : d - 1 = r + 1 := by omega
        dsimp [Esub]
        rw [hdr, ← hUi, ← hUj, elemSymmOn_insert_succ hiU r b, elemSymmOn_insert_succ hjU r b]
        have hbi_ge : b j ≤ b i := hb_anti hij
        have heU_nn : 0 ≤ elemSymmOn U r b := elemSymmOn_nonneg fun t _ => (hb_pos t).le
        nlinarith
  -- Step 1: Jensen via tangent line at M := (∑ w_S * t_S) / (∑ w_S)
  set wS : Finset (Fin k) → ℝ := fun S => (∏ j ∈ S, b j) ^ β
  set tS : Finset (Fin k) → ℝ := fun S => ∏ j ∈ S, Esub j
  have hwS_pos : ∀ S ∈ (univ : Finset (Fin k)).powersetCard d, 0 < wS S := fun S _ =>
    Real.rpow_pos_of_pos (Finset.prod_pos fun j _ => hb_pos j) _
  have htS_pos : ∀ S ∈ (univ : Finset (Fin k)).powersetCard d, 0 < tS S := fun S _ =>
    Finset.prod_pos fun j _ => hEsub_pos j
  have hPne : ((univ : Finset (Fin k)).powersetCard d).Nonempty := by
    obtain ⟨T, hT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin k))) (by simpa using hdk)
    exact ⟨T, mem_powersetCard.mpr hT⟩
  set Wtot : ℝ := ∑ S ∈ (univ : Finset (Fin k)).powersetCard d, wS S
  set Tnum : ℝ := ∑ S ∈ (univ : Finset (Fin k)).powersetCard d, wS S * tS S
  have hWtot_pos : 0 < Wtot := Finset.sum_pos hwS_pos hPne
  have hTnum_pos : 0 < Tnum := Finset.sum_pos (fun S hS => mul_pos (hwS_pos S hS) (htS_pos S hS)) hPne
  set M : ℝ := Tnum / Wtot
  have hM_pos : 0 < M := div_pos hTnum_pos hWtot_pos
  have hjensen : Wtot * M ^ (-c) ≤ ∑ S ∈ (univ : Finset (Fin k)).powersetCard d, wS S * (tS S) ^ (-c) := by
    have hpt : ∀ S ∈ (univ : Finset (Fin k)).powersetCard d,
        wS S * (M ^ (-c) - c * M ^ (-c - 1) * (tS S - M)) ≤ wS S * (tS S) ^ (-c) := fun S hS =>
      mul_le_mul_of_nonneg_left (rpow_neg_tangent_ge (htS_pos S hS) hM_pos hc_pos) (hwS_pos S hS).le
    have hsum := sum_le_sum hpt
    have hlhs_eq : ∑ S ∈ (univ : Finset (Fin k)).powersetCard d,
        wS S * (M ^ (-c) - c * M ^ (-c - 1) * (tS S - M)) = Wtot * M ^ (-c) := by
      have hterm : ∀ S ∈ (univ : Finset (Fin k)).powersetCard d,
          wS S * (M ^ (-c) - c * M ^ (-c - 1) * (tS S - M)) =
          wS S * M ^ (-c) - c * M ^ (-c - 1) * (wS S * tS S) + (c * M ^ (-c - 1) * M) * wS S :=
        fun _ _ => by ring
      rw [sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← sum_mul, ← mul_sum, ← mul_sum]
      change Wtot * M ^ (-c) - c * M ^ (-c - 1) * Tnum + c * M ^ (-c - 1) * M * Wtot = Wtot * M ^ (-c)
      have hMW : M * Wtot = Tnum := div_mul_cancel₀ Tnum hWtot_pos.ne'
      calc Wtot * M ^ (-c) - c * M ^ (-c - 1) * Tnum + c * M ^ (-c - 1) * M * Wtot
          = Wtot * M ^ (-c) - c * M ^ (-c - 1) * Tnum + c * M ^ (-c - 1) * (M * Wtot) := by ring
        _ = Wtot * M ^ (-c) := by rw [hMW]; ring
    linarith
  -- Step 2: Rayleigh anti-monotone correlation bounds Tnum * Ed ≤ Wtot * elemSymm d (b * Esub)
  let u : Fin k → ℝ := fun j => (b j) ^ (β - 1)
  have hu_pos : ∀ j, 0 < u j := fun j => Real.rpow_pos_of_pos (hb_pos j) _
  have hu_anti : Antitone u := fun i j hij =>
    Real.rpow_le_rpow (hb_pos j).le (hb_anti hij) (by linarith)
  have hray := rayleigh_elemSymm_antitone hd hdk hb_pos hu_pos hEsub_pos hu_anti hEsub_mono
  have heu_eq : elemSymm d (fun j => b j * u j) = Wtot := by
    unfold elemSymm; dsimp [Wtot, wS, u]
    refine sum_congr rfl fun S _ => ?_
    have hpt : ∀ j ∈ S, b j * (b j) ^ (β - 1) = (b j) ^ β := fun j _ => by
      conv_lhs => arg 1; rw [← Real.rpow_one (b j)]
      rw [← Real.rpow_add (hb_pos j)]; congr 1; ring
    rw [Finset.prod_congr rfl hpt, Real.finsetProd_rpow S b (fun j _ => (hb_pos j).le) β]
  have heuv_eq : elemSymm d (fun j => b j * u j * Esub j) = Tnum := by
    unfold elemSymm; dsimp [Tnum, wS, tS, u]
    refine sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    have hpt : ∀ j ∈ S, b j * (b j) ^ (β - 1) = (b j) ^ β := fun j _ => by
      conv_lhs => arg 1; rw [← Real.rpow_one (b j)]
      rw [← Real.rpow_add (hb_pos j)]; congr 1; ring
    rw [Finset.prod_congr rfl hpt, Real.finsetProd_rpow S b (fun j _ => (hb_pos j).le) β]
  rw [heu_eq, heuv_eq] at hray
  -- Step 3: Maclaurin on z j := b j * Esub j (with ∑ z j = d * Ed)
  have hsum_z : ∑ j : Fin k, b j * Esub j = (d : ℝ) * Ed := by
    have hterm : ∀ j : Fin k, b j * Esub j =
        ∑ S ∈ (univ : Finset (Fin k)).powersetCard d, if j ∈ S then ∏ r ∈ S, b r else 0 := by
      intro j
      have hd_eq : d = (d - 1) + 1 := by omega
      have h1 : elemSymmOn (insert j (univ.erase j)) ((d - 1) + 1) b =
          elemSymmOn (univ.erase j) ((d - 1) + 1) b + b j * elemSymmOn (univ.erase j) (d - 1) b :=
        elemSymmOn_insert_succ (notMem_erase j univ) (d - 1) b
      rw [Finset.insert_erase (mem_univ j), ← hd_eq] at h1
      have h2 : elemSymmOn (univ : Finset (Fin k)) d b =
          (∑ S ∈ (univ : Finset (Fin k)).powersetCard d, if j ∈ S then ∏ r ∈ S, b r else 0) +
          (∑ S ∈ (univ : Finset (Fin k)).powersetCard d, if j ∉ S then ∏ r ∈ S, b r else 0) := by
        unfold elemSymmOn; rw [← Finset.sum_add_distrib]
        exact sum_congr rfl fun S _ => by split_ifs <;> ring
      have h3 : (∑ S ∈ (univ : Finset (Fin k)).powersetCard d, if j ∉ S then ∏ r ∈ S, b r else 0) =
          elemSymmOn (univ.erase j) d b := by
        rw [← sum_filter]
        have hfilt : ((univ : Finset (Fin k)).powersetCard d).filter (fun S => j ∉ S) =
            (univ.erase j).powersetCard d := by
          ext S; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
          constructor
          · rintro ⟨hcard, hjS⟩
            exact ⟨fun r hr => mem_erase.mpr ⟨fun heq => hjS (heq ▸ hr), mem_univ r⟩, hcard⟩
          · rintro ⟨hsub, hcard⟩
            exact ⟨hcard, fun hjS => (mem_erase.mp (hsub hjS)).1 rfl⟩
        rw [hfilt]; rfl
      dsimp [Esub]; linarith
    rw [sum_congr rfl (fun j _ => hterm j), sum_comm]
    unfold Ed elemSymm; rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [← sum_filter]
    have hfilt : univ.filter (fun j : Fin k => j ∈ S) = S := by ext j; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, (mem_powersetCard.mp hS).2]
  have hmac : elemSymm d (fun j => b j * Esub j) ≤ ((d : ℝ) ^ d / (d.factorial : ℝ)) * Ed ^ d := by
    have hm := maclaurin_elemSymm (d := d) (fun j => mul_nonneg (hb_pos j).le (hEsub_pos j).le)
    rw [hsum_z, mul_pow] at hm
    calc elemSymm d (fun j => b j * Esub j)
        ≤ (d : ℝ) ^ d * Ed ^ d / (d.factorial : ℝ) := hm
      _ = ((d : ℝ) ^ d / (d.factorial : ℝ)) * Ed ^ d := by ring
  -- Combine Steps 2 & 3: M ≤ (d^d / d!) * Ed^{d - 1}
  have hM_le : M ≤ ((d : ℝ) ^ d / (d.factorial : ℝ)) * Ed ^ (d - 1) := by
    have h1 : Ed * Tnum ≤ Wtot * (((d : ℝ) ^ d / (d.factorial : ℝ)) * Ed ^ d) :=
      le_trans hray (mul_le_mul_of_nonneg_left hmac hWtot_pos.le)
    have hEd_pow : Ed ^ d = Ed * Ed ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    rw [hEd_pow] at h1
    have h2 : Tnum ≤ Wtot * (((d : ℝ) ^ d / (d.factorial : ℝ)) * Ed ^ (d - 1)) :=
      le_of_mul_le_mul_left (by linarith) hEd_pos
    exact (div_le_iff₀ hWtot_pos).mpr (by linarith)
  -- Raise M ≤ (d^d / d!) * Ed^{d - 1} to -c < 0 and combine with hjensen
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hdd_pos : 0 < (d : ℝ) ^ d / (d.factorial : ℝ) := div_pos (pow_pos hd_pos d) hfac_pos
  have hpow_ge : (((d : ℝ) ^ d / (d.factorial : ℝ)) * Ed ^ (d - 1)) ^ (-c) ≤ M ^ (-c) :=
    Real.rpow_le_rpow_of_nonpos hM_pos hM_le (by linarith)
  rw [Real.mul_rpow hdd_pos.le (pow_nonneg hEd_pos.le _)] at hpow_ge
  have hcomb : ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (-c) * ((Ed ^ (d - 1)) ^ (-c) * Wtot) ≤
      ∑ S ∈ (univ : Finset (Fin k)).powersetCard d, wS S * (tS S) ^ (-c) := by
    have h1 := mul_le_mul_of_nonneg_left hpow_ge hWtot_pos.le
    calc ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (-c) * ((Ed ^ (d - 1)) ^ (-c) * Wtot)
        = Wtot * (((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (-c) * (Ed ^ (d - 1)) ^ (-c)) := by ring
      _ ≤ Wtot * M ^ (-c) := h1
      _ ≤ ∑ S ∈ (univ : Finset (Fin k)).powersetCard d, wS S * (tS S) ^ (-c) := hjensen
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg hdd_pos.le c)
  have hcancel : ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ c * ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (-c) = 1 := by
    rw [← Real.rpow_add hdd_pos, add_neg_cancel, Real.rpow_zero]
  calc (Ed ^ (d - 1)) ^ (-c) * Wtot
      = (((d : ℝ) ^ d / (d.factorial : ℝ)) ^ c * ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (-c)) *
          ((Ed ^ (d - 1)) ^ (-c) * Wtot) := by rw [hcancel, one_mul]
    _ = ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ c *
          (((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (-c) * ((Ed ^ (d - 1)) ^ (-c) * Wtot)) := by ring
    _ ≤ ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ c *
          ∑ S ∈ (univ : Finset (Fin k)).powersetCard d, wS S * (tS S) ^ (-c) := hmul

/-- Orthonormality of Walsh characters `𝔼[χ_T χ_S] = 1_{T = S}`. -/
lemma walsh_ortho {n : ℕ} (T S : Finset (Fin n)) :
    GrossLSICut.expect (fun x : Cube n => walsh T x * walsh S x) = if T = S then 1 else 0 := by
  by_cases hTS : T = S
  · subst hTS; rw [if_pos rfl]
    have hpt : ∀ x : Cube n, walsh T x * walsh T x = 1 := fun x => by
      unfold walsh; rw [← Finset.prod_mul_distrib]
      have h1 : ∀ i ∈ T, bitSign (x i) * bitSign (x i) = 1 := fun i _ => by cases x i <;> simp [bitSign]
      rw [Finset.prod_congr rfl h1, Finset.prod_const_one]
    rw [GrossLSICut.expect_congr hpt, GrossLSICut.expect_const]
  · rw [if_neg hTS]
    have hex : ∃ i : Fin n, (i ∈ T ∧ i ∉ S) ∨ (i ∉ T ∧ i ∈ S) := by
      by_contra hall
      apply hTS; ext i
      constructor
      · intro hi; by_contra hnot; exact hall ⟨i, Or.inl ⟨hi, hnot⟩⟩
      · intro hi; by_contra hnot; exact hall ⟨i, Or.inr ⟨hnot, hi⟩⟩
    obtain ⟨i, hi⟩ := hex
    have hwalsh_notMem : ∀ {U : Finset (Fin n)}, i ∉ U → ∀ x : Cube n, walsh U (flipCoord x i) = walsh U x := by
      intro U hU x; unfold walsh
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun heq => hU (heq ▸ hj)
      simp [flipCoord, hne]
    have hneg : GrossLSICut.expect (fun x : Cube n => walsh T x * walsh S x) =
        -GrossLSICut.expect (fun x : Cube n => walsh T x * walsh S x) := by
      conv_lhs => rw [← expect_flipCoord i]
      rw [← expect_neg]
      refine GrossLSICut.expect_congr fun x => ?_
      rcases hi with ⟨hT, hS⟩ | ⟨hT, hS⟩
      · rw [walsh_flipCoord_mem hT x, hwalsh_notMem hS x]; ring
      · rw [hwalsh_notMem hT x, walsh_flipCoord_mem hS x]; ring
    linarith

/-- Weighted elementary symmetric polynomial `g(x) = λ e_d(a₁ x₁, ..., a_m x_m)` on `Cube m`. -/
noncomputable def weightedElemSymm {m : ℕ} (d : ℕ) (lam : ℝ) (a : Fin m → ℝ) (x : Cube m) : ℝ :=
  lam * ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ S, a i) * walsh S x

lemma fourierCoeff_weightedElemSymm {m : ℕ} (d : ℕ) (lam : ℝ) (a : Fin m → ℝ) (S : Finset (Fin m)) :
    GrossLSICut.fourierCoeff (weightedElemSymm d lam a) S =
      if S.card = d then lam * ∏ i ∈ S, a i else 0 := by
  unfold GrossLSICut.fourierCoeff weightedElemSymm
  have hpt : ∀ x : Cube m,
      (lam * ∑ T ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ T, a i) * walsh T x) * walsh S x =
      ∑ T ∈ (univ : Finset (Fin m)).powersetCard d, (lam * ∏ i ∈ T, a i) * (walsh T x * walsh S x) := by
    intro x; rw [Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl fun T _ => by ring
  rw [GrossLSICut.expect_congr hpt, expect_finset_sum]
  have hterm : ∀ T ∈ (univ : Finset (Fin m)).powersetCard d,
      GrossLSICut.expect (fun x : Cube m => (lam * ∏ i ∈ T, a i) * (walsh T x * walsh S x)) =
      if T = S then lam * ∏ i ∈ T, a i else 0 := by
    intro T _
    rw [expect_const_mul, walsh_ortho T S]
    split_ifs <;> ring
  rw [sum_congr rfl hterm]
  by_cases hcard : S.card = d
  · rw [if_pos hcard]
    have hSmem : S ∈ (univ : Finset (Fin m)).powersetCard d := mem_powersetCard.mpr ⟨subset_univ S, hcard⟩
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS; simp [hTS]
    · intro h; exact absurd hSmem h
  · rw [if_neg hcard]
    refine sum_eq_zero fun T hT => ?_
    have hTS : T ≠ S := fun heq => hcard (heq ▸ (mem_powersetCard.mp hT).2)
    simp [hTS]

lemma isHomog_weightedElemSymm {m : ℕ} (d : ℕ) (lam : ℝ) (a : Fin m → ℝ) :
    IsHomog d (weightedElemSymm d lam a) := fun S hS => by
  rw [fourierCoeff_weightedElemSymm, if_neg hS]

/-- Pointwise `L^∞` bound on coordinate derivatives of `weightedElemSymm` for non-negative `a`. -/
lemma abs_deriv_weightedElemSymm_le {m d : ℕ} (hd : 1 ≤ d) (lam : ℝ) {a : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (i : Fin m) (x : Cube m) :
    |GrossLSICut.deriv i (weightedElemSymm d lam a) x| ≤
      |lam| * a i * elemSymmOn (univ.erase i) (d - 1) a := by
  have hrew : |GrossLSICut.deriv i (weightedElemSymm d lam a) x| =
      |partialDeriv i (weightedElemSymm d lam a) x| := (abs_partialDeriv i _ x).symm
  rw [hrew, partialDeriv_eq_sum_homog (isHomog_weightedElemSymm d lam a) i x]
  calc |∑ S ∈ (univ : Finset (Fin m)).powersetCard d,
          if i ∈ S then GrossLSICut.fourierCoeff (weightedElemSymm d lam a) S * walsh (S.erase i) x else 0|
      ≤ ∑ S ∈ (univ : Finset (Fin m)).powersetCard d,
          |if i ∈ S then GrossLSICut.fourierCoeff (weightedElemSymm d lam a) S * walsh (S.erase i) x else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ (univ : Finset (Fin m)).powersetCard d,
          if i ∈ S then |lam| * ∏ k ∈ S, a k else 0 := by
        refine sum_congr rfl fun S hS => ?_
        split_ifs with hi
        · rw [fourierCoeff_weightedElemSymm, if_pos (mem_powersetCard.mp hS).2, abs_mul, abs_mul]
          have hwalsh_abs : |walsh (S.erase i) x| = 1 := by
            unfold walsh
            rw [Finset.abs_prod]
            have h1 : ∀ j ∈ S.erase i, |bitSign (x j)| = 1 := fun j _ => by cases x j <;> simp [bitSign]
            rw [Finset.prod_congr rfl h1, Finset.prod_const_one]
          rw [hwalsh_abs, mul_one, abs_of_nonneg (Finset.prod_nonneg fun k _ => ha k)]
        · simp
    _ = |lam| * a i * elemSymmOn (univ.erase i) (d - 1) a := by
        have hpull : ∀ S ∈ (univ : Finset (Fin m)).powersetCard d,
            (if i ∈ S then |lam| * ∏ k ∈ S, a k else 0) =
            |lam| * (if i ∈ S then ∏ k ∈ S, a k else 0) := fun S _ => by split_ifs <;> ring
        rw [sum_congr rfl hpull, ← mul_sum, mul_assoc]
        congr 1
        have hd_eq : d = (d - 1) + 1 := by omega
        have h1 : elemSymmOn (insert i (univ.erase i)) ((d - 1) + 1) a =
            elemSymmOn (univ.erase i) ((d - 1) + 1) a + a i * elemSymmOn (univ.erase i) (d - 1) a :=
          elemSymmOn_insert_succ (notMem_erase i univ) (d - 1) a
        rw [Finset.insert_erase (mem_univ i), ← hd_eq] at h1
        have h2 : elemSymmOn (univ : Finset (Fin m)) d a =
            (∑ S ∈ (univ : Finset (Fin m)).powersetCard d, if i ∈ S then ∏ k ∈ S, a k else 0) +
            (∑ S ∈ (univ : Finset (Fin m)).powersetCard d, if i ∉ S then ∏ k ∈ S, a k else 0) := by
          unfold elemSymmOn; rw [← Finset.sum_add_distrib]
          exact sum_congr rfl fun S _ => by split_ifs <;> ring
        have h3 : (∑ S ∈ (univ : Finset (Fin m)).powersetCard d, if i ∉ S then ∏ k ∈ S, a k else 0) =
            elemSymmOn (univ.erase i) d a := by
          rw [← sum_filter]
          have hfilt : ((univ : Finset (Fin m)).powersetCard d).filter (fun S => i ∉ S) =
              (univ.erase i).powersetCard d := by
            ext S; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
            constructor
            · rintro ⟨hcard, hiS⟩
              exact ⟨fun r hr => mem_erase.mpr ⟨fun heq => hiS (heq ▸ hr), mem_univ r⟩, hcard⟩
            · rintro ⟨hsub, hcard⟩
              exact ⟨hcard, fun hiS => (mem_erase.mp (hsub hiS)).1 rfl⟩
          rw [hfilt]; rfl
        linarith

/-- Positive-weight antitone core of `weighted_elemSymm_homog_p1` (`a ≥ 0` and `Antitone a`). -/
lemma weighted_elemSymm_homog_p1_antitone {m d : ℕ} (hd : 1 ≤ d) {lam : ℝ} {a : Fin m → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (ha_anti : Antitone a)
    (hinf : ∀ x : Cube m, |weightedElemSymm d lam a x| ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∑ S ∈ (univ : Finset (Fin m)).powersetCard d,
        |GrossLSICut.fourierCoeff (weightedElemSymm d lam a) S| ^ (2 - 2 * ε / (d : ℝ)) ≤
      ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (2 * ε / (d : ℝ)) * (1 / (d : ℝ)) *
        derivEnergy (2 - 2 * ε) (weightedElemSymm d lam a) := by
  set g := weightedElemSymm d lam a
  set p : ℝ := 2 - 2 * ε
  set c : ℝ := 2 * ε / (d : ℝ)
  set β : ℝ := 2 - c
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hβ_pos : 0 < β := by
    have : c ≤ 1 := by
      dsimp [c]; rw [div_le_one hd_pos]
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    dsimp [β]; linarith
  set Ed : ℝ := elemSymm d a
  have hEd_nn : 0 ≤ Ed := elemSymmOn_nonneg fun i _ => ha_nn i
  -- Degenerate case: lam = 0 or Ed = 0 → all Fourier coefficients vanish
  by_cases hdeg : |lam| * Ed = 0
  · have hLHS0 : ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, |GrossLSICut.fourierCoeff g S| ^ β = 0 := by
      refine sum_eq_zero fun S hS => ?_
      rw [fourierCoeff_weightedElemSymm, if_pos (mem_powersetCard.mp hS).2, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun i _ => ha_nn i)]
      rcases mul_eq_zero.mp hdeg with hlam0 | hEd0
      · rw [hlam0, zero_mul, Real.zero_rpow hβ_pos.ne']
      · have hprod0 : ∏ i ∈ S, a i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun T _ => Finset.prod_nonneg fun i _ => ha_nn i).mp hEd0 S hS
        rw [hprod0, mul_zero, Real.zero_rpow hβ_pos.ne']
    rw [hLHS0]
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)) ?_
    unfold derivEnergy; exact sum_nonneg fun i _ => lpPow_nonneg p _
  -- Non-degenerate case: |lam| > 0 and Ed > 0, and |lam| * Ed ≤ 1
  have hlam_pos : 0 < |lam| := lt_of_le_of_ne (abs_nonneg lam) (fun h => hdeg (by rw [← h, zero_mul]))
  have hEd_pos : 0 < Ed := lt_of_le_of_ne hEd_nn (fun h => hdeg (by rw [← h, mul_zero]))
  have hM_le1 : |lam| * Ed ≤ 1 := by
    have h0 := hinf (fun _ => false)
    have hg0 : g (fun _ => false) = lam * Ed := by
      unfold g weightedElemSymm Ed elemSymm
      congr 1
      refine sum_congr rfl fun S _ => ?_
      have hwf : walsh S (fun _ => false) = 1 := by
        unfold walsh; simp [bitSign]
      rw [hwf, mul_one]
    rw [hg0, abs_mul, abs_of_nonneg hEd_nn] at h0
    exact h0
  -- Step 1: Pointwise derivative floor + Parseval + AM-GM
  set Esub : Fin m → ℝ := fun i => elemSymmOn (univ.erase i) (d - 1) a
  set μ : Fin m → ℝ := fun i => |lam| * a i * Esub i
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i =>
    mul_nonneg (mul_nonneg hlam_pos.le (ha_nn i)) (elemSymmOn_nonneg fun j _ => ha_nn j)
  have hderiv_floor : ∀ i : Fin m, (μ i) ^ (-(2 * ε)) * (l2Norm (GrossLSICut.deriv i g)) ^ 2 ≤
      lpPow p (GrossLSICut.deriv i g) := by
    intro i
    rcases eq_or_lt_of_le (hμ_nn i) with hμ0 | hμ_pos
    · have hpt0 : ∀ x : Cube m, GrossLSICut.deriv i g x = 0 := fun x => by
        have h := abs_deriv_weightedElemSymm_le hd lam ha_nn i x
        exact abs_eq_zero.mp (le_antisymm (le_trans h hμ0.symm.le) (abs_nonneg _))
      have hl20 : (l2Norm (GrossLSICut.deriv i g)) ^ 2 = 0 := by
        rw [l2Norm_sq, GrossLSICut.expect_congr (fun x => show (GrossLSICut.deriv i g x) ^ 2 = (0 : ℝ) by rw [hpt0 x]; norm_num),
          GrossLSICut.expect_const]
      rw [hl20, mul_zero]; exact lpPow_nonneg p _
    · rw [l2Norm_sq]; unfold lpPow
      rw [← expect_const_mul]
      refine expect_mono fun x => ?_
      have habs_le : |GrossLSICut.deriv i g x| ≤ μ i := abs_deriv_weightedElemSymm_le hd lam ha_nn i x
      rcases eq_or_lt_of_le (abs_nonneg (GrossLSICut.deriv i g x)) with h0 | hpos
      · have hx0 : GrossLSICut.deriv i g x = 0 := abs_eq_zero.mp h0.symm
        rw [hx0]; simp [Real.zero_rpow hp_pos.ne']
      · have hpow : (μ i) ^ (-(2 * ε)) ≤ |GrossLSICut.deriv i g x| ^ (-(2 * ε)) :=
          Real.rpow_le_rpow_of_nonpos hpos habs_le (by linarith)
        have hmul := mul_le_mul_of_nonneg_right hpow (sq_nonneg (GrossLSICut.deriv i g x))
        refine le_trans hmul (le_of_eq ?_)
        have h2 : (GrossLSICut.deriv i g x) ^ 2 = |GrossLSICut.deriv i g x| ^ (2 : ℝ) := by
          rw [Real.rpow_two, sq_abs]
        rw [h2, ← Real.rpow_add hpos]; congr 1; dsimp [p]; ring
  have hstep1 :
      |lam| ^ p * ∑ S ∈ (univ : Finset (Fin m)).powersetCard d,
        (∏ i ∈ S, a i) ^ β * (∏ i ∈ S, Esub i) ^ (-c) ≤
      (1 / (d : ℝ)) * derivEnergy p g := by
    have hpt_amgm : ∀ S ∈ (univ : Finset (Fin m)).powersetCard d,
        |lam| ^ p * ((∏ i ∈ S, a i) ^ β * (∏ i ∈ S, Esub i) ^ (-c)) ≤
        (GrossLSICut.fourierCoeff g S) ^ 2 * ((1 / (d : ℝ)) * ∑ i ∈ S, (μ i) ^ (-(2 * ε))) := by
      intro S hS
      by_cases hp0 : ∏ i ∈ S, a i = 0
      · rw [hp0, Real.zero_rpow hβ_pos.ne', zero_mul, mul_zero]
        exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
          (sum_nonneg fun i _ => Real.rpow_nonneg (hμ_nn i) _))
      · have hai_pos : ∀ i ∈ S, 0 < a i := fun i hi =>
          lt_of_le_of_ne (ha_nn i) (fun h => hp0 (Finset.prod_eq_zero hi h.symm))
        have hEsub_pos_S : ∀ i ∈ S, 0 < Esub i := fun i hi => by
          have hEr : S.erase i ∈ (univ.erase i).powersetCard (d - 1) := by
            rw [mem_powersetCard]
            exact ⟨fun j hj => mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ j⟩,
              by rw [card_erase_of_mem hi, (mem_powersetCard.mp hS).2]⟩
          unfold Esub elemSymmOn
          calc (0 : ℝ) < ∏ j ∈ S.erase i, a j := Finset.prod_pos fun j hj => hai_pos j (mem_erase.mp hj).2
            _ ≤ ∑ T ∈ (univ.erase i).powersetCard (d - 1), ∏ j ∈ T, a j :=
                single_le_sum (f := fun T => ∏ j ∈ T, a j) (fun T _ => Finset.prod_nonneg fun j _ => ha_nn j) hEr
        have hμ_pos_S : ∀ i ∈ S, 0 < μ i := fun i hi =>
          mul_pos (mul_pos hlam_pos (hai_pos i hi)) (hEsub_pos_S i hi)
        have hSne : S.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hS).2]; omega)
        have hcard : (S.card : ℝ) = (d : ℝ) := by exact_mod_cast (mem_powersetCard.mp hS).2
        have ham := finset_amgm_rpow hSne (x := fun i => (μ i) ^ (-(2 * ε)))
          (fun i hi => Real.rpow_pos_of_pos (hμ_pos_S i hi) _)
        rw [hcard] at ham
        have hprod_eq : (∏ i ∈ S, (μ i) ^ (-(2 * ε))) ^ (1 / (d : ℝ)) =
            |lam| ^ (-(2 * ε)) * (∏ i ∈ S, a i) ^ (-c) * (∏ i ∈ S, Esub i) ^ (-c) := by
          rw [Real.finsetProd_rpow S μ (fun i hi => (hμ_pos_S i hi).le) (-(2 * ε)),
            ← Real.rpow_mul (Finset.prod_nonneg fun i hi => (hμ_pos_S i hi).le)]
          have hexp : -(2 * ε) * (1 / (d : ℝ)) = -c := by dsimp [c]; ring
          rw [hexp]
          have hμ_prod : ∏ i ∈ S, μ i = |lam| ^ d * (∏ i ∈ S, a i) * (∏ i ∈ S, Esub i) := by
            dsimp [μ]
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
              (mem_powersetCard.mp hS).2]
          rw [hμ_prod, Real.mul_rpow (mul_nonneg (pow_nonneg hlam_pos.le d) (Finset.prod_nonneg fun i hi => (hai_pos i hi).le))
              (Finset.prod_nonneg fun i hi => (hEsub_pos_S i hi).le),
            Real.mul_rpow (pow_nonneg hlam_pos.le d) (Finset.prod_nonneg fun i hi => (hai_pos i hi).le),
            ← Real.rpow_natCast |lam| d, ← Real.rpow_mul hlam_pos.le]
          have hdc : (d : ℝ) * (-c) = -(2 * ε) := by dsimp [c]; field_simp [hd_pos.ne']
          rw [hdc]
        rw [hprod_eq] at ham
        have hfc_sq : (GrossLSICut.fourierCoeff g S) ^ 2 = |lam| ^ (2 : ℝ) * (∏ i ∈ S, a i) ^ (2 : ℝ) := by
          rw [fourierCoeff_weightedElemSymm, if_pos (mem_powersetCard.mp hS).2, mul_pow,
            ← sq_abs lam, Real.rpow_two, Real.rpow_two]
        have hm := mul_le_mul_of_nonneg_left ham (sq_nonneg (GrossLSICut.fourierCoeff g S))
        refine le_trans (le_of_eq ?_) hm
        rw [hfc_sq]
        have hlam_comb : |lam| ^ (2 : ℝ) * |lam| ^ (-(2 * ε)) = |lam| ^ p := by
          rw [← Real.rpow_add hlam_pos]; congr 1
        have ha_comb : (∏ i ∈ S, a i) ^ (2 : ℝ) * (∏ i ∈ S, a i) ^ (-c) = (∏ i ∈ S, a i) ^ β := by
          rw [← Real.rpow_add (Finset.prod_pos hai_pos)]; congr 1
        calc |lam| ^ p * ((∏ i ∈ S, a i) ^ β * (∏ i ∈ S, Esub i) ^ (-c))
            = (|lam| ^ (2 : ℝ) * |lam| ^ (-(2 * ε))) *
                (((∏ i ∈ S, a i) ^ (2 : ℝ) * (∏ i ∈ S, a i) ^ (-c)) * (∏ i ∈ S, Esub i) ^ (-c)) := by
              rw [hlam_comb, ha_comb]
          _ = |lam| ^ (2 : ℝ) * (∏ i ∈ S, a i) ^ (2 : ℝ) *
                (|lam| ^ (-(2 * ε)) * (∏ i ∈ S, a i) ^ (-c) * (∏ i ∈ S, Esub i) ^ (-c)) := by ring
    calc |lam| ^ p * ∑ S ∈ (univ : Finset (Fin m)).powersetCard d,
            (∏ i ∈ S, a i) ^ β * (∏ i ∈ S, Esub i) ^ (-c)
        = ∑ S ∈ (univ : Finset (Fin m)).powersetCard d,
            |lam| ^ p * ((∏ i ∈ S, a i) ^ β * (∏ i ∈ S, Esub i) ^ (-c)) := mul_sum _ _ _
      _ ≤ ∑ S ∈ (univ : Finset (Fin m)).powersetCard d,
            (GrossLSICut.fourierCoeff g S) ^ 2 * ((1 / (d : ℝ)) * ∑ i ∈ S, (μ i) ^ (-(2 * ε))) :=
          sum_le_sum hpt_amgm
      _ = (1 / (d : ℝ)) * ∑ i : Fin m, (μ i) ^ (-(2 * ε)) * (l2Norm (GrossLSICut.deriv i g)) ^ 2 := by
          have h1 : ∀ S ∈ (univ : Finset (Fin m)).powersetCard d,
              (GrossLSICut.fourierCoeff g S) ^ 2 * ((1 / (d : ℝ)) * ∑ i ∈ S, (μ i) ^ (-(2 * ε))) =
              (1 / (d : ℝ)) * ∑ i : Fin m,
                (μ i) ^ (-(2 * ε)) * (if i ∈ S then (GrossLSICut.fourierCoeff g S) ^ 2 else 0) := by
            intro S _
            rw [← mul_assoc, mul_comm ((GrossLSICut.fourierCoeff g S) ^ 2), mul_assoc]
            congr 1
            have hfilt : univ.filter (fun i : Fin m => i ∈ S) = S := by ext i; simp
            have hsum_eq : ∑ i ∈ S, (μ i) ^ (-(2 * ε)) =
                ∑ i : Fin m, if i ∈ S then (μ i) ^ (-(2 * ε)) else 0 := by
              rw [← sum_filter, hfilt]
            rw [hsum_eq, mul_sum]
            exact sum_congr rfl fun i _ => by split_ifs <;> ring
          rw [sum_congr rfl h1, ← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_sum, l2Norm_deriv_sq_eq_sum_homog (isHomog_weightedElemSymm d lam a) i]
      _ ≤ (1 / (d : ℝ)) * derivEnergy p g := by
          unfold derivEnergy
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hderiv_floor i) (by positivity)
  -- Step 2: Restrict to the k positive coordinates (initial prefix of Fin m since a is antitone!)
  let P : Finset (Fin m) := univ.filter (fun i : Fin m => 0 < a i)
  set k : ℕ := P.card
  have hP_prefix : ∀ i : Fin m, i ∈ P ↔ i.val < k := by
    have hP_down : ∀ i j : Fin m, j ∈ P → i ≤ j → i ∈ P := fun i j hj hij =>
      mem_filter.mpr ⟨mem_univ i, lt_of_lt_of_le (mem_filter.mp hj).2 (ha_anti hij)⟩
    intro i
    constructor
    · intro hi
      have hsub : (univ.filter (fun r : Fin m => r ≤ i)) ⊆ P := fun r hr =>
        hP_down r i hi (mem_filter.mp hr).2
      have hcard_le : (univ.filter (fun r : Fin m => r ≤ i)).card ≤ k := card_le_card hsub
      have hcard_eq : (univ.filter (fun r : Fin m => r ≤ i)).card = i.val + 1 := by
        have hbij : (univ.filter (fun r : Fin m => r ≤ i)) =
            (Finset.range (i.val + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext r; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
          constructor
          · intro hr
            refine ⟨r.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hr), ?_⟩
            exact Fin.ext rfl
          · rintro ⟨v, hv, rfl⟩; exact Nat.le_of_lt_succ (Finset.mem_range.mp hv)
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro x y h; exact Subtype.ext (congrArg Fin.val h)
      omega
    · intro hik
      by_contra hnot
      have hsub : P ⊆ univ.filter (fun r : Fin m => r < i) := by
        intro r hr
        refine mem_filter.mpr ⟨mem_univ r, ?_⟩
        by_contra hge
        exact hnot (hP_down i r hr (le_of_not_gt hge))
      have hcard_le : k ≤ (univ.filter (fun r : Fin m => r < i)).card := card_le_card hsub
      have hcard_eq : (univ.filter (fun r : Fin m => r < i)).card = i.val := by
        have hbij : (univ.filter (fun r : Fin m => r < i)) =
            (Finset.range i.val).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext r; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
          constructor
          · intro hr; exact ⟨r.val, Finset.mem_range.mpr hr, Fin.ext rfl⟩
          · rintro ⟨v, hv, rfl⟩; exact Finset.mem_range.mp hv
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro x y h; exact Subtype.ext (congrArg Fin.val h)
      omega
  have hkm : k ≤ m := by
    calc k = P.card := rfl
      _ ≤ (univ : Finset (Fin m)).card := card_le_card (subset_univ P)
      _ = m := by simp
  have hdk : d ≤ k := by
    by_contra hlt
    have hEd0 : Ed = 0 := by
      unfold Ed elemSymm
      refine sum_eq_zero fun S hS => ?_
      have hnotSub : ¬(S ⊆ P) := fun hsub => by
        have : d ≤ k := by rw [← (mem_powersetCard.mp hS).2]; exact card_le_card hsub
        omega
      obtain ⟨i, hiS, hiP⟩ := Finset.not_subset.mp hnotSub
      have hai0 : a i = 0 := le_antisymm (not_lt.mp fun hpos => hiP (mem_filter.mpr ⟨mem_univ i, hpos⟩)) (ha_nn i)
      exact Finset.prod_eq_zero hiS hai0
    linarith
  let emb : Fin k ↪ Fin m := Fin.castLEEmb hkm
  let b : Fin k → ℝ := fun j => a (emb j)
  have hb_pos : ∀ j : Fin k, 0 < b j := fun j =>
    (mem_filter.mp ((hP_prefix (emb j)).mpr j.isLt)).2
  have hb_anti : Antitone b := fun i j hij => ha_anti hij
  -- Sums over powersetCard d of Fin m agree with sums over powersetCard d of Fin k (zero terms vanish)
  have hEd_eq : Ed = elemSymm d b := by
    unfold Ed elemSymm
    have hsub_sum : ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, ∏ i ∈ S, a i =
        ∑ S ∈ P.powersetCard d, ∏ i ∈ S, a i := by
      symm
      refine sum_subset (Finset.powersetCard_mono (subset_univ P)) fun S hS hSP => ?_
      have hnotSub : ¬(S ⊆ P) := fun hsub => hSP (mem_powersetCard.mpr ⟨hsub, (mem_powersetCard.mp hS).2⟩)
      obtain ⟨i, hiS, hiP⟩ := Finset.not_subset.mp hnotSub
      exact Finset.prod_eq_zero hiS (le_antisymm (not_lt.mp fun h => hiP (mem_filter.mpr ⟨mem_univ i, h⟩)) (ha_nn i))
    rw [hsub_sum]
    have hPmap : P = (univ : Finset (Fin k)).map emb := by
      ext i; simp only [mem_map, mem_univ, true_and, hP_prefix]
      constructor
      · intro hik; exact ⟨⟨i.val, hik⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [hPmap]
    refine Finset.sum_bij (fun S _ => univ.filter (fun j : Fin k => emb j ∈ S)) ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_powersetCard] at hS ⊢
      refine ⟨subset_univ _, ?_⟩
      have hmap : (univ.filter (fun j : Fin k => emb j ∈ S)).map emb = S := by
        ext i; simp only [mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hiS
          obtain ⟨j, _, rfl⟩ := mem_map.mp (hS.1 hiS)
          exact ⟨j, hiS, rfl⟩
      rw [← Finset.card_map emb, hmap, hS.2]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 : (univ.filter (fun j : Fin k => emb j ∈ S₁)).map emb = S₁ := by
        ext i; simp only [mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨j, hj, hji⟩ => hji ▸ hj, fun hi => by obtain ⟨j, _, rfl⟩ := mem_map.mp ((mem_powersetCard.mp hS₁).1 hi); exact ⟨j, hi, rfl⟩⟩
      have h2 : (univ.filter (fun j : Fin k => emb j ∈ S₂)).map emb = S₂ := by
        ext i; simp only [mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨j, hj, hji⟩ => hji ▸ hj, fun hi => by obtain ⟨j, _, rfl⟩ := mem_map.mp ((mem_powersetCard.mp hS₂).1 hi); exact ⟨j, hi, rfl⟩⟩
      rw [← h1, ← h2, hEq]
    · intro T hT
      refine ⟨T.map emb, ?_, ?_⟩
      · rw [mem_powersetCard] at hT ⊢
        exact ⟨Finset.map_subset_map.mpr (subset_univ T), by rw [Finset.card_map, hT.2]⟩
      · ext j; simp
    · intro S hS
      have hmap : (univ.filter (fun j : Fin k => emb j ∈ S)).map emb = S := by
        ext i; simp only [mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨j, hj, hji⟩ => hji ▸ hj, fun hi => by obtain ⟨j, _, rfl⟩ := mem_map.mp ((mem_powersetCard.mp hS).1 hi); exact ⟨j, hi, rfl⟩⟩
      conv_lhs => rw [← hmap]
      rw [Finset.prod_map]
  have hEsub_eq : ∀ j : Fin k, Esub (emb j) = elemSymmOn (univ.erase j) (d - 1) b := by
    intro j
    unfold Esub elemSymmOn
    have hsub_sum : ∑ T ∈ (univ.erase (emb j)).powersetCard (d - 1), ∏ r ∈ T, a r =
        ∑ T ∈ (P.erase (emb j)).powersetCard (d - 1), ∏ r ∈ T, a r := by
      symm
      refine sum_subset (Finset.powersetCard_mono (Finset.erase_subset_erase _ (subset_univ P))) fun T hT hTP => ?_
      have hnotSub : ¬(T ⊆ P.erase (emb j)) := fun hsub =>
        hTP (mem_powersetCard.mpr ⟨hsub, (mem_powersetCard.mp hT).2⟩)
      obtain ⟨r, hrT, hrP⟩ := Finset.not_subset.mp hnotSub
      have hrne : r ≠ emb j := (mem_erase.mp ((mem_powersetCard.mp hT).1 hrT)).1
      have hrNotP : r ∉ P := fun h => hrP (mem_erase.mpr ⟨hrne, h⟩)
      exact Finset.prod_eq_zero hrT (le_antisymm (not_lt.mp fun h => hrNotP (mem_filter.mpr ⟨mem_univ r, h⟩)) (ha_nn r))
    rw [hsub_sum]
    have hPmap : P.erase (emb j) = (univ.erase j).map emb := by
      ext i; simp only [mem_erase, mem_map, mem_univ, and_true, hP_prefix]
      constructor
      · rintro ⟨hne, hik⟩; exact ⟨⟨i.val, hik⟩, fun heq => hne (by simpa [emb] using congrArg emb heq), Fin.ext rfl⟩
      · rintro ⟨r, hrj, rfl⟩; exact ⟨fun heq => hrj (emb.injective heq), r.isLt⟩
    rw [hPmap]
    refine Finset.sum_bij (fun T _ => univ.filter (fun r : Fin k => emb r ∈ T)) ?_ ?_ ?_ ?_
    · intro T hT
      rw [mem_powersetCard] at hT ⊢
      have hmap : (univ.filter (fun r : Fin k => emb r ∈ T)).map emb = T := by
        ext i; simp only [mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨r, hr, hri⟩ => hri ▸ hr, fun hi => by obtain ⟨r, _, rfl⟩ := mem_map.mp (hT.1 hi); exact ⟨r, hi, rfl⟩⟩
      refine ⟨fun r hr => mem_erase.mpr ⟨fun heq => ?_, mem_univ r⟩, by rw [← Finset.card_map emb, hmap, hT.2]⟩
      subst heq
      obtain ⟨s, hs, hse⟩ := mem_map.mp (hT.1 (mem_filter.mp hr).2)
      exact (mem_erase.mp hs).1 (emb.injective hse)
    · intro T₁ hT₁ T₂ hT₂ hEq
      have h1 : (univ.filter (fun r : Fin k => emb r ∈ T₁)).map emb = T₁ := by
        ext i; simp only [mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨r, hr, hri⟩ => hri ▸ hr, fun hi => by obtain ⟨r, _, rfl⟩ := mem_map.mp ((mem_powersetCard.mp hT₁).1 hi); exact ⟨r, hi, rfl⟩⟩
      have h2 : (univ.filter (fun r : Fin k => emb r ∈ T₂)).map emb = T₂ := by
        ext i; simp only [mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨r, hr, hri⟩ => hri ▸ hr, fun hi => by obtain ⟨r, _, rfl⟩ := mem_map.mp ((mem_powersetCard.mp hT₂).1 hi); exact ⟨r, hi, rfl⟩⟩
      rw [← h1, ← h2, hEq]
    · intro U hU
      refine ⟨U.map emb, ?_, ?_⟩
      · rw [mem_powersetCard] at hU ⊢
        exact ⟨Finset.map_subset_map.mpr hU.1, by rw [Finset.card_map, hU.2]⟩
      · ext r; simp
    · intro T hT
      have hmap : (univ.filter (fun r : Fin k => emb r ∈ T)).map emb = T := by
        ext i; simp only [mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨r, hr, hri⟩ => hri ▸ hr, fun hi => by obtain ⟨r, _, rfl⟩ := mem_map.mp ((mem_powersetCard.mp hT).1 hi); exact ⟨r, hi, rfl⟩⟩
      conv_lhs => rw [← hmap]
      rw [Finset.prod_map]
  -- Biject both Fin m sums to Fin k sums
  have hsum_lhs_eq : ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ S, a i) ^ β =
      ∑ T ∈ (univ : Finset (Fin k)).powersetCard d, (∏ j ∈ T, b j) ^ β := by
    have hsub_sum : ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ S, a i) ^ β =
        ∑ S ∈ P.powersetCard d, (∏ i ∈ S, a i) ^ β := by
      symm
      refine sum_subset (Finset.powersetCard_mono (subset_univ P)) fun S hS hSP => ?_
      have hnotSub : ¬(S ⊆ P) := fun hsub => hSP (mem_powersetCard.mpr ⟨hsub, (mem_powersetCard.mp hS).2⟩)
      obtain ⟨i, hiS, hiP⟩ := Finset.not_subset.mp hnotSub
      rw [Finset.prod_eq_zero hiS (le_antisymm (not_lt.mp fun h => hiP (mem_filter.mpr ⟨mem_univ i, h⟩)) (ha_nn i)),
        Real.zero_rpow hβ_pos.ne']
    rw [hsub_sum]
    have hPmap : P = (univ : Finset (Fin k)).map emb := by
      ext i; simp only [mem_map, mem_univ, true_and, hP_prefix]
      exact ⟨fun hik => ⟨⟨i.val, hik⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hPmap]
    symm
    refine Finset.sum_bij (fun T _ => T.map emb) ?_ ?_ ?_ ?_
    · intro T hT; rw [mem_powersetCard] at hT ⊢
      exact ⟨Finset.map_subset_map.mpr (subset_univ T), by rw [Finset.card_map, hT.2]⟩
    · intro T₁ _ T₂ _ hEq; ext j
      have : emb j ∈ T₁.map emb ↔ emb j ∈ T₂.map emb := by rw [hEq]
      simpa using this
    · intro S hS
      refine ⟨univ.filter (fun j : Fin k => emb j ∈ S), ?_, ?_⟩
      · rw [mem_powersetCard] at hS ⊢
        have hmap : (univ.filter (fun j : Fin k => emb j ∈ S)).map emb = S := by
          ext i; simp only [mem_map, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨j, hj, hji⟩ => hji ▸ hj, fun hi => by obtain ⟨j, _, rfl⟩ := mem_map.mp (hS.1 hi); exact ⟨j, hi, rfl⟩⟩
        exact ⟨subset_univ _, by rw [← Finset.card_map emb, hmap, hS.2]⟩
      · ext i; simp only [mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨j, hj, hji⟩ => hji ▸ hj, fun hi => by obtain ⟨j, _, rfl⟩ := mem_map.mp ((mem_powersetCard.mp hS).1 hi); exact ⟨j, hi, rfl⟩⟩
    · intro T _; rw [Finset.prod_map]
  have hsum_rhs_eq :
      ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ S, a i) ^ β * (∏ i ∈ S, Esub i) ^ (-c) =
      ∑ T ∈ (univ : Finset (Fin k)).powersetCard d,
        (∏ j ∈ T, b j) ^ β * (∏ j ∈ T, elemSymmOn (univ.erase j) (d - 1) b) ^ (-c) := by
    have hsub_sum :
        ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ S, a i) ^ β * (∏ i ∈ S, Esub i) ^ (-c) =
        ∑ S ∈ P.powersetCard d, (∏ i ∈ S, a i) ^ β * (∏ i ∈ S, Esub i) ^ (-c) := by
      symm
      refine sum_subset (Finset.powersetCard_mono (subset_univ P)) fun S hS hSP => ?_
      have hnotSub : ¬(S ⊆ P) := fun hsub => hSP (mem_powersetCard.mpr ⟨hsub, (mem_powersetCard.mp hS).2⟩)
      obtain ⟨i, hiS, hiP⟩ := Finset.not_subset.mp hnotSub
      rw [Finset.prod_eq_zero hiS (le_antisymm (not_lt.mp fun h => hiP (mem_filter.mpr ⟨mem_univ i, h⟩)) (ha_nn i)),
        Real.zero_rpow hβ_pos.ne', zero_mul]
    rw [hsub_sum]
    have hPmap : P = (univ : Finset (Fin k)).map emb := by
      ext i; simp only [mem_map, mem_univ, true_and, hP_prefix]
      exact ⟨fun hik => ⟨⟨i.val, hik⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hPmap]
    symm
    refine Finset.sum_bij (fun T _ => T.map emb) ?_ ?_ ?_ ?_
    · intro T hT; rw [mem_powersetCard] at hT ⊢
      exact ⟨Finset.map_subset_map.mpr (subset_univ T), by rw [Finset.card_map, hT.2]⟩
    · intro T₁ _ T₂ _ hEq; ext j
      have : emb j ∈ T₁.map emb ↔ emb j ∈ T₂.map emb := by rw [hEq]
      simpa using this
    · intro S hS
      refine ⟨univ.filter (fun j : Fin k => emb j ∈ S), ?_, ?_⟩
      · rw [mem_powersetCard] at hS ⊢
        have hmap : (univ.filter (fun j : Fin k => emb j ∈ S)).map emb = S := by
          ext i; simp only [mem_map, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨j, hj, hji⟩ => hji ▸ hj, fun hi => by obtain ⟨j, _, rfl⟩ := mem_map.mp (hS.1 hi); exact ⟨j, hi, rfl⟩⟩
        exact ⟨subset_univ _, by rw [← Finset.card_map emb, hmap, hS.2]⟩
      · ext i; simp only [mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨j, hj, hji⟩ => hji ▸ hj, fun hi => by obtain ⟨j, _, rfl⟩ := mem_map.mp ((mem_powersetCard.mp hS).1 hi); exact ⟨j, hi, rfl⟩⟩
    · intro T _
      rw [Finset.prod_map, Finset.prod_map]
      congr 2
      exact Finset.prod_congr rfl fun j _ => (hEsub_eq j).symm
  -- Step 3: Compare |lam|^β ≤ |lam|^p * (Ed^{d-1})^{-c} (from |lam| * Ed ≤ 1) and apply combinatorial bound
  have hlam_bound : |lam| ^ β ≤ |lam| ^ p * (Ed ^ (d - 1)) ^ (-c) := by
    have hM_pow : (|lam| * Ed) ^ β ≤ (|lam| * Ed) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge (mul_pos hlam_pos hEd_pos) hM_le1 (by
        dsimp [β, p, c]
        have : 2 * ε / (d : ℝ) ≤ 2 * ε := by
          rw [div_le_iff₀ hd_pos]
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
        linarith)
    rw [Real.mul_rpow hlam_pos.le hEd_pos.le, Real.mul_rpow hlam_pos.le hEd_pos.le] at hM_pow
    have hEd_cancel : Ed ^ p * Ed ^ (-β) = (Ed ^ (d - 1)) ^ (-c) := by
      rw [← Real.rpow_add hEd_pos, ← Real.rpow_natCast Ed (d - 1), ← Real.rpow_mul hEd_pos.le]
      congr 1
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
      rw [hcast]; dsimp [p, β, c]; field_simp [hd_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_right hM_pow (Real.rpow_nonneg hEd_pos.le (-β))
    have h1 : Ed ^ β * Ed ^ (-β) = 1 := by rw [← Real.rpow_add hEd_pos, add_neg_cancel, Real.rpow_zero]
    calc |lam| ^ β = |lam| ^ β * (Ed ^ β * Ed ^ (-β)) := by rw [h1, mul_one]
      _ = (|lam| ^ β * Ed ^ β) * Ed ^ (-β) := by ring
      _ ≤ (|lam| ^ p * Ed ^ p) * Ed ^ (-β) := hmul
      _ = |lam| ^ p * (Ed ^ p * Ed ^ (-β)) := by ring
      _ = |lam| ^ p * (Ed ^ (d - 1)) ^ (-c) := by rw [hEd_cancel]
  have hcomb := weightedElemSymm_combinatorial_bound hd hdk hb_pos hb_anti hε0 hε1
  dsimp only at hcomb
  rw [← hEd_eq, ← hsum_lhs_eq, ← hsum_rhs_eq] at hcomb
  have hLHS_eq : ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, |GrossLSICut.fourierCoeff g S| ^ β =
      |lam| ^ β * ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ S, a i) ^ β := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [fourierCoeff_weightedElemSymm, if_pos (mem_powersetCard.mp hS).2, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun i _ => ha_nn i),
      Real.mul_rpow hlam_pos.le (Finset.prod_nonneg fun i _ => ha_nn i)]
  rw [hLHS_eq]
  calc |lam| ^ β * ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ S, a i) ^ β
      ≤ (|lam| ^ p * (Ed ^ (d - 1)) ^ (-c)) *
          ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ S, a i) ^ β :=
        mul_le_mul_of_nonneg_right hlam_bound
          (sum_nonneg fun S _ => Real.rpow_nonneg (Finset.prod_nonneg fun i _ => ha_nn i) _)
    _ = |lam| ^ p * ((Ed ^ (d - 1)) ^ (-c) *
          ∑ S ∈ (univ : Finset (Fin m)).powersetCard d, (∏ i ∈ S, a i) ^ β) := by ring
    _ ≤ |lam| ^ p * (((d : ℝ) ^ d / (d.factorial : ℝ)) ^ c *
          ∑ S ∈ (univ : Finset (Fin m)).powersetCard d,
            (∏ i ∈ S, a i) ^ β * (∏ i ∈ S, Esub i) ^ (-c)) :=
        mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg hlam_pos.le p)
    _ = ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ c *
          (|lam| ^ p * ∑ S ∈ (univ : Finset (Fin m)).powersetCard d,
            (∏ i ∈ S, a i) ^ β * (∏ i ∈ S, Esub i) ^ (-c)) := by ring
    _ ≤ ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ c * ((1 / (d : ℝ)) * derivEnergy p g) :=
        mul_le_mul_of_nonneg_left hstep1 (Real.rpow_nonneg (by positivity) c)
    _ = ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ c * (1 / (d : ℝ)) * derivEnergy p g := by ring

/-- **Weighted Elementary Symmetric Homogeneous Bound (`weighted_elemSymm_homog_p1`):**
    Zero-citation, singularity-free degree-free Homogeneous `(**)` all the way to `p = 1`
    for ALL weighted elementary symmetric polynomials `g(x) = λ e_d(a₁ x₁, ..., a_m x_m)`
    with `‖g‖_∞ ≤ 1` (arbitrary `m, d ≥ 1`, arbitrary signed weights `a : Fin m → ℝ`,
    arbitrary `lam : ℝ`, and ALL `ε ∈ (0, 1/2]`):
    1. `∑_{|S|=d} |ĝ S|^{2 - 2ε/d} ≤ (d^d / d!)^{2ε/d} * (1 / d) * derivEnergy (2 - 2ε) g`,
    2. `≤ exp(2ε) * (1 / d) * derivEnergy (2 - 2ε) g`. -/
theorem weighted_elemSymm_homog_p1 {m d : ℕ} (hd : 1 ≤ d) {lam : ℝ} {a : Fin m → ℝ}
    (hinf : ∀ x : Cube m, |weightedElemSymm d lam a x| ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (∑ S ∈ (univ : Finset (Fin m)).powersetCard d,
        |GrossLSICut.fourierCoeff (weightedElemSymm d lam a) S| ^ (2 - 2 * ε / (d : ℝ)) ≤
      ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (2 * ε / (d : ℝ)) * (1 / (d : ℝ)) *
        derivEnergy (2 - 2 * ε) (weightedElemSymm d lam a)) ∧
    (((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (2 * ε / (d : ℝ)) * (1 / (d : ℝ)) *
        derivEnergy (2 - 2 * ε) (weightedElemSymm d lam a) ≤
      Real.exp (2 * ε) * (1 / (d : ℝ)) *
        derivEnergy (2 - 2 * ε) (weightedElemSymm d lam a)) := by
  -- Step A: Combine sign flip (a i ↦ |a i|) and coordinate sort (σ : Perm (Fin m)) into a single Cube bijection!
  let sgn : Cube m := fun i => decide (a i < 0)
  let aAbs : Fin m → ℝ := fun i => |a i|
  let σ : Equiv.Perm (Fin m) := Fin.revPerm.trans (Tuple.sort aAbs)
  let a' : Fin m → ℝ := fun i => aAbs (σ i)
  have ha'_nn : ∀ i, 0 ≤ a' i := fun i => abs_nonneg _
  have ha'_anti : Antitone a' := fun i j hij => by
    dsimp [a', σ]
    exact Tuple.monotone_sort aAbs (Fin.rev_le_rev.mpr hij)
  -- Bijection φ : Cube m ≃ Cube m satisfying weightedElemSymm d lam a' x = weightedElemSymm d lam a (φ x)
  let φ : Cube m ≃ Cube m :=
    { toFun := fun x j => xor (x (σ.symm j)) (sgn j)
      invFun := fun y i => xor (y (σ i)) (sgn (σ i))
      left_inv := fun x => by
        ext i; simp only [Equiv.symm_apply_apply]
        cases x i <;> cases sgn (σ i) <;> rfl
      right_inv := fun y => by
        ext j; simp only [Equiv.apply_symm_apply]
        cases y j <;> cases sgn j <;> rfl }
  have hbit_xor : ∀ (b c : Bool), bitSign (xor b c) = bitSign b * bitSign c := by
    intro b c; cases b <;> cases c <;> simp [bitSign]
  have hsign_abs : ∀ j : Fin m, a j * bitSign (sgn j) = aAbs j := by
    intro j; dsimp [sgn, aAbs]
    by_cases hneg : a j < 0
    · simp [hneg, bitSign, abs_of_neg hneg]
    · simp [hneg, bitSign, abs_of_nonneg (not_lt.mp hneg)]
  have hg_eq : ∀ x : Cube m, weightedElemSymm d lam a' x = weightedElemSymm d lam a (φ x) := by
    intro x
    unfold weightedElemSymm
    congr 1
    refine Finset.sum_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_ ?_
    · intro S hS; rw [mem_powersetCard] at hS ⊢
      exact ⟨subset_univ _, by rw [Finset.card_map, hS.2]⟩
    · intro S₁ _ S₂ _ hEq; ext i
      have : σ i ∈ S₁.map σ.toEmbedding ↔ σ i ∈ S₂.map σ.toEmbedding := by rw [hEq]
      simpa using this
    · intro T hT
      refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
      · rw [mem_powersetCard] at hT ⊢
        exact ⟨subset_univ _, by rw [Finset.card_map, hT.2]⟩
      · ext j; simp
    · intro S _
      unfold walsh
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp [φ, a']
      rw [Equiv.symm_apply_apply, hbit_xor, ← hsign_abs (σ i)]; ring
  have hinf' : ∀ x : Cube m, |weightedElemSymm d lam a' x| ≤ 1 := fun x => by
    rw [hg_eq x]; exact hinf (φ x)
  -- LHS equality under σ + sign flip
  have hLHS_eq :
      ∑ S ∈ (univ : Finset (Fin m)).powersetCard d,
        |GrossLSICut.fourierCoeff (weightedElemSymm d lam a') S| ^ (2 - 2 * ε / (d : ℝ)) =
      ∑ T ∈ (univ : Finset (Fin m)).powersetCard d,
        |GrossLSICut.fourierCoeff (weightedElemSymm d lam a) T| ^ (2 - 2 * ε / (d : ℝ)) := by
    refine Finset.sum_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_ ?_
    · intro S hS; rw [mem_powersetCard] at hS ⊢
      exact ⟨subset_univ _, by rw [Finset.card_map, hS.2]⟩
    · intro S₁ _ S₂ _ hEq; ext i
      have : σ i ∈ S₁.map σ.toEmbedding ↔ σ i ∈ S₂.map σ.toEmbedding := by rw [hEq]
      simpa using this
    · intro T hT
      refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
      · rw [mem_powersetCard] at hT ⊢
        exact ⟨subset_univ _, by rw [Finset.card_map, hT.2]⟩
      · ext j; simp
    · intro S hS
      have hcardS : S.card = d := (mem_powersetCard.mp hS).2
      have hcardM : (S.map σ.toEmbedding).card = d := by rw [Finset.card_map, hcardS]
      rw [fourierCoeff_weightedElemSymm, if_pos hcardS, fourierCoeff_weightedElemSymm, if_pos hcardM,
        abs_mul, abs_mul, Finset.prod_map, Finset.abs_prod, Finset.abs_prod]
      congr 2
      refine Finset.prod_congr rfl fun i _ => by simp [a', aAbs]
  -- derivEnergy equality under σ + sign flip
  have hφ_flip : ∀ (x : Cube m) (i : Fin m), φ (flipCoord x i) = flipCoord (φ x) (σ i) := by
    intro x i; ext j
    dsimp [φ, flipCoord]
    by_cases hji : j = σ i
    · subst hji
      simp only [Equiv.symm_apply_apply, Function.update_self]
      cases x i <;> cases sgn (σ i) <;> rfl
    · have hne : σ.symm j ≠ i := fun heq => hji (by rw [← heq, Equiv.apply_symm_apply])
      simp only [Function.update_of_ne hne, Function.update_of_ne hji]
  have hE_eq : derivEnergy (2 - 2 * ε) (weightedElemSymm d lam a') =
      derivEnergy (2 - 2 * ε) (weightedElemSymm d lam a) := by
    unfold derivEnergy lpPow GrossLSICut.expect
    refine Finset.sum_bij (fun i _ => σ i) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => σ.injective h) (fun j _ => ⟨σ.symm j, mem_univ _, Equiv.apply_symm_apply σ j⟩) ?_
    intro i _
    congr 1
    refine Fintype.sum_equiv φ _ _ fun x => ?_
    unfold GrossLSICut.deriv
    rw [hg_eq x, hg_eq (flipCoord x i), hφ_flip x i]
  have h1 := weighted_elemSymm_homog_p1_antitone hd ha'_nn ha'_anti hinf' hε0 hε1
  rw [hLHS_eq, hE_eq] at h1
  refine ⟨h1, ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hdd_le : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (d : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hd_pos.le (d + 1)
    have hterm : (d : ℝ) ^ d / (d.factorial : ℝ) ≤
        ∑ k ∈ Finset.range (d + 1), (d : ℝ) ^ k / (k.factorial : ℝ) :=
      single_le_sum (f := fun k => (d : ℝ) ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))
    exact le_trans hterm hsum
  have hexp_le : ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (2 * ε / (d : ℝ)) ≤ Real.exp (2 * ε) := by
    have hpow := Real.rpow_le_rpow (by positivity) hdd_le (by positivity : (0 : ℝ) ≤ 2 * ε / (d : ℝ))
    rw [← Real.exp_mul] at hpow
    have hmul : (d : ℝ) * (2 * ε / (d : ℝ)) = 2 * ε := by field_simp [hd_pos.ne']
    rwa [hmul] at hpow
  have hE_nn : 0 ≤ (1 / (d : ℝ)) * derivEnergy (2 - 2 * ε) (weightedElemSymm d lam a) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => lpPow_nonneg _ _)
  calc ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (2 * ε / (d : ℝ)) * (1 / (d : ℝ)) *
        derivEnergy (2 - 2 * ε) (weightedElemSymm d lam a)
      = ((d : ℝ) ^ d / (d.factorial : ℝ)) ^ (2 * ε / (d : ℝ)) *
          ((1 / (d : ℝ)) * derivEnergy (2 - 2 * ε) (weightedElemSymm d lam a)) := by ring
    _ ≤ Real.exp (2 * ε) * ((1 / (d : ℝ)) * derivEnergy (2 - 2 * ε) (weightedElemSymm d lam a)) :=
        mul_le_mul_of_nonneg_right hexp_le hE_nn
    _ = Real.exp (2 * ε) * (1 / (d : ℝ)) * derivEnergy (2 - 2 * ε) (weightedElemSymm d lam a) := by ring

/-!
### Corollary R7-1a: Zero-Loss Disjoint Sum-Product Closure
-/

/-- Singularity-free degree-free Homogeneous `(**)` predicate with constant `C` all the way to `p = 1`. -/
def SatisfiesHomogStarStar {n : ℕ} (d : ℕ) (C : ℝ) (g : Cube n → ℝ) : Prop :=
  IsHomog d g ∧ (∀ x : Cube n, |g x| ≤ 1) ∧
  ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard d, |GrossLSICut.fourierCoeff g S| ^ (2 - 2 * ε / (d : ℝ)) ≤
      C ^ (2 * ε) * (1 / (d : ℝ)) * derivEnergy (2 - 2 * ε) g

/-- Every `‖g‖_∞ ≤ 1` weighted elementary symmetric polynomial satisfies `SatisfiesHomogStarStar d (exp 1)`. -/
lemma weightedElemSymm_satisfiesHomogStarStar {m d : ℕ} (hd : 1 ≤ d) {lam : ℝ} {a : Fin m → ℝ}
    (hinf : ∀ x : Cube m, |weightedElemSymm d lam a x| ≤ 1) :
    SatisfiesHomogStarStar d (Real.exp 1) (weightedElemSymm d lam a) := by
  refine ⟨isHomog_weightedElemSymm d lam a, hinf, ?_⟩
  intro ε hε0 hε1
  have h := weighted_elemSymm_homog_p1 hd hinf hε0 hε1
  have hexp : (Real.exp 1) ^ (2 * ε) = Real.exp (2 * ε) := by
    rw [← Real.exp_mul, one_mul]
  rw [hexp]
  exact le_trans h.1 h.2

/-- Left projection `Cube (m + k) → Cube m`. -/
def splitLeft {m k : ℕ} (z : Cube (m + k)) : Cube m := fun i => z (Fin.castAdd k i)

/-- Right projection `Cube (m + k) → Cube k`. -/
def splitRight {m k : ℕ} (z : Cube (m + k)) : Cube k := fun j => z (Fin.natAdd m j)

/-- Disjoint-variable direct sum `(g₁ ⊕ g₂)(x, y) := g₁(x) + g₂(y)`. -/
def disjointSum {m k : ℕ} (g₁ : Cube m → ℝ) (g₂ : Cube k → ℝ) (z : Cube (m + k)) : ℝ :=
  g₁ (splitLeft z) + g₂ (splitRight z)

/-- Disjoint-variable product `(g₁ ⊗ g₂)(x, y) := g₁(x) * g₂(y)`. -/
def disjointProd {m k : ℕ} (g₁ : Cube m → ℝ) (g₂ : Cube k → ℝ) (z : Cube (m + k)) : ℝ :=
  g₁ (splitLeft z) * g₂ (splitRight z)

/-- Equivalence `Cube (m + k) ≃ Cube m × Cube k`. -/
def cubeSplitEquiv (m k : ℕ) : Cube (m + k) ≃ Cube m × Cube k where
  toFun z := (splitLeft z, splitRight z)
  invFun p := Fin.addCases p.1 p.2
  left_inv z := by
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [splitLeft]
    · simp [splitRight]
  right_inv p := by
    ext i
    · simp [splitLeft]
    · simp [splitRight]

lemma expect_split_prod {m k : ℕ} (f : Cube m → ℝ) (h : Cube k → ℝ) :
    GrossLSICut.expect (fun z : Cube (m + k) => f (splitLeft z) * h (splitRight z)) =
      GrossLSICut.expect f * GrossLSICut.expect h := by
  unfold GrossLSICut.expect
  have hsum : ∑ z : Cube (m + k), f (splitLeft z) * h (splitRight z) =
      (∑ x : Cube m, f x) * (∑ y : Cube k, h y) := by
    have h1 := Fintype.sum_equiv (cubeSplitEquiv m k)
      (fun z => f (splitLeft z) * h (splitRight z)) (fun p => f p.1 * h p.2) (fun _ => rfl)
    rw [h1, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum, pow_add, div_mul_div_comm]

lemma expect_split_left {m k : ℕ} (f : Cube m → ℝ) :
    GrossLSICut.expect (fun z : Cube (m + k) => f (splitLeft z)) = GrossLSICut.expect f := by
  have h := expect_split_prod f (fun _ : Cube k => (1 : ℝ))
  simpa [GrossLSICut.expect_const] using h

lemma expect_split_right {m k : ℕ} (h : Cube k → ℝ) :
    GrossLSICut.expect (fun z : Cube (m + k) => h (splitRight z)) = GrossLSICut.expect h := by
  have h1 := expect_split_prod (fun _ : Cube m => (1 : ℝ)) h
  simpa [GrossLSICut.expect_const] using h1

/-- Left and right coordinate-set projections of `S : Finset (Fin (m + k))`. -/
def projLeft {m k : ℕ} (S : Finset (Fin (m + k))) : Finset (Fin m) :=
  univ.filter (fun i : Fin m => Fin.castAdd k i ∈ S)

def projRight {m k : ℕ} (S : Finset (Fin (m + k))) : Finset (Fin k) :=
  univ.filter (fun j : Fin k => Fin.natAdd m j ∈ S)

lemma card_eq_projLeft_add_projRight {m k : ℕ} (S : Finset (Fin (m + k))) :
    S.card = (projLeft S).card + (projRight S).card := by
  have hdisj : Disjoint ((projLeft S).map (Fin.castAddEmb k)) ((projRight S).map (Fin.natAddEmb m)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx1
    obtain ⟨j, _, hj⟩ := mem_map.mp hx2
    have := congrArg Fin.val hj
    simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hunion : S = ((projLeft S).map (Fin.castAddEmb k)) ∪ ((projRight S).map (Fin.natAddEmb m)) := by
    ext x
    simp only [mem_union, mem_map, projLeft, projRight, mem_filter, mem_univ, true_and,
      Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · constructor
      · intro h; exact Or.inl ⟨i, h, rfl⟩
      · rintro (⟨i', hi', hEq⟩ | ⟨j', _, hEq⟩)
        · exact (Fin.castAdd_injective m k hEq) ▸ hi'
        · exfalso; have := congrArg Fin.val hEq; simp at this; omega
    · constructor
      · intro h; exact Or.inr ⟨j, h, rfl⟩
      · rintro (⟨i', _, hEq⟩ | ⟨j', hj', hEq⟩)
        · exfalso; have := congrArg Fin.val hEq; simp at this; omega
        · exact (Fin.ext (by have := congrArg Fin.val hEq; simp at this; omega)) ▸ hj'
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

lemma walsh_split {m k : ℕ} (S : Finset (Fin (m + k))) (z : Cube (m + k)) :
    walsh S z = walsh (projLeft S) (splitLeft z) * walsh (projRight S) (splitRight z) := by
  have h1 : ∀ {r : ℕ} (T : Finset (Fin r)) (x : Cube r),
      walsh T x = ∏ i : Fin r, if i ∈ T then bitSign (x i) else 1 := by
    intro r T x
    unfold walsh
    rw [← Finset.prod_filter]
    congr 1; ext i; simp
  rw [h1 S z, h1 (projLeft S) (splitLeft z), h1 (projRight S) (splitRight z), Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => by simp [projLeft, splitLeft]
  · refine Finset.prod_congr rfl fun j _ => by simp [projRight, splitRight]

lemma fourierCoeff_disjointProd {m k : ℕ} (g₁ : Cube m → ℝ) (g₂ : Cube k → ℝ) (S : Finset (Fin (m + k))) :
    GrossLSICut.fourierCoeff (disjointProd g₁ g₂) S =
      GrossLSICut.fourierCoeff g₁ (projLeft S) * GrossLSICut.fourierCoeff g₂ (projRight S) := by
  unfold GrossLSICut.fourierCoeff disjointProd
  have hpt : ∀ z : Cube (m + k),
      (g₁ (splitLeft z) * g₂ (splitRight z)) * walsh S z =
      (g₁ (splitLeft z) * walsh (projLeft S) (splitLeft z)) *
        (g₂ (splitRight z) * walsh (projRight S) (splitRight z)) := by
    intro z; rw [walsh_split S z]; ring
  rw [GrossLSICut.expect_congr hpt]
  exact expect_split_prod (fun x => g₁ x * walsh (projLeft S) x) (fun y => g₂ y * walsh (projRight S) y)

lemma fourierCoeff_const_one {n : ℕ} (S : Finset (Fin n)) :
    GrossLSICut.fourierCoeff (fun _ : Cube n => (1 : ℝ)) S = if S = ∅ then 1 else 0 := by
  unfold GrossLSICut.fourierCoeff
  have hpt : ∀ x : Cube n, 1 * walsh S x = walsh S x * walsh ∅ x := fun x => by simp [walsh]
  rw [GrossLSICut.expect_congr hpt, walsh_ortho S ∅]

lemma splitLeft_flipCoord_castAdd {m k : ℕ} (z : Cube (m + k)) (i : Fin m) :
    splitLeft (flipCoord z (Fin.castAdd k i)) = flipCoord (splitLeft z) i := by
  ext r; dsimp [splitLeft, flipCoord]
  by_cases hri : r = i
  · subst hri; simp
  · have hne : Fin.castAdd k r ≠ Fin.castAdd k i := fun h => hri (Fin.castAdd_injective m k h)
    simp [splitLeft, Function.update_of_ne hne, Function.update_of_ne hri]

lemma splitRight_flipCoord_castAdd {m k : ℕ} (z : Cube (m + k)) (i : Fin m) :
    splitRight (flipCoord z (Fin.castAdd k i)) = splitRight z := by
  ext j; dsimp [splitRight, flipCoord]
  have hne : Fin.natAdd m j ≠ Fin.castAdd k i := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  simp [Function.update_of_ne hne]

lemma splitLeft_flipCoord_natAdd {m k : ℕ} (z : Cube (m + k)) (j : Fin k) :
    splitLeft (flipCoord z (Fin.natAdd m j)) = splitLeft z := by
  ext i; dsimp [splitLeft, flipCoord]
  have hne : Fin.castAdd k i ≠ Fin.natAdd m j := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  simp [Function.update_of_ne hne]

lemma splitRight_flipCoord_natAdd {m k : ℕ} (z : Cube (m + k)) (j : Fin k) :
    splitRight (flipCoord z (Fin.natAdd m j)) = flipCoord (splitRight z) j := by
  ext r; dsimp [splitRight, flipCoord]
  by_cases hrj : r = j
  · subst hrj; simp
  · have hne : Fin.natAdd m r ≠ Fin.natAdd m j := fun h => hrj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    simp [splitRight, Function.update_of_ne hne, Function.update_of_ne hrj]

/-- **Corollary R7-1a (`disjoint_sum_prod_closure`)**:
    Zero-loss closure of singularity-free Homogeneous `(**)` (all the way to `p = 1`) under:
    1. **Disjoint-variable direct sums** (`g₁ ⊕ g₂` of equal degree `d ≥ 1` with `‖g₁ ⊕ g₂‖_∞ ≤ 1`),
    2. **Disjoint-variable products** (`g₁ ⊗ g₂` of arbitrary degrees `d₁, d₂ ≥ 1`). -/
theorem disjoint_sum_prod_closure {C : ℝ} (hC : 0 ≤ C) :
    (∀ {m k d : ℕ}, 1 ≤ d → ∀ {g₁ : Cube m → ℝ} {g₂ : Cube k → ℝ},
      SatisfiesHomogStarStar d C g₁ → SatisfiesHomogStarStar d C g₂ →
      (∀ z : Cube (m + k), |disjointSum g₁ g₂ z| ≤ 1) →
      SatisfiesHomogStarStar d C (disjointSum g₁ g₂)) ∧
    (∀ {m k d₁ d₂ : ℕ}, 1 ≤ d₁ → 1 ≤ d₂ → ∀ {g₁ : Cube m → ℝ} {g₂ : Cube k → ℝ},
      SatisfiesHomogStarStar d₁ C g₁ → SatisfiesHomogStarStar d₂ C g₂ →
      SatisfiesHomogStarStar (d₁ + d₂) C (disjointProd g₁ g₂)) := by
  constructor
  · -- Part 1: Disjoint-variable direct sum closure
    intro m k d hd g₁ g₂ ⟨hg₁, _, hstar₁⟩ ⟨hg₂, _, hstar₂⟩ hinf_sum
    have hfc_sum : ∀ S : Finset (Fin (m + k)),
        GrossLSICut.fourierCoeff (disjointSum g₁ g₂) S =
        GrossLSICut.fourierCoeff g₁ (projLeft S) * (if projRight S = ∅ then 1 else 0) +
        (if projLeft S = ∅ then 1 else 0) * GrossLSICut.fourierCoeff g₂ (projRight S) := by
      intro S
      have h1 : GrossLSICut.fourierCoeff (disjointSum g₁ g₂) S =
          GrossLSICut.fourierCoeff (disjointProd g₁ (fun _ : Cube k => (1 : ℝ))) S +
          GrossLSICut.fourierCoeff (disjointProd (fun _ : Cube m => (1 : ℝ)) g₂) S := by
        unfold GrossLSICut.fourierCoeff disjointSum disjointProd
        rw [← expect_add]
        exact GrossLSICut.expect_congr fun z => by ring
      rw [h1, fourierCoeff_disjointProd, fourierCoeff_disjointProd,
        fourierCoeff_const_one, fourierCoeff_const_one]
    have hhomog : IsHomog d (disjointSum g₁ g₂) := by
      intro S hcard
      rw [hfc_sum S]
      have h1 : GrossLSICut.fourierCoeff g₁ (projLeft S) * (if projRight S = ∅ then 1 else 0) = 0 := by
        split_ifs with hR
        · have hL : (projLeft S).card ≠ d := by
            have := card_eq_projLeft_add_projRight S; rw [hR, card_empty, add_zero] at this; omega
          rw [hg₁ _ hL, zero_mul]
        · rw [mul_zero]
      have h2 : (if projLeft S = ∅ then 1 else 0) * GrossLSICut.fourierCoeff g₂ (projRight S) = 0 := by
        split_ifs with hL
        · have hR : (projRight S).card ≠ d := by
            have := card_eq_projLeft_add_projRight S; rw [hL, card_empty, zero_add] at this; omega
          rw [hg₂ _ hR, mul_zero]
        · rw [zero_mul]
      rw [h1, h2, add_zero]
    refine ⟨hhomog, hinf_sum, ?_⟩
    intro ε hε0 hε1
    set β := 2 - 2 * ε / (d : ℝ)
    have hβ_pos : 0 < β := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : 2 * ε / (d : ℝ) ≤ 1 := by
        rw [div_le_one hd_pos]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      dsimp [β]; linarith
    -- Split LHS into pure-left and pure-right subsets of cardinality d
    have hLHS_split :
        ∑ S ∈ (univ : Finset (Fin (m + k))).powersetCard d,
          |GrossLSICut.fourierCoeff (disjointSum g₁ g₂) S| ^ β =
        (∑ S₁ ∈ (univ : Finset (Fin m)).powersetCard d, |GrossLSICut.fourierCoeff g₁ S₁| ^ β) +
        (∑ S₂ ∈ (univ : Finset (Fin k)).powersetCard d, |GrossLSICut.fourierCoeff g₂ S₂| ^ β) := by
      let Lset := ((univ : Finset (Fin (m + k))).powersetCard d).filter (fun S => projRight S = ∅)
      let Rset := ((univ : Finset (Fin (m + k))).powersetCard d).filter (fun S => projLeft S = ∅)
      have hdisj : Disjoint Lset Rset := by
        rw [Finset.disjoint_left]
        intro S hL hR
        have h1 := card_eq_projLeft_add_projRight S
        rw [(mem_filter.mp hL).2, (mem_filter.mp hR).2] at h1
        simp only [card_empty, add_zero] at h1
        have h2 := (mem_powersetCard.mp (mem_filter.mp hL).1).2
        omega
      have hsub : ∑ S ∈ (univ : Finset (Fin (m + k))).powersetCard d,
            |GrossLSICut.fourierCoeff (disjointSum g₁ g₂) S| ^ β =
          ∑ S ∈ Lset ∪ Rset, |GrossLSICut.fourierCoeff (disjointSum g₁ g₂) S| ^ β := by
        symm
        refine sum_subset (Finset.union_subset (filter_subset _ _) (filter_subset _ _)) fun S hS hnot => ?_
        have hLne : projRight S ≠ ∅ := fun h => hnot (mem_union_left Rset (mem_filter.mpr ⟨hS, h⟩))
        have hRne : projLeft S ≠ ∅ := fun h => hnot (mem_union_right Lset (mem_filter.mpr ⟨hS, h⟩))
        rw [hfc_sum S, if_neg hLne, if_neg hRne]; simp [Real.zero_rpow hβ_pos.ne']
      rw [hsub, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_bij (fun S _ => projLeft S) ?_ ?_ ?_ ?_
        · intro S hS
          obtain ⟨hSd, hR0⟩ := mem_filter.mp hS
          have h1 := card_eq_projLeft_add_projRight S
          rw [hR0, card_empty, add_zero] at h1
          exact mem_powersetCard.mpr ⟨subset_univ _, by rw [← h1, (mem_powersetCard.mp hSd).2]⟩
        · intro S₁ hS₁ S₂ hS₂ hEq
          have hR1 := (mem_filter.mp hS₁).2
          have hR2 := (mem_filter.mp hS₂).2
          ext x
          refine Fin.addCases (fun i => ?_) (fun j => ?_) x
          · have : i ∈ projLeft S₁ ↔ i ∈ projLeft S₂ := by rw [hEq]
            simpa [projLeft] using this
          · have h1 : Fin.natAdd m j ∉ S₁ := fun h => by
              have : j ∈ projRight S₁ := mem_filter.mpr ⟨mem_univ j, h⟩
              rw [hR1] at this; exact notMem_empty j this
            have h2 : Fin.natAdd m j ∉ S₂ := fun h => by
              have : j ∈ projRight S₂ := mem_filter.mpr ⟨mem_univ j, h⟩
              rw [hR2] at this; exact notMem_empty j this
            simp [h1, h2]
        · intro S₁ hS₁
          refine ⟨S₁.map (Fin.castAddEmb k), ?_, ?_⟩
          · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [Finset.card_map, (mem_powersetCard.mp hS₁).2]⟩, ?_⟩
            ext j; simp only [projRight, mem_filter, mem_univ, true_and, mem_map, Fin.castAddEmb_apply,
              notMem_empty, iff_false, not_exists]
            rintro i ⟨_, hEq⟩; have := congrArg Fin.val hEq; simp at this; omega
          · ext i; simp [projLeft]
        · intro S hS
          obtain ⟨hSd, hR0⟩ := mem_filter.mp hS
          have hLne : projLeft S ≠ ∅ := fun h => by
            have h1 := card_eq_projLeft_add_projRight S
            rw [h, hR0] at h1
            simp only [card_empty, add_zero] at h1
            have h2 := (mem_powersetCard.mp hSd).2
            omega
          rw [hfc_sum S, if_pos hR0, if_neg hLne]; simp
      · refine Finset.sum_bij (fun S _ => projRight S) ?_ ?_ ?_ ?_
        · intro S hS
          obtain ⟨hSd, hL0⟩ := mem_filter.mp hS
          have h1 := card_eq_projLeft_add_projRight S
          rw [hL0, card_empty, zero_add] at h1
          exact mem_powersetCard.mpr ⟨subset_univ _, by rw [← h1, (mem_powersetCard.mp hSd).2]⟩
        · intro S₁ hS₁ S₂ hS₂ hEq
          have hL1 := (mem_filter.mp hS₁).2
          have hL2 := (mem_filter.mp hS₂).2
          ext x
          refine Fin.addCases (fun i => ?_) (fun j => ?_) x
          · have h1 : Fin.castAdd k i ∉ S₁ := fun h => by
              have : i ∈ projLeft S₁ := mem_filter.mpr ⟨mem_univ i, h⟩
              rw [hL1] at this; exact notMem_empty i this
            have h2 : Fin.castAdd k i ∉ S₂ := fun h => by
              have : i ∈ projLeft S₂ := mem_filter.mpr ⟨mem_univ i, h⟩
              rw [hL2] at this; exact notMem_empty i this
            simp [h1, h2]
          · have : j ∈ projRight S₁ ↔ j ∈ projRight S₂ := by rw [hEq]
            simpa [projRight] using this
        · intro S₂ hS₂
          refine ⟨S₂.map (Fin.natAddEmb m), ?_, ?_⟩
          · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [Finset.card_map, (mem_powersetCard.mp hS₂).2]⟩, ?_⟩
            ext i; simp only [projLeft, mem_filter, mem_univ, true_and, mem_map, Fin.natAddEmb_apply,
              notMem_empty, iff_false, not_exists]
            rintro j ⟨_, hEq⟩; have := congrArg Fin.val hEq; simp at this; omega
          · ext j; simp [projRight]
        · intro S hS
          obtain ⟨hSd, hL0⟩ := mem_filter.mp hS
          have hRne : projRight S ≠ ∅ := fun h => by
            have h1 := card_eq_projLeft_add_projRight S
            rw [h, hL0] at h1
            simp only [card_empty, add_zero] at h1
            have h2 := (mem_powersetCard.mp hSd).2
            omega
          rw [hfc_sum S, if_pos hL0, if_neg hRne]; simp
    -- derivEnergy splits additively across Fin.castAdd / Fin.natAdd
    have hE_split : derivEnergy (2 - 2 * ε) (disjointSum g₁ g₂) =
        derivEnergy (2 - 2 * ε) g₁ + derivEnergy (2 - 2 * ε) g₂ := by
      unfold derivEnergy
      rw [Fin.sum_univ_add]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        unfold lpPow
        have hpt : ∀ z : Cube (m + k), GrossLSICut.deriv (Fin.castAdd k i) (disjointSum g₁ g₂) z =
            GrossLSICut.deriv i g₁ (splitLeft z) := fun z => by
          unfold GrossLSICut.deriv disjointSum
          rw [splitLeft_flipCoord_castAdd, splitRight_flipCoord_castAdd]; ring
        rw [GrossLSICut.expect_congr (fun z => by rw [hpt z])]
        exact expect_split_left (fun x => |GrossLSICut.deriv i g₁ x| ^ (2 - 2 * ε))
      · refine sum_congr rfl fun j _ => ?_
        unfold lpPow
        have hpt : ∀ z : Cube (m + k), GrossLSICut.deriv (Fin.natAdd m j) (disjointSum g₁ g₂) z =
            GrossLSICut.deriv j g₂ (splitRight z) := fun z => by
          unfold GrossLSICut.deriv disjointSum
          rw [splitLeft_flipCoord_natAdd, splitRight_flipCoord_natAdd]; ring
        rw [GrossLSICut.expect_congr (fun z => by rw [hpt z])]
        exact expect_split_right (fun y => |GrossLSICut.deriv j g₂ y| ^ (2 - 2 * ε))
    rw [hLHS_split, hE_split]
    have h1 := hstar₁ hε0 hε1
    have h2 := hstar₂ hε0 hε1
    linarith
  · -- Part 2: Disjoint-variable product closure
    intro m k d₁ d₂ hd₁ hd₂ g₁ g₂ ⟨hg₁, hinf₁, hstar₁⟩ ⟨hg₂, hinf₂, hstar₂⟩
    have hhomog : IsHomog (d₁ + d₂) (disjointProd g₁ g₂) := by
      intro S hcard
      rw [fourierCoeff_disjointProd]
      by_cases h1 : (projLeft S).card = d₁
      · have h2 : (projRight S).card ≠ d₂ := by
          have := card_eq_projLeft_add_projRight S; omega
        rw [hg₂ _ h2, mul_zero]
      · rw [hg₁ _ h1, zero_mul]
    have hinf_prod : ∀ z : Cube (m + k), |disjointProd g₁ g₂ z| ≤ 1 := fun z => by
      unfold disjointProd; rw [abs_mul]
      calc |g₁ (splitLeft z)| * |g₂ (splitRight z)| ≤ 1 * 1 :=
            mul_le_mul (hinf₁ _) (hinf₂ _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    refine ⟨hhomog, hinf_prod, ?_⟩
    intro ε hε0 hε1
    set p : ℝ := 2 - 2 * ε
    set D : ℕ := d₁ + d₂
    set β : ℝ := 2 - 2 * ε / (D : ℝ)
    set β₁ : ℝ := 2 - 2 * ε / (d₁ : ℝ)
    set β₂ : ℝ := 2 - 2 * ε / (d₂ : ℝ)
    have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD_cast : (D : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := Nat.cast_add d₁ d₂
    have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
    have hp_pos : 0 < p := by dsimp [p]; linarith
    have hβ_pos : 0 < β := by
      have : 2 * ε / (D : ℝ) ≤ 1 := by
        rw [div_le_one hD_pos]
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
        linarith
      dsimp [β]; linarith
    -- Factor LHS(g₁ ⊗ g₂) = (∑_{|S₁|=d₁} |ĝ₁ S₁|^β) * (∑_{|S₂|=d₂} |ĝ₂ S₂|^β)
    have hLHS_prod :
        ∑ S ∈ (univ : Finset (Fin (m + k))).powersetCard D,
          |GrossLSICut.fourierCoeff (disjointProd g₁ g₂) S| ^ β =
        (∑ S₁ ∈ (univ : Finset (Fin m)).powersetCard d₁, |GrossLSICut.fourierCoeff g₁ S₁| ^ β) *
        (∑ S₂ ∈ (univ : Finset (Fin k)).powersetCard d₂, |GrossLSICut.fourierCoeff g₂ S₂| ^ β) := by
      let Good := ((univ : Finset (Fin (m + k))).powersetCard D).filter
        (fun S => (projLeft S).card = d₁ ∧ (projRight S).card = d₂)
      have hsub : ∑ S ∈ (univ : Finset (Fin (m + k))).powersetCard D,
            |GrossLSICut.fourierCoeff (disjointProd g₁ g₂) S| ^ β =
          ∑ S ∈ Good, |GrossLSICut.fourierCoeff (disjointProd g₁ g₂) S| ^ β := by
        symm
        refine sum_subset (filter_subset _ _) fun S hS hnot => ?_
        rw [fourierCoeff_disjointProd]
        by_cases h1 : (projLeft S).card = d₁
        · have h2 : (projRight S).card ≠ d₂ := fun h2 => hnot (mem_filter.mpr ⟨hS, h1, h2⟩)
          rw [hg₂ _ h2, mul_zero, abs_zero, Real.zero_rpow hβ_pos.ne']
        · rw [hg₁ _ h1, zero_mul, abs_zero, Real.zero_rpow hβ_pos.ne']
      rw [hsub, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_bij (fun S _ => (projLeft S, projRight S)) ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨_, h1, h2⟩ := mem_filter.mp hS
        exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, h1⟩,
          mem_powersetCard.mpr ⟨subset_univ _, h2⟩⟩
      · intro S₁ _ S₂ _ hEq
        have hL : projLeft S₁ = projLeft S₂ := congrArg Prod.fst hEq
        have hR : projRight S₁ = projRight S₂ := congrArg Prod.snd hEq
        ext x
        refine Fin.addCases (fun i => ?_) (fun j => ?_) x
        · have hi : i ∈ projLeft S₁ ↔ i ∈ projLeft S₂ := by rw [hL]
          simpa [projLeft] using hi
        · have hj : j ∈ projRight S₁ ↔ j ∈ projRight S₂ := by rw [hR]
          simpa [projRight] using hj
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        refine ⟨p.1.map (Fin.castAddEmb k) ∪ p.2.map (Fin.natAddEmb m), ?_, ?_⟩
        · have hL_eq : projLeft (p.1.map (Fin.castAddEmb k) ∪ p.2.map (Fin.natAddEmb m)) = p.1 := by
            ext i; simp only [projLeft, mem_filter, mem_univ, true_and, mem_union, mem_map,
              Fin.castAddEmb_apply, Fin.natAddEmb_apply]
            constructor
            · rintro (⟨i', hi', hEq⟩ | ⟨j', _, hEq⟩)
              · exact (Fin.castAdd_injective m k hEq) ▸ hi'
              · exfalso; have := congrArg Fin.val hEq; simp at this; omega
            · intro hi; exact Or.inl ⟨i, hi, rfl⟩
          have hR_eq : projRight (p.1.map (Fin.castAddEmb k) ∪ p.2.map (Fin.natAddEmb m)) = p.2 := by
            ext j; simp only [projRight, mem_filter, mem_univ, true_and, mem_union, mem_map,
              Fin.castAddEmb_apply, Fin.natAddEmb_apply]
            constructor
            · rintro (⟨i', _, hEq⟩ | ⟨j', hj', hEq⟩)
              · exfalso; have := congrArg Fin.val hEq; simp at this; omega
              · exact (Fin.ext (by have := congrArg Fin.val hEq; simp at this; omega)) ▸ hj'
            · intro hj; exact Or.inr ⟨j, hj, rfl⟩
          have hc1 := (mem_powersetCard.mp hp1).2
          have hc2 := (mem_powersetCard.mp hp2).2
          have hcard_tot := card_eq_projLeft_add_projRight (p.1.map (Fin.castAddEmb k) ∪ p.2.map (Fin.natAddEmb m))
          rw [hL_eq, hR_eq, hc1, hc2] at hcard_tot
          exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard_tot⟩, by rw [hL_eq, hc1], by rw [hR_eq, hc2]⟩
        · apply Prod.ext
          · ext i; simp only [projLeft, mem_filter, mem_univ, true_and, mem_union, mem_map,
              Fin.castAddEmb_apply, Fin.natAddEmb_apply]
            constructor
            · rintro (⟨i', hi', hEq⟩ | ⟨j', _, hEq⟩)
              · exact (Fin.castAdd_injective m k hEq) ▸ hi'
              · exfalso; have := congrArg Fin.val hEq; simp at this; omega
            · intro hi; exact Or.inl ⟨i, hi, rfl⟩
          · ext j; simp only [projRight, mem_filter, mem_univ, true_and, mem_union, mem_map,
              Fin.castAddEmb_apply, Fin.natAddEmb_apply]
            constructor
            · rintro (⟨i', _, hEq⟩ | ⟨j', hj', hEq⟩)
              · exfalso; have := congrArg Fin.val hEq; simp at this; omega
              · exact (Fin.ext (by have := congrArg Fin.val hEq; simp at this; omega)) ▸ hj'
            · intro hj; exact Or.inr ⟨j, hj, rfl⟩
      · intro S _
        rw [fourierCoeff_disjointProd, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    -- Hölder on each factor with θ₁ = d₁ / D, θ₂ = d₂ / D
    set θ₁ : ℝ := (d₁ : ℝ) / (D : ℝ)
    set θ₂ : ℝ := (d₂ : ℝ) / (D : ℝ)
    have hθ₁_pos : 0 < θ₁ := div_pos hd₁_pos hD_pos
    have hθ₂_pos : 0 < θ₂ := div_pos hd₂_pos hD_pos
    have hθ_sum : θ₁ + θ₂ = 1 := by dsimp [θ₁, θ₂]; rw [← add_div, ← hD_cast, div_self hD_pos.ne']
    have hθ₁_lt1 : θ₁ < 1 := by linarith
    have hθ₂_lt1 : θ₂ < 1 := by linarith
    have h1mθ₁ : 1 - θ₁ = θ₂ := by linarith
    have h1mθ₂ : 1 - θ₂ = θ₁ := by linarith
    have hholder_gen : ∀ {r dr : ℕ} (hdr : 1 ≤ dr) {gr : Cube r → ℝ} (hgr : IsHomog dr gr)
        (hinfr : ∀ x, |gr x| ≤ 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
        (hβeq : θ * (2 - 2 * ε / (dr : ℝ)) + (1 - θ) * 2 = β),
        ∑ S ∈ (univ : Finset (Fin r)).powersetCard dr, |GrossLSICut.fourierCoeff gr S| ^ β ≤
          (∑ S ∈ (univ : Finset (Fin r)).powersetCard dr,
              |GrossLSICut.fourierCoeff gr S| ^ (2 - 2 * ε / (dr : ℝ))) ^ θ *
            (lpPow p gr) ^ (1 - θ) := by
      intro r dr hdr gr hgr hinfr θ hθ0 hθ1 hβeq
      have hβr_pos : 0 < 2 - 2 * ε / (dr : ℝ) := by
        have hdr_pos : (0 : ℝ) < (dr : ℝ) := Nat.cast_pos.mpr (by omega)
        have : 2 * ε / (dr : ℝ) ≤ 1 := by
          rw [div_le_one hdr_pos]
          have hdr1 : (1 : ℝ) ≤ (dr : ℝ) := by exact_mod_cast hdr
          linarith
        linarith
      have hpt : ∀ S ∈ (univ : Finset (Fin r)).powersetCard dr,
          |GrossLSICut.fourierCoeff gr S| ^ β =
          (|GrossLSICut.fourierCoeff gr S| ^ (2 - 2 * ε / (dr : ℝ))) ^ θ *
            ((GrossLSICut.fourierCoeff gr S) ^ 2) ^ (1 - θ) := by
        intro S _
        rcases eq_or_lt_of_le (abs_nonneg (GrossLSICut.fourierCoeff gr S)) with h0 | hpos
        · have hf0 : GrossLSICut.fourierCoeff gr S = 0 := abs_eq_zero.mp h0.symm
          rw [hf0, abs_zero, Real.zero_rpow hβ_pos.ne', Real.zero_rpow hβr_pos.ne', Real.zero_rpow hθ0.ne', zero_mul]
        · have hsq : (GrossLSICut.fourierCoeff gr S) ^ 2 = |GrossLSICut.fourierCoeff gr S| ^ (2 : ℝ) := by
            rw [Real.rpow_two, sq_abs]
          rw [hsq, ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
          congr 1; linarith
      have hh := finset_holder_rpow ((univ : Finset (Fin r)).powersetCard dr)
        (a := fun S => |GrossLSICut.fourierCoeff gr S| ^ (2 - 2 * ε / (dr : ℝ)))
        (b := fun S => (GrossLSICut.fourierCoeff gr S) ^ 2)
        (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ => sq_nonneg _) hθ0 hθ1
      rw [← sum_congr rfl hpt, ← l2Norm_sq_eq_sum_homog hgr, l2Norm_sq] at hh
      have hl2_le_lp : GrossLSICut.expect (fun x : Cube r => (gr x) ^ 2) ≤ lpPow p gr := by
        unfold lpPow
        refine expect_mono fun x => ?_
        rcases eq_or_lt_of_le (abs_nonneg (gr x)) with h0 | hpos
        · have hx0 : gr x = 0 := abs_eq_zero.mp h0.symm
          rw [hx0]; simp [Real.zero_rpow hp_pos.ne']
        · have h2 : (gr x) ^ 2 = |gr x| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
          rw [h2]
          exact Real.rpow_le_rpow_of_exponent_ge hpos (hinfr x) (by dsimp [p]; linarith)
      exact le_trans hh (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (expect_nonneg fun _ => sq_nonneg _) hl2_le_lp (by linarith))
        (Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _))
    have hh1 := hholder_gen hd₁ hg₁ hinf₁ hθ₁_pos hθ₁_lt1 (by
      rw [h1mθ₁]; dsimp [θ₁, θ₂, β]; rw [hD_cast]; field_simp [hd₁_pos.ne', hD_pos.ne']; ring)
    have hh2 := hholder_gen hd₂ hg₂ hinf₂ hθ₂_pos hθ₂_lt1 (by
      rw [h1mθ₂]; dsimp [θ₁, θ₂, β]; rw [hD_cast]; field_simp [hd₂_pos.ne', hD_pos.ne']; ring)
    rw [h1mθ₁] at hh1; rw [h1mθ₂] at hh2
    -- Plug in hstar₁ and hstar₂
    have hE1_nn : 0 ≤ derivEnergy p g₁ := sum_nonneg fun _ _ => lpPow_nonneg _ _
    have hE2_nn : 0 ≤ derivEnergy p g₂ := sum_nonneg fun _ _ => lpPow_nonneg _ _
    have hlp1_nn : 0 ≤ lpPow p g₁ := lpPow_nonneg p g₁
    have hlp2_nn : 0 ≤ lpPow p g₂ := lpPow_nonneg p g₂
    have hC2ε_nn : 0 ≤ C ^ (2 * ε) := Real.rpow_nonneg hC _
    have hs1 := Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (hstar₁ hε0 hε1) hθ₁_pos.le
    have hs2 := Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (hstar₂ hε0 hε1) hθ₂_pos.le
    have hcomb1 : ∑ S₁ ∈ (univ : Finset (Fin m)).powersetCard d₁, |GrossLSICut.fourierCoeff g₁ S₁| ^ β ≤
        (C ^ (2 * ε) * (1 / (d₁ : ℝ)) * derivEnergy p g₁) ^ θ₁ * (lpPow p g₁) ^ θ₂ :=
      le_trans hh1 (mul_le_mul_of_nonneg_right hs1 (Real.rpow_nonneg hlp1_nn _))
    have hcomb2 : ∑ S₂ ∈ (univ : Finset (Fin k)).powersetCard d₂, |GrossLSICut.fourierCoeff g₂ S₂| ^ β ≤
        (C ^ (2 * ε) * (1 / (d₂ : ℝ)) * derivEnergy p g₂) ^ θ₂ * (lpPow p g₂) ^ θ₁ :=
      le_trans hh2 (mul_le_mul_of_nonneg_right hs2 (Real.rpow_nonneg hlp2_nn _))
    -- Multiply and apply young_rpow
    have hmul_prod :
        ∑ S ∈ (univ : Finset (Fin (m + k))).powersetCard D,
          |GrossLSICut.fourierCoeff (disjointProd g₁ g₂) S| ^ β ≤
        C ^ (2 * ε) *
          (((1 / (d₁ : ℝ)) * derivEnergy p g₁ * lpPow p g₂) ^ θ₁ *
           ((1 / (d₂ : ℝ)) * derivEnergy p g₂ * lpPow p g₁) ^ θ₂) := by
      rw [hLHS_prod]
      have hm := mul_le_mul hcomb1 hcomb2
        (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hlp1_nn _))
      refine le_trans hm (le_of_eq ?_)
      have hC_comb : (C ^ (2 * ε)) ^ θ₁ * (C ^ (2 * ε)) ^ θ₂ = C ^ (2 * ε) := by
        rcases eq_or_lt_of_le hC2ε_nn with h0 | hpos
        · rw [← h0, Real.zero_rpow hθ₁_pos.ne', zero_mul]
        · rw [← Real.rpow_add hpos, hθ_sum, Real.rpow_one]
      rw [mul_assoc (C ^ (2 * ε)), Real.mul_rpow hC2ε_nn (mul_nonneg (by positivity) hE1_nn),
        mul_assoc (C ^ (2 * ε)), Real.mul_rpow hC2ε_nn (mul_nonneg (by positivity) hE2_nn),
        Real.mul_rpow (mul_nonneg (by positivity) hE1_nn) hlp2_nn,
        Real.mul_rpow (mul_nonneg (by positivity) hE2_nn) hlp1_nn]
      calc (C ^ (2 * ε)) ^ θ₁ * ((1 / (d₁ : ℝ)) * derivEnergy p g₁) ^ θ₁ * (lpPow p g₁) ^ θ₂ *
            ((C ^ (2 * ε)) ^ θ₂ * ((1 / (d₂ : ℝ)) * derivEnergy p g₂) ^ θ₂ * (lpPow p g₂) ^ θ₁)
          = ((C ^ (2 * ε)) ^ θ₁ * (C ^ (2 * ε)) ^ θ₂) *
            ((((1 / (d₁ : ℝ)) * derivEnergy p g₁) ^ θ₁ * (lpPow p g₂) ^ θ₁) *
             (((1 / (d₂ : ℝ)) * derivEnergy p g₂) ^ θ₂ * (lpPow p g₁) ^ θ₂)) := by ring
        _ = C ^ (2 * ε) *
            ((((1 / (d₁ : ℝ)) * derivEnergy p g₁) ^ θ₁ * (lpPow p g₂) ^ θ₁) *
             (((1 / (d₂ : ℝ)) * derivEnergy p g₂) ^ θ₂ * (lpPow p g₁) ^ θ₂)) := by rw [hC_comb]
    have hyoung := young_rpow
      (u := (1 / (d₁ : ℝ)) * derivEnergy p g₁ * lpPow p g₂)
      (v := (1 / (d₂ : ℝ)) * derivEnergy p g₂ * lpPow p g₁)
      (θ := θ₁) (mul_nonneg (mul_nonneg (by positivity) hE1_nn) hlp2_nn)
      (mul_nonneg (mul_nonneg (by positivity) hE2_nn) hlp1_nn) hθ₁_pos hθ₁_lt1
    rw [h1mθ₁] at hyoung
    -- Evaluate derivEnergy p (disjointProd g₁ g₂) = derivEnergy p g₁ * lpPow p g₂ + lpPow p g₁ * derivEnergy p g₂
    have hE_prod : derivEnergy p (disjointProd g₁ g₂) =
        derivEnergy p g₁ * lpPow p g₂ + lpPow p g₁ * derivEnergy p g₂ := by
      unfold derivEnergy
      rw [Fin.sum_univ_add, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        unfold lpPow
        have hpt : ∀ z : Cube (m + k), |GrossLSICut.deriv (Fin.castAdd k i) (disjointProd g₁ g₂) z| ^ p =
            |GrossLSICut.deriv i g₁ (splitLeft z)| ^ p * |g₂ (splitRight z)| ^ p := fun z => by
          have hd_eq : GrossLSICut.deriv (Fin.castAdd k i) (disjointProd g₁ g₂) z =
              GrossLSICut.deriv i g₁ (splitLeft z) * g₂ (splitRight z) := by
            unfold GrossLSICut.deriv disjointProd
            rw [splitLeft_flipCoord_castAdd, splitRight_flipCoord_castAdd]; ring
          rw [hd_eq, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        rw [GrossLSICut.expect_congr hpt]
        exact expect_split_prod (fun x => |GrossLSICut.deriv i g₁ x| ^ p) (fun y => |g₂ y| ^ p)
      · refine sum_congr rfl fun j _ => ?_
        unfold lpPow
        have hpt : ∀ z : Cube (m + k), |GrossLSICut.deriv (Fin.natAdd m j) (disjointProd g₁ g₂) z| ^ p =
            |g₁ (splitLeft z)| ^ p * |GrossLSICut.deriv j g₂ (splitRight z)| ^ p := fun z => by
          have hd_eq : GrossLSICut.deriv (Fin.natAdd m j) (disjointProd g₁ g₂) z =
              g₁ (splitLeft z) * GrossLSICut.deriv j g₂ (splitRight z) := by
            unfold GrossLSICut.deriv disjointProd
            rw [splitLeft_flipCoord_natAdd, splitRight_flipCoord_natAdd]; ring
          rw [hd_eq, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        rw [GrossLSICut.expect_congr hpt]
        exact expect_split_prod (fun x => |g₁ x| ^ p) (fun y => |GrossLSICut.deriv j g₂ y| ^ p)
    have hlin : θ₁ * ((1 / (d₁ : ℝ)) * derivEnergy p g₁ * lpPow p g₂) +
        θ₂ * ((1 / (d₂ : ℝ)) * derivEnergy p g₂ * lpPow p g₁) =
        (1 / (D : ℝ)) * derivEnergy p (disjointProd g₁ g₂) := by
      rw [hE_prod]; dsimp [θ₁, θ₂]
      field_simp [hd₁_pos.ne', hd₂_pos.ne', hD_pos.ne']
    calc ∑ S ∈ (univ : Finset (Fin (m + k))).powersetCard D,
            |GrossLSICut.fourierCoeff (disjointProd g₁ g₂) S| ^ β
        ≤ C ^ (2 * ε) *
            (((1 / (d₁ : ℝ)) * derivEnergy p g₁ * lpPow p g₂) ^ θ₁ *
             ((1 / (d₂ : ℝ)) * derivEnergy p g₂ * lpPow p g₁) ^ θ₂) := hmul_prod
      _ ≤ C ^ (2 * ε) * (θ₁ * ((1 / (d₁ : ℝ)) * derivEnergy p g₁ * lpPow p g₂) +
            θ₂ * ((1 / (d₂ : ℝ)) * derivEnergy p g₂ * lpPow p g₁)) :=
          mul_le_mul_of_nonneg_left hyoung hC2ε_nn
      _ = C ^ (2 * ε) * (1 / (D : ℝ)) * derivEnergy p (disjointProd g₁ g₂) := by rw [hlin]; ring

end Standalone.HomogeneousDerivativeBounds

#print axioms Standalone.HomogeneousDerivativeBounds.homog_l2_deriv_bound
#print axioms Standalone.HomogeneousDerivativeBounds.homog_l2_deriv_bound_exp
#print axioms Standalone.HomogeneousDerivativeBounds.bh_1931_from_l2_deriv
#print axioms Standalone.HomogeneousDerivativeBounds.deg1_khintchine_fourth_moment
#print axioms Standalone.HomogeneousDerivativeBounds.deg2_singularity_free_p1
#print axioms Standalone.HomogeneousDerivativeBounds.primal_amgm_general_d
#print axioms Standalone.HomogeneousDerivativeBounds.deg2_polarization_deriv_l1
#print axioms Standalone.HomogeneousDerivativeBounds.deg2_spikiness_amgm
#print axioms Standalone.HomogeneousDerivativeBounds.star_leaf_clique_unbounded_refutation
#print axioms Standalone.HomogeneousDerivativeBounds.newton_elemSymm_logConcave
#print axioms Standalone.HomogeneousDerivativeBounds.rayleigh_elemSymm_antitone
#print axioms Standalone.HomogeneousDerivativeBounds.weighted_elemSymm_homog_p1
#print axioms Standalone.HomogeneousDerivativeBounds.disjoint_sum_prod_closure
