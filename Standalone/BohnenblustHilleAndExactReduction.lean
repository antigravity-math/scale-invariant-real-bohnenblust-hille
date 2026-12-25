import Standalone.NoiseSmoothedConj43AndNonBooleanR11

/-!
# Bohnenblust–Hille Bohnenblust--Hille Fourier entropy--influence, Hypergraph-Shearer hypergraph-Shearer Loomis--Whitney, All-Real Master Bridge `BH ≤ 4 LW`,
  and Unconditional All-Boolean Loomis--Whitney bound at `m = 1, 2, 3, 4` (`(5/3)^m` / `T_{√(3/5)}` Boost)

100% self-contained, zero-external-hypothesis, completely verified Lean 4.33.1 formalization
(importing ONLY `Standalone.NoiseSmoothedthe convex L1-gradient inequalityAndNonBooleanR11` and its transitive Standalone/Mathlib
dependencies; strictly `[propext, Classical.choice, Quot.sound]`, zero custom axioms):

1. **Part I — Core Functionals, Biased Hypercube Basis, & Analytic Primitives:**
   - `S12`, `laplacianL2`, `partialDeriv`, `uR`, `BH_m`, `BH`, `F_m`, `LW_r`, `LW`.
   - `biasedWalsh`, `biasedFourierCoeff`, exact biased orthonormality, Bessel bound,
     exact Beta integral `∫_0^1 q^{r-1} (1 - q)^{m-r} dq = 1 / (r * C(m, r))`, and
     Reverse Minkowski inequality for `θ ∈ (0, 1)`.
2. **Part II (2-Cube Comparison) — Exact 2-Cube Comparison & Universal `‖Lf‖₂² ≤ S_{1,2}(f)`:**
   - `thm_W1_pointwise_2cube`, `thm_W1_laplacian_le_S12`, `thm_W1_laplacian_eq_S12_boolean`.
3. **Part III (hypergraph-Shearer Loomis--Whitney & `the Blei--Loomis--Whitney lemma`) — All-Real Hypergraph-Shearer `BH_m` Reduction:**
   - `thm_A_LW_tensor`, `thm_A_LW_hypergraph_shearer`, `lemma_C1_blei_loomis_whitney`.
4. **Part IV — Unconditional All-Boolean Bohnenblust--Hille Fourier entropy--influence at `m = 1, 2, 3, 4` & All `m ≥ 3`:**
   - `thm_BH1_real` (`BH_1(f) ≤ S_{1,2}(f)`), `thm_BH1_boolean` (`BH_1(f) ≤ ‖Lf‖₂²`),
     `thm_F2_boolean`, `thm_BH2_boolean`, `thm_LW2_boolean`,
     `thm_A_BH3_boolean` (zero hypercontractivity, `4 √6`),
     `thm_A_BHm_boolean` (all `m ≥ 3`), `thm_A_BH4_boolean` (`81 √2 / 2`).
5. **Part V (Reverse-Minkowski Bridge) — All-Real Reverse-Minkowski Bridge `BH ≤ 4 LW`:**
   - `thm_A_MASTER_level_one`, `thm_A_MASTER_level`, `thm_A_MASTER_global_BH_le_4_LW`,
     `thm_A_MASTER_binomial_L2`, `thm_A_MASTER_noise_smoothed_BH` (`ρ = 1 / √3`).
6. **Part VI (One-Step Semigroup Recursion, Boolean degree-3/4 Loomis--Whitney and geometric contraction):**
   - `lemma_C2_pbiased_khintchine`, `thm_C_REC_all_real`, `thm_C_REC_endpoint_one`,
     `thm_C_LW3_boolean` (`344 √2 / 15`), `thm_C_LW4_boolean` (`512 * 2^{5/6}`),
     `thm_C_MASTER4_beats_2m` (`(3/5)^{m-4}`), `thm_C_MASTER4_noise_smoothed` (`ρ = √(3/5)`).
7. **Part VII (Bonus) — All-Real Symmetric `BH(f) ≤ n I(f) ≤ 2 S_{1,2}(f)`:**
   - `thm_real_symmetric_BH_le_2_S12`.
-/

open scoped BigOperators
open Finset Standalone.GrossLSICut Standalone.HomogeneousDerivativeBounds
  Standalone.NoiseSmoothedConj43AndNonBooleanR11

namespace Standalone.BohnenblustHilleAndExactReduction

/-! ## Part I: Core Definitions, Biased Basis, & Analytic Helpers -/

/-- `ℓ¹`-gradient `L²`-squared norm `S_{1,2}(f) = 𝔼_x[(∑_i |D_i f(x)|)^2]`. -/
noncomputable def S12 {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  expect (fun x => (∑ i : Fin n, |GrossLSICut.deriv i f x|) ^ 2)

/-- Squared `L²` norm of the discrete Laplacian: `‖L f‖₂² = 𝔼_x[(L f(x))^2]`. -/
noncomputable def laplacianL2 {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  expect (fun x => (laplacian f x) ^ 2)

/-- Reduced Fourier partial derivative `∂_R f(x) = ∑_{S ⊇ R} f̂(S) χ_{S \ R}(x)`. -/
noncomputable def partialDeriv {n : ℕ} (R : Finset (Fin n)) (f : Cube n → ℝ) : Cube n → ℝ :=
  fun x => ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => R ⊆ S),
    GrossLSICut.fourierCoeff f S * walsh (S \ R) x

/-- Noised partial derivative `u_R(q, x) = (T_{√(1-q)} ∂_R f)(x)`. -/
noncomputable def uR {n : ℕ} (q : ℝ) (R : Finset (Fin n)) (f : Cube n → ℝ) : Cube n → ℝ :=
  noiseOp (Real.sqrt (1 - q)) (partialDeriv R f)

/-- Degree-`m` Bohnenblust–Hille functional `BH_m(f) = m (m!)^{1/m} (∑_{|S|=m} |f̂(S)|^{2m/(m+1)})^{(m+1)/m}`. -/
noncomputable def BH_m {n : ℕ} (m : ℕ) (f : Cube n → ℝ) : ℝ :=
  (m : ℝ) * (m.factorial : ℝ) ^ (1 / (m : ℝ)) *
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
      |GrossLSICut.fourierCoeff f S| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^
      (((m : ℝ) + 1) / (m : ℝ))

/-- Total Bohnenblust–Hille functional `BH(f) = ∑_{m=1}^n BH_m(f)`. -/
noncomputable def BH {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, BH_m m f

/-- Averaged biased degree-`m` BH functional `F_m(q) = m (m!)^{1/m} q^m 𝔼_x[(∑_{|S|=m} |u_S(q,x)|^{2m/(m+1)})^{(m+1)/m}]`. -/
noncomputable def F_m {n : ℕ} (m : ℕ) (q : ℝ) (f : Cube n → ℝ) : ℝ :=
  (m : ℝ) * (m.factorial : ℝ) ^ (1 / (m : ℝ)) * q ^ m *
    expect (fun x =>
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        |uR q S f x| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^
        (((m : ℝ) + 1) / (m : ℝ)))

/-- Continuous integrand `F_m(q) / q` (defined with `q^{m-1}` so it is continuous on all `[0, 1]`). -/
noncomputable def F_m_div_q {n : ℕ} (m : ℕ) (q : ℝ) (f : Cube n → ℝ) : ℝ :=
  (m : ℝ) * (m.factorial : ℝ) ^ (1 / (m : ℝ)) * q ^ (m - 1) *
    expect (fun x =>
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        |uR q S f x| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^
        (((m : ℝ) + 1) / (m : ℝ)))

/-- Biased-hypercube Loomis–Whitney functional `LW_r(f) = ∫_0^1 (F_r(q) / q) dq`. -/
noncomputable def LW_r {n : ℕ} (r : ℕ) (f : Cube n → ℝ) : ℝ :=
  ∫ q in (0 : ℝ)..1, F_m_div_q r q f

/-- Total Loomis–Whitney functional `LW(f) = ∑_{r=1}^n LW_r(f)`. -/
noncomputable def LW {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 n, LW_r r f

/-- `ν_{√(1-q), x}`-orthonormal Walsh character `ψ_S^{(q, x)}(y) = ∏_{i ∈ S} (y_i - √(1-q) x_i) / √q`. -/
noncomputable def biasedWalsh {n : ℕ} (q : ℝ) (x : Cube n) (S : Finset (Fin n)) (y : Cube n) : ℝ :=
  ∏ i ∈ S, (bitSign (y i) - Real.sqrt (1 - q) * bitSign (x i)) / Real.sqrt q

/-- `ν_{√(1-q), x}`-Fourier coefficient `⟨f, ψ_S^{(q, x)}⟩_{ν_{√(1-q), x}}`. -/
noncomputable def biasedFourierCoeff {n : ℕ} (q : ℝ) (x : Cube n) (f : Cube n → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y * biasedWalsh q x S y

/-! ### Basic Expectation, Walsh, and Partial Derivative Identities -/

lemma expect_flipCoord {n : ℕ} (i : Fin n) (g : Cube n → ℝ) :
    expect (fun x => g (flipCoord x i)) = expect g := by
  unfold GrossLSICut.expect
  congr 1
  exact Fintype.sum_equiv (flipEquiv i) _ _ (fun _ => rfl)

lemma S12_nonneg {n : ℕ} (f : Cube n → ℝ) : 0 ≤ S12 f :=
  expect_nonneg fun _ => sq_nonneg _

lemma laplacianL2_nonneg {n : ℕ} (f : Cube n → ℝ) : 0 ≤ laplacianL2 f :=
  expect_nonneg fun _ => sq_nonneg _

lemma BH_m_nonneg {n : ℕ} (m : ℕ) (f : Cube n → ℝ) : 0 ≤ BH_m m f := by
  unfold BH_m
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
  exact Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

lemma F_m_div_q_nonneg {n : ℕ} (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (f : Cube n → ℝ) :
    0 ≤ F_m_div_q m q f := by
  unfold F_m_div_q
  refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hq _)) ?_
  exact expect_nonneg fun _ =>
    Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

lemma F_m_eq_q_mul_F_m_div_q {n : ℕ} {m : ℕ} (hm : 1 ≤ m) (q : ℝ) (f : Cube n → ℝ) :
    F_m m q f = q * F_m_div_q m q f := by
  unfold F_m F_m_div_q
  have hpow : q ^ m = q * q ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  rw [hpow]; ring

lemma walsh_sdiff_mul {n : ℕ} {R S : Finset (Fin n)} (hRS : R ⊆ S) (x : Cube n) :
    walsh (S \ R) x * walsh R x = walsh S x := by
  unfold walsh
  rw [← prod_union disjoint_sdiff_self_left, sdiff_union_of_subset hRS]

lemma abs_walsh {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : |walsh S x| = 1 := by
  unfold walsh
  rw [Finset.abs_prod]
  exact prod_eq_one fun i _ => abs_bitSign (x i)

lemma fourierCoeff_partialDeriv {n : ℕ} (R : Finset (Fin n)) (f : Cube n → ℝ) (T : Finset (Fin n)) :
    GrossLSICut.fourierCoeff (partialDeriv R f) T =
      if Disjoint R T then GrossLSICut.fourierCoeff f (R ∪ T) else 0 := by
  change expect (fun x =>
      (∑ S ∈ univ.filter (fun S : Finset (Fin n) => R ⊆ S),
        GrossLSICut.fourierCoeff f S * walsh (S \ R) x) * walsh T x) = _
  have h2 : expect (fun x =>
      (∑ S ∈ univ.filter (fun S : Finset (Fin n) => R ⊆ S),
        GrossLSICut.fourierCoeff f S * walsh (S \ R) x) * walsh T x) =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => R ⊆ S),
        if S \ R = T then GrossLSICut.fourierCoeff f S else 0 := by
    calc expect (fun x =>
            (∑ S ∈ univ.filter (fun S : Finset (Fin n) => R ⊆ S),
              GrossLSICut.fourierCoeff f S * walsh (S \ R) x) * walsh T x)
        = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => R ⊆ S),
            expect (fun x => (GrossLSICut.fourierCoeff f S * walsh (S \ R) x) * walsh T x) := by
          rw [← expect_sum]; exact GrossLSICut.expect_congr fun x => sum_mul _ _ _
      _ = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => R ⊆ S),
            GrossLSICut.fourierCoeff f S * expect (fun x => walsh (S \ R) x * walsh T x) := by
          refine sum_congr rfl fun S _ => ?_
          rw [← expect_const_mul]; exact GrossLSICut.expect_congr fun x => by ring
      _ = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => R ⊆ S),
            if S \ R = T then GrossLSICut.fourierCoeff f S else 0 := by
          refine sum_congr rfl fun S _ => ?_
          rw [walsh_orthonormal]; split_ifs <;> ring
  rw [h2]
  split_ifs with hdisj
  · rw [sum_eq_single (R ∪ T)]
    · rw [union_sdiff_cancel_left hdisj, if_pos rfl]
    · intro S hS hne
      have hRS : R ⊆ S := (mem_filter.mp hS).2
      rw [if_neg]
      intro heq
      apply hne
      rw [← heq, union_sdiff_of_subset hRS]
    · intro hnot
      exfalso; apply hnot
      exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
  · refine sum_eq_zero fun S hS => ?_
    rw [if_neg]
    intro heq
    apply hdisj
    rw [← heq]
    exact disjoint_sdiff_self_right

lemma levelWeight_partialDeriv_eq_levelMarginal {n r m : ℕ} {R : Finset (Fin n)}
    (hR : R.card = r) (hrm : r ≤ m) (f : Cube n → ℝ) :
    levelWeight (m - r) (partialDeriv R f) = levelMarginal m f R := by
  unfold levelWeight levelMarginal
  simp_rw [fourierCoeff_partialDeriv]
  have hfilt : ∑ T ∈ (univ : Finset (Fin n)).powersetCard (m - r),
      (if Disjoint R T then GrossLSICut.fourierCoeff f (R ∪ T) else 0) ^ 2 =
      ∑ T ∈ ((univ : Finset (Fin n)).powersetCard (m - r)).filter (Disjoint R),
        (GrossLSICut.fourierCoeff f (R ∪ T)) ^ 2 := by
    rw [sum_filter]; refine sum_congr rfl fun T _ => by split_ifs <;> simp
  rw [hfilt]
  refine sum_nbij (fun T => R ∪ T) ?_ ?_ ?_ ?_
  · intro T hT
    rcases mem_filter.mp hT with ⟨hTcard, hdisj⟩
    have hc : T.card = m - r := (mem_powersetCard.mp hTcard).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_left⟩
    rw [card_union_of_disjoint hdisj, hR, hc]; omega
  · intro T₁ hT₁ T₂ hT₂ heq
    have hd₁ : Disjoint R T₁ := (mem_filter.mp hT₁).2
    have hd₂ : Disjoint R T₂ := (mem_filter.mp hT₂).2
    have h1 := congrArg (fun S => S \ R) heq
    dsimp only at h1
    rwa [union_sdiff_cancel_left hd₁, union_sdiff_cancel_left hd₂] at h1
  · intro S hS
    rcases mem_filter.mp hS with ⟨hScard, hRS⟩
    have hc : S.card = m := (mem_powersetCard.mp hScard).2
    refine ⟨S \ R, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, disjoint_sdiff_self_right⟩,
      union_sdiff_of_subset hRS⟩
    rw [card_sdiff, Finset.inter_eq_left.mpr hRS, hc, hR]
  · intro _ _; rfl

lemma partialDeriv_singleton {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    partialDeriv {i} f x = walsh {i} x * GrossLSICut.deriv i f x := by
  rw [← walsh_inversion (GrossLSICut.deriv i f) x]
  unfold partialDeriv
  rw [mul_sum]
  have hfilt : ∑ S : Finset (Fin n), walsh {i} x * (GrossLSICut.fourierCoeff (GrossLSICut.deriv i f) S * walsh S x) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => ({i} : Finset (Fin n)) ⊆ S),
        walsh {i} x * (GrossLSICut.fourierCoeff f S * walsh S x) := by
    rw [sum_filter]
    refine sum_congr rfl fun S _ => ?_
    simp only [fourierCoeff_deriv, singleton_subset_iff]
    split_ifs <;> ring
  rw [hfilt]
  refine sum_congr rfl fun S hS => ?_
  have hsub : {i} ⊆ S := (mem_filter.mp hS).2
  have hw : walsh {i} x * walsh S x = walsh (S \ {i}) x := by
    rw [← walsh_sdiff_mul hsub x, mul_left_comm, walsh_mul_self, mul_one]
  calc GrossLSICut.fourierCoeff f S * walsh (S \ {i}) x
      = GrossLSICut.fourierCoeff f S * (walsh {i} x * walsh S x) := by rw [hw]
    _ = walsh {i} x * (GrossLSICut.fourierCoeff f S * walsh S x) := by ring

lemma partialDeriv_pair {n : ℕ} {i j : Fin n} (_hij : i ≠ j) (f : Cube n → ℝ) (x : Cube n) :
    partialDeriv ({i, j} : Finset (Fin n)) f x =
      walsh ({i, j} : Finset (Fin n)) x * GrossLSICut.deriv i (GrossLSICut.deriv j f) x := by
  rw [← walsh_inversion (GrossLSICut.deriv i (GrossLSICut.deriv j f)) x]
  unfold partialDeriv
  rw [mul_sum]
  have hfilt : ∑ S : Finset (Fin n),
      walsh {i, j} x * (GrossLSICut.fourierCoeff (GrossLSICut.deriv i (GrossLSICut.deriv j f)) S * walsh S x) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => ({i, j} : Finset (Fin n)) ⊆ S),
        walsh {i, j} x * (GrossLSICut.fourierCoeff f S * walsh S x) := by
    rw [sum_filter]
    refine sum_congr rfl fun S _ => ?_
    simp only [fourierCoeff_deriv, insert_subset_iff, singleton_subset_iff]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  rw [hfilt]
  refine sum_congr rfl fun S hS => ?_
  have hsub : {i, j} ⊆ S := (mem_filter.mp hS).2
  have hw : walsh {i, j} x * walsh S x = walsh (S \ {i, j}) x := by
    rw [← walsh_sdiff_mul hsub x, mul_left_comm, walsh_mul_self, mul_one]
  calc GrossLSICut.fourierCoeff f S * walsh (S \ {i, j}) x
      = GrossLSICut.fourierCoeff f S * (walsh {i, j} x * walsh S x) := by rw [hw]
    _ = walsh {i, j} x * (GrossLSICut.fourierCoeff f S * walsh S x) := by ring

lemma fourierCoeff_uR {n : ℕ} (q : ℝ) (R : Finset (Fin n)) (f : Cube n → ℝ) (T : Finset (Fin n)) :
    GrossLSICut.fourierCoeff (uR q R f) T =
      (Real.sqrt (1 - q)) ^ T.card *
        if Disjoint R T then GrossLSICut.fourierCoeff f (R ∪ T) else 0 := by
  unfold uR
  rw [fourierCoeff_noiseOp, fourierCoeff_partialDeriv]

lemma uR_one_eq_fourierCoeff {n : ℕ} (R : Finset (Fin n)) (f : Cube n → ℝ) (x : Cube n) :
    uR 1 R f x = GrossLSICut.fourierCoeff f R := by
  unfold uR noiseOp
  simp only [sub_self, Real.sqrt_zero]
  rw [sum_eq_single (∅ : Finset (Fin n))]
  · rw [card_empty, pow_zero, one_mul, fourierCoeff_partialDeriv,
      if_pos (disjoint_empty_right R), union_empty, walsh_empty, mul_one]
  · intro S _ hSne
    have hc : S.card ≠ 0 := by intro h; exact hSne (Finset.card_eq_zero.mp h)
    rw [zero_pow hc, zero_mul, zero_mul]
  · intro h; exact absurd (mem_univ _) h

lemma F_m_one_eq_BH_m {n : ℕ} (m : ℕ) (f : Cube n → ℝ) :
    F_m m 1 f = BH_m m f := by
  unfold F_m BH_m
  simp_rw [one_pow, mul_one, uR_one_eq_fourierCoeff, expect_const]

lemma laplacianL2_eq_sum_card_sq {n : ℕ} (f : Cube n → ℝ) :
    laplacianL2 f = ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * (GrossLSICut.fourierCoeff f S) ^ 2 := by
  unfold laplacianL2
  rw [← parseval (laplacian f)]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_laplacian, mul_pow]

lemma laplacianL2_sub_totalInfluence_eq {n : ℕ} (f : Cube n → ℝ) :
    laplacianL2 f - totalInfluence f =
      2 * ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
        expect (fun x => (partialDeriv R f x) ^ 2) := by
  rw [laplacianL2_eq_sum_card_sq, totalInfluence_eq_sum_card_mul_sq, ← sum_sub_distrib]
  have hRHS : ∀ R ∈ (univ : Finset (Fin n)).powersetCard 2,
      expect (fun x => (partialDeriv R f x) ^ 2) =
        ∑ S : Finset (Fin n), if R ⊆ S then (GrossLSICut.fourierCoeff f S) ^ 2 else 0 := by
    intro R _
    rw [← parseval (partialDeriv R f)]
    simp_rw [fourierCoeff_partialDeriv]
    have hfilt : ∑ T : Finset (Fin n),
        (if Disjoint R T then GrossLSICut.fourierCoeff f (R ∪ T) else 0) ^ 2 =
        ∑ T ∈ univ.filter (Disjoint R), (GrossLSICut.fourierCoeff f (R ∪ T)) ^ 2 := by
      rw [sum_filter]; refine sum_congr rfl fun T _ => by split_ifs <;> simp
    rw [hfilt, ← sum_filter]
    refine sum_nbij (fun T => R ∪ T) ?_ ?_ ?_ ?_
    · intro T hT; exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 := congrArg (fun S => S \ R) heq
      dsimp only at h1
      rwa [union_sdiff_cancel_left (mem_filter.mp hT₁).2,
        union_sdiff_cancel_left (mem_filter.mp hT₂).2] at h1
    · intro S hS
      exact ⟨S \ R, mem_filter.mpr ⟨mem_univ _, disjoint_sdiff_self_right⟩,
        union_sdiff_of_subset (mem_filter.mp hS).2⟩
    · intro _ _; rfl
  rw [sum_congr rfl hRHS, sum_comm, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  have hcnt : (∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
      if R ⊆ S then (GrossLSICut.fourierCoeff f S) ^ 2 else 0) =
      (Nat.choose S.card 2 : ℝ) * (GrossLSICut.fourierCoeff f S) ^ 2 := by
    rw [← sum_filter]
    have hfilt : ((univ : Finset (Fin n)).powersetCard 2).filter (fun R => R ⊆ S) = S.powersetCard 2 := by
      ext R; simp [mem_powersetCard, and_comm]
    rw [hfilt, sum_const, card_powersetCard, nsmul_eq_mul]
  rw [hcnt]
  have h2ch : 2 * (Nat.choose S.card 2 : ℝ) = (S.card : ℝ) ^ 2 - (S.card : ℝ) := by
    have hnat : 2 * Nat.choose S.card 2 = S.card * (S.card - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self S.card).two_dvd]
    have hcast : (2 : ℝ) * (Nat.choose S.card 2 : ℝ) = ((S.card * (S.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    cases hc : S.card with
    | zero => simp
    | succ k => push_cast; ring
  calc (S.card : ℝ) ^ 2 * (GrossLSICut.fourierCoeff f S) ^ 2 -
          (S.card : ℝ) * (GrossLSICut.fourierCoeff f S) ^ 2
      = ((S.card : ℝ) ^ 2 - (S.card : ℝ)) * (GrossLSICut.fourierCoeff f S) ^ 2 := by ring
    _ = 2 * ((Nat.choose S.card 2 : ℝ) * (GrossLSICut.fourierCoeff f S) ^ 2) := by
        rw [← h2ch]; ring

lemma laplacianL2_sub_totalInfluence_nonneg {n : ℕ} (f : Cube n → ℝ) :
    0 ≤ laplacianL2 f - totalInfluence f := by
  rw [laplacianL2_sub_totalInfluence_eq]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => expect_nonneg fun _ => sq_nonneg _)

lemma noiseKernel_symm {n : ℕ} (ρ : ℝ) (x y : Cube n) :
    noiseKernel ρ x y = noiseKernel ρ y x := by
  unfold noiseKernel
  refine prod_congr rfl fun i _ => by ring

lemma expect_noiseKernel_sum {n : ℕ} (ρ : ℝ) (Φ : Cube n → ℝ) :
    expect (fun x => ∑ y : Cube n, noiseKernel ρ x y * Φ y) = expect Φ := by
  unfold GrossLSICut.expect
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul]
  have h1 : ∑ x : Cube n, noiseKernel ρ x y = 1 := by
    simp_rw [noiseKernel_symm ρ _ y]
    exact sum_noiseKernel ρ y
  rw [h1, one_mul]

lemma expect_abs_noiseOp_le {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (g : Cube n → ℝ) :
    expect (fun x => |noiseOp ρ g x|) ≤ expect (fun x => |g x|) := by
  calc expect (fun x => |noiseOp ρ g x|)
      ≤ expect (fun x => noiseOp ρ (fun y => |g y|) x) :=
        expect_mono fun x => abs_noiseOp_le_noiseOp_abs hρ g x
    _ = expect (fun x => ∑ y : Cube n, noiseKernel ρ x y * |g y|) :=
        GrossLSICut.expect_congr fun x => noiseOp_eq_sum_noiseKernel ρ _ x
    _ = expect (fun x => |g x|) := expect_noiseKernel_sum ρ _

lemma continuous_uR {n : ℕ} (R : Finset (Fin n)) (f : Cube n → ℝ) (x : Cube n) :
    Continuous (fun q : ℝ => uR q R f x) := by
  unfold uR noiseOp
  refine continuous_finsetSum _ fun S _ => ?_
  exact (((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).pow S.card).mul
    continuous_const).mul continuous_const

lemma continuous_F_m_div_q {n : ℕ} {m : ℕ} (hm : 1 ≤ m) (f : Cube n → ℝ) :
    Continuous (fun q : ℝ => F_m_div_q m q f) := by
  unfold F_m_div_q GrossLSICut.expect
  have hp1 : 0 ≤ (2 * (m : ℝ)) / ((m : ℝ) + 1) := by positivity
  have hp2 : 0 ≤ ((m : ℝ) + 1) / (m : ℝ) := by positivity
  refine (continuous_const.mul (continuous_id.pow (m - 1))).mul ?_
  refine (continuous_finsetSum _ fun x _ => ?_).div_const _
  refine (continuous_finsetSum _ fun S _ => ?_).rpow_const fun _ => Or.inr hp2
  exact ((continuous_uR S f x).abs).rpow_const fun _ => Or.inr hp1

/-! ### Biased Product Measure Orthonormality, Fourier Identity, & Bessel Bound -/

lemma sum_bool_prod_factor {n : ℕ} (g : Fin n → Bool → ℝ) :
    ∑ y : Cube n, ∏ i : Fin n, g i (y i) = ∏ i : Fin n, (g i false + g i true) := by
  rw [← Fintype.prod_sum]
  refine prod_congr rfl fun i _ => ?_
  simp [add_comm]

lemma biasedWalsh_orthonormal {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (x : Cube n) (S T : Finset (Fin n)) :
    ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * biasedWalsh q x S y * biasedWalsh q x T y =
      if S = T then 1 else 0 := by
  set ρ := Real.sqrt (1 - q)
  have hρsq : ρ ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  have hfactor : ∀ y : Cube n,
      noiseKernel ρ x y * biasedWalsh q x S y * biasedWalsh q x T y =
        ∏ i : Fin n, ((1 + ρ * bitSign (x i) * bitSign (y i)) / 2 *
          (if i ∈ S then (bitSign (y i) - ρ * bitSign (x i)) / Real.sqrt q else 1) *
          (if i ∈ T then (bitSign (y i) - ρ * bitSign (x i)) / Real.sqrt q else 1)) := by
    intro y
    unfold noiseKernel biasedWalsh
    have hS : (∏ i ∈ S, (bitSign (y i) - ρ * bitSign (x i)) / Real.sqrt q) =
        ∏ i : Fin n, if i ∈ S then (bitSign (y i) - ρ * bitSign (x i)) / Real.sqrt q else 1 := by
      rw [← prod_filter]; congr 1; ext i; simp
    have hT : (∏ i ∈ T, (bitSign (y i) - ρ * bitSign (x i)) / Real.sqrt q) =
        ∏ i : Fin n, if i ∈ T then (bitSign (y i) - ρ * bitSign (x i)) / Real.sqrt q else 1 := by
      rw [← prod_filter]; congr 1; ext i; simp
    rw [hS, hT, ← prod_mul_distrib, ← prod_mul_distrib]
  simp_rw [hfactor]
  rw [sum_bool_prod_factor (fun i b =>
    (1 + ρ * bitSign (x i) * bitSign b) / 2 *
      (if i ∈ S then (bitSign b - ρ * bitSign (x i)) / Real.sqrt q else 1) *
      (if i ∈ T then (bitSign b - ρ * bitSign (x i)) / Real.sqrt q else 1))]
  have hbit : ∀ i : Fin n,
      ((1 + ρ * bitSign (x i) * bitSign false) / 2 *
        (if i ∈ S then (bitSign false - ρ * bitSign (x i)) / Real.sqrt q else 1) *
        (if i ∈ T then (bitSign false - ρ * bitSign (x i)) / Real.sqrt q else 1)) +
      ((1 + ρ * bitSign (x i) * bitSign true) / 2 *
        (if i ∈ S then (bitSign true - ρ * bitSign (x i)) / Real.sqrt q else 1) *
        (if i ∈ T then (bitSign true - ρ * bitSign (x i)) / Real.sqrt q else 1)) =
      if (i ∈ S ↔ i ∈ T) then 1 else 0 := by
    intro i
    have hxsq : bitSign (x i) ^ 2 = 1 := bitSign_sq (x i)
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
      simp only [hS, hT, ite_true, ite_false, iff_self, iff_false, false_iff,
        not_true_eq_false, bitSign_false, bitSign_true]
    · -- both in S and T
      have : ((1 + ρ * bitSign (x i) * 1) / 2 * ((1 - ρ * bitSign (x i)) / Real.sqrt q) *
          ((1 - ρ * bitSign (x i)) / Real.sqrt q) +
          (1 + ρ * bitSign (x i) * -1) / 2 * ((-1 - ρ * bitSign (x i)) / Real.sqrt q) *
          ((-1 - ρ * bitSign (x i)) / Real.sqrt q)) =
          (1 - ρ ^ 2 * bitSign (x i) ^ 2) / Real.sqrt q ^ 2 := by
        field_simp [hsq_ne]; ring
      rw [this, hxsq, hρsq, hsq, mul_one, sub_sub_cancel, div_self hq0.ne']
    · -- in S, not in T
      have : ((1 + ρ * bitSign (x i) * 1) / 2 * ((1 - ρ * bitSign (x i)) / Real.sqrt q) * 1 +
          (1 + ρ * bitSign (x i) * -1) / 2 * ((-1 - ρ * bitSign (x i)) / Real.sqrt q) * 1) = 0 := by
        field_simp [hsq_ne]; ring
      exact this
    · -- not in S, in T
      have : ((1 + ρ * bitSign (x i) * 1) / 2 * 1 * ((1 - ρ * bitSign (x i)) / Real.sqrt q) +
          (1 + ρ * bitSign (x i) * -1) / 2 * 1 * ((-1 - ρ * bitSign (x i)) / Real.sqrt q)) = 0 := by
        field_simp [hsq_ne]; ring
      exact this
    · -- neither
      ring
  simp_rw [hbit]
  by_cases hEq : S = T
  · subst hEq; simp
  · rw [if_neg hEq]
    have hex : ∃ i : Fin n, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra hall
      push Not at hall
      exact hEq (Finset.ext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (mem_univ i₀) (if_neg hi₀)

lemma biasedFourierCoeff_walsh {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (x : Cube n) (S R : Finset (Fin n)) :
    biasedFourierCoeff q x (walsh S) R =
      if R ⊆ S then (Real.sqrt q) ^ R.card * (Real.sqrt (1 - q)) ^ (S \ R).card * walsh (S \ R) x
      else 0 := by
  set ρ := Real.sqrt (1 - q)
  have hρsq : ρ ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  unfold biasedFourierCoeff
  have hfactor : ∀ y : Cube n,
      noiseKernel ρ x y * walsh S y * biasedWalsh q x R y =
        ∏ i : Fin n, ((1 + ρ * bitSign (x i) * bitSign (y i)) / 2 *
          (if i ∈ S then bitSign (y i) else 1) *
          (if i ∈ R then (bitSign (y i) - ρ * bitSign (x i)) / Real.sqrt q else 1)) := by
    intro y
    unfold noiseKernel walsh biasedWalsh
    have hS : (∏ i ∈ S, bitSign (y i)) = ∏ i : Fin n, if i ∈ S then bitSign (y i) else 1 := by
      rw [← prod_filter]; congr 1; ext i; simp
    have hR : (∏ i ∈ R, (bitSign (y i) - ρ * bitSign (x i)) / Real.sqrt q) =
        ∏ i : Fin n, if i ∈ R then (bitSign (y i) - ρ * bitSign (x i)) / Real.sqrt q else 1 := by
      rw [← prod_filter]; congr 1; ext i; simp
    rw [hS, hR, ← prod_mul_distrib, ← prod_mul_distrib]
  change ∑ y : Cube n, noiseKernel ρ x y * walsh S y * biasedWalsh q x R y = _
  simp_rw [hfactor]
  rw [sum_bool_prod_factor (fun i b =>
    (1 + ρ * bitSign (x i) * bitSign b) / 2 *
      (if i ∈ S then bitSign b else 1) *
      (if i ∈ R then (bitSign b - ρ * bitSign (x i)) / Real.sqrt q else 1))]
  have hbit : ∀ i : Fin n,
      ((1 + ρ * bitSign (x i) * bitSign false) / 2 * (if i ∈ S then bitSign false else 1) *
        (if i ∈ R then (bitSign false - ρ * bitSign (x i)) / Real.sqrt q else 1)) +
      ((1 + ρ * bitSign (x i) * bitSign true) / 2 * (if i ∈ S then bitSign true else 1) *
        (if i ∈ R then (bitSign true - ρ * bitSign (x i)) / Real.sqrt q else 1)) =
      if i ∈ R then (if i ∈ S then Real.sqrt q else 0)
      else (if i ∈ S then ρ * bitSign (x i) else 1) := by
    intro i
    have hxsq : bitSign (x i) ^ 2 = 1 := bitSign_sq (x i)
    by_cases hR : i ∈ R <;> by_cases hS : i ∈ S <;>
      simp only [hR, hS, ite_true, ite_false, bitSign_false, bitSign_true]
    · have : ((1 + ρ * bitSign (x i) * 1) / 2 * 1 * ((1 - ρ * bitSign (x i)) / Real.sqrt q) +
          (1 + ρ * bitSign (x i) * -1) / 2 * -1 * ((-1 - ρ * bitSign (x i)) / Real.sqrt q)) =
          (1 - ρ ^ 2 * bitSign (x i) ^ 2) / Real.sqrt q := by
        field_simp [hsq_ne]; ring
      rw [this, hxsq, mul_one, hρsq, sub_sub_cancel, div_eq_iff hsq_ne, Real.mul_self_sqrt hq0.le]
    · field_simp [hsq_ne]; ring
    · ring
    · ring
  simp_rw [hbit]
  by_cases hRS : R ⊆ S
  · rw [if_pos hRS]
    have hsplit : (∏ i : Fin n,
        if i ∈ R then (if i ∈ S then Real.sqrt q else 0)
        else (if i ∈ S then ρ * bitSign (x i) else 1)) =
        (∏ i ∈ R, Real.sqrt q) * (∏ i ∈ S \ R, (ρ * bitSign (x i))) := by
      have h1 : ∀ i : Fin n,
          (if i ∈ R then (if i ∈ S then Real.sqrt q else 0)
            else (if i ∈ S then ρ * bitSign (x i) else 1)) =
          (if i ∈ R then Real.sqrt q else 1) *
            (if i ∈ S \ R then ρ * bitSign (x i) else 1) := by
        intro i
        by_cases hiR : i ∈ R
        · simp [hiR, hRS hiR]
        · by_cases hiS : i ∈ S <;> simp [hiR, hiS]
      simp_rw [h1, prod_mul_distrib]
      congr 1
      · rw [Finset.prod_ite_mem, univ_inter]
      · rw [Finset.prod_ite_mem, univ_inter]; exact prod_mul_distrib
    rw [hsplit, prod_const, prod_mul_distrib, prod_const]
    unfold walsh; ring
  · rw [if_neg hRS]
    have hex : ∃ i ∈ R, i ∉ S := Finset.not_subset.mp hRS
    rcases hex with ⟨i₀, hiR, hiS⟩
    refine Finset.prod_eq_zero (mem_univ i₀) ?_
    simp [hiR, hiS]

lemma biasedFourierCoeff_eq_uR {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (x : Cube n) (f : Cube n → ℝ) (R : Finset (Fin n)) :
    biasedFourierCoeff q x f R = (Real.sqrt q) ^ R.card * uR q R f x := by
  have h1 : biasedFourierCoeff q x f R =
      ∑ S : Finset (Fin n), GrossLSICut.fourierCoeff f S * biasedFourierCoeff q x (walsh S) R := by
    unfold biasedFourierCoeff
    have hinv : ∀ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y * biasedWalsh q x R y =
        ∑ S : Finset (Fin n), GrossLSICut.fourierCoeff f S *
          (noiseKernel (Real.sqrt (1 - q)) x y * walsh S y * biasedWalsh q x R y) := by
      intro y
      conv_lhs => rw [← walsh_inversion f y]
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun S _ => by ring
    simp_rw [hinv]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => (mul_sum _ _ _).symm
  rw [h1]
  simp_rw [biasedFourierCoeff_walsh hq0 hq1 x _ R]
  have hfilt : ∑ S : Finset (Fin n), GrossLSICut.fourierCoeff f S *
      (if R ⊆ S then (Real.sqrt q) ^ R.card * (Real.sqrt (1 - q)) ^ (S \ R).card * walsh (S \ R) x
        else 0) =
      (Real.sqrt q) ^ R.card *
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => R ⊆ S),
          (Real.sqrt (1 - q)) ^ (S \ R).card * GrossLSICut.fourierCoeff f S * walsh (S \ R) x := by
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun S _ => by split_ifs <;> ring
  rw [hfilt]
  congr 1
  unfold uR noiseOp
  simp_rw [fourierCoeff_partialDeriv]
  have hfilt2 : ∑ T : Finset (Fin n),
      (Real.sqrt (1 - q)) ^ T.card *
        (if Disjoint R T then GrossLSICut.fourierCoeff f (R ∪ T) else 0) * walsh T x =
      ∑ T ∈ univ.filter (Disjoint R),
        (Real.sqrt (1 - q)) ^ T.card * GrossLSICut.fourierCoeff f (R ∪ T) * walsh T x := by
    rw [sum_filter]; refine sum_congr rfl fun T _ => by split_ifs <;> ring
  rw [hfilt2]
  refine (sum_nbij (fun T => R ∪ T) ?_ ?_ ?_ ?_).symm
  · intro T _; exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have h := congrArg (fun S => S \ R) heq
    dsimp only at h
    rwa [union_sdiff_cancel_left (mem_filter.mp hT₁).2,
      union_sdiff_cancel_left (mem_filter.mp hT₂).2] at h
  · intro S hS
    exact ⟨S \ R, mem_filter.mpr ⟨mem_univ _, disjoint_sdiff_self_right⟩,
      union_sdiff_of_subset (mem_filter.mp hS).2⟩
  · intro T hT
    rw [union_sdiff_cancel_left (mem_filter.mp hT).2]

lemma biased_bessel_ineq {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (x : Cube n) (f : Cube n → ℝ) (A : Finset (Finset (Fin n))) :
    ∑ R ∈ A, (biasedFourierCoeff q x f R) ^ 2 ≤
      ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * (f y) ^ 2 := by
  set ρ := Real.sqrt (1 - q)
  have hρ : |ρ| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (1 - q) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have h0 : 0 ≤ ∑ y : Cube n, noiseKernel ρ x y *
      (f y - ∑ R ∈ A, biasedFourierCoeff q x f R * biasedWalsh q x R y) ^ 2 :=
    sum_nonneg fun y _ => mul_nonneg (noiseKernel_nonneg hρ x y) (sq_nonneg _)
  have hexp : ∑ y : Cube n, noiseKernel ρ x y *
      (f y - ∑ R ∈ A, biasedFourierCoeff q x f R * biasedWalsh q x R y) ^ 2 =
      (∑ y : Cube n, noiseKernel ρ x y * (f y) ^ 2) -
        ∑ R ∈ A, (biasedFourierCoeff q x f R) ^ 2 := by
    have hsq : ∀ y : Cube n,
        noiseKernel ρ x y * (f y - ∑ R ∈ A, biasedFourierCoeff q x f R * biasedWalsh q x R y) ^ 2 =
        noiseKernel ρ x y * (f y) ^ 2 -
          2 * (∑ R ∈ A, biasedFourierCoeff q x f R * (noiseKernel ρ x y * f y * biasedWalsh q x R y)) +
          ∑ R ∈ A, ∑ T ∈ A, biasedFourierCoeff q x f R * biasedFourierCoeff q x f T *
            (noiseKernel ρ x y * biasedWalsh q x R y * biasedWalsh q x T y) := by
      intro y
      have hcross : 2 * noiseKernel ρ x y * f y *
          (∑ R ∈ A, biasedFourierCoeff q x f R * biasedWalsh q x R y) =
          2 * ∑ R ∈ A, biasedFourierCoeff q x f R * (noiseKernel ρ x y * f y * biasedWalsh q x R y) := by
        rw [mul_sum, mul_sum]; refine sum_congr rfl fun R _ => by ring
      have hquad : noiseKernel ρ x y *
          (∑ R ∈ A, biasedFourierCoeff q x f R * biasedWalsh q x R y) ^ 2 =
          ∑ R ∈ A, ∑ T ∈ A, biasedFourierCoeff q x f R * biasedFourierCoeff q x f T *
            (noiseKernel ρ x y * biasedWalsh q x R y * biasedWalsh q x T y) := by
        rw [sq, sum_mul, mul_sum]
        refine sum_congr rfl fun R _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun T _ => by ring
      have hsub : noiseKernel ρ x y *
          (f y - ∑ R ∈ A, biasedFourierCoeff q x f R * biasedWalsh q x R y) ^ 2 =
          noiseKernel ρ x y * (f y) ^ 2 -
          2 * noiseKernel ρ x y * f y * (∑ R ∈ A, biasedFourierCoeff q x f R * biasedWalsh q x R y) +
          noiseKernel ρ x y * (∑ R ∈ A, biasedFourierCoeff q x f R * biasedWalsh q x R y) ^ 2 := by ring
      rw [hsub, hcross, hquad]
    simp_rw [hsq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hterm2 : ∑ y : Cube n, ∑ R ∈ A,
        biasedFourierCoeff q x f R * (noiseKernel ρ x y * f y * biasedWalsh q x R y) =
        ∑ R ∈ A, (biasedFourierCoeff q x f R) ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun R _ => ?_
      rw [← mul_sum, sq]; rfl
    have hterm3 : ∑ y : Cube n, ∑ R ∈ A, ∑ T ∈ A,
        biasedFourierCoeff q x f R * biasedFourierCoeff q x f T *
          (noiseKernel ρ x y * biasedWalsh q x R y * biasedWalsh q x T y) =
        ∑ R ∈ A, (biasedFourierCoeff q x f R) ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun R hR => ?_
      rw [sum_comm]
      have hinner : ∑ T ∈ A, ∑ y : Cube n,
          biasedFourierCoeff q x f R * biasedFourierCoeff q x f T *
            (noiseKernel ρ x y * biasedWalsh q x R y * biasedWalsh q x T y) =
          ∑ T ∈ A, if R = T then (biasedFourierCoeff q x f R) ^ 2 else 0 := by
        refine sum_congr rfl fun T _ => ?_
        rw [← mul_sum, biasedWalsh_orthonormal hq0 hq1 x R T]
        split_ifs with heq
        · subst heq; ring
        · ring
      rw [hinner, sum_ite_eq A R, if_pos hR]
    rw [hterm2, hterm3]; ring
  linarith

lemma biased_parseval_level_le {n m : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (x : Cube n) {f : Cube n → ℝ} (hf : ∀ y, |f y| ≤ 1) :
    q ^ m * ∑ R ∈ (univ : Finset (Fin n)).powersetCard m, (uR q R f x) ^ 2 ≤ 1 := by
  have hbes := biased_bessel_ineq hq0 hq1 x f ((univ : Finset (Fin n)).powersetCard m)
  have hLHS : ∑ R ∈ (univ : Finset (Fin n)).powersetCard m, (biasedFourierCoeff q x f R) ^ 2 =
      q ^ m * ∑ R ∈ (univ : Finset (Fin n)).powersetCard m, (uR q R f x) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun R hR => ?_
    rw [biasedFourierCoeff_eq_uR hq0 hq1 x f R, mul_pow, (mem_powersetCard.mp hR).2,
      ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt hq0.le]
  have hρ : |Real.sqrt (1 - q)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (1 - q) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hRHS : ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * (f y) ^ 2 ≤ 1 := by
    calc ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * (f y) ^ 2
        ≤ ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * 1 := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (noiseKernel_nonneg hρ x y)
          have hfy := hf y
          nlinarith [sq_abs (f y), abs_nonneg (f y)]
      _ = 1 := by simp [sum_noiseKernel]
  linarith

/-! ### Convex / Concave Power Jensen, Reverse Minkowski, & Exact Beta Integral -/

lemma weighted_rpow_ge_rpow_weighted {ι : Type*} (S : Finset ι) {w g : ι → ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hwsum : ∑ i ∈ S, w i = 1) (hg : ∀ i ∈ S, 0 ≤ g i)
    {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ S, w i * g i) ^ p ≤ ∑ i ∈ S, w i * (g i) ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hpgt
  · simp
  · have hp0 : 0 < p := by linarith
    have hθ0 : 0 < 1 / p := by positivity
    have hθ1 : 1 / p < 1 := by rw [div_lt_one hp0]; exact hpgt
    have hhold := finset_holder_rpow S (a := fun i => w i * (g i) ^ p) (b := w)
      (fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hg i hi) _)) hw hθ0 hθ1
    have hL : ∑ i ∈ S, (w i * (g i) ^ p) ^ (1 / p) * (w i) ^ (1 - 1 / p) = ∑ i ∈ S, w i * g i := by
      refine sum_congr rfl fun i hi => ?_
      rw [Real.mul_rpow (hw i hi) (Real.rpow_nonneg (hg i hi) _),
        ← Real.rpow_mul (hg i hi), mul_one_div_cancel hp0.ne', Real.rpow_one,
        mul_right_comm, ← Real.rpow_add' (hw i hi) (by norm_num : (1 / p + (1 - 1 / p) : ℝ) ≠ 0)]
      have : (1 / p + (1 - 1 / p) : ℝ) = 1 := by ring
      rw [this, Real.rpow_one]
    rw [hL, hwsum, Real.one_rpow, mul_one] at hhold
    have hpow := Real.rpow_le_rpow (sum_nonneg fun i hi => mul_nonneg (hw i hi) (hg i hi)) hhold hp0.le
    rw [← Real.rpow_mul (sum_nonneg fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hg i hi) _)),
      one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
    exact hpow

lemma expect_rpow_ge_rpow_expect {n : ℕ} {g : Cube n → ℝ} (hg : ∀ x, 0 ≤ g x)
    {p : ℝ} (hp : 1 ≤ p) :
    (expect g) ^ p ≤ expect (fun x => (g x) ^ p) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hwsum : ∑ _x : Cube n, ((2 : ℝ) ^ n)⁻¹ = 1 := by
    rw [sum_const, card_univ, card_cube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_inv_cancel₀ h2.ne']
  have h := weighted_rpow_ge_rpow_weighted (univ : Finset (Cube n))
    (w := fun _ => ((2 : ℝ) ^ n)⁻¹) (g := g)
    (fun _ _ => by positivity) hwsum (fun x _ => hg x) hp
  have hrew : ∀ u : Cube n → ℝ, ∑ x : Cube n, ((2 : ℝ) ^ n)⁻¹ * u x = expect u := by
    intro u; unfold GrossLSICut.expect; rw [← mul_sum, inv_mul_eq_div]
  rwa [hrew g, hrew (fun x => (g x) ^ p)] at h

lemma expect_rpow_le_rpow_expect {n : ℕ} {g : Cube n → ℝ} (hg : ∀ x, 0 ≤ g x)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    expect (fun x => (g x) ^ θ) ≤ (expect g) ^ θ := by
  have hp : 1 ≤ 1 / θ := (one_le_div hθ0).mpr hθ1
  have h := expect_rpow_ge_rpow_expect (g := fun x => (g x) ^ θ)
    (fun x => Real.rpow_nonneg (hg x) _) hp
  have hrew : (fun x => ((g x) ^ θ) ^ (1 / θ)) = g := by
    funext x
    rw [← Real.rpow_mul (hg x), mul_one_div_cancel hθ0.ne', Real.rpow_one]
  rw [hrew] at h
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (expect_nonneg fun x => Real.rpow_nonneg (hg x) _) _) h hθ0.le
  rw [← Real.rpow_mul (expect_nonneg fun x => Real.rpow_nonneg (hg x) _),
    one_div_mul_cancel hθ0.ne', Real.rpow_one] at hpow
  exact hpow

/-- Reverse Minkowski inequality for `θ ∈ (0, 1)` on finite sums. -/
lemma reverse_minkowski {ι κ : Type*} (I : Finset ι) (K : Finset κ) {a : ι → κ → ℝ}
    (ha : ∀ i ∈ I, ∀ k ∈ K, 0 ≤ a i k) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∑ i ∈ I, (∑ k ∈ K, (a i k) ^ θ) ^ (1 / θ) ≤
      (∑ k ∈ K, (∑ i ∈ I, a i k) ^ θ) ^ (1 / θ) := by
  let A : κ → ℝ := fun k => ∑ i ∈ I, a i k
  have hA_nn : ∀ k ∈ K, 0 ≤ A k := fun k hk => sum_nonneg fun i hi => ha i hi k hk
  set S : ℝ := ∑ k ∈ K, (A k) ^ θ
  have hS_nn : 0 ≤ S := sum_nonneg fun k hk => Real.rpow_nonneg (hA_nn k hk) _
  by_cases hS0 : S = 0
  · have hA0 : ∀ k ∈ K, A k = 0 := by
      intro k hk
      have hterm : (A k) ^ θ = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun j hj => Real.rpow_nonneg (hA_nn j hj) _)).mp hS0 k hk
      by_contra hne
      have hpos : 0 < A k := lt_of_le_of_ne (hA_nn k hk) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos θ).ne' hterm
    have ha0 : ∀ i ∈ I, ∀ k ∈ K, a i k = 0 := fun i hi k hk =>
      (sum_eq_zero_iff_of_nonneg (fun j hj => ha j hj k hk)).mp (hA0 k hk) i hi
    have hL0 : ∑ i ∈ I, (∑ k ∈ K, (a i k) ^ θ) ^ (1 / θ) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hs : ∑ k ∈ K, (a i k) ^ θ = 0 :=
        sum_eq_zero fun k hk => by rw [ha0 i hi k hk, Real.zero_rpow hθ0.ne']
      rw [hs, Real.zero_rpow (by positivity)]
    rw [hL0, hS0, Real.zero_rpow (by positivity)]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hstep : ∀ i ∈ I,
        (∑ k ∈ K, (a i k) ^ θ) ^ (1 / θ) ≤
          (∑ k ∈ K, if A k = 0 then 0 else a i k / (A k) ^ (1 - θ)) * S ^ ((1 - θ) / θ) := by
      intro i hi
      let u : κ → ℝ := fun k => if A k = 0 then 0 else a i k / (A k) ^ (1 - θ)
      let v : κ → ℝ := fun k => (A k) ^ θ
      have hu : ∀ k ∈ K, 0 ≤ u k := by
        intro k hk; dsimp [u]; split_ifs
        · exact le_rfl
        · exact div_nonneg (ha i hi k hk) (Real.rpow_nonneg (hA_nn k hk) _)
      have hv : ∀ k ∈ K, 0 ≤ v k := fun k hk => Real.rpow_nonneg (hA_nn k hk) _
      have hhold := finset_holder_rpow K hu hv hθ0 hθ1
      have hL : ∑ k ∈ K, (u k) ^ θ * (v k) ^ (1 - θ) = ∑ k ∈ K, (a i k) ^ θ := by
        refine sum_congr rfl fun k hk => ?_
        dsimp [u, v]
        split_ifs with hAk0
        · have haik0 : a i k = 0 :=
            (sum_eq_zero_iff_of_nonneg (fun j hj => ha j hj k hk)).mp hAk0 i hi
          rw [haik0, Real.zero_rpow hθ0.ne', zero_mul]
        · have hAk_pos : 0 < A k := lt_of_le_of_ne (hA_nn k hk) (Ne.symm hAk0)
          rw [Real.div_rpow (ha i hi k hk) (Real.rpow_nonneg hAk_pos.le _),
            ← Real.rpow_mul hAk_pos.le, ← Real.rpow_mul hAk_pos.le,
            mul_comm (1 - θ) θ, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hAk_pos _).ne']
      rw [hL] at hhold
      have hpow := Real.rpow_le_rpow
        (sum_nonneg fun k hk => Real.rpow_nonneg (ha i hi k hk) _) hhold (by positivity : (0 : ℝ) ≤ 1 / θ)
      rw [Real.mul_rpow (Real.rpow_nonneg (sum_nonneg hu) _) (Real.rpow_nonneg hS_nn _),
        ← Real.rpow_mul (sum_nonneg hu), mul_one_div_cancel hθ0.ne', Real.rpow_one,
        ← Real.rpow_mul hS_nn, mul_one_div] at hpow
      exact hpow
    calc ∑ i ∈ I, (∑ k ∈ K, (a i k) ^ θ) ^ (1 / θ)
        ≤ ∑ i ∈ I, (∑ k ∈ K, if A k = 0 then 0 else a i k / (A k) ^ (1 - θ)) * S ^ ((1 - θ) / θ) :=
          sum_le_sum hstep
      _ = (∑ k ∈ K, ∑ i ∈ I, if A k = 0 then 0 else a i k / (A k) ^ (1 - θ)) * S ^ ((1 - θ) / θ) := by
          rw [← sum_mul, sum_comm]
      _ = S * S ^ ((1 - θ) / θ) := by
          congr 1
          refine sum_congr rfl fun k hk => ?_
          split_ifs with hAk0
          · simp [hAk0, Real.zero_rpow hθ0.ne']
          · have hAk_pos : 0 < A k := lt_of_le_of_ne (hA_nn k hk) (Ne.symm hAk0)
            rw [← sum_div]
            change A k / (A k) ^ (1 - θ) = (A k) ^ θ
            rw [div_eq_iff (Real.rpow_pos_of_pos hAk_pos _).ne', ← Real.rpow_add hAk_pos,
              add_sub_cancel, Real.rpow_one]
      _ = S ^ (1 / θ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one S]
          rw [← Real.rpow_add hS_pos]
          congr 1; field_simp [hθ0.ne']; ring

/-- Exact elementary Beta integral `∫_0^1 q^{r-1} (1 - q)^{d} dq = 1 / (r * C(r + d, r))`. -/
lemma beta_integral_aux (r : ℕ) (hr : 1 ≤ r) :
    ∀ d : ℕ, ∫ q in (0 : ℝ)..1, q ^ (r - 1) * (1 - q) ^ d =
      1 / ((r : ℝ) * (Nat.choose (r + d) r : ℝ))
  | 0 => by
    simp only [pow_zero, mul_one, add_zero, Nat.choose_self, Nat.cast_one, mul_one]
    have hderiv : ∀ q ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t ^ r / (r : ℝ)) (q ^ (r - 1)) q := by
      intro q _
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h := (hasDerivAt_pow r q).div_const (r : ℝ)
      refine h.congr_deriv ?_
      rw [mul_div_cancel_left₀ _ hr0]
    have hint : IntervalIntegrable (fun q : ℝ => q ^ (r - 1)) MeasureTheory.volume 0 1 :=
      (continuous_id.pow (r - 1)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hr0 : r ≠ 0 := by omega
    simp [zero_pow hr0]
  | d + 1 => by
    have hderiv : ∀ q ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t ^ r * (1 - t) ^ (d + 1))
          ((r : ℝ) * q ^ (r - 1) * (1 - q) ^ (d + 1) -
            ((d + 1 : ℕ) : ℝ) * q ^ r * (1 - q) ^ d) q := by
      intro q _
      have h1 : HasDerivAt (fun t : ℝ => t ^ r) ((r : ℝ) * q ^ (r - 1)) q := hasDerivAt_pow r q
      have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) q := by
        simpa using (hasDerivAt_const q (1 : ℝ)).fun_sub (hasDerivAt_id q)
      have h3 : HasDerivAt (fun t : ℝ => (1 - t) ^ (d + 1))
          (((d + 1 : ℕ) : ℝ) * (1 - q) ^ d * (-1)) q := by
        have hcomp := (hasDerivAt_pow (d + 1) (1 - q)).comp q h2
        simpa only [Function.comp_def, Nat.add_sub_cancel] using hcomp
      refine (h1.fun_mul h3).congr_deriv ?_
      ring
    have hint1 : IntervalIntegrable (fun q : ℝ => (r : ℝ) * q ^ (r - 1) * (1 - q) ^ (d + 1))
        MeasureTheory.volume 0 1 :=
      ((continuous_const.mul (continuous_id.pow (r - 1))).mul
        ((continuous_const.sub continuous_id).pow (d + 1))).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun q : ℝ => ((d + 1 : ℕ) : ℝ) * q ^ r * (1 - q) ^ d)
        MeasureTheory.volume 0 1 :=
      ((continuous_const.mul (continuous_id.pow r)).mul
        ((continuous_const.sub continuous_id).pow d)).intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    have hzero : (1 : ℝ) ^ r * (1 - 1) ^ (d + 1) - (0 : ℝ) ^ r * (1 - 0) ^ (d + 1) = 0 := by
      have hr0 : r ≠ 0 := by omega
      simp [zero_pow hr0]
    rw [hzero, intervalIntegral.integral_sub hint1 hint2] at hibp
    have heq : ∫ q in (0 : ℝ)..1, (r : ℝ) * q ^ (r - 1) * (1 - q) ^ (d + 1) =
        ∫ q in (0 : ℝ)..1, ((d + 1 : ℕ) : ℝ) * q ^ r * (1 - q) ^ d := by linarith
    have hsplit : ∀ q : ℝ, q ^ r * (1 - q) ^ d =
        q ^ (r - 1) * (1 - q) ^ d - q ^ (r - 1) * (1 - q) ^ (d + 1) := by
      intro q
      cases r with
      | zero => omega
      | succ k => simp [pow_succ]; ring
    have hintA : IntervalIntegrable (fun q : ℝ => q ^ (r - 1) * (1 - q) ^ d)
        MeasureTheory.volume 0 1 :=
      ((continuous_id.pow (r - 1)).mul ((continuous_const.sub continuous_id).pow d)).intervalIntegrable 0 1
    have hintB : IntervalIntegrable (fun q : ℝ => q ^ (r - 1) * (1 - q) ^ (d + 1))
        MeasureTheory.volume 0 1 :=
      ((continuous_id.pow (r - 1)).mul ((continuous_const.sub continuous_id).pow (d + 1))).intervalIntegrable 0 1
    have hL : ∫ q in (0 : ℝ)..1, (r : ℝ) * q ^ (r - 1) * (1 - q) ^ (d + 1) =
        (r : ℝ) * ∫ q in (0 : ℝ)..1, q ^ (r - 1) * (1 - q) ^ (d + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun q _ => by ring
    have hR : ∫ q in (0 : ℝ)..1, ((d + 1 : ℕ) : ℝ) * q ^ r * (1 - q) ^ d =
        ((d + 1 : ℕ) : ℝ) * ((∫ q in (0 : ℝ)..1, q ^ (r - 1) * (1 - q) ^ d) -
          (∫ q in (0 : ℝ)..1, q ^ (r - 1) * (1 - q) ^ (d + 1))) := by
      rw [← intervalIntegral.integral_sub hintA hintB, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun q _ => by rw [mul_assoc, hsplit q]
    rw [hL, hR] at heq
    have ih := beta_integral_aux r hr d
    rw [ih] at heq
    have hsum_pos : (0 : ℝ) < (r : ℝ) + ((d + 1 : ℕ) : ℝ) := by positivity
    have hch_rel : ((d + 1 : ℕ) : ℝ) * (Nat.choose (r + (d + 1)) r : ℝ) =
        ((r + d + 1 : ℕ) : ℝ) * (Nat.choose (r + d) r : ℝ) := by
      have hnat : (d + 1) * Nat.choose (r + d + 1) r = (r + d + 1) * Nat.choose (r + d) r := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ r + d + 1 by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ r + d by omega)
        have hs1 : r + d + 1 - r = d + 1 := by omega
        have hs2 : r + d - r = d := by omega
        rw [hs1, Nat.factorial_succ] at h1
        rw [hs2] at h2
        have h3 : ((d + 1) * Nat.choose (r + d + 1) r) * (r.factorial * d.factorial) =
            ((r + d + 1) * Nat.choose (r + d) r) * (r.factorial * d.factorial) := by
          calc ((d + 1) * Nat.choose (r + d + 1) r) * (r.factorial * d.factorial)
              = Nat.choose (r + d + 1) r * r.factorial * ((d + 1) * d.factorial) := by ring
            _ = (r + d + 1).factorial := h1
            _ = (r + d + 1) * (r + d).factorial := Nat.factorial_succ (r + d)
            _ = (r + d + 1) * (Nat.choose (r + d) r * r.factorial * d.factorial) := by rw [← h2]
            _ = ((r + d + 1) * Nat.choose (r + d) r) * (r.factorial * d.factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos d)) h3
      have hcast : ((d + 1 : ℕ) : ℝ) * (Nat.choose (r + d + 1) r : ℝ) =
          ((r + d + 1 : ℕ) : ℝ) * (Nat.choose (r + d) r : ℝ) := by exact_mod_cast hnat
      rwa [show r + (d + 1) = r + d + 1 by omega]
    have hch1_pos : (0 : ℝ) < (Nat.choose (r + d) r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hch2_pos : (0 : ℝ) < (Nat.choose (r + (d + 1)) r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : ((r : ℝ) + ((d + 1 : ℕ) : ℝ)) *
        (∫ q in (0 : ℝ)..1, q ^ (r - 1) * (1 - q) ^ (d + 1)) =
        ((d + 1 : ℕ) : ℝ) / ((r : ℝ) * (Nat.choose (r + d) r : ℝ)) := by
      rw [mul_sub, mul_one_div] at heq; linarith
    have hr_add : (r : ℝ) + ((d + 1 : ℕ) : ℝ) = ((r + d + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hr_add] at h1
    have hr_add_pos : (0 : ℝ) < ((r + d + 1 : ℕ) : ℝ) := by rw [← hr_add]; exact hsum_pos
    apply mul_left_cancel₀ hr_add_pos.ne'
    rw [h1]
    have hcross : ((d + 1 : ℕ) : ℝ) * ((r : ℝ) * (Nat.choose (r + (d + 1)) r : ℝ)) =
        ((r + d + 1 : ℕ) : ℝ) * ((r : ℝ) * (Nat.choose (r + d) r : ℝ)) := by
      calc ((d + 1 : ℕ) : ℝ) * ((r : ℝ) * (Nat.choose (r + (d + 1)) r : ℝ))
          = (r : ℝ) * (((d + 1 : ℕ) : ℝ) * (Nat.choose (r + (d + 1)) r : ℝ)) := by ring
        _ = (r : ℝ) * (((r + d + 1 : ℕ) : ℝ) * (Nat.choose (r + d) r : ℝ)) := by rw [hch_rel]
        _ = ((r + d + 1 : ℕ) : ℝ) * ((r : ℝ) * (Nat.choose (r + d) r : ℝ)) := by ring
    rw [mul_one_div, div_eq_div_iff (mul_ne_zero hr_pos.ne' hch1_pos.ne')
      (mul_ne_zero hr_pos.ne' hch2_pos.ne')]
    exact hcross

lemma beta_integral_exact {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    ∫ q in (0 : ℝ)..1, q ^ (r - 1) * (1 - q) ^ (m - r) =
      1 / ((r : ℝ) * (Nat.choose m r : ℝ)) := by
  have h := beta_integral_aux r hr (m - r)
  rwa [Nat.add_sub_of_le hrm] at h

/-! ## Part II: the 2-cube comparison — Pointwise 2-Cube Comparison & Universal `‖Lf‖₂² ≤ S_{1,2}(f)` -/

/-- **the 2-cube comparison (Pointwise 2-Cube Bound):**
    For every real `f : Q_n → ℝ`, `i ≠ j`, and `x ∈ Q_n`:
    `|D_i D_j f(x)| ≤ min(𝔼_{x_j}[|D_i f|], 𝔼_{x_i}[|D_j f|])`. -/
theorem thm_W1_pointwise_2cube {n : ℕ} {i j : Fin n} (f : Cube n → ℝ) (x : Cube n) :
    |GrossLSICut.deriv i (GrossLSICut.deriv j f) x| ≤
      min ((|GrossLSICut.deriv i f x| + |GrossLSICut.deriv i f (flipCoord x j)|) / 2)
          ((|GrossLSICut.deriv j f x| + |GrossLSICut.deriv j f (flipCoord x i)|) / 2) := by
  refine le_min ?_ ?_
  · rw [deriv_comm]
    unfold GrossLSICut.deriv
    calc |(GrossLSICut.deriv i f x - GrossLSICut.deriv i f (flipCoord x j)) / 2|
        = |GrossLSICut.deriv i f x - GrossLSICut.deriv i f (flipCoord x j)| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (|GrossLSICut.deriv i f x| + |GrossLSICut.deriv i f (flipCoord x j)|) / 2 :=
          div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
  · unfold GrossLSICut.deriv
    calc |(GrossLSICut.deriv j f x - GrossLSICut.deriv j f (flipCoord x i)) / 2|
        = |GrossLSICut.deriv j f x - GrossLSICut.deriv j f (flipCoord x i)| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (|GrossLSICut.deriv j f x| + |GrossLSICut.deriv j f (flipCoord x i)|) / 2 :=
          div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)

lemma thm_W1_coord_hessian_le {n : ℕ} (i j : Fin n) (f : Cube n → ℝ) :
    expect (fun x => (GrossLSICut.deriv i (GrossLSICut.deriv j f) x) ^ 2) ≤
      expect (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x|) := by
  have hpt : ∀ x : Cube n,
      (GrossLSICut.deriv i (GrossLSICut.deriv j f) x) ^ 2 ≤
        ((|GrossLSICut.deriv i f x| + |GrossLSICut.deriv i f (flipCoord x j)|) / 2) *
        ((|GrossLSICut.deriv j f x| + |GrossLSICut.deriv j f (flipCoord x i)|) / 2) := by
    intro x
    have h := thm_W1_pointwise_2cube (i := i) (j := j) f x
    have h1 := le_trans h (min_le_left _ _)
    have h2 := le_trans h (min_le_right _ _)
    rw [← sq_abs, sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  calc expect (fun x => (GrossLSICut.deriv i (GrossLSICut.deriv j f) x) ^ 2)
      ≤ expect (fun x =>
          ((|GrossLSICut.deriv i f x| + |GrossLSICut.deriv i f (flipCoord x j)|) / 2) *
          ((|GrossLSICut.deriv j f x| + |GrossLSICut.deriv j f (flipCoord x i)|) / 2)) :=
        expect_mono hpt
    _ = (expect (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x|) +
         expect (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f (flipCoord x i)|) +
         expect (fun x => |GrossLSICut.deriv i f (flipCoord x j)| * |GrossLSICut.deriv j f x|) +
         expect (fun x => |GrossLSICut.deriv i f (flipCoord x j)| * |GrossLSICut.deriv j f (flipCoord x i)|)) / 4 := by
        have hrew : ∀ x : Cube n,
            ((|GrossLSICut.deriv i f x| + |GrossLSICut.deriv i f (flipCoord x j)|) / 2) *
            ((|GrossLSICut.deriv j f x| + |GrossLSICut.deriv j f (flipCoord x i)|) / 2) =
            (1 / 4 : ℝ) * (|GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x| +
              |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f (flipCoord x i)| +
              |GrossLSICut.deriv i f (flipCoord x j)| * |GrossLSICut.deriv j f x| +
              |GrossLSICut.deriv i f (flipCoord x j)| * |GrossLSICut.deriv j f (flipCoord x i)|) := fun _ => by ring
        rw [GrossLSICut.expect_congr hrew, expect_const_mul, expect_add, expect_add, expect_add]
        ring
    _ = expect (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x|) := by
        have habs_i : ∀ x, |GrossLSICut.deriv i f (flipCoord x i)| = |GrossLSICut.deriv i f x| := fun x => by
          rw [deriv_flipCoord, abs_neg]
        have habs_j : ∀ x, |GrossLSICut.deriv j f (flipCoord x j)| = |GrossLSICut.deriv j f x| := fun x => by
          rw [deriv_flipCoord, abs_neg]
        have ht2 : expect (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f (flipCoord x i)|) =
            expect (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x|) := by
          rw [← expect_flipCoord i (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x|)]
          exact GrossLSICut.expect_congr fun x => by rw [habs_i]
        have ht3 : expect (fun x => |GrossLSICut.deriv i f (flipCoord x j)| * |GrossLSICut.deriv j f x|) =
            expect (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x|) := by
          rw [← expect_flipCoord j (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x|)]
          exact GrossLSICut.expect_congr fun x => by rw [habs_j]
        have ht4 : expect (fun x => |GrossLSICut.deriv i f (flipCoord x j)| * |GrossLSICut.deriv j f (flipCoord x i)|) =
            expect (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x|) := by
          calc expect (fun x => |GrossLSICut.deriv i f (flipCoord x j)| * |GrossLSICut.deriv j f (flipCoord x i)|)
              = expect (fun x => |GrossLSICut.deriv i f (flipCoord (flipCoord x j) j)| *
                  |GrossLSICut.deriv j f (flipCoord (flipCoord x j) i)|) := (expect_flipCoord j _).symm
            _ = expect (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f (flipCoord x i)|) :=
                GrossLSICut.expect_congr fun x => by rw [flipCoord_involutive, flipCoord_comm, habs_j]
            _ = expect (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x|) := ht2
        rw [ht2, ht3, ht4]; ring

/-- **the 2-cube comparison (Universal All-Real Comparison `‖Lf‖₂² ≤ S_{1,2}(f)`):**
    For EVERY real function `f : Q_n → ℝ`, `‖L f‖₂² ≤ S_{1,2}(f)`. -/
theorem thm_W1_laplacian_le_S12 {n : ℕ} (f : Cube n → ℝ) :
    laplacianL2 f ≤ S12 f := by
  have hLHS : laplacianL2 f =
      ∑ i : Fin n, ∑ j : Fin n, expect (fun x => (GrossLSICut.deriv i (GrossLSICut.deriv j f) x) ^ 2) := by
    rw [laplacianL2_eq_sum_card_sq]
    have hparse : ∀ i j : Fin n,
        expect (fun x => (GrossLSICut.deriv i (GrossLSICut.deriv j f) x) ^ 2) =
          ∑ S : Finset (Fin n), if i ∈ S ∧ j ∈ S then (GrossLSICut.fourierCoeff f S) ^ 2 else 0 := by
      intro i j
      rw [← parseval (GrossLSICut.deriv i (GrossLSICut.deriv j f))]
      refine sum_congr rfl fun S _ => ?_
      rw [fourierCoeff_deriv, fourierCoeff_deriv]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    simp_rw [hparse]
    rw [sum_comm]
    have hswap : (∑ j : Fin n, ∑ i : Fin n, ∑ S : Finset (Fin n),
        if i ∈ S ∧ j ∈ S then (GrossLSICut.fourierCoeff f S) ^ 2 else 0) =
        ∑ S : Finset (Fin n), ∑ j : Fin n, ∑ i : Fin n,
          if i ∈ S ∧ j ∈ S then (GrossLSICut.fourierCoeff f S) ^ 2 else 0 := by
      trans (∑ j : Fin n, ∑ S : Finset (Fin n), ∑ i : Fin n,
          if i ∈ S ∧ j ∈ S then (GrossLSICut.fourierCoeff f S) ^ 2 else 0)
      · exact sum_congr rfl fun j _ => sum_comm
      · exact sum_comm
    rw [hswap]
    refine sum_congr rfl fun S _ => ?_
    have h1 : ∀ j : Fin n,
        (∑ i : Fin n, if i ∈ S ∧ j ∈ S then (GrossLSICut.fourierCoeff f S) ^ 2 else 0) =
          if j ∈ S then (S.card : ℝ) * (GrossLSICut.fourierCoeff f S) ^ 2 else 0 := by
      intro j
      by_cases hj : j ∈ S
      · simp only [hj, and_true, ite_true]
        rw [← sum_filter]
        have : univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
        rw [this, sum_const, nsmul_eq_mul]
      · simp [hj]
    simp_rw [h1]
    rw [← sum_filter]
    have : univ.filter (fun j : Fin n => j ∈ S) = S := by ext j; simp
    rw [this, sum_const, nsmul_eq_mul]; ring
  have hRHS : S12 f =
      ∑ i : Fin n, ∑ j : Fin n, expect (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x|) := by
    unfold S12
    calc expect (fun x => (∑ i : Fin n, |GrossLSICut.deriv i f x|) ^ 2)
        = expect (fun x => ∑ i : Fin n, ∑ j : Fin n, |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x|) := by
          refine GrossLSICut.expect_congr fun x => ?_
          rw [sq, sum_mul]; refine sum_congr rfl fun i _ => mul_sum _ _ _
      _ = ∑ i : Fin n, expect (fun x => ∑ j : Fin n, |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x|) :=
          expect_sum _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, expect (fun x => |GrossLSICut.deriv i f x| * |GrossLSICut.deriv j f x|) :=
          sum_congr rfl fun i _ => expect_sum _ _
  rw [hLHS, hRHS]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => thm_W1_coord_hessian_le i j f

/-- **the 2-cube comparison (Exact Boolean Equality `‖Lf‖₂² = S_{1,2}(f)`):**
    For EVERY Boolean function `f : Q_n → {-1, 1}`, `‖L f‖₂² = S_{1,2}(f)`. -/
theorem thm_W1_laplacian_eq_S12_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    laplacianL2 f = S12 f := by
  unfold laplacianL2 S12
  refine GrossLSICut.expect_congr fun x => ?_
  have hterm : ∀ i : Fin n, f x * GrossLSICut.deriv i f x = |GrossLSICut.deriv i f x| := by
    intro i
    unfold GrossLSICut.deriv
    rcases hf x with h1 | h1 <;> rcases hf (flipCoord x i) with h2 | h2 <;> norm_num [h1, h2]
  have hsum : f x * laplacian f x = ∑ i : Fin n, |GrossLSICut.deriv i f x| := by
    unfold laplacian; rw [mul_sum]; exact sum_congr rfl fun i _ => hterm i
  calc (laplacian f x) ^ 2
      = (f x) ^ 2 * (laplacian f x) ^ 2 := by rw [hf.sq_eq_one x, one_mul]
    _ = (f x * laplacian f x) ^ 2 := by ring
    _ = (∑ i : Fin n, |GrossLSICut.deriv i f x|) ^ 2 := by rw [hsum]

/-! ## Part III: the hypergraph-Shearer Loomis--Whitney bound (All-Real Hypergraph-Shearer `BH_m` Reduction) & the Blei--Loomis--Whitney lemma -/

/-- General tensor form of **Hypergraph-Shearer Loomis--Whitney** (`1 ≤ r ≤ m`):
    For EVERY `v : Finset (Fin n) → ℝ` and `1 ≤ r ≤ m`:
    `m (m!)^{1/m} (∑_{|S|=m} |v_S|^{2m/(m+1)})^{(m+1)/m} ≤ (m (r!)^{1/r} / C(m, r)) (∑_{|R|=r} (∑_{|S|=m, R ⊆ S} v_S^2)^{r/(r+1)})^{(r+1)/r}`. -/
theorem thm_A_LW_tensor {n r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (v : Finset (Fin n) → ℝ) :
    (m : ℝ) * (m.factorial : ℝ) ^ (1 / (m : ℝ)) *
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        |v S| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^ (((m : ℝ) + 1) / (m : ℝ)) ≤
      ((m : ℝ) * (r.factorial : ℝ) ^ (1 / (r : ℝ)) / (Nat.choose m r : ℝ)) *
        (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
          (∑ S ∈ ((univ : Finset (Fin n)).powersetCard m).filter (fun S => R ⊆ S),
            (v S) ^ 2) ^ ((r : ℝ) / ((r : ℝ) + 1))) ^ (((r : ℝ) + 1) / (r : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose m r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrm)
  have hch1_pos : (0 : ℝ) < (Nat.choose (m - 1) (r - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hmfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hrfact_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  let W : Finset (Fin n) → ℝ := fun R =>
    ∑ S ∈ ((univ : Finset (Fin n)).powersetCard m).filter (fun S => R ⊆ S), (v S) ^ 2
  have hW_nn : ∀ R, 0 ≤ W R := fun R => sum_nonneg fun _ _ => sq_nonneg _
  let Y : Finset (Fin n) → ℝ := fun R => (W R) ^ ((r : ℝ) / ((r : ℝ) + 1))
  have hY_nn : ∀ R, 0 ≤ Y R := fun R => Real.rpow_nonneg (hW_nn R) _
  set Z : ℝ := ∑ R ∈ (univ : Finset (Fin n)).powersetCard r, Y R
  have hZ_nn : 0 ≤ Z := sum_nonneg fun R _ => hY_nn R
  -- Exact binomial identity: `r * C(m, r) = m * C(m - 1, r - 1)`
  have hch_id : (r : ℝ) * (Nat.choose m r : ℝ) = (m : ℝ) * (Nat.choose (m - 1) (r - 1) : ℝ) := by
    have hnat : r * Nat.choose m r = m * Nat.choose (m - 1) (r - 1) := by
      cases m with
      | zero => omega
      | succ m' =>
        cases r with
        | zero => omega
        | succ r' =>
          have h := Nat.add_one_mul_choose_eq m' r'
          simp only [Nat.succ_sub_one]
          rw [mul_comm (r' + 1)]
          exact h.symm
    exact_mod_cast hnat
  -- Factor each term `|v S|^{2m/(m+1)} = f1(S)^{m/(m+1)} * f2(S)^{1/(m+1)}`:
  let f1 : Finset (Fin n) → ℝ := fun S =>
    if v S = 0 then 0 else
      ∏ R ∈ S.powersetCard r,
        ((v S) ^ 2 / (W R) ^ ((1 : ℝ) / ((r : ℝ) + 1))) ^ (1 / (Nat.choose m r : ℝ))
  let f2 : Finset (Fin n) → ℝ := fun S =>
    ∏ R ∈ S.powersetCard r, (Y R) ^ (1 / (Nat.choose (m - 1) (r - 1) : ℝ))
  have hf1_nn : ∀ S ∈ (univ : Finset (Fin n)).powersetCard m, 0 ≤ f1 S := by
    intro S _
    dsimp [f1]; split_ifs
    · exact le_rfl
    · exact prod_nonneg fun R _ => Real.rpow_nonneg
        (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (hW_nn R) _)) _
  have hf2_nn : ∀ S ∈ (univ : Finset (Fin n)).powersetCard m, 0 ≤ f2 S :=
    fun S _ => prod_nonneg fun R _ => Real.rpow_nonneg (hY_nn R) _
  -- Pointwise factorization: `|v S|^{2m/(m+1)} = f1(S)^{m/(m+1)} * f2(S)^{1/(m+1)}`
  have hfac : ∀ S ∈ (univ : Finset (Fin n)).powersetCard m,
      |v S| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) =
        (f1 S) ^ ((m : ℝ) / ((m : ℝ) + 1)) * (f2 S) ^ (1 / ((m : ℝ) + 1)) := by
    intro S hS
    have hScard : S.card = m := (mem_powersetCard.mp hS).2
    by_cases hv0 : v S = 0
    · simp only [hv0, abs_zero, f1, ite_true]
      rw [Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), zero_mul]
    · have hvpos : 0 < (v S) ^ 2 := sq_pos_of_ne_zero hv0
      have hWpos : ∀ R ∈ S.powersetCard r, 0 < W R := by
        intro R hR
        have hRS : R ⊆ S := (mem_powersetCard.mp hR).1
        exact lt_of_lt_of_le hvpos (single_le_sum (fun T _ => sq_nonneg (v T))
          (mem_filter.mpr ⟨hS, hRS⟩))
      dsimp only [f1, f2]; rw [if_neg hv0]
      rw [← Real.finsetProd_rpow _ _ (fun R _ => Real.rpow_nonneg
          (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (hW_nn R) _)) _),
        ← Real.finsetProd_rpow _ _ (fun R _ => Real.rpow_nonneg (hY_nn R) _),
        ← prod_mul_distrib]
      have hterm : ∀ R ∈ S.powersetCard r,
          (((v S) ^ 2 / (W R) ^ ((1 : ℝ) / ((r : ℝ) + 1))) ^ (1 / (Nat.choose m r : ℝ))) ^
              ((m : ℝ) / ((m : ℝ) + 1)) *
            ((Y R) ^ (1 / (Nat.choose (m - 1) (r - 1) : ℝ))) ^ (1 / ((m : ℝ) + 1)) =
          ((v S) ^ 2) ^ ((m : ℝ) / (((m : ℝ) + 1) * (Nat.choose m r : ℝ))) := by
        intro R hR
        have hWRp : 0 < W R := hWpos R hR
        rw [← Real.rpow_mul (div_nonneg hvpos.le (Real.rpow_nonneg hWRp.le _)),
          Real.div_rpow hvpos.le (Real.rpow_nonneg hWRp.le _),
          ← Real.rpow_mul hWRp.le,
          ← Real.rpow_mul (hY_nn R),
          show Y R = (W R) ^ ((r : ℝ) / ((r : ℝ) + 1)) from rfl,
          ← Real.rpow_mul hWRp.le]
        have hexpW : (1 : ℝ) / ((r : ℝ) + 1) * (1 / (Nat.choose m r : ℝ) * ((m : ℝ) / ((m : ℝ) + 1))) =
            (r : ℝ) / ((r : ℝ) + 1) * (1 / (Nat.choose (m - 1) (r - 1) : ℝ) * (1 / ((m : ℝ) + 1))) := by
          have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hr1, hm1, hch_pos.ne', hch1_pos.ne']
          linarith [hch_id]
        rw [hexpW, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hWRp _).ne']
        congr 1
        have hden : ((m : ℝ) + 1) * (Nat.choose m r : ℝ) ≠ 0 := by positivity
        field_simp [hch_pos.ne', show (m : ℝ) + 1 ≠ 0 by positivity, hden]
      rw [prod_congr rfl hterm, prod_const, card_powersetCard, hScard,
        ← Real.rpow_natCast, ← Real.rpow_mul hvpos.le]
      have hsq : |v S| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) =
          ((v S) ^ 2) ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
        rw [← sq_abs (v S), ← Real.rpow_natCast |v S| 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; push_cast; ring
      rw [hsq]; congr 1
      field_simp [hch_pos.ne']
  -- Apply Hölder with `θ = m / (m + 1)`:
  have hθ0 : 0 < (m : ℝ) / ((m : ℝ) + 1) := by positivity
  have hθ1 : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have h1mθ : 1 - (m : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
  have hhold := finset_holder_rpow ((univ : Finset (Fin n)).powersetCard m) hf1_nn hf2_nn hθ0 hθ1
  rw [h1mθ] at hhold
  have hsum_eq : ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
      |v S| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        (f1 S) ^ ((m : ℝ) / ((m : ℝ) + 1)) * (f2 S) ^ (1 / ((m : ℝ) + 1)) :=
    sum_congr rfl hfac
  -- Bound `F1 = ∑_{|S|=m} f1(S) ≤ Z / C(m, r)` by AM–GM:
  have hF1 : ∑ S ∈ (univ : Finset (Fin n)).powersetCard m, f1 S ≤ Z / (Nat.choose m r : ℝ) := by
    have hamgm : ∀ S ∈ (univ : Finset (Fin n)).powersetCard m,
        f1 S ≤ (1 / (Nat.choose m r : ℝ)) *
          ∑ R ∈ S.powersetCard r, if W R = 0 then 0 else (v S) ^ 2 / (W R) ^ ((1 : ℝ) / ((r : ℝ) + 1)) := by
      intro S hS
      have hScard : S.card = m := (mem_powersetCard.mp hS).2
      dsimp only [f1]
      split_ifs with hv0
      · exact mul_nonneg (by positivity) (sum_nonneg fun R _ => by
          split_ifs
          · exact le_rfl
          · exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (hW_nn R) _))
      · have hWne : ∀ R ∈ S.powersetCard r, W R ≠ 0 := by
          intro R hR
          exact (lt_of_lt_of_le (sq_pos_of_ne_zero hv0)
            (single_le_sum (fun T _ => sq_nonneg (v T))
              (mem_filter.mpr ⟨hS, (mem_powersetCard.mp hR).1⟩))).ne'
        have hwsum : ∑ _R ∈ S.powersetCard r, (1 / (Nat.choose m r : ℝ)) = 1 := by
          rw [sum_const, card_powersetCard, hScard, nsmul_eq_mul, mul_one_div_cancel hch_pos.ne']
        have ham := Real.geom_mean_le_arith_mean_weighted (S.powersetCard r)
          (fun _ => 1 / (Nat.choose m r : ℝ))
          (fun R => (v S) ^ 2 / (W R) ^ ((1 : ℝ) / ((r : ℝ) + 1)))
          (fun _ _ => by positivity) hwsum
          (fun R _ => div_nonneg (sq_nonneg _) (Real.rpow_nonneg (hW_nn R) _))
        rw [← mul_sum] at ham
        refine ham.trans (le_of_eq (congrArg _ (sum_congr rfl fun R hR => ?_)))
        rw [if_neg (hWne R hR)]
    calc ∑ S ∈ (univ : Finset (Fin n)).powersetCard m, f1 S
        ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
            (1 / (Nat.choose m r : ℝ)) *
              ∑ R ∈ S.powersetCard r,
                if W R = 0 then 0 else (v S) ^ 2 / (W R) ^ ((1 : ℝ) / ((r : ℝ) + 1)) :=
          sum_le_sum hamgm
      _ = (1 / (Nat.choose m r : ℝ)) *
            ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
              ∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
                if R ⊆ S then (if W R = 0 then 0 else (v S) ^ 2 / (W R) ^ ((1 : ℝ) / ((r : ℝ) + 1))) else 0 := by
          rw [← mul_sum]; congr 1
          refine sum_congr rfl fun S _ => ?_
          rw [← sum_filter]
          congr 1; ext R; simp [mem_powersetCard, and_comm]
      _ = (1 / (Nat.choose m r : ℝ)) *
            ∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
              ∑ S ∈ ((univ : Finset (Fin n)).powersetCard m).filter (fun S => R ⊆ S),
                if W R = 0 then 0 else (v S) ^ 2 / (W R) ^ ((1 : ℝ) / ((r : ℝ) + 1)) := by
          rw [sum_comm]; congr 1
          refine sum_congr rfl fun R _ => (sum_filter _ _).symm
      _ = Z / (Nat.choose m r : ℝ) := by
          rw [one_div_mul_eq_div]; congr 1
          refine sum_congr rfl fun R _ => ?_
          by_cases hWR0 : W R = 0
          · simp [Y, hWR0, Real.zero_rpow (by positivity : (r : ℝ) / ((r : ℝ) + 1) ≠ 0)]
          · simp only [hWR0, ite_false]
            have hWRp : 0 < W R := lt_of_le_of_ne (hW_nn R) (Ne.symm hWR0)
            rw [← sum_div]
            change W R / (W R) ^ ((1 : ℝ) / ((r : ℝ) + 1)) = (W R) ^ ((r : ℝ) / ((r : ℝ) + 1))
            rw [div_eq_iff (Real.rpow_pos_of_pos hWRp _).ne', ← Real.rpow_add hWRp]
            have hexp : (r : ℝ) / ((r : ℝ) + 1) + 1 / ((r : ℝ) + 1) = 1 := by
              field_simp [show (r : ℝ) + 1 ≠ 0 by positivity]
            rw [hexp, Real.rpow_one]
  -- Bound `F2 = ∑_{|S|=m} f2(S) ≤ (r! * Z)^{m/r} / m!` by Module #23 `friedgut_loomis_whitney_hypergraph`:
  have hF2 : ∑ S ∈ (univ : Finset (Fin n)).powersetCard m, f2 S ≤
      ((r.factorial : ℝ) * Z) ^ ((m : ℝ) / (r : ℝ)) / (m.factorial : ℝ) := by
    have hflw := friedgut_loomis_whitney_hypergraph m r hr hrm Y hY_nn
    rw [le_div_iff₀ hmfact_pos, mul_comm]
    exact hflw
  -- Combine `hhold`, `hF1`, `hF2` and raise to `(m + 1) / m`:
  have hcomb : ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
      |v S| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) ≤
      (Z / (Nat.choose m r : ℝ)) ^ ((m : ℝ) / ((m : ℝ) + 1)) *
        (((r.factorial : ℝ) * Z) ^ ((m : ℝ) / (r : ℝ)) / (m.factorial : ℝ)) ^ (1 / ((m : ℝ) + 1)) := by
    rw [hsum_eq]
    exact hhold.trans (mul_le_mul
      (Real.rpow_le_rpow (sum_nonneg hf1_nn) hF1 hθ0.le)
      (Real.rpow_le_rpow (sum_nonneg hf2_nn) hF2 (by positivity))
      (Real.rpow_nonneg (sum_nonneg hf2_nn) _)
      (Real.rpow_nonneg (div_nonneg hZ_nn hch_pos.le) _))
  have hpow := Real.rpow_le_rpow
    (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hcomb (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) / (m : ℝ))
  have hRHS_simp :
      ((Z / (Nat.choose m r : ℝ)) ^ ((m : ℝ) / ((m : ℝ) + 1)) *
        (((r.factorial : ℝ) * Z) ^ ((m : ℝ) / (r : ℝ)) / (m.factorial : ℝ)) ^ (1 / ((m : ℝ) + 1))) ^
        (((m : ℝ) + 1) / (m : ℝ)) =
      (Z / (Nat.choose m r : ℝ)) * (((r.factorial : ℝ) * Z) ^ (1 / (r : ℝ)) / (m.factorial : ℝ) ^ (1 / (m : ℝ))) := by
    have h1 : 0 ≤ Z / (Nat.choose m r : ℝ) := div_nonneg hZ_nn hch_pos.le
    have h2 : 0 ≤ ((r.factorial : ℝ) * Z) ^ ((m : ℝ) / (r : ℝ)) / (m.factorial : ℝ) :=
      div_nonneg (Real.rpow_nonneg (mul_nonneg hrfact_pos.le hZ_nn) _) hmfact_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _),
      ← Real.rpow_mul h1, ← Real.rpow_mul h2]
    have he1 : (m : ℝ) / ((m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ)) = 1 := by
      field_simp [hm_pos.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
    have he2 : 1 / ((m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ)) = 1 / (m : ℝ) := by
      field_simp [hm_pos.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
    rw [he1, Real.rpow_one, he2,
      Real.div_rpow (Real.rpow_nonneg (mul_nonneg hrfact_pos.le hZ_nn) _) hmfact_pos.le,
      ← Real.rpow_mul (mul_nonneg hrfact_pos.le hZ_nn)]
    have he3 : (m : ℝ) / (r : ℝ) * (1 / (m : ℝ)) = 1 / (r : ℝ) := by
      field_simp [hm_pos.ne', hr_pos.ne']
    rw [he3]
  rw [hRHS_simp] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow
    (mul_nonneg hm_pos.le (Real.rpow_nonneg hmfact_pos.le (1 / (m : ℝ))))
  refine hmul.trans (le_of_eq ?_)
  rw [Real.mul_rpow hrfact_pos.le hZ_nn]
  have hmfact_rpow_ne : (m.factorial : ℝ) ^ (1 / (m : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hmfact_pos _).ne'
  have hZpow : Z * Z ^ (1 / (r : ℝ)) = Z ^ (((r : ℝ) + 1) / (r : ℝ)) := by
    by_cases hZ0 : Z = 0
    · simp [hZ0, Real.zero_rpow (by positivity : (((r : ℝ) + 1) / (r : ℝ)) ≠ 0)]
    · have hZp : 0 < Z := lt_of_le_of_ne hZ_nn (Ne.symm hZ0)
      conv_lhs => arg 1; rw [← Real.rpow_one Z]
      rw [← Real.rpow_add hZp]
      congr 1; field_simp [hr_pos.ne']
  calc (m : ℝ) * (m.factorial : ℝ) ^ (1 / (m : ℝ)) *
          (Z / (Nat.choose m r : ℝ) *
            ((r.factorial : ℝ) ^ (1 / (r : ℝ)) * Z ^ (1 / (r : ℝ)) /
              (m.factorial : ℝ) ^ (1 / (m : ℝ))))
      = ((m : ℝ) * (r.factorial : ℝ) ^ (1 / (r : ℝ)) / (Nat.choose m r : ℝ)) *
          (Z * Z ^ (1 / (r : ℝ))) *
          ((m.factorial : ℝ) ^ (1 / (m : ℝ)) / (m.factorial : ℝ) ^ (1 / (m : ℝ))) := by ring
    _ = ((m : ℝ) * (r.factorial : ℝ) ^ (1 / (r : ℝ)) / (Nat.choose m r : ℝ)) *
          Z ^ (((r : ℝ) + 1) / (r : ℝ)) := by
        rw [div_self hmfact_rpow_ne, mul_one, hZpow]

/-- **the hypergraph-Shearer Loomis--Whitney bound :**
    For EVERY real `f : Q_n → ℝ` and EVERY `1 ≤ r ≤ m`:
    `BH_m(f) ≤ (m (r!)^{1/r} / C(m, r)) (∑_{|R|=r} W_{m-r}(∂_R f)^{r/(r+1)})^{(r+1)/r}`. -/
theorem thm_A_LW_hypergraph_shearer {n r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (f : Cube n → ℝ) :
    BH_m m f ≤
      ((m : ℝ) * (r.factorial : ℝ) ^ (1 / (r : ℝ)) / (Nat.choose m r : ℝ)) *
        (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
          (levelWeight (m - r) (partialDeriv R f)) ^ ((r : ℝ) / ((r : ℝ) + 1))) ^
          (((r : ℝ) + 1) / (r : ℝ)) := by
  have h := thm_A_LW_tensor hr hrm (fun S => GrossLSICut.fourierCoeff f S)
  refine h.trans (le_of_eq ?_)
  congr 2
  refine sum_congr rfl fun R hR => ?_
  rw [levelWeight_partialDeriv_eq_levelMarginal (mem_powersetCard.mp hR).2 hrm f]
  rfl

/-- **the Blei--Loomis--Whitney lemma :**
    For EVERY `m ≥ 2` and EVERY `v : Finset (Fin n) → ℝ`:
    `m (m!)^{1/m} (∑_{|S|=m} |v_S|^{2m/(m+1)})^{(m+1)/m} ≤ ((m-1)!)^{1/(m-1)} (∑_{|R|=m-1} (∑_{k ∉ R} v_{insert k R}^2)^{(m-1)/m})^{m/(m-1)}`. -/
lemma lemma_C1_blei_loomis_whitney {n m : ℕ} (hm : 2 ≤ m) (v : Finset (Fin n) → ℝ) :
    (m : ℝ) * (m.factorial : ℝ) ^ (1 / (m : ℝ)) *
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        |v S| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^ (((m : ℝ) + 1) / (m : ℝ)) ≤
      ((m - 1).factorial : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) *
        (∑ R ∈ (univ : Finset (Fin n)).powersetCard (m - 1),
          (∑ k ∈ (univ : Finset (Fin n)) \ R, (v (insert k R)) ^ 2) ^
            (((m - 1 : ℕ) : ℝ) / (m : ℝ))) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
  have h := thm_A_LW_tensor (r := m - 1) (m := m) (by omega) (by omega) v
  have hm_cast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
    have : (m - 1) + 1 = m := by omega
    exact_mod_cast this
  have hch : Nat.choose m (m - 1) = m := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.choose_succ_self_right]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hch, hm_cast, mul_div_cancel_left₀ _ hm_pos.ne'] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  refine sum_congr rfl fun R hR => ?_
  congr 1
  have hRcard : R.card = m - 1 := (mem_powersetCard.mp hR).2
  refine (sum_nbij (fun k => insert k R) ?_ ?_ ?_ ?_).symm
  · intro k hk
    have hkR : k ∉ R := (mem_sdiff.mp hk).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_insert k R⟩
    rw [card_insert_of_notMem hkR, hRcard]; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have hk₁R : k₁ ∉ R := (mem_sdiff.mp hk₁).2
    have h1 : k₁ ∈ insert k₂ R := heq ▸ mem_insert_self k₁ R
    rcases mem_insert.mp h1 with rfl | hmem
    · rfl
    · exact absurd hmem hk₁R
  · intro S hS
    have hRS : R ⊆ S := (mem_filter.mp hS).2
    have hScard : S.card = m := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have hpos : 0 < (S \ R).card := by
      rw [card_sdiff, Finset.inter_eq_left.mpr hRS, hScard, hRcard]; omega
    rcases Finset.card_pos.mp hpos with ⟨k, hk⟩
    rcases mem_sdiff.mp hk with ⟨hkS, hkR⟩
    refine ⟨k, mem_sdiff.mpr ⟨mem_univ k, hkR⟩, ?_⟩
    refine eq_of_subset_of_card_le (insert_subset hkS hRS) ?_
    rw [card_insert_of_notMem hkR, hRcard, hScard]; omega
  · intro _ _; rfl

/-! ## Part IV: Unconditional All-Boolean Bohnenblust--Hille Fourier entropy--influence at `m = 1, 2, 3, 4` and All `m ≥ 3` -/

/-- **All-Real `m = 1` BH Bound:** For EVERY real `f : Q_n → ℝ`, `BH_1(f) ≤ S_{1,2}(f)`.
    (Note: `BH_1(f) ≤ I(f)` fails even on Boolean `Maj_3`, where `BH_1 = 9/4 > 3/2 = I`;
    the sharp universal bound is `S_{1,2}(f)`, which equals `‖L f‖₂²` for all Booleans.) -/
theorem thm_BH1_real {n : ℕ} (f : Cube n → ℝ) :
    BH_m 1 f ≤ S12 f := by
  unfold BH_m S12
  simp only [Nat.cast_one, Nat.factorial_one, div_one, Real.one_rpow, mul_one]
  norm_num
  have hrew : ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, |GrossLSICut.fourierCoeff f S| =
      ∑ i : Fin n, |GrossLSICut.fourierCoeff f {i}| := by
    refine (sum_nbij (fun i : Fin n => ({i} : Finset (Fin n))) ?_ ?_ ?_ ?_).symm
    · intro i _; exact mem_powersetCard.mpr ⟨subset_univ _, card_singleton i⟩
    · intro i _ j _ h; exact singleton_injective h
    · intro S hS
      rcases card_eq_one.mp (mem_powersetCard.mp hS).2 with ⟨i, rfl⟩
      exact ⟨i, mem_univ i, rfl⟩
    · intro _ _; rfl
  rw [hrew]
  have hcoeff : ∀ i : Fin n, |GrossLSICut.fourierCoeff f {i}| ≤ expect (fun x => |GrossLSICut.deriv i f x|) := by
    intro i
    have heq : GrossLSICut.fourierCoeff f {i} = expect (fun x => GrossLSICut.deriv i f x * walsh {i} x) := by
      have h := fourierCoeff_deriv i f {i}
      rw [if_pos (mem_singleton_self i)] at h
      exact h.symm
    rw [heq]
    calc |expect (fun x => GrossLSICut.deriv i f x * walsh {i} x)|
        ≤ expect (fun x => |GrossLSICut.deriv i f x * walsh {i} x|) := by
          unfold GrossLSICut.expect
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
          exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = expect (fun x => |GrossLSICut.deriv i f x|) := by
          refine GrossLSICut.expect_congr fun x => ?_
          rw [abs_mul, abs_walsh, mul_one]
  have hsum : ∑ i : Fin n, |GrossLSICut.fourierCoeff f {i}| ≤
      expect (fun x => ∑ i : Fin n, |GrossLSICut.deriv i f x|) := by
    rw [expect_sum]
    exact sum_le_sum fun i _ => hcoeff i
  have hsq : (∑ i : Fin n, |GrossLSICut.fourierCoeff f {i}|) ^ 2 ≤
      (expect (fun x => ∑ i : Fin n, |GrossLSICut.deriv i f x|)) ^ 2 :=
    pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hsum 2
  have hjens := expect_rpow_ge_rpow_expect (g := fun x => ∑ i : Fin n, |GrossLSICut.deriv i f x|)
    (fun _ => sum_nonneg fun _ _ => abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)
  have h2 : ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) := fun z => Real.rpow_two z
  simp_rw [h2] at hjens
  exact hsq.trans hjens

/-- **All-Boolean `m = 1` BH-FEI:** For EVERY Boolean `f : Q_n → {-1, 1}`,
    `BH_1(f) ≤ ‖L f‖₂²` (and `I(f) ≤ ‖L f‖₂²`). -/
theorem thm_BH1_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    BH_m 1 f ≤ laplacianL2 f := by
  rw [thm_W1_laplacian_eq_S12_boolean hf]
  exact thm_BH1_real f

lemma boolean_pair_abs_le_two_sq {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f)
    {R : Finset (Fin n)} (hR : R.card = 2) (x : Cube n) :
    |partialDeriv R f x| ≤ 2 * (partialDeriv R f x) ^ 2 := by
  rcases card_eq_two.mp hR with ⟨i, j, hij, rfl⟩
  rw [partialDeriv_pair hij f x, abs_mul, abs_walsh, one_mul, mul_pow, walsh_sq, one_mul]
  unfold GrossLSICut.deriv
  rcases hf x with h1 | h1 <;>
    rcases hf (flipCoord x i) with h2 | h2 <;>
    rcases hf (flipCoord x j) with h3 | h3 <;>
    rcases hf (flipCoord (flipCoord x i) j) with h4 | h4 <;>
    norm_num [h1, h2, h3, h4]

lemma sum_pair_uR_L1_le_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f)
    {q : ℝ} (hq0 : 0 ≤ q) (_hq1 : q ≤ 1) :
    ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, expect (fun x => |uR q R f x|) ≤
      laplacianL2 f - totalInfluence f := by
  have hρ : |Real.sqrt (1 - q)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (1 - q) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  rw [laplacianL2_sub_totalInfluence_eq, mul_sum]
  refine sum_le_sum fun R hR => ?_
  calc expect (fun x => |uR q R f x|)
      ≤ expect (fun x => |partialDeriv R f x|) := expect_abs_noiseOp_le hρ _
    _ ≤ expect (fun x => 2 * (partialDeriv R f x) ^ 2) :=
        expect_mono fun x => boolean_pair_abs_le_two_sq hf (mem_powersetCard.mp hR).2 x
    _ = 2 * expect (fun x => (partialDeriv R f x) ^ 2) := expect_const_mul 2 _

lemma pointwise_pair_four_thirds_le {n : ℕ} {f : Cube n → ℝ} (hf : ∀ y, |f y| ≤ 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : Cube n) :
    ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, |uR q R f x| ^ ((4 : ℝ) / 3) ≤
      q ^ (-(2 / 3 : ℝ)) *
        (∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, |uR q R f x|) ^ ((2 : ℝ) / 3) := by
  have hhold := finset_holder_rpow ((univ : Finset (Fin n)).powersetCard 2)
    (a := fun R => |uR q R f x|) (b := fun R => (uR q R f x) ^ 2)
    (fun _ _ => abs_nonneg _) (fun _ _ => sq_nonneg _)
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 : ℝ) / 3 < 1)
  have hL : ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
      |uR q R f x| ^ ((2 : ℝ) / 3) * ((uR q R f x) ^ 2) ^ (1 - (2 : ℝ) / 3) =
      ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, |uR q R f x| ^ ((4 : ℝ) / 3) := by
    refine sum_congr rfl fun R _ => ?_
    rw [← sq_abs (uR q R f x), ← Real.rpow_natCast |uR q R f x| 2,
      ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_add' (abs_nonneg _) (by norm_num : (2 / 3 + (2 : ℕ) * (1 - 2 / 3) : ℝ) ≠ 0)]
    congr 1; norm_num
  rw [hL] at hhold
  have hbes := biased_parseval_level_le (m := 2) hq0 hq1 x hf
  have hsq_le : ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, (uR q R f x) ^ 2 ≤ q ^ (-2 : ℝ) := by
    have hq2 : 0 < q ^ 2 := by positivity
    have h1 : ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, (uR q R f x) ^ 2 ≤ 1 / q ^ 2 := by
      rwa [le_div_iff₀' hq2]
    refine h1.trans (le_of_eq ?_)
    rw [Real.rpow_neg hq0.le, one_div, Real.rpow_two]
  have hpow := Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) hsq_le
    (by norm_num : (0 : ℝ) ≤ 1 - 2 / 3)
  rw [← Real.rpow_mul hq0.le] at hpow
  have hexp : (-2 : ℝ) * (1 - 2 / 3) = -(2 / 3 : ℝ) := by norm_num
  rw [hexp] at hpow
  refine hhold.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hpow
    (Real.rpow_nonneg (sum_nonneg fun _ _ => abs_nonneg _) _)

/-- **Theorem (`m = 2` Unconditional Pointwise-in-`q` `F_2` Bound):**
    For EVERY Boolean `f : Q_n → {-1, 1}` and EVERY `q ∈ [0, 1]`:
    `F_2(q) ≤ 2 √2 * q * (‖L f‖₂² - I(f))`. -/
theorem thm_F2_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    F_m 2 q f ≤ 2 * Real.sqrt 2 * q * (laplacianL2 f - totalInfluence f) := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · unfold F_m; simp
  · have hf_abs : ∀ y, |f y| ≤ 1 := fun y => (hf.abs_eq_one y).le
    have hpt : ∀ x : Cube n,
        (∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, |uR q R f x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 2) ≤
          q⁻¹ * ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, |uR q R f x| := by
      intro x
      have h1 := pointwise_pair_four_thirds_le hf_abs hqpos hq1 x
      have h2 := Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [Real.mul_rpow (Real.rpow_nonneg hqpos.le _) (Real.rpow_nonneg (sum_nonneg fun _ _ => abs_nonneg _) _),
        ← Real.rpow_mul hqpos.le, ← Real.rpow_mul (sum_nonneg fun _ _ => abs_nonneg _)] at h2
      have he1 : -(2 / 3 : ℝ) * (3 / 2) = -1 := by norm_num
      have he2 : (2 / 3 : ℝ) * (3 / 2) = 1 := by norm_num
      rwa [he1, he2, Real.rpow_neg_one, Real.rpow_one] at h2
    unfold F_m
    have hcoef : ((2 : ℕ) : ℝ) * ((2 : ℕ).factorial : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = 2 * Real.sqrt 2 := by
      simp [Nat.factorial, Real.sqrt_eq_rpow]
    have hexp1 : (2 * ((2 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) + 1) = (4 : ℝ) / 3 := by norm_num
    have hexp2 : (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 := by norm_num
    rw [hcoef, hexp1, hexp2]
    have hexp_le : expect (fun x =>
        (∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, |uR q R f x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) ≤
        q⁻¹ * (laplacianL2 f - totalInfluence f) := by
      calc expect (fun x =>
              (∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, |uR q R f x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
          ≤ expect (fun x => q⁻¹ * ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, |uR q R f x|) :=
            expect_mono hpt
        _ = q⁻¹ * ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, expect (fun x => |uR q R f x|) := by
            rw [expect_const_mul, expect_sum]
        _ ≤ q⁻¹ * (laplacianL2 f - totalInfluence f) :=
            mul_le_mul_of_nonneg_left (sum_pair_uR_L1_le_boolean hf hq0 hq1) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2 * q ^ 2)
    refine hmul.trans (le_of_eq ?_)
    have hq2 : q ^ 2 * q⁻¹ = q := by rw [sq, mul_assoc, mul_inv_cancel₀ hqpos.ne', mul_one]
    calc 2 * Real.sqrt 2 * q ^ 2 * (q⁻¹ * (laplacianL2 f - totalInfluence f))
        = 2 * Real.sqrt 2 * (q ^ 2 * q⁻¹) * (laplacianL2 f - totalInfluence f) := by ring
      _ = 2 * Real.sqrt 2 * q * (laplacianL2 f - totalInfluence f) := by rw [hq2]

/-- **Unconditional All-Boolean Bohnenblust--Hille Fourier entropy--influence at `m = 2`:**
    `BH_2(f) ≤ 2 √2 (‖L f‖₂² - I(f))`. -/
theorem thm_BH2_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    BH_m 2 f ≤ 2 * Real.sqrt 2 * (laplacianL2 f - totalInfluence f) := by
  rw [← F_m_one_eq_BH_m 2 f]
  simpa using thm_F2_boolean hf (q := 1) (by norm_num) le_rfl

/-- **Unconditional All-Boolean Loomis--Whitney bound at `m = 2`:**
    `LW_2(f) ≤ 2 √2 (‖L f‖₂² - I(f))`. -/
theorem thm_LW2_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    LW_r 2 f ≤ 2 * Real.sqrt 2 * (laplacianL2 f - totalInfluence f) := by
  unfold LW_r
  have hmono : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      F_m_div_q 2 q f ≤ 2 * Real.sqrt 2 * (laplacianL2 f - totalInfluence f) := by
    intro q ⟨hq0, hq1⟩
    rcases eq_or_lt_of_le hq0 with rfl | hqpos
    · unfold F_m_div_q; simp
      linarith [laplacianL2_sub_totalInfluence_nonneg f]
    · have h := thm_F2_boolean hf hq0 hq1
      rw [F_m_eq_q_mul_F_m_div_q (by norm_num) q f] at h
      have hmul : q * F_m_div_q 2 q f ≤ q * (2 * Real.sqrt 2 * (laplacianL2 f - totalInfluence f)) := by
        linarith
      exact le_of_mul_le_mul_left hmul hqpos
  have hint1 : IntervalIntegrable (fun q => F_m_div_q 2 q f) MeasureTheory.volume 0 1 :=
    (continuous_F_m_div_q (by norm_num) f).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun _ : ℝ => 2 * Real.sqrt 2 * (laplacianL2 f - totalInfluence f))
      MeasureTheory.volume 0 1 := continuous_const.intervalIntegrable 0 1
  have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 hmono
  simpa using hle

lemma levelWeight_uR_eq {n d : ℕ} {q : ℝ} (hq1 : q ≤ 1) (R : Finset (Fin n)) (f : Cube n → ℝ) :
    levelWeight d (uR q R f) = (1 - q) ^ d * levelWeight d (partialDeriv R f) := by
  unfold levelWeight
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  unfold uR
  rw [fourierCoeff_noiseOp, mul_pow, (mem_powersetCard.mp hT).2,
    ← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt (by linarith)]

lemma sum_pair_uR_four_thirds_expect_le {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    expect (fun x => ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, |uR q R f x| ^ ((4 : ℝ) / 3)) ≤
      q ^ (-(2 / 3 : ℝ)) * (laplacianL2 f - totalInfluence f) ^ ((2 : ℝ) / 3) := by
  have hf_abs : ∀ y, |f y| ≤ 1 := fun y => (hf.abs_eq_one y).le
  calc expect (fun x => ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, |uR q R f x| ^ ((4 : ℝ) / 3))
      ≤ expect (fun x => q ^ (-(2 / 3 : ℝ)) *
          (∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, |uR q R f x|) ^ ((2 : ℝ) / 3)) :=
        expect_mono fun x => pointwise_pair_four_thirds_le hf_abs hq0 hq1 x
    _ = q ^ (-(2 / 3 : ℝ)) *
          expect (fun x => (∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, |uR q R f x|) ^ ((2 : ℝ) / 3)) :=
        expect_const_mul _ _
    _ ≤ q ^ (-(2 / 3 : ℝ)) *
          (expect (fun x => ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, |uR q R f x|)) ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left
          (expect_rpow_le_rpow_expect (fun _ => sum_nonneg fun _ _ => abs_nonneg _)
            (by norm_num) (by norm_num))
          (Real.rpow_nonneg hq0.le _)
    _ = q ^ (-(2 / 3 : ℝ)) *
          (∑ R ∈ (univ : Finset (Fin n)).powersetCard 2, expect (fun x => |uR q R f x|)) ^ ((2 : ℝ) / 3) := by
        rw [expect_sum]
    _ ≤ q ^ (-(2 / 3 : ℝ)) * (laplacianL2 f - totalInfluence f) ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sum_nonneg fun _ _ => expect_nonneg fun _ => abs_nonneg _)
            (sum_pair_uR_L1_le_boolean hf hq0.le hq1) (by norm_num))
          (Real.rpow_nonneg hq0.le _)

/-- Elementary `(4/3, 4)` Khintchine bound for degree-1 weight (ZERO hypercontractivity):
    `W_1(g)^{2/3} ≤ 3^{1/3} 𝔼[|g|^{4/3}]`. -/
lemma levelWeight_one_rpow_le_khintchine {n : ℕ} (g : Cube n → ℝ) :
    (levelWeight 1 g) ^ ((2 : ℝ) / 3) ≤
      (3 : ℝ) ^ ((1 : ℝ) / 3) * expect (fun x => |g x| ^ ((4 : ℝ) / 3)) := by
  let g1 : Cube n → ℝ := fun x =>
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, GrossLSICut.fourierCoeff g S * walsh S x
  have hfc_g1 : ∀ S : Finset (Fin n), GrossLSICut.fourierCoeff g1 S =
      if S.card = 1 then GrossLSICut.fourierCoeff g S else 0 := by
    intro S
    have h1 : expect (fun x =>
        (∑ T ∈ (univ : Finset (Fin n)).powersetCard 1,
          GrossLSICut.fourierCoeff g T * walsh T x) * walsh S x) =
        ∑ T ∈ (univ : Finset (Fin n)).powersetCard 1,
          GrossLSICut.fourierCoeff g T * expect (fun x => walsh T x * walsh S x) := by
      calc expect (fun x =>
              (∑ T ∈ (univ : Finset (Fin n)).powersetCard 1,
                GrossLSICut.fourierCoeff g T * walsh T x) * walsh S x)
          = ∑ T ∈ (univ : Finset (Fin n)).powersetCard 1,
              expect (fun x => (GrossLSICut.fourierCoeff g T * walsh T x) * walsh S x) := by
            rw [← expect_sum]; exact GrossLSICut.expect_congr fun x => sum_mul _ _ _
        _ = ∑ T ∈ (univ : Finset (Fin n)).powersetCard 1,
              GrossLSICut.fourierCoeff g T * expect (fun x => walsh T x * walsh S x) := by
            refine sum_congr rfl fun T _ => ?_
            rw [← expect_const_mul]; exact GrossLSICut.expect_congr fun x => by ring
    change expect (fun x =>
      (∑ T ∈ (univ : Finset (Fin n)).powersetCard 1,
        GrossLSICut.fourierCoeff g T * walsh T x) * walsh S x) = _
    rw [h1]
    simp_rw [walsh_orthonormal]
    by_cases hS : S.card = 1
    · rw [if_pos hS]
      rw [sum_eq_single S]
      · simp
      · intro T _ hne; simp [hne]
      · intro hnot; exact absurd (mem_powersetCard.mpr ⟨subset_univ _, hS⟩) hnot
    · rw [if_neg hS]
      refine sum_eq_zero fun T hT => ?_
      have hne : T ≠ S := fun heq => hS (heq ▸ (mem_powersetCard.mp hT).2)
      simp [hne]
  have hg1_homog : IsHomog 1 g1 := fun S hS => by rw [hfc_g1, if_neg hS]
  have hg1_L2 : expect (fun x => (g1 x) ^ 2) = levelWeight 1 g := by
    rw [← parseval g1]
    unfold levelWeight
    simp_rw [hfc_g1]
    have hsq_if : ∀ S : Finset (Fin n),
        (if S.card = 1 then GrossLSICut.fourierCoeff g S else 0) ^ 2 =
        if S.card = 1 then (GrossLSICut.fourierCoeff g S) ^ 2 else 0 := fun S => by
      split_ifs <;> simp
    simp_rw [hsq_if]
    rw [← sum_filter]
    congr 1; ext S; simp [mem_powersetCard]
  have hg1_L4 : expect (fun x => (g1 x) ^ 4) ≤ 3 * (levelWeight 1 g) ^ 2 := by
    have hkh := (deg1_khintchine_fourth_moment hg1_homog).1
    rwa [hg1_L2] at hkh
  have hinner : levelWeight 1 g = expect (fun x => g x * g1 x) := by
    unfold levelWeight g1
    have h1 : expect (fun x => g x * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1,
        GrossLSICut.fourierCoeff g S * walsh S x) =
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1,
          GrossLSICut.fourierCoeff g S * expect (fun x => g x * walsh S x) := by
      calc expect (fun x => g x * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1,
              GrossLSICut.fourierCoeff g S * walsh S x)
          = ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1,
              expect (fun x => g x * (GrossLSICut.fourierCoeff g S * walsh S x)) := by
            rw [← expect_sum]; exact GrossLSICut.expect_congr fun x => mul_sum _ _ _
        _ = ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1,
              GrossLSICut.fourierCoeff g S * expect (fun x => g x * walsh S x) := by
            refine sum_congr rfl fun S _ => ?_
            rw [← expect_const_mul]; exact GrossLSICut.expect_congr fun x => by ring
    rw [h1]
    refine sum_congr rfl fun S _ => by rw [sq]; rfl
  -- Hölder `(4/3, 4)` on `expect (g * g1)`:
  have hhold_raw := finset_holder_rpow (univ : Finset (Cube n))
    (a := fun x => |g x| ^ ((4 : ℝ) / 3)) (b := fun x => (g1 x) ^ 4)
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ => by positivity)
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 : ℝ) / 4 < 1)
  have hhold_L : ∑ x : Cube n, (|g x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) * ((g1 x) ^ 4) ^ (1 - (3 : ℝ) / 4) =
      ∑ x : Cube n, |g x| * |g1 x| := by
    refine sum_congr rfl fun x _ => ?_
    rw [← Real.rpow_mul (abs_nonneg _), show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, Real.rpow_one,
      show (g1 x) ^ 4 = |g1 x| ^ (4 : ℕ) by rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (g1 x) ^ 4)],
      ← Real.rpow_natCast |g1 x| 4, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  rw [hhold_L] at hhold_raw
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hhold_exp : expect (fun x => |g x| * |g1 x|) ≤
      (expect (fun x => |g x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
        (expect (fun x => (g1 x) ^ 4)) ^ ((1 : ℝ) / 4) := by
    unfold GrossLSICut.expect
    rw [Real.div_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) h2pos.le,
      Real.div_rpow (sum_nonneg fun _ _ => by positivity) h2pos.le,
      div_mul_div_comm, ← Real.rpow_add h2pos, show (3 / 4 + 1 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one]
    exact div_le_div_of_nonneg_right (by simpa [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num] using hhold_raw) h2pos.le
  have hW_le : levelWeight 1 g ≤
      (expect (fun x => |g x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
        (3 * (levelWeight 1 g) ^ 2) ^ ((1 : ℝ) / 4) := by
    calc levelWeight 1 g
        = expect (fun x => g x * g1 x) := hinner
      _ ≤ expect (fun x => |g x| * |g1 x|) :=
          expect_mono fun x => by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (expect (fun x => |g x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
            (expect (fun x => (g1 x) ^ 4)) ^ ((1 : ℝ) / 4) := hhold_exp
      _ ≤ (expect (fun x => |g x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
            (3 * (levelWeight 1 g) ^ 2) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (expect_nonneg fun _ => by positivity) hg1_L4 (by norm_num))
            (Real.rpow_nonneg (expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
  by_cases hW0 : levelWeight 1 g = 0
  · rw [hW0, Real.zero_rpow (by norm_num)]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  · have hWp : 0 < levelWeight 1 g := lt_of_le_of_ne (levelWeight_nonneg 1 g) (Ne.symm hW0)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg _),
      ← Real.rpow_natCast (levelWeight 1 g) 2, ← Real.rpow_mul hWp.le] at hW_le
    have he1 : ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    rw [he1] at hW_le
    have hdiv : (levelWeight 1 g) ^ ((1 : ℝ) / 2) ≤
        (expect (fun x => |g x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) * (3 : ℝ) ^ ((1 : ℝ) / 4) := by
      have hmul : (levelWeight 1 g) ^ ((1 : ℝ) / 2) * (levelWeight 1 g) ^ ((1 : ℝ) / 2) ≤
          ((expect (fun x => |g x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) * (3 : ℝ) ^ ((1 : ℝ) / 4)) *
            (levelWeight 1 g) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hWp, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
        linarith
      exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hWp _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hWp.le _) hdiv (by norm_num : (0 : ℝ) ≤ 4 / 3)
    rw [← Real.rpow_mul hWp.le,
      Real.mul_rpow (Real.rpow_nonneg (expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
        (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at hpow
    have ha1 : (1 / 2 : ℝ) * (4 / 3) = 2 / 3 := by norm_num
    have ha2 : (3 / 4 : ℝ) * (4 / 3) = 1 := by norm_num
    have ha3 : (1 / 4 : ℝ) * (4 / 3) = 1 / 3 := by norm_num
    rw [ha1, ha2, ha3, Real.rpow_one, mul_comm] at hpow
    exact hpow

/-- **Theorem A-BH3 :**
    For EVERY Boolean function `f : Q_n → {-1, 1}`:
    `BH_3(f) ≤ 4 √6 * (‖L f‖₂² - I(f))`. -/
theorem thm_A_BH3_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    BH_m 3 f ≤ 4 * Real.sqrt 6 * (laplacianL2 f - totalInfluence f) := by
  have halw := thm_A_LW_hypergraph_shearer (r := 2) (m := 3) (by norm_num) (by norm_num) f
  have hcoef : ((3 : ℕ) : ℝ) * ((2 : ℕ).factorial : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) / (Nat.choose 3 2 : ℝ) =
      Real.sqrt 2 := by
    have hch : Nat.choose 3 2 = 3 := by decide
    rw [hch]; simp [Nat.factorial, Real.sqrt_eq_rpow]
  have he1 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = (2 : ℝ) / 3 := by norm_num
  have he2 : (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 := by norm_num
  rw [hcoef, he1, he2] at halw
  -- Plug in `q = 1 / 2`:
  have hsum_le : ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
      (levelWeight 1 (partialDeriv R f)) ^ ((2 : ℝ) / 3) ≤
      (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) *
        (2 : ℝ) ^ ((2 : ℝ) / 3) * (laplacianL2 f - totalInfluence f) ^ ((2 : ℝ) / 3) := by
    have hterm : ∀ R ∈ (univ : Finset (Fin n)).powersetCard 2,
        (levelWeight 1 (partialDeriv R f)) ^ ((2 : ℝ) / 3) ≤
          (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) *
            expect (fun x => |uR (1 / 2) R f x| ^ ((4 : ℝ) / 3)) := by
      intro R _
      have hsc := levelWeight_uR_eq (d := 1) (q := 1 / 2) (by norm_num) R f
      have hW : levelWeight 1 (partialDeriv R f) = 2 * levelWeight 1 (uR (1 / 2) R f) := by
        norm_num at hsc; linarith
      rw [hW, Real.mul_rpow (by norm_num) (levelWeight_nonneg 1 _)]
      have hkh := levelWeight_one_rpow_le_khintchine (uR (1 / 2) R f)
      calc (2 : ℝ) ^ ((2 : ℝ) / 3) * (levelWeight 1 (uR (1 / 2) R f)) ^ ((2 : ℝ) / 3)
          ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) * ((3 : ℝ) ^ ((1 : ℝ) / 3) *
              expect (fun x => |uR (1 / 2) R f x| ^ ((4 : ℝ) / 3))) :=
            mul_le_mul_of_nonneg_left hkh (by positivity)
        _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) *
              expect (fun x => |uR (1 / 2) R f x| ^ ((4 : ℝ) / 3)) := by ring
    calc ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
            (levelWeight 1 (partialDeriv R f)) ^ ((2 : ℝ) / 3)
        ≤ ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
            (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) *
              expect (fun x => |uR (1 / 2) R f x| ^ ((4 : ℝ) / 3)) := sum_le_sum hterm
      _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) *
            expect (fun x => ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
              |uR (1 / 2) R f x| ^ ((4 : ℝ) / 3)) := by
          rw [← mul_sum, expect_sum]
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) *
            ((1 / 2 : ℝ) ^ (-(2 / 3 : ℝ)) * (laplacianL2 f - totalInfluence f) ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left
            (sum_pair_uR_four_thirds_expect_le hf (by norm_num) (by norm_num)) (by positivity)
      _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) *
            (2 : ℝ) ^ ((2 : ℝ) / 3) * (laplacianL2 f - totalInfluence f) ^ ((2 : ℝ) / 3) := by
          have hinv : (1 / 2 : ℝ) ^ (-(2 / 3 : ℝ)) = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
          rw [hinv]; ring
  have hpow := Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (levelWeight_nonneg 1 _) _)
    hsum_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hE_nn := laplacianL2_sub_totalInfluence_nonneg f
  have hRHS_eq : ((2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) *
      (2 : ℝ) ^ ((2 : ℝ) / 3) * (laplacianL2 f - totalInfluence f) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
      4 * Real.sqrt 3 * (laplacianL2 f - totalInfluence f) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hE_nn _),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_mul hE_nn,
      show ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 by norm_num,
      show ((1 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 / 2 by norm_num]
    simp only [Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  rw [hRHS_eq] at hpow
  refine halw.trans ((mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg 2)).trans (le_of_eq ?_))
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  calc Real.sqrt 2 * (4 * Real.sqrt 3 * (laplacianL2 f - totalInfluence f))
      = 4 * (Real.sqrt 2 * Real.sqrt 3) * (laplacianL2 f - totalInfluence f) := by ring
    _ = 4 * Real.sqrt 6 * (laplacianL2 f - totalInfluence f) := by rw [h6]

/-- **Theorem A-BHm :**
    For EVERY Boolean function `f : Q_n → {-1, 1}` and EVERY `m ≥ 3`:
    `BH_m(f) ≤ 2 √2 * (1 + 1 / (m - 2))^{m - 2} * 3^{m - 2} * (‖L f‖₂² - I(f))`. -/
theorem thm_A_BHm_boolean {n m : ℕ} (hm : 3 ≤ m) {f : Cube n → ℝ} (hf : IsBoolean f) :
    BH_m m f ≤
      2 * Real.sqrt 2 * (1 + 1 / ((m - 2 : ℕ) : ℝ)) ^ (m - 2) * (3 : ℝ) ^ (m - 2) *
        (laplacianL2 f - totalInfluence f) := by
  have halw := thm_A_LW_hypergraph_shearer (r := 2) (m := m) (by norm_num) (by omega) f
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoef : (m : ℝ) * ((2 : ℕ).factorial : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) / (Nat.choose m 2 : ℝ) =
      2 * Real.sqrt 2 / ((m - 1 : ℕ) : ℝ) := by
    have hch : 2 * (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
      have hnat : 2 * Nat.choose m 2 = m * (m - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
      exact_mod_cast hnat
    have hch_pos : (0 : ℝ) < (Nat.choose m 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    rw [← Real.sqrt_eq_rpow, div_eq_div_iff hch_pos.ne' hm1_pos.ne']
    calc (m : ℝ) * Real.sqrt 2 * ((m - 1 : ℕ) : ℝ)
        = Real.sqrt 2 * ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by ring
      _ = Real.sqrt 2 * (2 * (Nat.choose m 2 : ℝ)) := by rw [← hch]
      _ = 2 * Real.sqrt 2 * (Nat.choose m 2 : ℝ) := by ring
  have he1 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = (2 : ℝ) / 3 := by norm_num
  have he2 : (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 := by norm_num
  rw [hcoef, he1, he2] at halw
  -- Set `q = 1 / (m - 1)` so `1 - q = (m - 2) / (m - 1)`:
  set q : ℝ := 1 / ((m - 1 : ℕ) : ℝ)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    dsimp [q]; rw [div_lt_one hm1_pos]
    exact_mod_cast (show 1 < m - 1 by omega)
  have h1mq : 1 - q = ((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
    dsimp [q]
    have hsub : ((m - 1 : ℕ) : ℝ) - 1 = ((m - 2 : ℕ) : ℝ) := by
      have : (m - 2) + 1 = m - 1 := by omega
      have hcast : ((m - 2 : ℕ) : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    field_simp [hm1_pos.ne']; linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  -- Hypercontractivity `(4/3, 2)` on `uR q R f` gives `W_{m-2}(uR q R f)^{2/3} ≤ (3^{m-2})^{2/3} 𝔼[|uR q R f|^{4/3}]`:
  have hbb_term : ∀ R ∈ (univ : Finset (Fin n)).powersetCard 2,
      (levelWeight (m - 2) (partialDeriv R f)) ^ ((2 : ℝ) / 3) ≤
        ((3 : ℝ) ^ (m - 2) / (1 - q) ^ (m - 2)) ^ ((2 : ℝ) / 3) *
          expect (fun x => |uR q R f x| ^ ((4 : ℝ) / 3)) := by
    intro R _
    have hsc := levelWeight_uR_eq (d := m - 2) (q := q) hq1.le R f
    have hW_le_T : (1 / 3 : ℝ) ^ (m - 2) * levelWeight (m - 2) (uR q R f) ≤
        expect (fun x => (noiseOp (Real.sqrt ((4 : ℝ) / 3 - 1)) (uR q R f) x) ^ 2) := by
      rw [← parseval (noiseOp (Real.sqrt ((4 : ℝ) / 3 - 1)) (uR q R f))]
      unfold levelWeight
      rw [mul_sum]
      calc ∑ S ∈ (univ : Finset (Fin n)).powersetCard (m - 2),
              (1 / 3 : ℝ) ^ (m - 2) * (GrossLSICut.fourierCoeff (uR q R f) S) ^ 2
          = ∑ S ∈ (univ : Finset (Fin n)).powersetCard (m - 2),
              (GrossLSICut.fourierCoeff (noiseOp (Real.sqrt ((4 : ℝ) / 3 - 1)) (uR q R f)) S) ^ 2 := by
            refine sum_congr rfl fun S hS => ?_
            rw [fourierCoeff_noiseOp, mul_pow, (mem_powersetCard.mp hS).2,
              ← pow_mul, mul_comm (m - 2) 2, pow_mul, Real.sq_sqrt (by norm_num)]
            norm_num
        _ ≤ ∑ S : Finset (Fin n),
              (GrossLSICut.fourierCoeff (noiseOp (Real.sqrt ((4 : ℝ) / 3 - 1)) (uR q R f)) S) ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hbb := bonami_beckner_L2_le_Lp (p := 4 / 3) (by norm_num) (by norm_num) (uR q R f)
    have h43_2 : ((4 : ℝ) / 3) / 2 = (2 : ℝ) / 3 := by norm_num
    rw [h43_2] at hbb
    have hW_rpow : ((1 / 3 : ℝ) ^ (m - 2) * levelWeight (m - 2) (uR q R f)) ^ ((2 : ℝ) / 3) ≤
        expect (fun x => |uR q R f x| ^ ((4 : ℝ) / 3)) :=
      (Real.rpow_le_rpow (mul_nonneg (by positivity) (levelWeight_nonneg _ _)) hW_le_T (by norm_num)).trans hbb
    have hW_eq : levelWeight (m - 2) (partialDeriv R f) =
        ((3 : ℝ) ^ (m - 2) / (1 - q) ^ (m - 2)) *
          ((1 / 3 : ℝ) ^ (m - 2) * levelWeight (m - 2) (uR q R f)) := by
      rw [hsc]
      have h3 : (3 : ℝ) ^ (m - 2) * (1 / 3 : ℝ) ^ (m - 2) = 1 := by
        rw [← mul_pow]; norm_num
      have h1qne : (1 - q) ^ (m - 2) ≠ 0 := (pow_pos h1mq_pos _).ne'
      calc levelWeight (m - 2) (partialDeriv R f)
          = 1 * ((1 - q) ^ (m - 2) / (1 - q) ^ (m - 2)) * levelWeight (m - 2) (partialDeriv R f) := by
            rw [div_self h1qne, one_mul, one_mul]
        _ = ((3 : ℝ) ^ (m - 2) * (1 / 3 : ℝ) ^ (m - 2)) *
              ((1 - q) ^ (m - 2) / (1 - q) ^ (m - 2)) * levelWeight (m - 2) (partialDeriv R f) := by
            rw [h3]
        _ = (3 : ℝ) ^ (m - 2) / (1 - q) ^ (m - 2) *
              ((1 / 3 : ℝ) ^ (m - 2) * ((1 - q) ^ (m - 2) * levelWeight (m - 2) (partialDeriv R f))) := by
            ring
    rw [hW_eq, Real.mul_rpow (by positivity) (mul_nonneg (by positivity) (levelWeight_nonneg _ _))]
    exact mul_le_mul_of_nonneg_left hW_rpow (by positivity)
  have hsum_le : ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
      (levelWeight (m - 2) (partialDeriv R f)) ^ ((2 : ℝ) / 3) ≤
      ((3 : ℝ) ^ (m - 2) / (1 - q) ^ (m - 2)) ^ ((2 : ℝ) / 3) *
        q ^ (-(2 / 3 : ℝ)) * (laplacianL2 f - totalInfluence f) ^ ((2 : ℝ) / 3) := by
    calc ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
            (levelWeight (m - 2) (partialDeriv R f)) ^ ((2 : ℝ) / 3)
        ≤ ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
            ((3 : ℝ) ^ (m - 2) / (1 - q) ^ (m - 2)) ^ ((2 : ℝ) / 3) *
              expect (fun x => |uR q R f x| ^ ((4 : ℝ) / 3)) := sum_le_sum hbb_term
      _ = ((3 : ℝ) ^ (m - 2) / (1 - q) ^ (m - 2)) ^ ((2 : ℝ) / 3) *
            expect (fun x => ∑ R ∈ (univ : Finset (Fin n)).powersetCard 2,
              |uR q R f x| ^ ((4 : ℝ) / 3)) := by rw [← mul_sum, expect_sum]
      _ ≤ ((3 : ℝ) ^ (m - 2) / (1 - q) ^ (m - 2)) ^ ((2 : ℝ) / 3) *
            (q ^ (-(2 / 3 : ℝ)) * (laplacianL2 f - totalInfluence f) ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (sum_pair_uR_four_thirds_expect_le hf hq0 hq1.le) (by positivity)
      _ = ((3 : ℝ) ^ (m - 2) / (1 - q) ^ (m - 2)) ^ ((2 : ℝ) / 3) *
            q ^ (-(2 / 3 : ℝ)) * (laplacianL2 f - totalInfluence f) ^ ((2 : ℝ) / 3) := by ring
  have hpow := Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (levelWeight_nonneg _ _) _)
    hsum_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hE_nn := laplacianL2_sub_totalInfluence_nonneg f
  have hRHS_eq : (((3 : ℝ) ^ (m - 2) / (1 - q) ^ (m - 2)) ^ ((2 : ℝ) / 3) *
      q ^ (-(2 / 3 : ℝ)) * (laplacianL2 f - totalInfluence f) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
      ((3 : ℝ) ^ (m - 2) / (1 - q) ^ (m - 2)) * q⁻¹ * (laplacianL2 f - totalInfluence f) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hE_nn _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hq0.le _),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (m - 2) / (1 - q) ^ (m - 2)),
      ← Real.rpow_mul hq0.le, ← Real.rpow_mul hE_nn]
    norm_num [Real.rpow_neg_one]
  rw [hRHS_eq] at hpow
  refine halw.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans (le_of_eq ?_))
  have hqinv : ((m - 1 : ℕ) : ℝ)⁻¹ * q⁻¹ = 1 := by
    dsimp [q]; rw [one_div, inv_inv, inv_mul_cancel₀ hm1_pos.ne']
  have h1mq_inv : (1 - q)⁻¹ = 1 + 1 / ((m - 2 : ℕ) : ℝ) := by
    rw [h1mq, inv_div]
    have hadd : ((m - 1 : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ) + 1 := by
      have : m - 1 = (m - 2) + 1 := by omega
      exact_mod_cast this
    rw [hadd, add_div, div_self hm2_pos.ne']
  calc 2 * Real.sqrt 2 / ((m - 1 : ℕ) : ℝ) *
          ((3 : ℝ) ^ (m - 2) / (1 - q) ^ (m - 2) * q⁻¹ * (laplacianL2 f - totalInfluence f))
      = 2 * Real.sqrt 2 * (((m - 1 : ℕ) : ℝ)⁻¹ * q⁻¹) * ((1 - q)⁻¹) ^ (m - 2) *
          (3 : ℝ) ^ (m - 2) * (laplacianL2 f - totalInfluence f) := by
        rw [inv_pow]; ring
    _ = 2 * Real.sqrt 2 * (1 + 1 / ((m - 2 : ℕ) : ℝ)) ^ (m - 2) * (3 : ℝ) ^ (m - 2) *
          (laplacianL2 f - totalInfluence f) := by
        rw [hqinv, h1mq_inv]; ring

/-- **Unconditional All-Boolean Bohnenblust--Hille Fourier entropy--influence at `m = 4`:**
    `BH_4(f) ≤ (81 √2 / 2) * (‖L f‖₂² - I(f))`. -/
theorem thm_A_BH4_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    BH_m 4 f ≤ (81 * Real.sqrt 2 / 2) * (laplacianL2 f - totalInfluence f) := by
  have h := thm_A_BHm_boolean (m := 4) (by norm_num) hf
  refine h.trans (le_of_eq ?_)
  have hc : 2 * Real.sqrt 2 * (1 + 1 / ((4 - 2 : ℕ) : ℝ)) ^ (4 - 2) * (3 : ℝ) ^ (4 - 2) =
      81 * Real.sqrt 2 / 2 := by norm_num; ring
  rw [hc]

/-! ## Part V: the Reverse-Minkowski bridge — All-Real Reverse-Minkowski Bridge `BH(f) ≤ 4 LW(f)` -/

/-- **the Reverse-Minkowski bridge (Level `r = 1`):** For EVERY real `f : Q_n → ℝ`, `BH_1(f) ≤ LW_1(f)`. -/
theorem thm_A_MASTER_level_one {n : ℕ} (f : Cube n → ℝ) :
    BH_m 1 f ≤ LW_r 1 f := by
  unfold LW_r
  have hpt : ∀ q ∈ Set.Icc (0 : ℝ) 1, BH_m 1 f ≤ F_m_div_q 1 q f := by
    intro q _
    unfold BH_m F_m_div_q
    simp only [Nat.cast_one, Nat.factorial_one, div_one, Real.one_rpow, mul_one,
      Nat.sub_self, pow_zero]
    norm_num
    have hcoeff : ∀ S ∈ (univ : Finset (Fin n)).powersetCard 1,
        |GrossLSICut.fourierCoeff f S| ≤ expect (fun x => |uR q S f x|) := by
      intro S _
      have heq : GrossLSICut.fourierCoeff f S = expect (uR q S f) := by
        have h := fourierCoeff_uR q S f ∅
        simp only [card_empty, pow_zero, one_mul, disjoint_empty_right, ite_true, union_empty] at h
        unfold GrossLSICut.fourierCoeff at h
        simp only [walsh_empty, mul_one] at h
        exact h.symm
      rw [heq]
      unfold GrossLSICut.expect
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
    have hsum : ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, |GrossLSICut.fourierCoeff f S| ≤
        expect (fun x => ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, |uR q S f x|) := by
      rw [expect_sum]; exact sum_le_sum hcoeff
    have hsq := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hsum 2
    have hjens := expect_rpow_ge_rpow_expect
      (g := fun x => ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, |uR q S f x|)
      (fun _ => sum_nonneg fun _ _ => abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)
    have h2 : ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) := fun z => Real.rpow_two z
    simp_rw [h2] at hjens
    exact hsq.trans hjens
  have hint1 : IntervalIntegrable (fun _ : ℝ => BH_m 1 f) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun q => F_m_div_q 1 q f) MeasureTheory.volume 0 1 :=
    (continuous_F_m_div_q (by norm_num) f).intervalIntegrable 0 1
  have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 hpt
  simpa using hle

/-- **the Reverse-Minkowski bridge (Part 1 — All-Real Level-`r` Reverse-Minkowski Lower Bound, `r ≥ 2`):**
    For EVERY real `f : Q_n → ℝ` and EVERY `r ≥ 2`:
    `∑_{m=r}^n (1 / m) * ((r - 1) / (r + 1))^{m - r} * BH_m(f) ≤ LW_r(f)`. -/
theorem thm_A_MASTER_level {n r : ℕ} (hr : 2 ≤ r) (f : Cube n → ℝ) :
    ∑ m ∈ Finset.Icc r n,
      (1 / (m : ℝ)) * (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) * BH_m m f ≤ LW_r r f := by
  by_cases hrn : r ≤ n
  swap
  · have hemp : Finset.Icc r n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, sum_empty]
    unfold LW_r
    exact intervalIntegral.integral_nonneg (by norm_num) (fun q hq => F_m_div_q_nonneg r hq.1 f)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrfact_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  set p : ℝ := (2 * (r : ℝ)) / ((r : ℝ) + 1)
  set θ : ℝ := (r : ℝ) / ((r : ℝ) + 1)
  have hp1 : 1 < p := by
    dsimp [p]; rw [one_lt_div (by positivity)]
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hp2 : p ≤ 2 := by
    dsimp [p]; rw [div_le_iff₀ (by positivity)]; linarith
  have hpm1 : p - 1 = ((r : ℝ) - 1) / ((r : ℝ) + 1) := by
    dsimp [p]; field_simp [show (r : ℝ) + 1 ≠ 0 by positivity]; ring
  have hpm1_pos : 0 < p - 1 := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by dsimp [θ]; rw [div_lt_one (by positivity)]; linarith
  have hinvθ : 1 / θ = ((r : ℝ) + 1) / (r : ℝ) := by dsimp [θ]; rw [one_div_div]
  -- Pointwise-in-`q` lower bound for `q ∈ [0, 1]`:
  have hpt : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      ∑ m ∈ Finset.Icc r n,
        (((r : ℝ) * (Nat.choose m r : ℝ) / (m : ℝ)) *
          (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) * BH_m m f) *
          (q ^ (r - 1) * (1 - q) ^ (m - r)) ≤ F_m_div_q r q f := by
    intro q ⟨hq0, hq1⟩
    -- Step 1: Jensen on `expect` (`z ↦ z^{(r+1)/r}` is convex):
    have hjens : (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
        expect (fun x => |uR q R f x| ^ p)) ^ (((r : ℝ) + 1) / (r : ℝ)) ≤
        expect (fun x => (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
          |uR q R f x| ^ p) ^ (((r : ℝ) + 1) / (r : ℝ))) := by
      rw [← expect_sum]
      exact expect_rpow_ge_rpow_expect
        (fun _ => sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        (by rw [one_le_div hr_pos]; linarith)
    -- Step 2: Bonami–Beckner `(p, 2)` on each `uR q R f`:
    have hbb_each : ∀ R ∈ (univ : Finset (Fin n)).powersetCard r,
        (∑ m ∈ Finset.Icc r n,
          ((1 - q) * (p - 1)) ^ (m - r) * levelWeight (m - r) (partialDeriv R f)) ^ θ ≤
        expect (fun x => |uR q R f x| ^ p) := by
      intro R _
      have hbb := bonami_beckner_L2_le_Lp hp1 hp2 (uR q R f)
      have hp_half : p / 2 = θ := by dsimp [p, θ]; ring
      rw [hp_half] at hbb
      have hL2_ge : ∑ m ∈ Finset.Icc r n,
          ((1 - q) * (p - 1)) ^ (m - r) * levelWeight (m - r) (partialDeriv R f) ≤
          expect (fun x => (noiseOp (Real.sqrt (p - 1)) (uR q R f) x) ^ 2) := by
        rw [← parseval (noiseOp (Real.sqrt (p - 1)) (uR q R f))]
        -- Partition `univ : Finset (Finset (Fin n))` by cardinality `d = m - r`:
        have hpart : ∑ m ∈ Finset.Icc r n,
            ((1 - q) * (p - 1)) ^ (m - r) * levelWeight (m - r) (partialDeriv R f) =
            ∑ d ∈ Finset.Icc 0 (n - r),
              ∑ T ∈ (univ : Finset (Fin n)).powersetCard d,
                (GrossLSICut.fourierCoeff (noiseOp (Real.sqrt (p - 1)) (uR q R f)) T) ^ 2 := by
          refine sum_nbij (fun m => m - r) ?_ ?_ ?_ ?_
          · intro m hm; rcases mem_Icc.mp hm with ⟨h1, h2⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · intro m₁ hm₁ m₂ hm₂ heq
            dsimp only at heq
            have h1 := (mem_Icc.mp hm₁).1; have h2 := (mem_Icc.mp hm₂).1; omega
          · intro d hd; rcases mem_Icc.mp hd with ⟨_, h2⟩
            exact ⟨d + r, mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
          · intro m hm
            have hrm : r ≤ m := (mem_Icc.mp hm).1
            unfold levelWeight; rw [mul_sum]
            refine sum_congr rfl fun T hT => ?_
            have hTcard : T.card = m - r := (mem_powersetCard.mp hT).2
            unfold uR
            rw [fourierCoeff_noiseOp, fourierCoeff_noiseOp, hTcard, mul_pow, mul_pow, mul_pow]
            have hp_sq : (Real.sqrt (p - 1) ^ (m - r)) ^ 2 = (p - 1) ^ (m - r) := by
              rw [← pow_mul, mul_comm (m - r) 2, pow_mul, Real.sq_sqrt hpm1_pos.le]
            have hq_sq : (Real.sqrt (1 - q) ^ (m - r)) ^ 2 = (1 - q) ^ (m - r) := by
              rw [← pow_mul, mul_comm (m - r) 2, pow_mul, Real.sq_sqrt (by linarith : 0 ≤ 1 - q)]
            rw [hp_sq, hq_sq]; ring
        rw [hpart]
        have hbi : ∑ d ∈ Finset.Icc 0 (n - r),
            ∑ T ∈ (univ : Finset (Fin n)).powersetCard d,
              (GrossLSICut.fourierCoeff (noiseOp (Real.sqrt (p - 1)) (uR q R f)) T) ^ 2 =
            ∑ T ∈ (Finset.Icc 0 (n - r)).biUnion (fun d => (univ : Finset (Fin n)).powersetCard d),
              (GrossLSICut.fourierCoeff (noiseOp (Real.sqrt (p - 1)) (uR q R f)) T) ^ 2 := by
          symm
          refine sum_biUnion ?_
          intro d₁ _ d₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro T hT₁ hT₂
          exact hne ((mem_powersetCard.mp hT₁).2.symm.trans (mem_powersetCard.mp hT₂).2)
        rw [hbi]
        exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      exact (Real.rpow_le_rpow
        (sum_nonneg fun m _ => mul_nonneg (pow_nonneg (mul_nonneg (by linarith) hpm1_pos.le) _)
          (levelWeight_nonneg _ _))
        hL2_ge hθ0.le).trans hbb
    -- Step 3: Reverse Minkowski + the hypergraph-Shearer Loomis--Whitney bound termwise:
    have hrm_ineq := reverse_minkowski (Finset.Icc r n) ((univ : Finset (Fin n)).powersetCard r)
      (a := fun m R => ((1 - q) * (p - 1)) ^ (m - r) * levelWeight (m - r) (partialDeriv R f))
      (fun m _ R _ => mul_nonneg (pow_nonneg (mul_nonneg (by linarith) hpm1_pos.le) _)
        (levelWeight_nonneg _ _))
      hθ0 hθ1
    rw [hinvθ] at hrm_ineq
    have hcomb : (∑ m ∈ Finset.Icc r n,
        ((1 - q) * (p - 1)) ^ (m - r) *
          (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
            (levelWeight (m - r) (partialDeriv R f)) ^ θ) ^ (((r : ℝ) + 1) / (r : ℝ))) ≤
        expect (fun x => (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
          |uR q R f x| ^ p) ^ (((r : ℝ) + 1) / (r : ℝ))) := by
      have hfactor_out : ∑ m ∈ Finset.Icc r n,
          ((1 - q) * (p - 1)) ^ (m - r) *
            (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
              (levelWeight (m - r) (partialDeriv R f)) ^ θ) ^ (((r : ℝ) + 1) / (r : ℝ)) =
          ∑ m ∈ Finset.Icc r n,
            (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
              (((1 - q) * (p - 1)) ^ (m - r) * levelWeight (m - r) (partialDeriv R f)) ^ θ) ^
              (((r : ℝ) + 1) / (r : ℝ)) := by
        refine sum_congr rfl fun m _ => ?_
        have hnn : 0 ≤ ((1 - q) * (p - 1)) ^ (m - r) :=
          pow_nonneg (mul_nonneg (by linarith) hpm1_pos.le) _
        have hsum_nn : 0 ≤ ∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
            (levelWeight (m - r) (partialDeriv R f)) ^ θ :=
          sum_nonneg fun _ _ => Real.rpow_nonneg (levelWeight_nonneg _ _) _
        simp_rw [Real.mul_rpow hnn (levelWeight_nonneg _ _)]
        rw [← mul_sum, Real.mul_rpow (Real.rpow_nonneg hnn _) hsum_nn,
          ← Real.rpow_mul hnn, show θ * (((r : ℝ) + 1) / (r : ℝ)) = 1 by
            dsimp [θ]; field_simp [hr_pos.ne', show (r : ℝ) + 1 ≠ 0 by positivity],
          Real.rpow_one]
      rw [hfactor_out]
      refine hrm_ineq.trans ?_
      have hsum_le : ∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
          (∑ m ∈ Finset.Icc r n,
            ((1 - q) * (p - 1)) ^ (m - r) * levelWeight (m - r) (partialDeriv R f)) ^ θ ≤
          ∑ R ∈ (univ : Finset (Fin n)).powersetCard r, expect (fun x => |uR q R f x| ^ p) :=
        sum_le_sum hbb_each
      exact (Real.rpow_le_rpow
        (sum_nonneg fun _ _ => Real.rpow_nonneg
          (sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (mul_nonneg (by linarith) hpm1_pos.le) _)
            (levelWeight_nonneg _ _)) _)
        hsum_le (by positivity)).trans hjens
    -- Multiply by `r * (r!)^{1/r} * q^{r-1}` and apply `thm_A_LW_hypergraph_shearer`:
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (mul_nonneg (mul_nonneg hr_pos.le (Real.rpow_nonneg hrfact_pos.le (1 / (r : ℝ))))
        (pow_nonneg hq0 (r - 1)))
    refine (?_ : _ ≤ _).trans hmul
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    have hrm : r ≤ m := (mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hch_pos : (0 : ℝ) < (Nat.choose m r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrm)
    have halw := thm_A_LW_hypergraph_shearer (by omega) hrm f
    have hZ_ge : (Nat.choose m r : ℝ) / (m : ℝ) * BH_m m f ≤
        (r.factorial : ℝ) ^ (1 / (r : ℝ)) *
          (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
            (levelWeight (m - r) (partialDeriv R f)) ^ θ) ^ (((r : ℝ) + 1) / (r : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left halw (div_nonneg hch_pos.le hm_pos.le)
      refine h1.trans (le_of_eq ?_)
      have hcancel : (Nat.choose m r : ℝ) / (m : ℝ) *
          ((m : ℝ) * (r.factorial : ℝ) ^ (1 / (r : ℝ)) / (Nat.choose m r : ℝ)) =
          (r.factorial : ℝ) ^ (1 / (r : ℝ)) := by
        rw [show (Nat.choose m r : ℝ) / (m : ℝ) *
            ((m : ℝ) * (r.factorial : ℝ) ^ (1 / (r : ℝ)) / (Nat.choose m r : ℝ)) =
            (r.factorial : ℝ) ^ (1 / (r : ℝ)) * ((m : ℝ) / (m : ℝ)) *
              ((Nat.choose m r : ℝ) / (Nat.choose m r : ℝ)) by ring,
          div_self hm_pos.ne', div_self hch_pos.ne', mul_one, mul_one]
      rw [← mul_assoc, hcancel]
    have hsc_nn : 0 ≤ (r : ℝ) * q ^ (r - 1) * ((1 - q) * (p - 1)) ^ (m - r) :=
      mul_nonneg (mul_nonneg hr_pos.le (pow_nonneg hq0 _))
        (pow_nonneg (mul_nonneg (by linarith) hpm1_pos.le) _)
    have hstep := mul_le_mul_of_nonneg_left hZ_ge hsc_nn
    rw [mul_pow, hpm1] at hstep
    calc ((r : ℝ) * (Nat.choose m r : ℝ) / (m : ℝ) *
            (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) * BH_m m f) *
            (q ^ (r - 1) * (1 - q) ^ (m - r))
        = (r : ℝ) * q ^ (r - 1) * ((1 - q) ^ (m - r) * (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r)) *
            ((Nat.choose m r : ℝ) / (m : ℝ) * BH_m m f) := by ring
      _ ≤ (r : ℝ) * q ^ (r - 1) * ((1 - q) ^ (m - r) * (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r)) *
            ((r.factorial : ℝ) ^ (1 / (r : ℝ)) *
              (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
                (levelWeight (m - r) (partialDeriv R f)) ^ θ) ^ (((r : ℝ) + 1) / (r : ℝ))) := hstep
      _ = (r : ℝ) * (r.factorial : ℝ) ^ (1 / (r : ℝ)) * q ^ (r - 1) *
            (((1 - q) * (p - 1)) ^ (m - r) *
              (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
                (levelWeight (m - r) (partialDeriv R f)) ^ θ) ^ (((r : ℝ) + 1) / (r : ℝ))) := by
          rw [mul_pow, hpm1]; ring
  -- Integrate `hpt` over `q ∈ [0, 1]` using `beta_integral_exact`:
  have hint_term : ∀ m ∈ Finset.Icc r n,
      IntervalIntegrable (fun q : ℝ =>
        (((r : ℝ) * (Nat.choose m r : ℝ) / (m : ℝ)) *
          (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) * BH_m m f) *
          (q ^ (r - 1) * (1 - q) ^ (m - r))) MeasureTheory.volume 0 1 := by
    intro m _
    exact (continuous_const.mul ((continuous_id.pow (r - 1)).mul
      ((continuous_const.sub continuous_id).pow (m - r)))).intervalIntegrable 0 1
  have hintL : IntervalIntegrable (fun q : ℝ =>
      ∑ m ∈ Finset.Icc r n,
        (((r : ℝ) * (Nat.choose m r : ℝ) / (m : ℝ)) *
          (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) * BH_m m f) *
          (q ^ (r - 1) * (1 - q) ^ (m - r))) MeasureTheory.volume 0 1 :=
    (continuous_finsetSum _ fun m _ =>
      continuous_const.mul ((continuous_id.pow (r - 1)).mul
        ((continuous_const.sub continuous_id).pow (m - r)))).intervalIntegrable 0 1
  have hintR : IntervalIntegrable (fun q => F_m_div_q r q f) MeasureTheory.volume 0 1 :=
    (continuous_F_m_div_q (by omega) f).intervalIntegrable 0 1
  have hint_le := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hintL hintR hpt
  rw [intervalIntegral.integral_finsetSum hint_term] at hint_le
  refine (le_of_eq ?_).trans hint_le
  refine sum_congr rfl fun m hm => ?_
  have hrm : r ≤ m := (mem_Icc.mp hm).1
  have hch_pos : (0 : ℝ) < (Nat.choose m r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrm)
  rw [intervalIntegral.integral_const_mul, beta_integral_exact (by omega) hrm]
  rw [show (((r : ℝ) * (Nat.choose m r : ℝ) / (m : ℝ)) *
        (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) * BH_m m f) *
        (1 / ((r : ℝ) * (Nat.choose m r : ℝ))) =
      (1 / (m : ℝ)) * (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) * BH_m m f *
        (((r : ℝ) * (Nat.choose m r : ℝ)) / ((r : ℝ) * (Nat.choose m r : ℝ))) by ring,
    div_self (mul_ne_zero hr_pos.ne' hch_pos.ne'), mul_one]

/-! ### Elementary Proof of `4 * ∑_{r=2}^m ((r - 1) / (r + 1))^{m - r} ≥ m` for ALL `m ≥ 2` -/

lemma exp_two_sevenths_le : Real.exp (2 / 7 : ℝ) ≤ 4 / 3 := by
  have hb := Real.exp_bound (x := (2 / 7 : ℝ)) (n := 4)
    (by norm_num : |(2 / 7 : ℝ)| ≤ 1) (by norm_num : 0 < 4)
  have habs := (abs_sub_le_iff.mp hb).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at habs
  norm_num at habs
  linarith

lemma exp_six_fifths_le : Real.exp (6 / 5 : ℝ) ≤ 10 / 3 := by
  have hb := Real.exp_bound (x := (3 / 5 : ℝ)) (n := 6)
    (by norm_num : |(3 / 5 : ℝ)| ≤ 1) (by norm_num : 0 < 6)
  have habs := (abs_sub_le_iff.mp hb).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at habs
  norm_num at habs
  have h35 : Real.exp (3 / 5 : ℝ) ≤ 1823 / 1000 := by linarith
  have hsq : Real.exp (6 / 5 : ℝ) = (Real.exp (3 / 5 : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [hsq]
  have hpos := (Real.exp_pos (3 / 5 : ℝ)).le
  nlinarith

lemma c_m_div_m_ge_quarter : ∀ m : ℕ, 2 ≤ m →
    (m : ℝ) / 4 ≤ ∑ r ∈ Finset.Icc 2 m, (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) := by
  intro m hm
  by_cases hsmall : m ≤ 20
  · interval_cases m <;> norm_num [Finset.sum_Icc_succ_top]
  · have hm21 : 21 ≤ m := by omega
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (21 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm21
      linarith
    -- Define smooth, increasing, convex `φ(t) = exp(-2(m - t) / (t - 1))` on `(1, m]`:
    let φ : ℝ → ℝ := fun t => Real.exp (-2 * ((m : ℝ) - t) / (t - 1))
    let φ' : ℝ → ℝ := fun t => (2 * ((m : ℝ) - 1) / (t - 1) ^ 2) * φ t
    have hφ_deriv : ∀ t : ℝ, 1 < t → HasDerivAt φ (φ' t) t := by
      intro t ht
      have ht1 : t - 1 ≠ 0 := by linarith
      have hnum : HasDerivAt (fun s : ℝ => -2 * ((m : ℝ) - s)) 2 t := by
        have h1 : HasDerivAt (fun s : ℝ => (m : ℝ) - s) (-1) t := by
          simpa using (hasDerivAt_const t (m : ℝ)).fun_sub (hasDerivAt_id t)
        simpa using h1.const_mul (-2)
      have hden : HasDerivAt (fun s : ℝ => s - 1) 1 t := by
        simpa using (hasDerivAt_id t).sub_const 1
      have hq : HasDerivAt (fun s : ℝ => -2 * ((m : ℝ) - s) / (s - 1))
          (2 * ((m : ℝ) - 1) / (t - 1) ^ 2) t := by
        refine (hnum.div hden ht1).congr_deriv ?_
        field_simp [ht1]; ring
      simpa [φ, φ', mul_comm] using hq.exp
    have hφ'_deriv : ∀ t : ℝ, 1 < t →
        HasDerivAt φ' ((4 * ((m : ℝ) - 1) * ((m : ℝ) - t) / (t - 1) ^ 4) * φ t) t := by
      intro t ht
      have ht1 : t - 1 ≠ 0 := by linarith
      have hpow2 : HasDerivAt (fun s : ℝ => (s - 1) ^ 2) (2 * (t - 1)) t := by
        have h1 : HasDerivAt (fun s : ℝ => s - 1) 1 t := by simpa using (hasDerivAt_id t).sub_const 1
        have hcomp := (hasDerivAt_pow 2 (t - 1)).comp t h1
        simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hcomp
      have hfrac : HasDerivAt (fun s : ℝ => 2 * ((m : ℝ) - 1) / (s - 1) ^ 2)
          (-4 * ((m : ℝ) - 1) / (t - 1) ^ 3) t := by
        refine ((hasDerivAt_const t (2 * ((m : ℝ) - 1))).div hpow2 (pow_ne_zero 2 ht1)).congr_deriv ?_
        field_simp [ht1]; ring
      refine (hfrac.fun_mul (hφ_deriv t ht)).congr_deriv ?_
      dsimp only [φ']
      field_simp [ht1]; ring
    -- `φ` is monotone increasing on `(1, m]` and convex (`φ(t) ≥ φ(c) + φ'(c)(t - c)`):
    have hφ_mono : MonotoneOn φ (Set.Ici (2 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 2) ?_ ?_ ?_
      · intro t ht; exact (hφ_deriv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ici] at ht
        exact (hφ_deriv t (by linarith [Set.mem_Ioi.mp ht])).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        rw [(hφ_deriv t (by linarith [Set.mem_Ioi.mp ht])).deriv]
        dsimp [φ', φ]; positivity
    have hφ'_mono : MonotoneOn φ' (Set.Icc (2 : ℝ) (m : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 2 (m : ℝ)) ?_ ?_ ?_
      · intro t ht; exact (hφ'_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        exact (hφ'_deriv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hφ'_deriv t (by linarith [ht.1])).deriv]
        have hmt : 0 ≤ (m : ℝ) - t := by linarith [ht.2]
        have hφp : 0 ≤ φ t := (Real.exp_pos _).le
        have ht1p : 0 < (t - 1) ^ 4 := pow_pos (by linarith [ht.1]) 4
        exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm1_pos.le) hmt) ht1p.le) hφp
    -- Tangent-line lower bound `φ(t) ≥ φ(c) + φ'(c) * (t - c)` for `t, c ∈ [2, m]`:
    have htan : ∀ c ∈ Set.Icc (2 : ℝ) (m : ℝ), ∀ t ∈ Set.Icc (2 : ℝ) (m : ℝ),
        φ c + φ' c * (t - c) ≤ φ t := by
      intro c hc t ht
      let ψ : ℝ → ℝ := fun s => φ s - φ c - φ' c * (s - c)
      have hψ_deriv : ∀ s : ℝ, 1 < s → HasDerivAt ψ (φ' s - φ' c) s := by
        intro s hs
        have hlin : HasDerivAt (fun u : ℝ => φ' c * (u - c)) (φ' c) s := by
          simpa using ((hasDerivAt_id s).sub_const c).const_mul (φ' c)
        exact ((hφ_deriv s hs).sub_const (φ c)).fun_sub hlin
      rcases le_total c t with hct | htc
      · have hinc : MonotoneOn ψ (Set.Icc c (m : ℝ)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc c (m : ℝ)) ?_ ?_ ?_
          · intro s hs; exact (hψ_deriv s (by linarith [hc.1, hs.1])).continuousAt.continuousWithinAt
          · intro s hs; rw [interior_Icc] at hs
            exact (hψ_deriv s (by linarith [hc.1, hs.1])).differentiableAt.differentiableWithinAt
          · intro s hs; rw [interior_Icc] at hs
            rw [(hψ_deriv s (by linarith [hc.1, hs.1])).deriv]
            linarith [hφ'_mono hc ⟨by linarith [hc.1, hs.1], hs.2.le⟩ hs.1.le]
        have h0 := hinc ⟨le_rfl, hc.2⟩ ⟨hct, ht.2⟩ hct
        dsimp [ψ] at h0; linarith
      · have hdec : AntitoneOn ψ (Set.Icc (2 : ℝ) c) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 2 c) ?_ ?_ ?_
          · intro s hs; exact (hψ_deriv s (by linarith [hs.1])).continuousAt.continuousWithinAt
          · intro s hs; rw [interior_Icc] at hs
            exact (hψ_deriv s (by linarith [hs.1])).differentiableAt.differentiableWithinAt
          · intro s hs; rw [interior_Icc] at hs
            rw [(hψ_deriv s (by linarith [hs.1])).deriv]
            linarith [hφ'_mono ⟨hs.1.le, by linarith [hs.2, hc.2]⟩ hc hs.2.le]
        have h0 := hdec ⟨ht.1, htc⟩ ⟨hc.1, le_rfl⟩ htc
        dsimp [ψ] at h0; linarith
    -- Midpoint integral lower bound on any `[a, b] ⊆ [2, m]`:
    have hmid_int : ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ (m : ℝ) →
        (b - a) * φ ((a + b) / 2) ≤ ∫ t in a..b, φ t := by
      intro a b ha hab hb
      set c := (a + b) / 2
      have hc : c ∈ Set.Icc (2 : ℝ) (m : ℝ) := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
      have hintL : IntervalIntegrable (fun t => φ c + φ' c * (t - c)) MeasureTheory.volume a b :=
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable a b
      have hintR : IntervalIntegrable φ MeasureTheory.volume a b := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        intro t ht
        exact (hφ_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
      have hle := intervalIntegral.integral_mono_on hab hintL hintR
        (fun t ht => htan c hc t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have heval : ∫ t in a..b, (φ c + φ' c * (t - c)) = (b - a) * φ c := by
        have hd : ∀ t ∈ Set.uIcc a b,
            HasDerivAt (fun s => φ c * s + φ' c * (s - c) ^ 2 / 2) (φ c + φ' c * (t - c)) t := by
          intro t _
          have h1 : HasDerivAt (fun s => φ c * s) (φ c) t := by
            simpa using (hasDerivAt_id t).const_mul (φ c)
          have h2 : HasDerivAt (fun s => φ' c * (s - c) ^ 2 / 2) (φ' c * (t - c)) t := by
            have ha1 : HasDerivAt (fun s => (s - c) ^ 2) (2 * (t - c)) t := by
              have hcomp := (hasDerivAt_pow 2 (t - c)).comp t ((hasDerivAt_id t).sub_const c)
              simpa only [Function.comp_def, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hcomp
            refine ((ha1.const_mul (φ' c)).div_const 2).congr_deriv ?_; ring
          exact h1.fun_add h2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hintL]
        dsimp [c]; ring
      rwa [heval] at hle
    -- Compare integral `∫_2^m φ` to discrete sum `∑_{r=3}^m φ(r)`:
    have hriemann : ∀ k : ℕ, 2 ≤ k → k ≤ m →
        ∫ t in (2 : ℝ)..(k : ℝ), φ t ≤ ∑ r ∈ Finset.Icc 3 k, φ (r : ℝ) := by
      intro k hk _
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hstep : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), φ t ≤ φ ((k + 1 : ℕ) : ℝ) := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hle_k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hint1 : IntervalIntegrable φ MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le hle_k]
            intro t ht; exact (hφ_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
          have hint2 : IntervalIntegrable (fun _ => φ ((k + 1 : ℕ) : ℝ)) MeasureTheory.volume
              (k : ℝ) ((k + 1 : ℕ) : ℝ) := continuous_const.intervalIntegrable _ _
          have hm_le := intervalIntegral.integral_mono_on hle_k hint1 hint2
            (fun t ht => hφ_mono (Set.mem_Ici.mpr (by linarith [ht.1]))
              (Set.mem_Ici.mpr (by linarith [hk2, hle_k])) ht.2)
          simp only [intervalIntegral.integral_const, smul_eq_mul] at hm_le
          have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
          rwa [hdiff, one_mul] at hm_le
        have hintA : IntervalIntegrable φ MeasureTheory.volume (2 : ℝ) (k : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by exact_mod_cast hk : (2 : ℝ) ≤ (k : ℝ))]
          intro t ht; exact (hφ_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
        have hintB : IntervalIntegrable φ MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
          intro t ht
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          exact (hφ_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
        rw [← intervalIntegral.integral_add_adjacent_intervals hintA hintB,
          Finset.sum_Icc_succ_top (by omega : 3 ≤ k + 1)]
        linarith [ih (by omega)]
    -- Compare `φ(r) ≤ ((r - 1) / (r + 1))^{m - r}` for `r ≥ 2`:
    have hφ_le_rat : ∀ r ∈ Finset.Icc 2 m,
        φ (r : ℝ) ≤ (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) := by
      intro r hr
      rcases mem_Icc.mp hr with ⟨hr2, hrm⟩
      have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        linarith
      have hrp1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
      have hexp1 : ((r : ℝ) + 1) / ((r : ℝ) - 1) ≤ Real.exp (2 / ((r : ℝ) - 1)) := by
        have hadd : ((r : ℝ) + 1) / ((r : ℝ) - 1) = 2 / ((r : ℝ) - 1) + 1 := by
          field_simp [hr1_pos.ne']; ring
        rw [hadd]
        exact Real.add_one_le_exp _
      have hinv : Real.exp (-(2 / ((r : ℝ) - 1))) ≤ ((r : ℝ) - 1) / ((r : ℝ) + 1) := by
        rw [Real.exp_neg]
        have h := inv_anti₀ (div_pos hrp1_pos hr1_pos) hexp1
        rwa [inv_div] at h
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hinv (m - r)
      rw [← Real.exp_nat_mul] at hpow
      refine (le_of_eq ?_).trans hpow
      dsimp [φ]; congr 1
      rw [Nat.cast_sub hrm]; ring
    -- Evaluate integral on `[a₁, a₂]` and `[a₂, m]`:
    set a₁ : ℝ := 1 + ((m : ℝ) - 1) / 2
    set a₂ : ℝ := 1 + 3 * ((m : ℝ) - 1) / 4
    have ha₁2 : 2 ≤ a₁ := by
      dsimp [a₁]
      have h21 : (21 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm21
      linarith
    have ha₁a₂ : a₁ ≤ a₂ := by dsimp [a₁, a₂]; linarith
    have ha₂m : a₂ ≤ (m : ℝ) := by dsimp [a₂]; linarith
    have hint2a₁ : 0 ≤ ∫ t in (2 : ℝ)..a₁, φ t :=
      intervalIntegral.integral_nonneg ha₁2 (fun _ _ => (Real.exp_pos _).le)
    have hint_all : (∫ t in (2 : ℝ)..a₁, φ t) + (∫ t in a₁..a₂, φ t) + (∫ t in a₂..(m : ℝ), φ t) =
        ∫ t in (2 : ℝ)..(m : ℝ), φ t := by
      have hcont : ∀ u v : ℝ, 2 ≤ u → u ≤ v → IntervalIntegrable φ MeasureTheory.volume u v := by
        intro u v hu huv
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le huv]
        intro t ht; exact (hφ_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
      rw [intervalIntegral.integral_add_adjacent_intervals (hcont 2 a₁ le_rfl ha₁2) (hcont a₁ a₂ ha₁2 ha₁a₂),
        intervalIntegral.integral_add_adjacent_intervals (hcont 2 a₂ le_rfl (by linarith)) (hcont a₂ m (by linarith) ha₂m)]
    have hm1 := hmid_int a₁ a₂ ha₁2 ha₁a₂ (by linarith)
    have hm2 := hmid_int a₂ (m : ℝ) (by linarith) ha₂m le_rfl
    have hφ_c1 : (3 / 10 : ℝ) ≤ φ ((a₁ + a₂) / 2) := by
      have heq : -2 * ((m : ℝ) - (a₁ + a₂) / 2) / ((a₁ + a₂) / 2 - 1) = -(6 / 5 : ℝ) := by
        rw [show (m : ℝ) - (a₁ + a₂) / 2 = (3 / 8 : ℝ) * ((m : ℝ) - 1) by dsimp [a₁, a₂]; ring,
          show (a₁ + a₂) / 2 - 1 = (5 / 8 : ℝ) * ((m : ℝ) - 1) by dsimp [a₁, a₂]; ring,
          show -2 * (3 / 8 * ((m : ℝ) - 1)) = -(3 / 4 : ℝ) * ((m : ℝ) - 1) by ring,
          mul_div_mul_right _ _ hm1_pos.ne']
        norm_num
      dsimp [φ]; rw [heq, Real.exp_neg]
      have h := inv_anti₀ (Real.exp_pos (6 / 5 : ℝ)) exp_six_fifths_le
      norm_num at h; exact h
    have hφ_c2 : (3 / 4 : ℝ) ≤ φ ((a₂ + (m : ℝ)) / 2) := by
      have heq : -2 * ((m : ℝ) - (a₂ + (m : ℝ)) / 2) / ((a₂ + (m : ℝ)) / 2 - 1) = -(2 / 7 : ℝ) := by
        rw [show (m : ℝ) - (a₂ + (m : ℝ)) / 2 = (1 / 8 : ℝ) * ((m : ℝ) - 1) by dsimp [a₂]; ring,
          show (a₂ + (m : ℝ)) / 2 - 1 = (7 / 8 : ℝ) * ((m : ℝ) - 1) by dsimp [a₂]; ring,
          show -2 * (1 / 8 * ((m : ℝ) - 1)) = -(1 / 4 : ℝ) * ((m : ℝ) - 1) by ring,
          mul_div_mul_right _ _ hm1_pos.ne']
        norm_num
      dsimp [φ]; rw [heq, Real.exp_neg]
      have h := inv_anti₀ (Real.exp_pos (2 / 7 : ℝ)) exp_two_sevenths_le
      norm_num at h; exact h
    have hlow1 : ((m : ℝ) - 1) / 4 * (3 / 10) ≤ ∫ t in a₁..a₂, φ t := by
      have hw : a₂ - a₁ = ((m : ℝ) - 1) / 4 := by dsimp [a₁, a₂]; ring
      rw [hw] at hm1
      exact (mul_le_mul_of_nonneg_left hφ_c1 (by linarith)).trans hm1
    have hlow2 : ((m : ℝ) - 1) / 4 * (3 / 4) ≤ ∫ t in a₂..(m : ℝ), φ t := by
      have hw : (m : ℝ) - a₂ = ((m : ℝ) - 1) / 4 := by dsimp [a₂]; ring
      rw [hw] at hm2
      exact (mul_le_mul_of_nonneg_left hφ_c2 (by linarith)).trans hm2
    have hsum_ge : ∑ r ∈ Finset.Icc 3 m, φ (r : ℝ) ≤
        ∑ r ∈ Finset.Icc 2 m, (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) := by
      calc ∑ r ∈ Finset.Icc 3 m, φ (r : ℝ)
          ≤ ∑ r ∈ Finset.Icc 2 m, φ (r : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by omega))
              (fun _ _ _ => (Real.exp_pos _).le)
        _ ≤ ∑ r ∈ Finset.Icc 2 m, (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) :=
            sum_le_sum hφ_le_rat
    have h21r : (21 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm21
    have hriem := hriemann m hm le_rfl
    linarith

/-- **the Reverse-Minkowski bridge (Part 2 — Global All-Real Bridge `BH(f) ≤ 4 * LW(f)`):**
    For EVERY real function `f : Q_n → ℝ`: `BH(f) ≤ 4 * LW(f)`. -/
theorem thm_A_MASTER_global_BH_le_4_LW {n : ℕ} (f : Cube n → ℝ) :
    BH f ≤ 4 * LW f := by
  by_cases hn0 : n = 0
  · subst hn0; unfold BH LW; simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    -- Split `r = 1` and `r ∈ [2, n]` in `LW f`:
    have hLW_ge : BH_m 1 f + ∑ r ∈ Finset.Icc 2 n, ∑ m ∈ Finset.Icc r n,
        (1 / (m : ℝ)) * (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) * BH_m m f ≤ LW f := by
      unfold LW
      have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext r; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp)]
      exact add_le_add (thm_A_MASTER_level_one f)
        (sum_le_sum fun r hr => thm_A_MASTER_level (mem_Icc.mp hr).1 f)
    -- Swap sums `∑_{r=2}^n ∑_{m=r}^n = ∑_{m=2}^n ∑_{r=2}^m`:
    have hswap : ∑ r ∈ Finset.Icc 2 n, ∑ m ∈ Finset.Icc r n,
        (1 / (m : ℝ)) * (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) * BH_m m f =
        ∑ m ∈ Finset.Icc 2 n,
          ((∑ r ∈ Finset.Icc 2 m, (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r)) / (m : ℝ)) * BH_m m f := by
      have h1 : ∀ r ∈ Finset.Icc 2 n,
          ∑ m ∈ Finset.Icc r n,
            (1 / (m : ℝ)) * (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) * BH_m m f =
          ∑ m ∈ Finset.Icc 2 n,
            if r ≤ m then (1 / (m : ℝ)) * (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r) * BH_m m f else 0 := by
        intro r hr
        rw [← sum_filter]
        congr 1; ext m; simp only [mem_Icc, mem_filter]; have := (mem_Icc.mp hr).1; omega
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun m hm => ?_
      have hm2 : 2 ≤ m := (mem_Icc.mp hm).1
      have hmn : m ≤ n := (mem_Icc.mp hm).2
      rw [← sum_filter]
      have hfilt : (Finset.Icc 2 n).filter (fun r => r ≤ m) = Finset.Icc 2 m := by
        ext r; simp only [mem_filter, mem_Icc]; omega
      rw [hfilt, sum_div, sum_mul]
      refine sum_congr rfl fun r _ => by ring
    rw [hswap] at hLW_ge
    have hBH_le : (1 / 4 : ℝ) * BH f ≤
        BH_m 1 f + ∑ m ∈ Finset.Icc 2 n,
          ((∑ r ∈ Finset.Icc 2 m, (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r)) / (m : ℝ)) * BH_m m f := by
      unfold BH
      have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext r; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp), mul_add, mul_sum]
      refine add_le_add ?_ (sum_le_sum fun m hm => ?_)
      · linarith [BH_m_nonneg 1 f]
      · have hm2 : 2 ≤ m := (mem_Icc.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcm := c_m_div_m_ge_quarter m hm2
        have hdiv : (1 / 4 : ℝ) ≤
            (∑ r ∈ Finset.Icc 2 m, (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (m - r)) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]; linarith
        exact mul_le_mul_of_nonneg_right hdiv (BH_m_nonneg m f)
    linarith

/-- **the Reverse-Minkowski bridge (Part 4 — Exact All-`r` Binomial `L²` Identity):**
    For EVERY real `f : Q_n → ℝ`, EVERY `r ≥ 2`, and EVERY `q ≤ 1`:
    `q^{r-2} ∑_{|R|=r} 𝔼[u_R(q)^2] = (1 / (r(r-1))) ∑_{k=r}^n k(k-1) W_k(f) C(k-2, r-2) q^{r-2} (1 - q)^{k-r}`. -/
theorem thm_A_MASTER_binomial_L2 {n r : ℕ} (hr : 2 ≤ r) {q : ℝ} (hq1 : q ≤ 1) (f : Cube n → ℝ) :
    q ^ (r - 2) * ∑ R ∈ (univ : Finset (Fin n)).powersetCard r, expect (fun x => (uR q R f x) ^ 2) =
      (1 / ((r * (r - 1) : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Icc r n, ((k * (k - 1) : ℕ) : ℝ) * levelWeight k f *
          ((Nat.choose (k - 2) (r - 2) : ℝ) * q ^ (r - 2) * (1 - q) ^ (k - r)) := by
  by_cases hrn : r ≤ n
  swap
  · have hemp1 : (univ : Finset (Fin n)).powersetCard r = ∅ := by
      rw [Finset.powersetCard_eq_empty]; simp; omega
    have hemp2 : Finset.Icc r n = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hemp1, hemp2]
  have hparse : ∀ R ∈ (univ : Finset (Fin n)).powersetCard r,
      expect (fun x => (uR q R f x) ^ 2) =
        ∑ k ∈ Finset.Icc r n, (1 - q) ^ (k - r) * levelMarginal k f R := by
    intro R hR
    have hRcard : R.card = r := (mem_powersetCard.mp hR).2
    rw [← parseval (uR q R f)]
    -- Group `T : Finset (Fin n)` by cardinality `d = k - r` (terms with `Disjoint R T` have `|T| ≤ n - r`):
    have hsplit : ∑ T : Finset (Fin n), (GrossLSICut.fourierCoeff (uR q R f) T) ^ 2 =
        ∑ d ∈ Finset.Icc 0 (n - r),
          ∑ T ∈ (univ : Finset (Fin n)).powersetCard d,
            (GrossLSICut.fourierCoeff (uR q R f) T) ^ 2 := by
      have hbi : ∑ d ∈ Finset.Icc 0 (n - r),
          ∑ T ∈ (univ : Finset (Fin n)).powersetCard d,
            (GrossLSICut.fourierCoeff (uR q R f) T) ^ 2 =
          ∑ T ∈ (Finset.Icc 0 (n - r)).biUnion (fun d => (univ : Finset (Fin n)).powersetCard d),
            (GrossLSICut.fourierCoeff (uR q R f) T) ^ 2 := by
        symm
        refine sum_biUnion ?_
        intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro T hT₁ hT₂
        exact hne ((mem_powersetCard.mp hT₁).2.symm.trans (mem_powersetCard.mp hT₂).2)
      rw [hbi]
      symm
      refine sum_subset (subset_univ _) fun T _ hnot => ?_
      rw [fourierCoeff_uR]
      split_ifs with hdisj
      · exfalso; apply hnot
        refine mem_biUnion.mpr ⟨T.card, mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩,
          mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
        have hle : (R ∪ T).card ≤ n := by
          simpa using card_le_univ (R ∪ T)
        rw [card_union_of_disjoint hdisj, hRcard] at hle; omega
      · simp
    rw [hsplit]
    refine (sum_nbij (fun k => k - r) ?_ ?_ ?_ ?_).symm
    · intro k hk; rcases mem_Icc.mp hk with ⟨h1, h2⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have h1 := (mem_Icc.mp hk₁).1; have h2 := (mem_Icc.mp hk₂).1; omega
    · intro d hd; rcases mem_Icc.mp hd with ⟨_, h2⟩
      exact ⟨d + r, mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro k hk
      have hrk : r ≤ k := (mem_Icc.mp hk).1
      rw [← levelWeight_partialDeriv_eq_levelMarginal hRcard hrk f, ← levelWeight_uR_eq hq1 R f]
      rfl
  rw [sum_congr rfl hparse, sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hrk : r ≤ k := (mem_Icc.mp hk).1
  rw [← mul_sum, sum_levelMarginal_eq_choose_mul_levelWeight]
  have hbin : (Nat.choose k r : ℝ) * ((r * (r - 1) : ℕ) : ℝ) =
      ((k * (k - 1) : ℕ) : ℝ) * (Nat.choose (k - 2) (r - 2) : ℝ) := by
    have hnat : Nat.choose k r * (r * (r - 1)) = k * (k - 1) * Nat.choose (k - 2) (r - 2) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hrk
      have h2 := Nat.choose_mul_factorial_mul_factorial (show r - 2 ≤ k - 2 by omega)
      have hs : k - 2 - (r - 2) = k - r := by omega
      rw [hs] at h2
      have hfr : r.factorial = r * (r - 1) * (r - 2).factorial := by
        cases r with
        | zero => omega
        | succ r1 =>
          cases r1 with
          | zero => omega
          | succ r2 => simp [Nat.factorial_succ]; ring
      have hfk : k.factorial = k * (k - 1) * (k - 2).factorial := by
        cases k with
        | zero => omega
        | succ k1 =>
          cases k1 with
          | zero => omega
          | succ k2 => simp [Nat.factorial_succ]; ring
      have h3 : (Nat.choose k r * (r * (r - 1))) * ((r - 2).factorial * (k - r).factorial) =
          (k * (k - 1) * Nat.choose (k - 2) (r - 2)) * ((r - 2).factorial * (k - r).factorial) := by
        calc (Nat.choose k r * (r * (r - 1))) * ((r - 2).factorial * (k - r).factorial)
            = Nat.choose k r * (r * (r - 1) * (r - 2).factorial) * (k - r).factorial := by ring
          _ = Nat.choose k r * r.factorial * (k - r).factorial := by rw [← hfr]
          _ = k.factorial := h1
          _ = k * (k - 1) * (k - 2).factorial := hfk
          _ = k * (k - 1) * (Nat.choose (k - 2) (r - 2) * (r - 2).factorial * (k - r).factorial) := by
              rw [← h2]
          _ = (k * (k - 1) * Nat.choose (k - 2) (r - 2)) * ((r - 2).factorial * (k - r).factorial) := by
              ring
      exact Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (Nat.factorial_pos (r - 2)) (Nat.factorial_pos (k - r))) h3
    exact_mod_cast hnat
  have hrpos : ((r * (r - 1) : ℕ) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'
  have hch_eq : (Nat.choose k r : ℝ) =
      (1 / ((r * (r - 1) : ℕ) : ℝ)) * (((k * (k - 1) : ℕ) : ℝ) * (Nat.choose (k - 2) (r - 2) : ℝ)) := by
    rw [one_div_mul_eq_div, eq_div_iff hrpos]
    exact hbin
  rw [hch_eq]; ring

/-- Exact noise scaling of `BH_m`: `BH_m m (T_ρ f) = (ρ^2)^m * BH_m m f` for `m ≥ 1`. -/
lemma BH_m_noiseOp {n m : ℕ} (hm : 1 ≤ m) (ρ : ℝ) (f : Cube n → ℝ) :
    BH_m m (noiseOp ρ f) = (ρ ^ 2) ^ m * BH_m m f := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold BH_m
  have hsum : ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
      |GrossLSICut.fourierCoeff (noiseOp ρ f) S| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) =
      (|ρ| ^ m) ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
          |GrossLSICut.fourierCoeff f S| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [fourierCoeff_noiseOp, (mem_powersetCard.mp hS).2, abs_mul, abs_pow,
      Real.mul_rpow (pow_nonneg (abs_nonneg _) _) (abs_nonneg _)]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (pow_nonneg (abs_nonneg _) _) _)
      (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (pow_nonneg (abs_nonneg _) _)]
  have hexp : (2 * (m : ℝ)) / ((m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ)) = 2 := by
    field_simp [hm_pos.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
  rw [hexp, Real.rpow_two, ← pow_mul, mul_comm m 2, pow_mul, sq_abs]
  ring

/-- **the Reverse-Minkowski bridge (Part 3 — Unconditional Boolean Noise-Smoothed All-`m` Bohnenblust--Hille Fourier entropy--influence at `ρ = 1 / √3`):**
    For EVERY Boolean function `f : Q_n → {-1, 1}`:
    `∑_{m=2}^n (1 / m) * BH_m(T_{1/√3} f) ≤ (2 √2 / 9) * (‖L f‖₂² - I(f))`. -/
theorem thm_A_MASTER_noise_smoothed_BH {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    ∑ m ∈ Finset.Icc 2 n, (1 / (m : ℝ)) * BH_m m (noiseOp (1 / Real.sqrt 3) f) ≤
      (2 * Real.sqrt 2 / 9) * (laplacianL2 f - totalInfluence f) := by
  have hm2 := thm_A_MASTER_level (r := 2) (by norm_num) f
  have hlw2 := thm_LW2_boolean hf
  have hcomb := hm2.trans hlw2
  have hLHS : ∑ m ∈ Finset.Icc 2 n, (1 / (m : ℝ)) * BH_m m (noiseOp (1 / Real.sqrt 3) f) =
      (1 / 9 : ℝ) * ∑ m ∈ Finset.Icc 2 n,
        (1 / (m : ℝ)) * (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) ^ (m - 2) * BH_m m f := by
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hm2' : 2 ≤ m := (mem_Icc.mp hm).1
    rw [BH_m_noiseOp (by omega)]
    have hsq : ((1 / Real.sqrt 3) ^ 2) ^ m = (1 / 9 : ℝ) * (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) ^ (m - 2) := by
      have h13 : (1 / Real.sqrt 3) ^ 2 = (1 / 3 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hr : ((2 : ℝ) - 1) / ((2 : ℝ) + 1) = (1 / 3 : ℝ) := by norm_num
      rw [h13, hr]
      have hadd : m = 2 + (m - 2) := by omega
      conv_lhs => rw [hadd]
      rw [pow_add]; norm_num
    rw [hsq]; ring
  rw [hLHS]
  have hmul := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 1 / 9)
  linarith

/-! ## Part VI: the one-step semigroup recursion, the degree-3 Boolean Loomis--Whitney bound, the degree-4 Boolean Loomis--Whitney bound, & the geometric contraction corollary -/

/-- Exact 4th-moment bound for `ν_{√(1-q₁), x}`-linear functions:
    `𝔼_ν[(∑_k c_k ψ_k)^4] ≤ max(3, (4 - 3 q₁) / q₁) * (∑_k c_k^2)^2`. -/
lemma pbiased_deg1_fourth_moment_le {n : ℕ} {q₁ : ℝ} (hq0 : 0 < q₁) (hq1 : q₁ ≤ 1)
    (x : Cube n) (c : Fin n → ℝ) :
    ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q₁)) x y *
        (∑ k : Fin n, c k * ((bitSign (y k) - Real.sqrt (1 - q₁) * bitSign (x k)) / Real.sqrt q₁)) ^ 4 ≤
      max 3 ((4 - 3 * q₁) / q₁) * (∑ k : Fin n, (c k) ^ 2) ^ 2 := by
  set ρ := Real.sqrt (1 - q₁)
  have hρsq : ρ ^ 2 = 1 - q₁ := Real.sq_sqrt (by linarith)
  have hsq : Real.sqrt q₁ ^ 2 = q₁ := Real.sq_sqrt hq0.le
  have hsq_ne : Real.sqrt q₁ ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  let ν : Cube n → ℝ := fun y => noiseKernel ρ x y
  let ψ : Fin n → Cube n → ℝ := fun k y => (bitSign (y k) - ρ * bitSign (x k)) / Real.sqrt q₁
  let L : Cube n → ℝ := fun y => ∑ k : Fin n, c k * ψ k y
  set W : ℝ := ∑ k : Fin n, (c k) ^ 2
  set κ : ℝ := max 3 ((4 - 3 * q₁) / q₁)
  have hκ_ge3 : 3 ≤ κ := le_max_left _ _
  -- Exact single-bit moments of `ψ k` under `ν`:
  have hbit_moments : ∀ (a b d e : Fin n),
      ∑ y : Cube n, ν y * (ψ a y * ψ b y * ψ d y * ψ e y) =
        if a = b ∧ b = d ∧ d = e then (4 - 3 * q₁) / q₁
        else if (a = b ∧ d = e ∧ a ≠ d) ∨ (a = d ∧ b = e ∧ a ≠ b) ∨ (a = e ∧ b = d ∧ a ≠ b) then 1
        else 0 := by
    intro a b d e
    let mult : Fin n → ℕ := fun i =>
      (if i = a then 1 else 0) + (if i = b then 1 else 0) +
      (if i = d then 1 else 0) + (if i = e then 1 else 0)
    have hfac : ∀ y : Cube n,
        ν y * (ψ a y * ψ b y * ψ d y * ψ e y) =
          ∏ i : Fin n, ((1 + ρ * bitSign (x i) * bitSign (y i)) / 2 *
            ((bitSign (y i) - ρ * bitSign (x i)) / Real.sqrt q₁) ^ (mult i)) := by
      intro y
      have hψ_prod : ψ a y * ψ b y * ψ d y * ψ e y =
          ∏ i : Fin n, ((bitSign (y i) - ρ * bitSign (x i)) / Real.sqrt q₁) ^ (mult i) := by
        have h1 : ∀ u : Fin n, ψ u y =
            ∏ i : Fin n, ((bitSign (y i) - ρ * bitSign (x i)) / Real.sqrt q₁) ^ (if i = u then 1 else 0) := by
          intro u
          rw [prod_eq_single u]
          · simp [ψ]
          · intro i _ hne; simp [hne]
          · intro hnot; exact absurd (mem_univ u) hnot
        rw [h1 a, h1 b, h1 d, h1 e, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        dsimp only [mult]; simp only [pow_add]
      rw [hψ_prod]
      unfold ν noiseKernel
      rw [← prod_mul_distrib]
    simp_rw [hfac]
    rw [sum_bool_prod_factor (fun i b =>
      (1 + ρ * bitSign (x i) * bitSign b) / 2 *
        ((bitSign b - ρ * bitSign (x i)) / Real.sqrt q₁) ^ (mult i))]
    have hm_val : ∀ i : Fin n,
        ((1 + ρ * bitSign (x i) * bitSign false) / 2 *
          ((bitSign false - ρ * bitSign (x i)) / Real.sqrt q₁) ^ (mult i)) +
        ((1 + ρ * bitSign (x i) * bitSign true) / 2 *
          ((bitSign true - ρ * bitSign (x i)) / Real.sqrt q₁) ^ (mult i)) =
        match mult i with
        | 0 => 1
        | 1 => 0
        | 2 => 1
        | 4 => (4 - 3 * q₁) / q₁
        | _ =>
          ((1 + ρ * bitSign (x i) * 1) / 2 * ((1 - ρ * bitSign (x i)) / Real.sqrt q₁) ^ (mult i)) +
          ((1 + ρ * bitSign (x i) * -1) / 2 * ((-1 - ρ * bitSign (x i)) / Real.sqrt q₁) ^ (mult i)) := by
      intro i
      have hxsq : bitSign (x i) ^ 2 = 1 := bitSign_sq (x i)
      simp only [bitSign_false, bitSign_true]
      match hmi : mult i with
      | 0 => simp; ring
      | 1 =>
        simp only [pow_one]
        field_simp [hsq_ne]; ring
      | 2 =>
        have hcalc : (1 + ρ * bitSign (x i) * 1) / 2 * ((1 - ρ * bitSign (x i)) / Real.sqrt q₁) ^ 2 +
            (1 + ρ * bitSign (x i) * -1) / 2 * ((-1 - ρ * bitSign (x i)) / Real.sqrt q₁) ^ 2 =
            (1 - ρ ^ 2 * bitSign (x i) ^ 2) / Real.sqrt q₁ ^ 2 := by
          field_simp [hsq_ne]; ring
        rw [hcalc, hxsq, mul_one, hρsq, hsq, sub_sub_cancel, div_self hq0.ne']
        rfl
      | 3 => rfl
      | 4 =>
        have hcalc : (1 + ρ * bitSign (x i) * 1) / 2 * ((1 - ρ * bitSign (x i)) / Real.sqrt q₁) ^ 4 +
            (1 + ρ * bitSign (x i) * -1) / 2 * ((-1 - ρ * bitSign (x i)) / Real.sqrt q₁) ^ 4 =
            (1 - ρ ^ 2 * bitSign (x i) ^ 2) * (1 + 3 * ρ ^ 2 * bitSign (x i) ^ 2) / (Real.sqrt q₁ ^ 2) ^ 2 := by
          field_simp [hsq_ne]; ring
        rw [hcalc, hxsq, mul_one, hρsq, hsq, sub_sub_cancel, sq, mul_div_mul_left _ _ hq0.ne']
        show (1 + 3 * (1 - q₁) * 1) / q₁ = (4 - 3 * q₁) / q₁
        ring
      | k + 5 => rfl
    simp_rw [hm_val]
    by_cases h4 : a = b ∧ b = d ∧ d = e
    · rcases h4 with ⟨rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      rw [prod_eq_single a]
      · simp [mult]
      · intro i _ hne; simp [mult, hne]
      · intro hnot; exact absurd (mem_univ a) hnot
    · rw [if_neg h4]
      by_cases h2 : (a = b ∧ d = e ∧ a ≠ d) ∨ (a = d ∧ b = e ∧ a ≠ b) ∨ (a = e ∧ b = d ∧ a ≠ b)
      · rw [if_pos h2]
        refine prod_eq_one fun i _ => ?_
        rcases h2 with ⟨rfl, rfl, hne⟩ | ⟨rfl, rfl, hne⟩ | ⟨rfl, rfl, hne⟩
        · by_cases hi1 : i = a
          · subst hi1; simp [mult, hne]
          · by_cases hi2 : i = d
            · subst hi2; simp [mult, hne.symm]
            · simp [mult, hi1, hi2]
        · by_cases hi1 : i = a
          · subst hi1; simp [mult, hne]
          · by_cases hi2 : i = b
            · subst hi2; simp [mult, hne.symm]
            · simp [mult, hi1, hi2]
        · by_cases hi1 : i = a
          · subst hi1; simp [mult, hne]
          · by_cases hi2 : i = b
            · subst hi2; simp [mult, hne.symm]
            · simp [mult, hi1, hi2]
      · rw [if_neg h2]
        have hex1 : ∃ i : Fin n, mult i = 1 := by
          by_cases hab : a = b
          · subst hab
            by_cases had : a = d
            · subst had
              have hae : a ≠ e := fun heq => h4 ⟨rfl, rfl, heq⟩
              exact ⟨e, by simp [mult, hae.symm]⟩
            · by_cases hae : a = e
              · subst hae; exact ⟨d, by simp [mult, Ne.symm had]⟩
              · have hde : d ≠ e := fun heq => h2 (Or.inl ⟨rfl, heq, had⟩)
                exact ⟨d, by simp [mult, Ne.symm had, hde]⟩
          · by_cases had : a = d
            · subst had
              by_cases hae : a = e
              · subst hae; exact ⟨b, by simp [mult, Ne.symm hab]⟩
              · have hbe : b ≠ e := fun heq => h2 (Or.inr (Or.inl ⟨rfl, heq, hab⟩))
                exact ⟨b, by simp [mult, Ne.symm hab, hbe]⟩
            · by_cases hae : a = e
              · subst hae
                have hbd : b ≠ d := fun heq => h2 (Or.inr (Or.inr ⟨rfl, heq, hab⟩))
                exact ⟨b, by simp [mult, Ne.symm hab, hbd]⟩
              · exact ⟨a, by simp [mult, hab, had, hae]⟩
        rcases hex1 with ⟨i₀, hi₀⟩
        refine prod_eq_zero (mem_univ i₀) ?_
        rw [hi₀]
        rfl
  change ∑ y : Cube n, ν y * (L y) ^ 4 ≤ κ * W ^ 2
  have hexp : ∑ y : Cube n, ν y * (L y) ^ 4 =
      ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ e : Fin n,
        (c a * c b * c d * c e) * (∑ y : Cube n, ν y * (ψ a y * ψ b y * ψ d y * ψ e y)) := by
    have hpow : ∀ y : Cube n, ν y * (L y) ^ 4 =
        ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ e : Fin n,
          (c a * c b * c d * c e) * (ν y * (ψ a y * ψ b y * ψ d y * ψ e y)) := by
      intro y
      have h4 : (L y) ^ 4 = L y * L y * L y * L y := by ring
      rw [h4]
      dsimp only [L]
      simp only [sum_mul, mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
        sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring
    simp_rw [hpow]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => (mul_sum _ _ _).symm
  rw [hexp]
  simp_rw [hbit_moments]
  have h4_eq : ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ e : Fin n,
      (c a * c b * c d * c e) *
        (if a = b ∧ b = d ∧ d = e then (4 - 3 * q₁) / q₁
         else if (a = b ∧ d = e ∧ a ≠ d) ∨ (a = d ∧ b = e ∧ a ≠ b) ∨ (a = e ∧ b = d ∧ a ≠ b) then 1
         else 0) =
      3 * W ^ 2 + ((4 - 3 * q₁) / q₁ - 3) * ∑ a : Fin n, (c a) ^ 4 := by
    have hsplit : ∀ a b d e : Fin n,
        (if a = b ∧ b = d ∧ d = e then (4 - 3 * q₁) / q₁
         else if (a = b ∧ d = e ∧ a ≠ d) ∨ (a = d ∧ b = e ∧ a ≠ b) ∨ (a = e ∧ b = d ∧ a ≠ b) then (1 : ℝ)
         else 0) =
        (if a = b ∧ d = e then (1 : ℝ) else 0) +
        (if a = d ∧ b = e then (1 : ℝ) else 0) +
        (if a = e ∧ b = d then (1 : ℝ) else 0) +
        (if a = b ∧ b = d ∧ d = e then ((4 - 3 * q₁) / q₁ - 3) else 0) := by
      intro a b d e
      by_cases hab : a = b
      · subst hab
        by_cases had : a = d
        · subst had
          by_cases hae : a = e
          · subst hae; simp; ring
          · simp [hae]
        · by_cases hae : a = e
          · subst hae; simp [had]
          · by_cases hde : d = e
            · subst hde; simp [had]
            · simp [had, hae, hde]
      · by_cases had : a = d
        · subst had
          by_cases hbe : b = e
          · subst hbe; simp [hab]
          · simp [hab, hbe]
        · by_cases hae : a = e
          · subst hae
            by_cases hbd : b = d
            · subst hbd; simp [hab]
            · simp [hab, had, hbd]
          · simp [hab, had, hae]
    simp_rw [hsplit, mul_add, sum_add_distrib]
    have hs1 : ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ e : Fin n,
        (c a * c b * c d * c e) * (if a = b ∧ d = e then (1 : ℝ) else 0) = W ^ 2 := by
      have : ∀ a b d : Fin n, ∑ e : Fin n,
          (c a * c b * c d * c e) * (if a = b ∧ d = e then (1 : ℝ) else 0) =
          if a = b then (c a) ^ 2 * (c d) ^ 2 else 0 := by
        intro a b d
        by_cases hab : a = b
        · subst hab
          rw [if_pos rfl, sum_eq_single d]
          · simp; ring
          · intro e _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (mem_univ d) hnot
        · simp [hab]
      simp_rw [this]
      have : ∀ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
          (if a = b then (c a) ^ 2 * (c d) ^ 2 else 0) = (c a) ^ 2 * W := by
        intro a
        rw [sum_eq_single a]
        · simp [W, mul_sum]
        · intro b _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (mem_univ a) hnot
      simp_rw [this, ← sum_mul]
      rw [sq]
    have hs2 : ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ e : Fin n,
        (c a * c b * c d * c e) * (if a = d ∧ b = e then (1 : ℝ) else 0) = W ^ 2 := by
      have : ∀ a b d : Fin n, ∑ e : Fin n,
          (c a * c b * c d * c e) * (if a = d ∧ b = e then (1 : ℝ) else 0) =
          if a = d then (c a) ^ 2 * (c b) ^ 2 else 0 := by
        intro a b d
        by_cases had : a = d
        · subst had
          rw [if_pos rfl, sum_eq_single b]
          · simp; ring
          · intro e _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (mem_univ b) hnot
        · simp [had]
      simp_rw [this]
      have : ∀ a b : Fin n, ∑ d : Fin n,
          (if a = d then (c a) ^ 2 * (c b) ^ 2 else 0) = (c a) ^ 2 * (c b) ^ 2 := by
        intro a b
        rw [sum_eq_single a]
        · simp
        · intro d _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (mem_univ a) hnot
      simp_rw [this, ← mul_sum, ← sum_mul]
      rw [sq]
    have hs3 : ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ e : Fin n,
        (c a * c b * c d * c e) * (if a = e ∧ b = d then (1 : ℝ) else 0) = W ^ 2 := by
      have : ∀ a b d : Fin n, ∑ e : Fin n,
          (c a * c b * c d * c e) * (if a = e ∧ b = d then (1 : ℝ) else 0) =
          if b = d then (c a) ^ 2 * (c b) ^ 2 else 0 := by
        intro a b d
        by_cases hbd : b = d
        · subst hbd
          rw [if_pos rfl, sum_eq_single a]
          · simp; ring
          · intro e _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (mem_univ a) hnot
        · simp [hbd]
      simp_rw [this]
      have : ∀ a b : Fin n, ∑ d : Fin n,
          (if b = d then (c a) ^ 2 * (c b) ^ 2 else 0) = (c a) ^ 2 * (c b) ^ 2 := by
        intro a b
        rw [sum_eq_single b]
        · simp
        · intro d _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (mem_univ b) hnot
      simp_rw [this, ← mul_sum, ← sum_mul]
      rw [sq]
    have hs4 : ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ e : Fin n,
        (c a * c b * c d * c e) * (if a = b ∧ b = d ∧ d = e then ((4 - 3 * q₁) / q₁ - 3) else 0) =
        ((4 - 3 * q₁) / q₁ - 3) * ∑ a : Fin n, (c a) ^ 4 := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single a]
      · rw [sum_eq_single a]
        · rw [sum_eq_single a]
          · simp; ring
          · intro e _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (mem_univ a) hnot
        · intro d _ hne; refine sum_eq_zero fun e _ => by simp [Ne.symm hne]
        · intro hnot; exact absurd (mem_univ a) hnot
      · intro b _ hne; refine sum_eq_zero fun d _ => sum_eq_zero fun e _ => by simp [Ne.symm hne]
      · intro hnot; exact absurd (mem_univ a) hnot
    rw [hs1, hs2, hs3, hs4]; ring
  rw [h4_eq]
  have h4_le_2 : ∑ a : Fin n, (c a) ^ 4 ≤ W ^ 2 := by
    dsimp [W]; rw [sq, sum_mul]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    calc (c a) ^ 4 = (c a) ^ 2 * (c a) ^ 2 := by ring
      _ ≤ ∑ b : Fin n, (c a) ^ 2 * (c b) ^ 2 :=
          single_le_sum (f := fun b => (c a) ^ 2 * (c b) ^ 2)
            (fun b _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ a)
  by_cases hcmp : (4 - 3 * q₁) / q₁ ≤ 3
  · have hnonpos : ((4 - 3 * q₁) / q₁ - 3) * ∑ a : Fin n, (c a) ^ 4 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sum_nonneg fun _ _ => by positivity)
    have hκ3 : 3 * W ^ 2 ≤ κ * W ^ 2 := mul_le_mul_of_nonneg_right hκ_ge3 (sq_nonneg _)
    linarith
  · push Not at hcmp
    have h1 : ((4 - 3 * q₁) / q₁ - 3) * ∑ a : Fin n, (c a) ^ 4 ≤ ((4 - 3 * q₁) / q₁ - 3) * W ^ 2 :=
      mul_le_mul_of_nonneg_left h4_le_2 (by linarith)
    have hκ_ge : (4 - 3 * q₁) / q₁ ≤ κ := le_max_right _ _
    have h2 : ((4 - 3 * q₁) / q₁) * W ^ 2 ≤ κ * W ^ 2 := mul_le_mul_of_nonneg_right hκ_ge (sq_nonneg _)
    linarith

/-- **the p-biased Khintchine lemma ` Khintchine Inequality, ZERO Hypercontractivity):**
    For `q₁ ∈ (0, 1]`, `m ≥ 3`, `x ∈ Q_n`, and arbitrary `h : Q_n → ℝ`:
    `∑_k (ĥ^{(ν_{√(1-q₁), x})}({k}))^2 ≤ κ(q₁)^{1/(m-1)} (𝔼_{ν_{√(1-q₁), x}}[|h|^{2(m-1)/m}])^{m/(m-1)}`,
    where `κ(q₁) = max 3 ((4 - 3 q₁) / q₁) ≤ 4 / q₁`. -/
theorem lemma_C2_pbiased_khintchine {n m : ℕ} (hm : 3 ≤ m) {q₁ : ℝ} (hq0 : 0 < q₁) (hq1 : q₁ ≤ 1)
    (x : Cube n) (h : Cube n → ℝ) :
    ∑ k : Fin n, (biasedFourierCoeff q₁ x h {k}) ^ 2 ≤
      (max 3 ((4 - 3 * q₁) / q₁)) ^ (1 / ((m - 1 : ℕ) : ℝ)) *
        (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q₁)) x y *
          |h y| ^ ((2 * ((m - 1 : ℕ) : ℝ)) / (m : ℝ))) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
  set ρ := Real.sqrt (1 - q₁)
  have hρ_abs : |ρ| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (1 - q₁) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  let ν : Cube n → ℝ := fun y => noiseKernel ρ x y
  have hν_nn : ∀ y, 0 ≤ ν y := fun y => noiseKernel_nonneg hρ_abs x y
  let c : Fin n → ℝ := fun k => biasedFourierCoeff q₁ x h {k}
  let ψ : Fin n → Cube n → ℝ := fun k y => (bitSign (y k) - ρ * bitSign (x k)) / Real.sqrt q₁
  have hψ_eq : ∀ k y, biasedWalsh q₁ x {k} y = ψ k y := fun k y => by
    unfold biasedWalsh; simp [ψ, ρ]
  let L : Cube n → ℝ := fun y => ∑ k : Fin n, c k * ψ k y
  set W : ℝ := ∑ k : Fin n, (c k) ^ 2
  have hW_nn : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  set κ : ℝ := max 3 ((4 - 3 * q₁) / q₁)
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hL4 : ∑ y : Cube n, ν y * (L y) ^ 4 ≤ κ * W ^ 2 :=
    pbiased_deg1_fourth_moment_le hq0 hq1 x c
  -- Exact 2nd moment `𝔼_ν[L^2] = W` and inner product `𝔼_ν[h * L] = W`:
  have hL2 : ∑ y : Cube n, ν y * (L y) ^ 2 = W := by
    have hsq : ∀ y : Cube n, ν y * (L y) ^ 2 =
        ∑ a : Fin n, ∑ b : Fin n, (c a * c b) * (ν y * biasedWalsh q₁ x {a} y * biasedWalsh q₁ x {b} y) := by
      intro y
      simp_rw [hψ_eq]
      dsimp only [L]
      rw [sq, sum_mul, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun b _ => by ring
    simp_rw [hsq]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    have hinner : ∑ b : Fin n, ∑ y : Cube n,
        (c a * c b) * (ν y * biasedWalsh q₁ x {a} y * biasedWalsh q₁ x {b} y) =
        ∑ b : Fin n, if ({a} : Finset (Fin n)) = {b} then (c a) ^ 2 else 0 := by
      refine sum_congr rfl fun b _ => ?_
      rw [← mul_sum]
      dsimp only [ν]
      rw [biasedWalsh_orthonormal hq0 hq1 x {a} {b}]
      split_ifs with heq
      · have hab : a = b := singleton_injective heq; subst hab; ring
      · ring
    rw [hinner, sum_eq_single a]
    · simp
    · intro b _ hne; rw [if_neg]; intro heq; exact hne (singleton_injective heq).symm
    · intro hnot; exact absurd (mem_univ a) hnot
  have hinner : ∑ y : Cube n, ν y * h y * L y = W := by
    have h1 : ∀ y : Cube n, ν y * h y * L y =
        ∑ k : Fin n, c k * (ν y * h y * biasedWalsh q₁ x {k} y) := by
      intro y; simp_rw [hψ_eq]; dsimp only [L]; rw [mul_sum]
      refine sum_congr rfl fun k _ => by ring
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, sq]; rfl
  -- Interpolate `L^{r_m'}` between `L^2` and `L^4`:
  set pm : ℝ := (2 * ((m - 1 : ℕ) : ℝ)) / (m : ℝ)
  set rm : ℝ := (2 * ((m - 1 : ℕ) : ℝ)) / ((m - 2 : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpm_pos : 0 < pm := by positivity
  have hrm_pos : 0 < rm := by positivity
  have hconj : 1 / pm + 1 / rm = 1 := by
    dsimp [pm, rm]
    have hm_eq : (m : ℝ) + ((m - 2 : ℕ) : ℝ) = 2 * ((m - 1 : ℕ) : ℝ) := by
      have : m + (m - 2) = 2 * (m - 1) := by omega
      exact_mod_cast this
    field_simp [hm_pos.ne', hm1_pos.ne', hm2_pos.ne']
    linarith
  have hLrm : (∑ y : Cube n, ν y * |L y| ^ rm) ^ (1 / rm) ≤
      κ ^ (1 / (2 * ((m - 1 : ℕ) : ℝ))) * W ^ ((1 : ℝ) / 2) := by
    by_cases hm3 : m = 3
    · subst hm3
      have hrm4 : rm = 4 := by dsimp [rm]; norm_num
      have h14 : 1 / (2 * (((3 - 1 : ℕ) : ℝ))) = 1 / 4 := by norm_num
      rw [hrm4, h14]
      have habs4 : ∀ y, |L y| ^ (4 : ℝ) = (L y) ^ 4 := fun y => by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← abs_pow,
          abs_of_nonneg (by positivity : 0 ≤ (L y) ^ 4)]
      simp_rw [habs4]
      have hpow := Real.rpow_le_rpow (sum_nonneg fun y _ => mul_nonneg (hν_nn y) (by positivity))
        hL4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow hκ_pos.le (sq_nonneg _), ← Real.rpow_natCast W 2, ← Real.rpow_mul hW_nn] at hpow
      norm_num at hpow ⊢; exact hpow
    · have hm4 : 4 ≤ m := by omega
      set α : ℝ := 1 / ((m - 2 : ℕ) : ℝ)
      have hα0 : 0 < α := by positivity
      have hα1 : α < 1 := by
        dsimp [α]; rw [div_lt_one hm2_pos]
        exact_mod_cast (show 1 < m - 2 by omega)
      have hhold := finset_holder_rpow (univ : Finset (Cube n))
        (a := fun y => ν y * (L y) ^ 4) (b := fun y => ν y * (L y) ^ 2)
        (fun y _ => mul_nonneg (hν_nn y) (by positivity))
        (fun y _ => mul_nonneg (hν_nn y) (sq_nonneg _)) hα0 hα1
      have hL_eq : ∑ y : Cube n, (ν y * (L y) ^ 4) ^ α * (ν y * (L y) ^ 2) ^ (1 - α) =
          ∑ y : Cube n, ν y * |L y| ^ rm := by
        refine sum_congr rfl fun y _ => ?_
        have h4eq : (L y) ^ 4 = |L y| ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← abs_pow,
            abs_of_nonneg (by positivity : 0 ≤ (L y) ^ 4)]
        have h2eq : (L y) ^ 2 = |L y| ^ (2 : ℝ) := by
          rw [Real.rpow_two, sq_abs]
        rw [Real.mul_rpow (hν_nn y) (by positivity), Real.mul_rpow (hν_nn y) (sq_nonneg _),
          h4eq, h2eq, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
        have hνcomb : (ν y) ^ α * (ν y) ^ (1 - α) = ν y := by
          rw [← Real.rpow_add' (hν_nn y) (by norm_num : α + (1 - α) ≠ 0), add_sub_cancel, Real.rpow_one]
        have hLcomb : |L y| ^ (4 * α) * |L y| ^ (2 * (1 - α)) = |L y| ^ rm := by
          have hsum_exp : 4 * α + 2 * (1 - α) = rm := by
            dsimp [α, rm]
            have hm_eq : ((m - 2 : ℕ) : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) := by
              have : (m - 2) + 1 = m - 1 := by omega
              exact_mod_cast this
            field_simp [hm2_pos.ne']; linarith
          rw [← Real.rpow_add' (abs_nonneg _) (by rw [hsum_exp]; exact hrm_pos.ne'), hsum_exp]
        calc (ν y) ^ α * |L y| ^ (4 * α) * ((ν y) ^ (1 - α) * |L y| ^ (2 * (1 - α)))
            = ((ν y) ^ α * (ν y) ^ (1 - α)) * (|L y| ^ (4 * α) * |L y| ^ (2 * (1 - α))) := by ring
          _ = ν y * |L y| ^ rm := by rw [hνcomb, hLcomb]
      rw [hL_eq, hL2] at hhold
      have hstep : ∑ y : Cube n, ν y * |L y| ^ rm ≤ (κ * W ^ 2) ^ α * W ^ (1 - α) :=
        hhold.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (sum_nonneg fun y _ => mul_nonneg (hν_nn y) (by positivity)) hL4 hα0.le)
          (Real.rpow_nonneg hW_nn _))
      have hpow := Real.rpow_le_rpow
        (sum_nonneg fun y _ => mul_nonneg (hν_nn y) (Real.rpow_nonneg (abs_nonneg _) _))
        hstep (by positivity : (0 : ℝ) ≤ 1 / rm)
      refine hpow.trans (le_of_eq ?_)
      rw [Real.mul_rpow hκ_pos.le (sq_nonneg _), ← Real.rpow_natCast W 2, ← Real.rpow_mul hW_nn,
        mul_assoc, ← Real.rpow_add' hW_nn (by push_cast; linarith : ((2 : ℕ) : ℝ) * α + (1 - α) ≠ 0),
        Real.mul_rpow (Real.rpow_nonneg hκ_pos.le _) (Real.rpow_nonneg hW_nn _),
        ← Real.rpow_mul hκ_pos.le, ← Real.rpow_mul hW_nn]
      congr 1
      · congr 1; dsimp [α, rm]; field_simp [hm1_pos.ne', hm2_pos.ne']
      · congr 1
        dsimp [α, rm]
        have hm_eq : ((m - 2 : ℕ) : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) := by
          have : (m - 2) + 1 = m - 1 := by omega
          exact_mod_cast this
        field_simp [hm1_pos.ne', hm2_pos.ne']; linarith
  -- Hölder `(pm, rm)` on `W = ∑ y, ν y * h y * L y`:
  have h1pm0 : 0 < 1 / pm := by positivity
  have h1pm1 : 1 / pm < 1 := by
    have : 1 / rm > 0 := by positivity
    linarith
  have hhold2 := finset_holder_rpow (univ : Finset (Cube n))
    (a := fun y => ν y * |h y| ^ pm) (b := fun y => ν y * |L y| ^ rm)
    (fun y _ => mul_nonneg (hν_nn y) (Real.rpow_nonneg (abs_nonneg _) _))
    (fun y _ => mul_nonneg (hν_nn y) (Real.rpow_nonneg (abs_nonneg _) _))
    h1pm0 h1pm1
  have h1m : 1 - 1 / pm = 1 / rm := by linarith
  rw [h1m] at hhold2
  have hL2_eq : ∑ y : Cube n, (ν y * |h y| ^ pm) ^ (1 / pm) * (ν y * |L y| ^ rm) ^ (1 / rm) =
      ∑ y : Cube n, ν y * |h y| * |L y| := by
    refine sum_congr rfl fun y _ => ?_
    rw [Real.mul_rpow (hν_nn y) (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (hν_nn y) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hpm_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hrm_pos.ne', Real.rpow_one]
    have hνc : (ν y) ^ (1 / pm) * (ν y) ^ (1 / rm) = ν y := by
      rw [← Real.rpow_add' (hν_nn y) (by rw [hconj]; norm_num), hconj, Real.rpow_one]
    calc (ν y) ^ (1 / pm) * |h y| * ((ν y) ^ (1 / rm) * |L y|)
        = ((ν y) ^ (1 / pm) * (ν y) ^ (1 / rm)) * |h y| * |L y| := by ring
      _ = ν y * |h y| * |L y| := by rw [hνc]
  rw [hL2_eq] at hhold2
  have hW_le : W ≤ (∑ y : Cube n, ν y * |h y| ^ pm) ^ (1 / pm) *
      (κ ^ (1 / (2 * ((m - 1 : ℕ) : ℝ))) * W ^ ((1 : ℝ) / 2)) := by
    calc W = ∑ y : Cube n, ν y * h y * L y := hinner.symm
      _ ≤ ∑ y : Cube n, ν y * |h y| * |L y| := by
          refine sum_le_sum fun y _ => ?_
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) (hν_nn y)
      _ ≤ (∑ y : Cube n, ν y * |h y| ^ pm) ^ (1 / pm) * (∑ y : Cube n, ν y * |L y| ^ rm) ^ (1 / rm) :=
          hhold2
      _ ≤ (∑ y : Cube n, ν y * |h y| ^ pm) ^ (1 / pm) *
            (κ ^ (1 / (2 * ((m - 1 : ℕ) : ℝ))) * W ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hLrm
            (Real.rpow_nonneg (sum_nonneg fun y _ => mul_nonneg (hν_nn y) (Real.rpow_nonneg (abs_nonneg _) _)) _)
  -- Divide by `W^{1/2}` and square:
  by_cases hW0 : W = 0
  · change W ≤ _
    rw [hW0]
    exact mul_nonneg (Real.rpow_nonneg hκ_pos.le _)
      (Real.rpow_nonneg (sum_nonneg fun y _ => mul_nonneg (hν_nn y) (Real.rpow_nonneg (abs_nonneg _) _)) _)
  · have hWp : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    have hdiv : W ^ ((1 : ℝ) / 2) ≤
        (∑ y : Cube n, ν y * |h y| ^ pm) ^ (1 / pm) * κ ^ (1 / (2 * ((m - 1 : ℕ) : ℝ))) := by
      have hmul : W ^ ((1 : ℝ) / 2) * W ^ ((1 : ℝ) / 2) ≤
          ((∑ y : Cube n, ν y * |h y| ^ pm) ^ (1 / pm) * κ ^ (1 / (2 * ((m - 1 : ℕ) : ℝ)))) *
            W ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hWp, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
        linarith
      exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hWp _)
    have hsq := Real.rpow_le_rpow (Real.rpow_nonneg hWp.le _) hdiv (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Real.rpow_mul hWp.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg (sum_nonneg fun y _ => mul_nonneg (hν_nn y) (Real.rpow_nonneg (abs_nonneg _) _)) _)
        (Real.rpow_nonneg hκ_pos.le _),
      ← Real.rpow_mul (sum_nonneg fun y _ => mul_nonneg (hν_nn y) (Real.rpow_nonneg (abs_nonneg _) _)),
      ← Real.rpow_mul hκ_pos.le] at hsq
    have he1 : (1 / pm) * 2 = (m : ℝ) / ((m - 1 : ℕ) : ℝ) := by
      dsimp [pm]; field_simp [hm_pos.ne', hm1_pos.ne']
    have he2 : (1 / (2 * ((m - 1 : ℕ) : ℝ))) * 2 = 1 / ((m - 1 : ℕ) : ℝ) := by
      field_simp [hm1_pos.ne']
    rw [he1, he2, mul_comm] at hsq
    exact hsq

/-- Semigroup composition identity for biased degree-1 coefficients of `u_R(q₂)`:
    for `k ∉ R` and `(1 - q₁)(1 - q₂) = 1 - q`,
    `biasedFourierCoeff q₁ x (uR q₂ R f) {k} = √q₁ * √(1 - q₂) * uR q (insert k R) f x`. -/
lemma biasedFourierCoeff_uR_singleton {n : ℕ} {q q₁ q₂ : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ ≤ 1) (_hq₂1 : q₂ ≤ 1)
    (hcomp : (1 - q₁) * (1 - q₂) = 1 - q)
    {R : Finset (Fin n)} {k : Fin n} (hkR : k ∉ R) (f : Cube n → ℝ) (x : Cube n) :
    biasedFourierCoeff q₁ x (uR q₂ R f) {k} =
      Real.sqrt q₁ * Real.sqrt (1 - q₂) * uR q (insert k R) f x := by
  rw [biasedFourierCoeff_eq_uR hq₁0 hq₁1 x (uR q₂ R f) {k}, card_singleton, pow_one, mul_assoc]
  congr 1
  -- Show `uR q₁ {k} (uR q₂ R f) x = √(1 - q₂) * uR q (insert k R) f x` via Walsh inversion:
  rw [← walsh_inversion (uR q₁ {k} (uR q₂ R f)) x, ← walsh_inversion (uR q (insert k R) f) x, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [fourierCoeff_uR, fourierCoeff_uR, fourierCoeff_uR]
  by_cases hkT : k ∈ T
  · have hnd1 : ¬Disjoint ({k} : Finset (Fin n)) T := by simp [hkT]
    have hnd2 : ¬Disjoint (insert k R) T := fun hd => (Finset.disjoint_left.mp hd (mem_insert_self k R)) hkT
    rw [if_neg hnd1, if_neg hnd2]; ring
  · have hd1 : Disjoint ({k} : Finset (Fin n)) T := by simp [hkT]
    rw [if_pos hd1]
    have hunion_card : ({k} ∪ T).card = T.card + 1 := by
      rw [singleton_union, card_insert_of_notMem hkT]
    have hdisj_iff : Disjoint R ({k} ∪ T) ↔ Disjoint (insert k R) T := by
      simp only [Finset.disjoint_left, mem_union, mem_singleton, mem_insert]
      constructor
      · intro h a ha haT
        rcases ha with rfl | haR
        · exact hkT haT
        · exact h haR (Or.inr haT)
      · intro h a haR ha'
        rcases ha' with rfl | haT
        · exact hkR haR
        · exact h (Or.inr haR) haT
    have hunion_eq : R ∪ ({k} ∪ T) = insert k R ∪ T := by
      ext a; simp only [mem_union, mem_singleton, mem_insert]; tauto
    simp only [hunion_card, hdisj_iff, hunion_eq]
    have hsqrt_prod : Real.sqrt (1 - q₁) * Real.sqrt (1 - q₂) = Real.sqrt (1 - q) := by
      rw [← Real.sqrt_mul (by linarith), hcomp]
    split_ifs
    · have hpow : Real.sqrt (1 - q₁) ^ T.card * Real.sqrt (1 - q₂) ^ T.card = Real.sqrt (1 - q) ^ T.card := by
        rw [← mul_pow, hsqrt_prod]
      rw [pow_succ, ← hpow]; ring
    · ring

/-- Unified **One-Step Semigroup Recursion** (1-q₂) = 1-q`). -/
theorem thm_C_REC_general {n m : ℕ} (hm : 3 ≤ m) {q q₁ q₂ : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hcomp : (1 - q₁) * (1 - q₂) = 1 - q) (f : Cube n → ℝ) :
    F_m m q f ≤
      ((max 3 ((4 - 3 * q₁) / q₁)) ^ (1 / ((m - 1 : ℕ) : ℝ)) / ((m - 1 : ℕ) : ℝ)) *
        (q ^ m / (q₁ * q₂ ^ (m - 1) * (1 - q₂))) * F_m (m - 1) q₂ f := by
  have hq0 : 0 < q := by nlinarith
  have hq1 : q ≤ 1 := by nlinarith
  have h1mq₂ : 0 < 1 - q₂ := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set κ : ℝ := max 3 ((4 - 3 * q₁) / q₁)
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set ρ₁ := Real.sqrt (1 - q₁)
  have hρ₁_abs : |ρ₁| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (1 - q₁) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  -- Pointwise-in-`x` bound:
  have hpt : ∀ x : Cube n,
      (m : ℝ) * (m.factorial : ℝ) ^ (1 / (m : ℝ)) *
        (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
          |uR q S f x| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^ (((m : ℝ) + 1) / (m : ℝ)) ≤
      (κ ^ (1 / ((m - 1 : ℕ) : ℝ)) / (q₁ * (1 - q₂))) *
        ∑ y : Cube n, noiseKernel ρ₁ x y *
          (((m - 1).factorial : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) *
            (∑ R ∈ (univ : Finset (Fin n)).powersetCard (m - 1),
              |uR q₂ R f y| ^ ((2 * ((m - 1 : ℕ) : ℝ)) / (m : ℝ))) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ))) := by
    intro x
    have hc1 := lemma_C1_blei_loomis_whitney (m := m) (by omega) (fun S => uR q S f x)
    -- Bound each inner `∑_{k ∉ R} (uR q (insert k R) f x)^2` using `lemma_C2_pbiased_khintchine`:
    have hinner : ∀ R ∈ (univ : Finset (Fin n)).powersetCard (m - 1),
        (∑ k ∈ (univ : Finset (Fin n)) \ R, (uR q (insert k R) f x) ^ 2) ^
          (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ≤
        (κ ^ (1 / ((m - 1 : ℕ) : ℝ)) / (q₁ * (1 - q₂))) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
          ∑ y : Cube n, noiseKernel ρ₁ x y *
            |uR q₂ R f y| ^ ((2 * ((m - 1 : ℕ) : ℝ)) / (m : ℝ)) := by
      intro R _
      have hsum_le : q₁ * (1 - q₂) *
          ∑ k ∈ (univ : Finset (Fin n)) \ R, (uR q (insert k R) f x) ^ 2 ≤
          ∑ k : Fin n, (biasedFourierCoeff q₁ x (uR q₂ R f) {k}) ^ 2 := by
        rw [mul_sum]
        calc ∑ k ∈ (univ : Finset (Fin n)) \ R, q₁ * (1 - q₂) * (uR q (insert k R) f x) ^ 2
            = ∑ k ∈ (univ : Finset (Fin n)) \ R, (biasedFourierCoeff q₁ x (uR q₂ R f) {k}) ^ 2 := by
              refine sum_congr rfl fun k hk => ?_
              rw [biasedFourierCoeff_uR_singleton hq₁0 hq₁1 hq₂1.le hcomp (mem_sdiff.mp hk).2 f x,
                mul_pow, mul_pow, Real.sq_sqrt hq₁0.le, Real.sq_sqrt h1mq₂.le]
          _ ≤ ∑ k : Fin n, (biasedFourierCoeff q₁ x (uR q₂ R f) {k}) ^ 2 :=
              sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have hc2 := lemma_C2_pbiased_khintchine hm hq₁0 hq₁1 x (uR q₂ R f)
      have hdiv : ∑ k ∈ (univ : Finset (Fin n)) \ R, (uR q (insert k R) f x) ^ 2 ≤
          (κ ^ (1 / ((m - 1 : ℕ) : ℝ)) / (q₁ * (1 - q₂))) *
            (∑ y : Cube n, noiseKernel ρ₁ x y *
              |uR q₂ R f y| ^ ((2 * ((m - 1 : ℕ) : ℝ)) / (m : ℝ))) ^ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
        have h1 := hsum_le.trans hc2
        rw [div_mul_eq_mul_div, le_div_iff₀' (mul_pos hq₁0 h1mq₂)]
        exact h1
      have hpow := Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) hdiv
        (by positivity : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ))
      refine hpow.trans (le_of_eq ?_)
      have hsum_nn : 0 ≤ ∑ y : Cube n, noiseKernel ρ₁ x y *
          |uR q₂ R f y| ^ ((2 * ((m - 1 : ℕ) : ℝ)) / (m : ℝ)) :=
        sum_nonneg fun y _ => mul_nonneg (noiseKernel_nonneg hρ₁_abs x y) (Real.rpow_nonneg (abs_nonneg _) _)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hsum_nn _),
        ← Real.rpow_mul hsum_nn,
        show (m : ℝ) / ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) / (m : ℝ)) = 1 by
          field_simp [hm_pos.ne', hm1_pos.ne'],
        Real.rpow_one]
    have hsum_R : ∑ R ∈ (univ : Finset (Fin n)).powersetCard (m - 1),
        (∑ k ∈ (univ : Finset (Fin n)) \ R, (uR q (insert k R) f x) ^ 2) ^
          (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ≤
        (κ ^ (1 / ((m - 1 : ℕ) : ℝ)) / (q₁ * (1 - q₂))) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
          ∑ y : Cube n, noiseKernel ρ₁ x y *
            ∑ R ∈ (univ : Finset (Fin n)).powersetCard (m - 1),
              |uR q₂ R f y| ^ ((2 * ((m - 1 : ℕ) : ℝ)) / (m : ℝ)) := by
      calc ∑ R ∈ (univ : Finset (Fin n)).powersetCard (m - 1),
              (∑ k ∈ (univ : Finset (Fin n)) \ R, (uR q (insert k R) f x) ^ 2) ^
                (((m - 1 : ℕ) : ℝ) / (m : ℝ))
          ≤ ∑ R ∈ (univ : Finset (Fin n)).powersetCard (m - 1),
              (κ ^ (1 / ((m - 1 : ℕ) : ℝ)) / (q₁ * (1 - q₂))) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
                ∑ y : Cube n, noiseKernel ρ₁ x y *
                  |uR q₂ R f y| ^ ((2 * ((m - 1 : ℕ) : ℝ)) / (m : ℝ)) := sum_le_sum hinner
        _ = (κ ^ (1 / ((m - 1 : ℕ) : ℝ)) / (q₁ * (1 - q₂))) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
              ∑ y : Cube n, noiseKernel ρ₁ x y *
                ∑ R ∈ (univ : Finset (Fin n)).powersetCard (m - 1),
                  |uR q₂ R f y| ^ ((2 * ((m - 1 : ℕ) : ℝ)) / (m : ℝ)) := by
            rw [← mul_sum]; congr 1
            rw [sum_comm]
            refine sum_congr rfl fun y _ => (mul_sum _ _ _).symm
    -- Raise to `m / (m - 1)` and apply weighted Jensen over `ν_{ρ₁, x}`:
    have hpow := Real.rpow_le_rpow
      (sum_nonneg fun _ _ => Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _)
      hsum_R (by positivity : (0 : ℝ) ≤ (m : ℝ) / ((m - 1 : ℕ) : ℝ))
    have hsum_y_nn : 0 ≤ ∑ y : Cube n, noiseKernel ρ₁ x y *
        ∑ R ∈ (univ : Finset (Fin n)).powersetCard (m - 1),
          |uR q₂ R f y| ^ ((2 * ((m - 1 : ℕ) : ℝ)) / (m : ℝ)) :=
      sum_nonneg fun y _ => mul_nonneg (noiseKernel_nonneg hρ₁_abs x y)
        (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.mul_rpow (by positivity) hsum_y_nn,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ κ ^ (1 / ((m - 1 : ℕ) : ℝ)) / (q₁ * (1 - q₂))),
      show (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) = 1 by
        field_simp [hm_pos.ne', hm1_pos.ne'],
      Real.rpow_one] at hpow
    have hjens := weighted_rpow_ge_rpow_weighted (univ : Finset (Cube n))
      (w := fun y => noiseKernel ρ₁ x y)
      (g := fun y => ∑ R ∈ (univ : Finset (Fin n)).powersetCard (m - 1),
        |uR q₂ R f y| ^ ((2 * ((m - 1 : ℕ) : ℝ)) / (m : ℝ)))
      (p := (m : ℝ) / ((m - 1 : ℕ) : ℝ))
      (fun y _ => noiseKernel_nonneg hρ₁_abs x y) (sum_noiseKernel ρ₁ x)
      (fun _ _ => sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (by rw [one_le_div hm1_pos]; exact_mod_cast (show m - 1 ≤ m by omega))
    have hcomb := hc1.trans (mul_le_mul_of_nonneg_left
      (hpow.trans (mul_le_mul_of_nonneg_left hjens (by positivity)))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    refine hcomb.trans (le_of_eq ?_)
    rw [mul_left_comm, mul_sum]
    refine congrArg _ (sum_congr rfl fun y _ => by ring)
  -- Take `expect` over `x` and use `expect_noiseKernel_sum`:
  have hexp := expect_mono hpt
  conv_rhs at hexp => rw [expect_const_mul, expect_noiseKernel_sum]
  have hmul := mul_le_mul_of_nonneg_left hexp (pow_nonneg hq0.le m)
  unfold F_m
  have hm_cast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
    have : (m - 1) + 1 = m := by omega
    exact_mod_cast this
  rw [hm_cast]
  have hL_eq : (m : ℝ) * (m.factorial : ℝ) ^ (1 / (m : ℝ)) * q ^ m *
      expect (fun x => (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        |uR q S f x| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^ (((m : ℝ) + 1) / (m : ℝ))) =
      q ^ m * expect (fun x => (m : ℝ) * (m.factorial : ℝ) ^ (1 / (m : ℝ)) *
        (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
          |uR q S f x| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^ (((m : ℝ) + 1) / (m : ℝ))) := by
    rw [expect_const_mul]; ring
  rw [hL_eq]
  refine hmul.trans (le_of_eq ?_)
  rw [expect_const_mul]
  have hq2_ne : q₂ ^ (m - 1) ≠ 0 := (pow_pos hq₂0 _).ne'
  field_simp [hm1_pos.ne', hq₁0.ne', h1mq₂.ne', hq2_ne]

/-- **the one-step semigroup recursion `):**
    `F_m(q) ≤ (κ(q₁)^{1/(m-1)} / (m - 1)) * (q^m / (q₁ q₂^{m-1} (1 - q₂))) * F_{m-1}(q₂)`. -/
theorem thm_C_REC_all_real {n m : ℕ} (hm : 3 ≤ m) {q q₁ q₂ : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hcomp : (1 - q₁) * (1 - q₂) = 1 - q) (f : Cube n → ℝ) :
    F_m m q f ≤
      ((max 3 ((4 - 3 * q₁) / q₁)) ^ (1 / ((m - 1 : ℕ) : ℝ)) / ((m - 1 : ℕ) : ℝ)) *
        (q ^ m / (q₁ * q₂ ^ (m - 1) * (1 - q₂))) * F_m (m - 1) q₂ f :=
  thm_C_REC_general hm hq₁0 hq₁1.le hq₂0 hq₂1 hcomp f

/-- **the one-step semigroup recursion (Endpoint `q = 1`, `q₁ = 1`):**
    `BH_m(f) ≤ (3^{1/(m-1)} / (m - 1)) * (1 / (q₂^{m-1} (1 - q₂))) * F_{m-1}(q₂)`. -/
theorem thm_C_REC_endpoint_one {n m : ℕ} (hm : 3 ≤ m) {q₂ : ℝ}
    (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1) (f : Cube n → ℝ) :
    BH_m m f ≤
      ((3 : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ)) / ((m - 1 : ℕ) : ℝ)) *
        (1 / (q₂ ^ (m - 1) * (1 - q₂))) * F_m (m - 1) q₂ f := by
  rw [← F_m_one_eq_BH_m m f]
  have h := thm_C_REC_general hm (q := 1) (q₁ := 1) (q₂ := q₂)
    (by norm_num) le_rfl hq₂0 hq₂1 (by ring) f
  have hmax : max (3 : ℝ) ((4 - 3 * 1) / 1) = 3 := by norm_num
  rw [hmax] at h
  simpa using h

lemma max_kappa_le_four_div {q₁ : ℝ} (hq0 : 0 < q₁) (hq1 : q₁ ≤ 1) :
    max 3 ((4 - 3 * q₁) / q₁) ≤ 4 / q₁ := by
  refine max_le ?_ ?_
  · rw [le_div_iff₀ hq0]; linarith
  · exact div_le_div_of_nonneg_right (by linarith) hq0.le

/-- **Unconditional Boolean Degree-3 Loomis--Whitney Bound (Zero Hypercontractivity):**
    For EVERY Boolean function `f : Q_n → {-1, 1}`:
    `LW_3(f) ≤ (344 √2 / 15) * (‖L f‖₂² - I(f))`. -/
theorem thm_C_LW3_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    LW_r 3 f ≤ (344 * Real.sqrt 2 / 15) * (laplacianL2 f - totalInfluence f) := by
  set E : ℝ := laplacianL2 f - totalInfluence f
  have hE_nn : 0 ≤ E := laplacianL2_sub_totalInfluence_nonneg f
  -- Pointwise bound on `2 * t * F_m_div_q 3 (1 - t^2) f` for `t ∈ (0, 1)`:
  have hpt : ∀ t : ℝ, 0 < t → t < 1 →
      2 * t * F_m_div_q 3 (1 - t ^ 2) f ≤
        4 * Real.sqrt 2 * E * ((1 + t) ^ 2 / Real.sqrt (1 - t)) := by
    intro t ht0 ht1
    set q := 1 - t ^ 2
    set q₁ := 1 - t
    have hq0 : 0 < q := by dsimp [q]; nlinarith
    have hq1 : q < 1 := by dsimp [q]; nlinarith
    have hq₁0 : 0 < q₁ := by dsimp [q₁]; linarith
    have hq₁1 : q₁ < 1 := by dsimp [q₁]; linarith
    have hcomp : (1 - q₁) * (1 - q₁) = 1 - q := by dsimp [q, q₁]; ring
    have hrec := thm_C_REC_all_real (m := 3) (by norm_num) hq₁0 hq₁1 hq₁0 hq₁1 hcomp f
    have hκ : (max 3 ((4 - 3 * q₁) / q₁)) ^ (1 / (((3 - 1 : ℕ) : ℝ))) ≤ 2 / Real.sqrt q₁ := by
      have h1 : (max 3 ((4 - 3 * q₁) / q₁)) ^ ((1 : ℝ) / 2) ≤ (4 / q₁) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (max_kappa_le_four_div hq₁0 hq₁1.le) (by norm_num)
      have h2 : (4 / q₁) ^ ((1 : ℝ) / 2) = 2 / Real.sqrt q₁ := by
        rw [Real.div_rpow (by norm_num) hq₁0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        norm_num
      simpa using h1.trans h2.le
    have hf2 := thm_F2_boolean hf hq₁0.le hq₁1.le
    have hF3 : F_m 3 q f ≤
        (2 / Real.sqrt q₁ / 2) * (q ^ 3 / (q₁ * q₁ ^ 2 * t)) * (2 * Real.sqrt 2 * q₁ * E) := by
      have h1mq₁ : 1 - q₁ = t := by dsimp [q₁]; ring
      rw [h1mq₁] at hrec
      have hF2_nn : 0 ≤ F_m 2 q₁ f := by
        rw [F_m_eq_q_mul_F_m_div_q (by norm_num) q₁ f]
        exact mul_nonneg hq₁0.le (F_m_div_q_nonneg 2 hq₁0.le f)
      have hA : (max 3 ((4 - 3 * q₁) / q₁)) ^ (1 / (((3 - 1 : ℕ) : ℝ))) / (((3 - 1 : ℕ) : ℝ)) *
          (q ^ 3 / (q₁ * q₁ ^ 2 * t)) ≤
          (2 / Real.sqrt q₁ / 2) * (q ^ 3 / (q₁ * q₁ ^ 2 * t)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hκ (by norm_num)) (by positivity)
      exact hrec.trans (mul_le_mul hA hf2 hF2_nn (by positivity))
    rw [F_m_eq_q_mul_F_m_div_q (by norm_num) q f] at hF3
    have hdivq : F_m_div_q 3 q f ≤
        2 * Real.sqrt 2 * E * (q ^ 2 / (q₁ ^ 2 * Real.sqrt q₁ * t)) := by
      have hmul : q * F_m_div_q 3 q f ≤
          q * (2 * Real.sqrt 2 * E * (q ^ 2 / (q₁ ^ 2 * Real.sqrt q₁ * t))) := by
        refine hF3.trans (le_of_eq ?_)
        have hsq_ne : Real.sqrt q₁ ≠ 0 := (Real.sqrt_pos.mpr hq₁0).ne'
        field_simp [hq₁0.ne', ht0.ne', hsq_ne]
      exact le_of_mul_le_mul_left hmul hq0
    have hmul2t := mul_le_mul_of_nonneg_left hdivq (by positivity : (0 : ℝ) ≤ 2 * t)
    refine hmul2t.trans (le_of_eq ?_)
    have hq_fac : q = q₁ * (1 + t) := by dsimp [q, q₁]; ring
    have hsq_ne : Real.sqrt q₁ ≠ 0 := (Real.sqrt_pos.mpr hq₁0).ne'
    rw [hq_fac]
    field_simp [hq₁0.ne', ht0.ne', hsq_ne]; ring
  -- Integrate on `t ∈ [0, b]` for every `b ∈ (0, 1)` via `monotoneOn_of_deriv_nonneg`:
  let g : ℝ → ℝ := fun q => F_m_div_q 3 q f
  have hg_cont : Continuous g := continuous_F_m_div_q (by norm_num) f
  let Φ : ℝ → ℝ := fun t => (∫ q in (0 : ℝ)..1, g q) - (∫ q in (0 : ℝ)..(1 - t ^ 2), g q)
  let H : ℝ → ℝ := fun t =>
    -8 * (1 - t) ^ ((1 : ℝ) / 2) + (8 / 3 : ℝ) * (1 - t) ^ ((3 : ℝ) / 2) -
      (2 / 5 : ℝ) * (1 - t) ^ ((5 : ℝ) / 2)
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (2 * t * g (1 - t ^ 2)) t := by
    intro t
    have hi : HasDerivAt (fun s : ℝ => ∫ q in (0 : ℝ)..s, g q) (g (1 - t ^ 2)) (1 - t ^ 2) :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (1 - t ^ 2))
        (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds (1 - t ^ 2))) hg_cont.continuousAt
    have hsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      refine ((hasDerivAt_const t (1 : ℝ)).fun_sub h1).congr_deriv ?_; ring
    have hcomp := hi.comp t hsq
    have hsub := (hasDerivAt_const t (∫ q in (0 : ℝ)..1, g q)).fun_sub hcomp
    refine hsub.congr_deriv ?_; ring
  have hH_deriv : ∀ t : ℝ, t < 1 → HasDerivAt H ((1 + t) ^ 2 / Real.sqrt (1 - t)) t := by
    intro t ht1
    have h1mt : 0 < 1 - t := by linarith
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hr1 : HasDerivAt (fun s : ℝ => (1 - s) ^ ((1 : ℝ) / 2))
        ((1 / 2 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2 - 1) * (-1)) t :=
      (hsub.rpow_const (Or.inl h1mt.ne')).congr_deriv (by ring)
    have hr2 : HasDerivAt (fun s : ℝ => (1 - s) ^ ((3 : ℝ) / 2))
        ((3 / 2 : ℝ) * (1 - t) ^ ((3 : ℝ) / 2 - 1) * (-1)) t :=
      (hsub.rpow_const (Or.inl h1mt.ne')).congr_deriv (by ring)
    have hr3 : HasDerivAt (fun s : ℝ => (1 - s) ^ ((5 : ℝ) / 2))
        ((5 / 2 : ℝ) * (1 - t) ^ ((5 : ℝ) / 2 - 1) * (-1)) t :=
      (hsub.rpow_const (Or.inl h1mt.ne')).congr_deriv (by ring)
    have hall := ((hr1.const_mul (-8)).fun_add (hr2.const_mul (8 / 3))).fun_sub (hr3.const_mul (2 / 5))
    refine hall.congr_deriv ?_
    have hsq_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1mt
    have hp1 : (1 - t) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (1 - t))⁻¹ := by
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg h1mt.le, ← Real.sqrt_eq_rpow]
    have hp2 : (1 - t) ^ ((3 : ℝ) / 2 - 1) = Real.sqrt (1 - t) := by
      rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hp3 : (1 - t) ^ ((5 : ℝ) / 2 - 1) = (1 - t) * Real.sqrt (1 - t) := by
      rw [show (5 / 2 - 1 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1mt, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hp1, hp2, hp3]
    field_simp [hsq_pos.ne']
    rw [Real.sq_sqrt h1mt.le]
    ring
  have hbound_b : ∀ b : ℝ, 0 < b → b < 1 → Φ b ≤ (344 * Real.sqrt 2 / 15) * E := by
    intro b hb0 hb1
    let D : ℝ → ℝ := fun t => 4 * Real.sqrt 2 * E * H t - Φ t
    have hD_mono : MonotoneOn D (Set.Icc 0 b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) ?_ ?_ ?_
      · intro t ht
        exact (((hH_deriv t (by linarith [ht.2])).const_mul (4 * Real.sqrt 2 * E)).fun_sub
          (hΦ_deriv t)).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        exact (((hH_deriv t (by linarith [ht.2])).const_mul (4 * Real.sqrt 2 * E)).fun_sub
          (hΦ_deriv t)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(((hH_deriv t (by linarith [ht.2])).const_mul (4 * Real.sqrt 2 * E)).fun_sub
          (hΦ_deriv t)).deriv]
        linarith [hpt t ht.1 (by linarith [ht.2])]
    have h0b := hD_mono ⟨le_rfl, hb0.le⟩ ⟨hb0.le, le_rfl⟩ hb0.le
    dsimp [D] at h0b
    have hΦ0 : Φ 0 = 0 := by dsimp [Φ]; simp
    have hH0 : H 0 = -(86 / 15 : ℝ) := by dsimp [H]; norm_num
    have hHb_nonpos : H b ≤ 0 := by
      have h1mb : 0 < 1 - b := by linarith
      have hrew : H b = -(2 / 15 : ℝ) * (1 - b) ^ ((1 : ℝ) / 2) * (43 + 14 * b + 3 * b ^ 2) := by
        have hp2 : (1 - b) ^ ((3 : ℝ) / 2) = (1 - b) * (1 - b) ^ ((1 : ℝ) / 2) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1mb, Real.rpow_one]
        have hp3 : (1 - b) ^ ((5 : ℝ) / 2) = (1 - b) ^ 2 * (1 - b) ^ ((1 : ℝ) / 2) := by
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add h1mb, Real.rpow_two]
        dsimp [H]; rw [hp2, hp3]; ring
      rw [hrew]
      have hpos1 : 0 ≤ (1 - b) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg h1mb.le _
      have hpos2 : 0 ≤ 43 + 14 * b + 3 * b ^ 2 := by nlinarith
      nlinarith
    rw [hΦ0, hH0] at h0b
    have hEHb : 4 * Real.sqrt 2 * E * H b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hHb_nonpos
    linarith
  -- Send `b → 1⁻`:
  have hΦ_cont : Continuous Φ := by
    have hI : Continuous (fun s : ℝ => ∫ q in (0 : ℝ)..s, g q) :=
      intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0
    exact continuous_const.sub (hI.comp (continuous_const.sub (continuous_id.pow 2)))
  have hlim : Filter.Tendsto Φ (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (LW_r 3 f)) := by
    have h1 : Φ 1 = LW_r 3 f := by unfold LW_r; dsimp [Φ, g]; simp
    rw [← h1]
    exact hΦ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hne : (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    simp
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact hbound_b b hb.1 hb.2

/-- **Unconditional Boolean Degree-4 Loomis--Whitney Bound (Zero Hypercontractivity):**
    For EVERY Boolean function `f : Q_n → {-1, 1}`:
    `LW_4(f) ≤ 512 * 2^{5/6} * (‖L f‖₂² - I(f))`. -/
theorem thm_C_LW4_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    LW_r 4 f ≤ (512 * (2 : ℝ) ^ ((5 : ℝ) / 6)) * (laplacianL2 f - totalInfluence f) := by
  set E : ℝ := laplacianL2 f - totalInfluence f
  have hE_nn : 0 ≤ E := laplacianL2_sub_totalInfluence_nonneg f
  -- Pointwise bound on `4 * u^3 * F_m_div_q 4 (1 - u^4) f` for `u ∈ (0, 1)`:
  have hpt : ∀ u : ℝ, 0 < u → u < 1 →
      4 * u ^ 3 * F_m_div_q 4 (1 - u ^ 4) f ≤
        (512 * (2 : ℝ) ^ ((5 : ℝ) / 6) / 6) * E * (1 - u) ^ (-(5 / 6 : ℝ)) := by
    intro u hu0 hu1
    set q := 1 - u ^ 4
    set q₂ := 1 - u ^ 2
    set qt := 1 - u
    have hq0 : 0 < q := by dsimp [q]; nlinarith [pow_lt_one₀ hu0.le hu1 (by norm_num : 4 ≠ 0)]
    have hq1 : q < 1 := by dsimp [q]; linarith [pow_pos hu0 4]
    have hq₂0 : 0 < q₂ := by dsimp [q₂]; nlinarith
    have hq₂1 : q₂ < 1 := by dsimp [q₂]; nlinarith
    have hqt0 : 0 < qt := by dsimp [qt]; linarith
    have hqt1 : qt < 1 := by dsimp [qt]; linarith
    have hcomp1 : (1 - q₂) * (1 - q₂) = 1 - q := by dsimp [q, q₂]; ring
    have hcomp2 : (1 - qt) * (1 - qt) = 1 - q₂ := by dsimp [q₂, qt]; ring
    -- Step 1 (`m = 4 → 3`):
    have hrec4 := thm_C_REC_all_real (m := 4) (by norm_num) hq₂0 hq₂1 hq₂0 hq₂1 hcomp1 f
    -- Step 2 (`m = 3 → 2`):
    have hrec3 := thm_C_REC_all_real (m := 3) (by norm_num) hqt0 hqt1 hqt0 hqt1 hcomp2 f
    -- Step 3 (`m = 2` floor):
    have hf2 := thm_F2_boolean hf hqt0.le hqt1.le
    have hκ4 : (max 3 ((4 - 3 * q₂) / q₂)) ^ (1 / (((4 - 1 : ℕ) : ℝ))) ≤
        (4 : ℝ) ^ ((1 : ℝ) / 3) / q₂ ^ ((1 : ℝ) / 3) := by
      have h1 : (max 3 ((4 - 3 * q₂) / q₂)) ^ ((1 : ℝ) / 3) ≤ (4 / q₂) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) (max_kappa_le_four_div hq₂0 hq₂1.le) (by norm_num)
      rw [Real.div_rpow (by norm_num) hq₂0.le] at h1
      simpa using h1
    have hκ3 : (max 3 ((4 - 3 * qt) / qt)) ^ (1 / (((3 - 1 : ℕ) : ℝ))) ≤
        2 / qt ^ ((1 : ℝ) / 2) := by
      have h1 : (max 3 ((4 - 3 * qt) / qt)) ^ ((1 : ℝ) / 2) ≤ (4 / qt) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (max_kappa_le_four_div hqt0 hqt1.le) (by norm_num)
      rw [Real.div_rpow (by norm_num) hqt0.le, show (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 by
        rw [← Real.sqrt_eq_rpow]; norm_num] at h1
      simpa using h1
    -- Combine Step 2 + Step 3:
    have hF3_le : F_m 3 q₂ f ≤
        (2 * Real.sqrt 2 * E) * (q₂ ^ 3 / (qt ^ ((5 : ℝ) / 2) * u)) := by
      have h1mqt : 1 - qt = u := by dsimp [qt]; ring
      rw [h1mqt] at hrec3
      have hF2_nn : 0 ≤ F_m 2 qt f := by
        rw [F_m_eq_q_mul_F_m_div_q (by norm_num) qt f]
        exact mul_nonneg hqt0.le (F_m_div_q_nonneg 2 hqt0.le f)
      have hA : (max 3 ((4 - 3 * qt) / qt)) ^ (1 / (((3 - 1 : ℕ) : ℝ))) / (((3 - 1 : ℕ) : ℝ)) *
          (q₂ ^ 3 / (qt * qt ^ 2 * u)) ≤
          (2 / qt ^ ((1 : ℝ) / 2) / 2) * (q₂ ^ 3 / (qt * qt ^ 2 * u)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hκ3 (by norm_num)) (by positivity)
      refine (hrec3.trans (mul_le_mul hA hf2 hF2_nn (by positivity))).trans (le_of_eq ?_)
      have hqt52 : qt ^ ((5 : ℝ) / 2) = qt ^ 2 * qt ^ ((1 : ℝ) / 2) := by
        rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hqt0, Real.rpow_two]
      rw [hqt52]
      have hqt12_ne : qt ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hqt0 _).ne'
      field_simp [hqt0.ne', hu0.ne', hqt12_ne]; ring
    -- Combine Step 1 + `hF3_le`:
    have hF4_le : F_m 4 q f ≤
        ((4 : ℝ) ^ ((1 : ℝ) / 3) * 2 * Real.sqrt 2 * E / 3) *
          (q ^ 4 / (q₂ ^ ((4 : ℝ) / 3) * qt ^ ((5 : ℝ) / 2) * u ^ 3)) := by
      have h1mq₂ : 1 - q₂ = u ^ 2 := by dsimp [q₂]; ring
      rw [h1mq₂] at hrec4
      have hF3_nn : 0 ≤ F_m 3 q₂ f := by
        rw [F_m_eq_q_mul_F_m_div_q (by norm_num) q₂ f]
        exact mul_nonneg hq₂0.le (F_m_div_q_nonneg 3 hq₂0.le f)
      have hA : (max 3 ((4 - 3 * q₂) / q₂)) ^ (1 / (((4 - 1 : ℕ) : ℝ))) / (((4 - 1 : ℕ) : ℝ)) *
          (q ^ 4 / (q₂ * q₂ ^ 3 * u ^ 2)) ≤
          ((4 : ℝ) ^ ((1 : ℝ) / 3) / q₂ ^ ((1 : ℝ) / 3) / 3) * (q ^ 4 / (q₂ * q₂ ^ 3 * u ^ 2)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hκ4 (by norm_num)) (by positivity)
      refine (hrec4.trans (mul_le_mul hA hF3_le hF3_nn (by positivity))).trans (le_of_eq ?_)
      have hq2_43 : q₂ ^ ((4 : ℝ) / 3) = q₂ * q₂ ^ ((1 : ℝ) / 3) := by
        rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hq₂0, Real.rpow_one]
      rw [hq2_43]
      have hq2_13_ne : q₂ ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hq₂0 _).ne'
      have hqt52_ne : qt ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hqt0 _).ne'
      field_simp [hq₂0.ne', hu0.ne', hq2_13_ne, hqt52_ne]
    -- Divide by `q` and multiply by `4 * u^3`:
    rw [F_m_eq_q_mul_F_m_div_q (by norm_num) q f] at hF4_le
    have hdivq : F_m_div_q 4 q f ≤
        ((4 : ℝ) ^ ((1 : ℝ) / 3) * 2 * Real.sqrt 2 * E / 3) *
          (q ^ 3 / (q₂ ^ ((4 : ℝ) / 3) * qt ^ ((5 : ℝ) / 2) * u ^ 3)) := by
      have hmul : q * F_m_div_q 4 q f ≤
          q * (((4 : ℝ) ^ ((1 : ℝ) / 3) * 2 * Real.sqrt 2 * E / 3) *
            (q ^ 3 / (q₂ ^ ((4 : ℝ) / 3) * qt ^ ((5 : ℝ) / 2) * u ^ 3))) := by
        refine hF4_le.trans (le_of_eq ?_); ring
      exact le_of_mul_le_mul_left hmul hq0
    have hmul4u := mul_le_mul_of_nonneg_left hdivq (by positivity : (0 : ℝ) ≤ 4 * u ^ 3)
    -- Simplify `q^3 / (q₂^{4/3} * qt^{5/2}) = (1 + u)^{5/3} * (1 + u^2)^3 * qt^{-5/6}`:
    have hratio : q ^ 3 / (q₂ ^ ((4 : ℝ) / 3) * qt ^ ((5 : ℝ) / 2)) =
        (1 + u) ^ ((5 : ℝ) / 3) * (1 + u ^ 2) ^ 3 * qt ^ (-(5 / 6 : ℝ)) := by
      have h1pu : 0 < 1 + u := by linarith
      have hq_fac : q = qt * (1 + u) * (1 + u ^ 2) := by dsimp [q, qt]; ring
      have hq₂_fac : q₂ = qt * (1 + u) := by dsimp [q₂, qt]; ring
      rw [hq_fac, hq₂_fac, mul_pow, mul_pow, Real.mul_rpow hqt0.le h1pu.le]
      have hqt_pow : qt ^ 3 / (qt ^ ((4 : ℝ) / 3) * qt ^ ((5 : ℝ) / 2)) = qt ^ (-(5 / 6 : ℝ)) := by
        rw [← Real.rpow_add hqt0, ← Real.rpow_natCast qt 3, ← Real.rpow_sub hqt0]
        congr 1; norm_num
      have h1pu_pow : (1 + u) ^ 3 / (1 + u) ^ ((4 : ℝ) / 3) = (1 + u) ^ ((5 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (1 + u) 3, ← Real.rpow_sub h1pu]
        congr 1; norm_num
      calc qt ^ 3 * (1 + u) ^ 3 * (1 + u ^ 2) ^ 3 /
              (qt ^ ((4 : ℝ) / 3) * (1 + u) ^ ((4 : ℝ) / 3) * qt ^ ((5 : ℝ) / 2))
          = ((1 + u) ^ 3 / (1 + u) ^ ((4 : ℝ) / 3)) * (1 + u ^ 2) ^ 3 *
              (qt ^ 3 / (qt ^ ((4 : ℝ) / 3) * qt ^ ((5 : ℝ) / 2))) := by ring
        _ = (1 + u) ^ ((5 : ℝ) / 3) * (1 + u ^ 2) ^ 3 * qt ^ (-(5 / 6 : ℝ)) := by
            rw [h1pu_pow, hqt_pow]
    -- Bound `(1 + u)^{5/3} ≤ 2^{5/3}` and `(1 + u^2)^3 ≤ 8`:
    have hb1 : (1 + u) ^ ((5 : ℝ) / 3) ≤ (2 : ℝ) ^ ((5 : ℝ) / 3) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have hb2 : (1 + u ^ 2) ^ 3 ≤ (8 : ℝ) := by
      have h1 : 1 + u ^ 2 ≤ 2 := by nlinarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 3
      norm_num at h2; exact h2
    have hconst : (8 * (4 : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt 2 / 3) * ((2 : ℝ) ^ ((5 : ℝ) / 3) * 8) =
        512 * (2 : ℝ) ^ ((5 : ℝ) / 6) / 6 := by
      have h4 : (4 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hsq2 : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2
      rw [h4, hsq2]
      have h2pow : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((5 : ℝ) / 3) =
          4 * (2 : ℝ) ^ ((5 : ℝ) / 6) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show (2 / 3 + 1 / 2 + 5 / 3 : ℝ) = 2 + 5 / 6 by norm_num,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
        norm_num
      calc (8 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 2) / 3) * ((2 : ℝ) ^ ((5 : ℝ) / 3) * 8)
          = (64 / 3) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((5 : ℝ) / 3)) := by
            ring
        _ = (64 / 3) * (4 * (2 : ℝ) ^ ((5 : ℝ) / 6)) := by rw [h2pow]
        _ = 512 * (2 : ℝ) ^ ((5 : ℝ) / 6) / 6 := by ring
    refine hmul4u.trans ?_
    have hrew : 4 * u ^ 3 * (((4 : ℝ) ^ ((1 : ℝ) / 3) * 2 * Real.sqrt 2 * E / 3) *
        (q ^ 3 / (q₂ ^ ((4 : ℝ) / 3) * qt ^ ((5 : ℝ) / 2) * u ^ 3))) =
        (8 * (4 : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt 2 / 3) * E *
          ((1 + u) ^ ((5 : ℝ) / 3) * (1 + u ^ 2) ^ 3 * qt ^ (-(5 / 6 : ℝ))) := by
      rw [← hratio]
      have hu3 : u ^ 3 ≠ 0 := (pow_pos hu0 3).ne'
      calc 4 * u ^ 3 * (((4 : ℝ) ^ ((1 : ℝ) / 3) * 2 * Real.sqrt 2 * E / 3) *
              (q ^ 3 / (q₂ ^ ((4 : ℝ) / 3) * qt ^ ((5 : ℝ) / 2) * u ^ 3)))
          = (8 * (4 : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt 2 / 3) * E *
              (q ^ 3 / (q₂ ^ ((4 : ℝ) / 3) * qt ^ ((5 : ℝ) / 2))) * (u ^ 3 / u ^ 3) := by ring
        _ = (8 * (4 : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt 2 / 3) * E *
              (q ^ 3 / (q₂ ^ ((4 : ℝ) / 3) * qt ^ ((5 : ℝ) / 2))) := by
            rw [div_self hu3, mul_one]
    rw [hrew]
    have hprod_le : (1 + u) ^ ((5 : ℝ) / 3) * (1 + u ^ 2) ^ 3 ≤ (2 : ℝ) ^ ((5 : ℝ) / 3) * 8 :=
      mul_le_mul hb1 hb2 (by positivity) (by positivity)
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg hqt0.le (-(5 / 6 : ℝ))))
      (mul_nonneg (by positivity : 0 ≤ 8 * (4 : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt 2 / 3) hE_nn)
    refine hstep.trans (le_of_eq ?_)
    rw [← hconst]; ring
  -- Integrate on `u ∈ [0, b]` for every `b ∈ (0, 1)` via `monotoneOn_of_deriv_nonneg`:
  let g : ℝ → ℝ := fun q => F_m_div_q 4 q f
  have hg_cont : Continuous g := continuous_F_m_div_q (by norm_num) f
  let Φ : ℝ → ℝ := fun u => (∫ q in (0 : ℝ)..1, g q) - (∫ q in (0 : ℝ)..(1 - u ^ 4), g q)
  let H : ℝ → ℝ := fun u => -6 * (1 - u) ^ ((1 : ℝ) / 6)
  have hΦ_deriv : ∀ u : ℝ, HasDerivAt Φ (4 * u ^ 3 * g (1 - u ^ 4)) u := by
    intro u
    have hi : HasDerivAt (fun s : ℝ => ∫ q in (0 : ℝ)..s, g q) (g (1 - u ^ 4)) (1 - u ^ 4) :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (1 - u ^ 4))
        (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds (1 - u ^ 4))) hg_cont.continuousAt
    have hp4 : HasDerivAt (fun s : ℝ => 1 - s ^ 4) (-4 * u ^ 3) u := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * u ^ 3) u := by simpa using hasDerivAt_pow 4 u
      refine ((hasDerivAt_const u (1 : ℝ)).fun_sub h1).congr_deriv ?_; ring
    have hsub := (hasDerivAt_const u (∫ q in (0 : ℝ)..1, g q)).fun_sub (hi.comp u hp4)
    refine hsub.congr_deriv ?_; ring
  have hH_deriv : ∀ u : ℝ, u < 1 → HasDerivAt H ((1 - u) ^ (-(5 / 6 : ℝ))) u := by
    intro u hu1
    have h1mu : 0 < 1 - u := by linarith
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have hr := (hsub.rpow_const (Or.inl h1mu.ne') (p := (1 : ℝ) / 6)).const_mul (-6)
    refine hr.congr_deriv ?_
    have he : (1 / 6 - 1 : ℝ) = -(5 / 6 : ℝ) := by norm_num
    rw [he]; ring
  set K : ℝ := 512 * (2 : ℝ) ^ ((5 : ℝ) / 6) / 6
  have hK_nn : 0 ≤ K := by positivity
  have hbound_b : ∀ b : ℝ, 0 < b → b < 1 → Φ b ≤ (512 * (2 : ℝ) ^ ((5 : ℝ) / 6)) * E := by
    intro b hb0 hb1
    let D : ℝ → ℝ := fun u => K * E * H u - Φ u
    have hD_mono : MonotoneOn D (Set.Icc 0 b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) ?_ ?_ ?_
      · intro u hu
        exact (((hH_deriv u (by linarith [hu.2])).const_mul (K * E)).fun_sub
          (hΦ_deriv u)).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Icc] at hu
        exact (((hH_deriv u (by linarith [hu.2])).const_mul (K * E)).fun_sub
          (hΦ_deriv u)).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(((hH_deriv u (by linarith [hu.2])).const_mul (K * E)).fun_sub
          (hΦ_deriv u)).deriv]
        linarith [hpt u hu.1 (by linarith [hu.2])]
    have h0b := hD_mono ⟨le_rfl, hb0.le⟩ ⟨hb0.le, le_rfl⟩ hb0.le
    dsimp [D] at h0b
    have hΦ0 : Φ 0 = 0 := by dsimp [Φ]; simp
    have hH0 : H 0 = -6 := by dsimp [H]; norm_num
    have hHb_nonpos : H b ≤ 0 := by
      dsimp [H]
      have : 0 ≤ (1 - b) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (by linarith) _
      linarith
    rw [hΦ0, hH0] at h0b
    have hEHb : K * E * H b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK_nn hE_nn) hHb_nonpos
    have h6KE : 6 * (K * E) = (512 * (2 : ℝ) ^ ((5 : ℝ) / 6)) * E := by
      dsimp [K]; ring
    linarith
  have hΦ_cont : Continuous Φ := by
    have hI : Continuous (fun s : ℝ => ∫ q in (0 : ℝ)..s, g q) :=
      intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0
    exact continuous_const.sub (hI.comp (continuous_const.sub (continuous_id.pow 4)))
  have hlim : Filter.Tendsto Φ (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (LW_r 4 f)) := by
    have h1 : Φ 1 = LW_r 4 f := by unfold LW_r; dsimp [Φ, g]; simp
    rw [← h1]
    exact hΦ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hne : (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    simp
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact hbound_b b hb.1 hb.2

/-- **Iterated Degree-m Geometric Contraction Beyond 2^m:**
    For EVERY Boolean function `f : Q_n → {-1, 1}`:
    `∑_{m=4}^n (1 / m) * (3 / 5)^{m - 4} * BH_m(f) ≤ 512 * 2^{5/6} * (‖L f‖₂² - I(f))`. -/
theorem thm_C_MASTER4_beats_2m {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    ∑ m ∈ Finset.Icc 4 n, (1 / (m : ℝ)) * ((3 / 5 : ℝ) ^ (m - 4)) * BH_m m f ≤
      (512 * (2 : ℝ) ^ ((5 : ℝ) / 6)) * (laplacianL2 f - totalInfluence f) := by
  have hm4 := thm_A_MASTER_level (r := 4) (by norm_num) f
  have h35 : (((4 : ℕ) : ℝ) - 1) / (((4 : ℕ) : ℝ) + 1) = (3 / 5 : ℝ) := by norm_num
  rw [h35] at hm4
  exact hm4.trans (thm_C_LW4_boolean hf)

/-- **the geometric contraction corollary (Noise-Smoothed All-`m` Bohnenblust--Hille Fourier entropy--influence at `ρ = √(3/5)`):**
    For EVERY Boolean function `f : Q_n → {-1, 1}`:
    `∑_{m=4}^n (1 / m) * BH_m(T_{√(3/5)} f) ≤ 512 * 2^{5/6} * (3 / 5)^4 * (‖L f‖₂² - I(f))`. -/
theorem thm_C_MASTER4_noise_smoothed {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    ∑ m ∈ Finset.Icc 4 n, (1 / (m : ℝ)) * BH_m m (noiseOp (Real.sqrt (3 / 5)) f) ≤
      (512 * (2 : ℝ) ^ ((5 : ℝ) / 6)) * ((3 / 5 : ℝ) ^ 4) * (laplacianL2 f - totalInfluence f) := by
  have hLHS : ∑ m ∈ Finset.Icc 4 n, (1 / (m : ℝ)) * BH_m m (noiseOp (Real.sqrt (3 / 5)) f) =
      ((3 / 5 : ℝ) ^ 4) * ∑ m ∈ Finset.Icc 4 n,
        (1 / (m : ℝ)) * ((3 / 5 : ℝ) ^ (m - 4)) * BH_m m f := by
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hm4 : 4 ≤ m := (mem_Icc.mp hm).1
    rw [BH_m_noiseOp (by omega), Real.sq_sqrt (by norm_num)]
    have hpow : (3 / 5 : ℝ) ^ m = (3 / 5 : ℝ) ^ 4 * (3 / 5 : ℝ) ^ (m - 4) := by
      rw [← pow_add, Nat.add_sub_of_le hm4]
    rw [hpow]; ring
  rw [hLHS]
  have hmul := mul_le_mul_of_nonneg_left (thm_C_MASTER4_beats_2m hf) (by positivity : (0 : ℝ) ≤ (3 / 5 : ℝ) ^ 4)
  linarith

/-! ## Part VII (Bonus): Unconditional All-Real Symmetric `BH(f) ≤ n I(f) ≤ 2 S_{1,2}(f)` -/

/-- For any two equal-cardinality subsets `S, T ⊆ Fin n`, there exists a permutation mapping `S` to `T`. -/
lemma exists_perm_map_eq {n : ℕ} {S T : Finset (Fin n)} (hcard : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, σ i ∈ T ↔ i ∈ S := by
  have hcard_c : Sᶜ.card = Tᶜ.card := by
    rw [card_compl, card_compl, hcard]
  have e1 : {i : Fin n // i ∈ S} ≃ {j : Fin n // j ∈ T} :=
    Fintype.equivOfCardEq (by simp [hcard])
  have e2 : {i : Fin n // i ∉ S} ≃ {j : Fin n // j ∉ T} :=
    Fintype.equivOfCardEq (by
      have hc1 : Fintype.card {i : Fin n // i ∉ S} = Sᶜ.card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
      have hc2 : Fintype.card {j : Fin n // j ∉ T} = Tᶜ.card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp)
      rw [hc1, hc2, hcard_c])
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨σ, fun i => ?_⟩
  by_cases hi : i ∈ S
  · have hσ : σ i = (e1 ⟨i, hi⟩).1 := by
      simp [σ, Equiv.sumCompl, hi]
    rw [hσ]; exact iff_of_true (e1 ⟨i, hi⟩).2 hi
  · have hσ : σ i = (e2 ⟨i, hi⟩).1 := by
      simp [σ, Equiv.sumCompl, hi]
    rw [hσ]; exact iff_of_false (e2 ⟨i, hi⟩).2 hi

lemma factorial_mul_choose_le_pow (n : ℕ) : ∀ m : ℕ, m ≤ n → m.factorial * Nat.choose n m ≤ n ^ m
  | 0, _ => by simp
  | m + 1, hmn => by
    have hrec : (m + 1).factorial * Nat.choose n (m + 1) =
        (n - m) * (m.factorial * Nat.choose n m) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hmn
      have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega)
      have hsub : n - m = (n - (m + 1)) + 1 := by omega
      have h3 : ((m + 1).factorial * Nat.choose n (m + 1)) * (n - (m + 1)).factorial =
          ((n - m) * (m.factorial * Nat.choose n m)) * (n - (m + 1)).factorial := by
        calc ((m + 1).factorial * Nat.choose n (m + 1)) * (n - (m + 1)).factorial
            = Nat.choose n (m + 1) * (m + 1).factorial * (n - (m + 1)).factorial := by ring
          _ = n.factorial := h1
          _ = Nat.choose n m * m.factorial * (n - m).factorial := h2.symm
          _ = Nat.choose n m * m.factorial * ((n - m) * (n - (m + 1)).factorial) := by
              conv_lhs => rw [hsub, Nat.factorial_succ]; rw [← hsub]
          _ = ((n - m) * (m.factorial * Nat.choose n m)) * (n - (m + 1)).factorial := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h3
    rw [hrec, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n m) (factorial_mul_choose_le_pow n m (by omega))

/-- **Bonus  ≤ n I(f) ≤ 2 S_{1,2}(f)`):**
    For EVERY symmetric real function `f : Q_n → ℝ` (`∀ σ x, f (x ∘ σ) = f x`):
    `BH(f) ≤ n * I(f)` and `((n + 1) / 2) * I(f) ≤ S_{1,2}(f)`, hence `BH(f) ≤ 2 * S_{1,2}(f)`. -/
theorem thm_real_symmetric_BH_le_2_S12 {n : ℕ} {f : Cube n → ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Cube n), f (x ∘ σ) = f x) :
    BH f ≤ (n : ℝ) * totalInfluence f ∧ (n : ℝ) * totalInfluence f ≤ 2 * S12 f := by
  -- Helper: symmetric `f` has equal Fourier coefficients on equal-size subsets:
  have hfc_eq : ∀ S T : Finset (Fin n), S.card = T.card →
      GrossLSICut.fourierCoeff f S = GrossLSICut.fourierCoeff f T := by
    intro S T hcard
    rcases exists_perm_map_eq hcard with ⟨σ, hσ⟩
    unfold GrossLSICut.fourierCoeff GrossLSICut.expect
    congr 1
    let eCube : Cube n ≃ Cube n :=
      { toFun := fun x => x ∘ σ.symm
        invFun := fun x => x ∘ σ
        left_inv := fun x => by funext i; simp
        right_inv := fun x => by funext i; simp }
    have heq_sum : ∑ x : Cube n, f (x ∘ σ.symm) * walsh T (x ∘ σ.symm) = ∑ x : Cube n, f x * walsh T x :=
      Fintype.sum_equiv eCube (fun x => f (x ∘ σ.symm) * walsh T (x ∘ σ.symm)) (fun x => f x * walsh T x) (fun _ => rfl)
    rw [← heq_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    rw [hsym σ.symm x]
    congr 1
    unfold walsh
    refine Finset.prod_nbij (s := S) (t := T) (f := fun i => bitSign (x i))
      (g := fun j => bitSign ((x ∘ σ.symm) j)) (fun i => σ i) ?_ ?_ ?_ ?_
    · intro i hi; exact (hσ i).mpr hi
    · intro i₁ _ i₂ _ heq; exact σ.injective heq
    · intro j hj; exact ⟨σ.symm j, (hσ (σ.symm j)).mp (by simpa using hj), by simp⟩
    · intro i _; simp
  -- Part 1: `BH f ≤ n * totalInfluence f`:
  have hpart1 : BH f ≤ (n : ℝ) * totalInfluence f := by
    rw [totalInfluence_eq_sum_card_mul_sq]
    have hI_eq : ∑ S : Finset (Fin n), (S.card : ℝ) * (GrossLSICut.fourierCoeff f S) ^ 2 =
        ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * levelWeight m f := by
      have hbi : ∑ m ∈ Finset.Icc 0 n, ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
          (S.card : ℝ) * (GrossLSICut.fourierCoeff f S) ^ 2 =
          ∑ S : Finset (Fin n), (S.card : ℝ) * (GrossLSICut.fourierCoeff f S) ^ 2 := by
        rw [← sum_biUnion]
        · congr 1; ext S; simp only [mem_biUnion, mem_Icc, mem_powersetCard, mem_univ,
            subset_univ, true_and, iff_true]
          exact ⟨S.card, ⟨Nat.zero_le _, by simpa using card_le_univ S⟩, rfl⟩
        · intro m₁ _ m₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro S h1 h2; exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
      rw [← hbi]
      have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp)]
      have h0 : ∑ S ∈ (univ : Finset (Fin n)).powersetCard 0,
          (S.card : ℝ) * (GrossLSICut.fourierCoeff f S) ^ 2 = 0 := by
        refine sum_eq_zero fun S hS => by rw [(mem_powersetCard.mp hS).2]; simp
      rw [h0, zero_add]
      refine sum_congr rfl fun m _ => ?_
      unfold levelWeight; rw [mul_sum]
      refine sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
    rw [hI_eq, mul_sum]
    unfold BH
    refine sum_le_sum fun m hm => ?_
    rcases mem_Icc.mp hm with ⟨hm1, hmn⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hch_pos : (0 : ℝ) < (Nat.choose n m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
    have hne : ((univ : Finset (Fin n)).powersetCard m).Nonempty := by
      rw [← Finset.card_pos, card_powersetCard, card_univ, Fintype.card_fin]
      exact Nat.choose_pos hmn
    rcases hne with ⟨S₀, hS₀⟩
    have hS₀card : S₀.card = m := (mem_powersetCard.mp hS₀).2
    set c : ℝ := |GrossLSICut.fourierCoeff f S₀|
    have hc_eq : ∀ S ∈ (univ : Finset (Fin n)).powersetCard m, |GrossLSICut.fourierCoeff f S| = c := by
      intro S hS; dsimp [c]; rw [hfc_eq S S₀ ((mem_powersetCard.mp hS).2.trans hS₀card.symm)]
    have hW_eq : levelWeight m f = (Nat.choose n m : ℝ) * c ^ 2 := by
      unfold levelWeight
      have h1 : ∀ S ∈ (univ : Finset (Fin n)).powersetCard m,
          (GrossLSICut.fourierCoeff f S) ^ 2 = c ^ 2 := fun S hS => by
        rw [← sq_abs, hc_eq S hS]
      rw [sum_congr rfl h1, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold BH_m
    have hsum_eq : ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        |GrossLSICut.fourierCoeff f S| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) =
        (Nat.choose n m : ℝ) * c ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) := by
      rw [sum_congr rfl (fun S hS => by rw [hc_eq S hS]), sum_const, card_powersetCard,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_eq, hW_eq, Real.mul_rpow hch_pos.le (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _),
      show (2 * (m : ℝ)) / ((m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ)) = 2 by
        field_simp [hm_pos.ne', show (m : ℝ) + 1 ≠ 0 by positivity],
      Real.rpow_two]
    have hch_split : (Nat.choose n m : ℝ) ^ (((m : ℝ) + 1) / (m : ℝ)) =
        (Nat.choose n m : ℝ) ^ (1 / (m : ℝ)) * (Nat.choose n m : ℝ) := by
      rw [show ((m : ℝ) + 1) / (m : ℝ) = 1 / (m : ℝ) + 1 by field_simp [hm_pos.ne']; ring,
        Real.rpow_add hch_pos, Real.rpow_one]
    rw [hch_split]
    have hfac_le : (m.factorial : ℝ) ^ (1 / (m : ℝ)) * (Nat.choose n m : ℝ) ^ (1 / (m : ℝ)) ≤ (n : ℝ) := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) hch_pos.le]
      have hnat_le : (m.factorial : ℝ) * (Nat.choose n m : ℝ) ≤ (n : ℝ) ^ m := by
        exact_mod_cast factorial_mul_choose_le_pow n m hmn
      have hpow := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) hch_pos.le) hnat_le
        (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
      refine hpow.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast (n : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg n),
        mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    have hstep := mul_le_mul_of_nonneg_right hfac_le (mul_nonneg hm_pos.le (mul_nonneg hch_pos.le (sq_nonneg c)))
    linarith
  -- Part 2: `n * I(f) ≤ 2 * S_{1,2}(f)` (via `S_{1,2}(f) ≥ ((n + 1) / 2) * I(f)`):
  have hpart2 : (n : ℝ) * totalInfluence f ≤ 2 * S12 f := by
    -- Express `totalInfluence f = ∑ i, 𝔼[(D_i f)^2]` and compare on each Hamming weight layer:
    -- By symmetry, `|D_i f(x)|` depends only on `(wt(x), x i)`:
    let wt : Cube n → ℕ := fun x => (univ.filter (fun i : Fin n => x i = true)).card
    have hf_wt : ∀ x y : Cube n, wt x = wt y → f x = f y := by
      intro x y hwt
      rcases exists_perm_map_eq hwt with ⟨σ, hσ⟩
      have hxy : x = y ∘ σ := by
        funext i
        have hiff : y (σ i) = true ↔ x i = true := by
          simpa using hσ i
        cases hx : x i <;> cases hy : y (σ i) <;> simp_all
      rw [hxy, hsym σ y]
    have hD_same_dir : ∀ x : Cube n, ∀ i j : Fin n, x i = x j →
        |GrossLSICut.deriv i f x| = |GrossLSICut.deriv j f x| := by
      intro x i j hij
      unfold GrossLSICut.deriv
      have hwt_eq : wt (flipCoord x i) = wt (flipCoord x j) := by
        have hstep : ∀ k : Fin n, wt (flipCoord x k) =
            if x k = true then wt x - 1 else wt x + 1 := by
          intro k
          dsimp [wt]
          by_cases hk : x k = true
          · rw [if_pos hk]
            have hset : univ.filter (fun a : Fin n => flipCoord x k a = true) =
                (univ.filter (fun a : Fin n => x a = true)).erase k := by
              ext a; by_cases hak : a = k
              · subst hak; simp [flipCoord, hk]
              · simp only [mem_filter, mem_univ, true_and, mem_erase, hak, ne_eq, not_false_eq_true,
                  flipCoord_apply_ne x hak]
            rw [hset, card_erase_of_mem (mem_filter.mpr ⟨mem_univ k, hk⟩)]
          · rw [if_neg hk]
            have hkf : x k = false := Bool.eq_false_iff.mpr hk
            have hset : univ.filter (fun a : Fin n => flipCoord x k a = true) =
                insert k (univ.filter (fun a : Fin n => x a = true)) := by
              ext a; by_cases hak : a = k
              · subst hak; simp [flipCoord, hkf]
              · simp only [mem_filter, mem_univ, true_and, mem_insert, hak, false_or,
                  flipCoord_apply_ne x hak]
            rw [hset, card_insert_of_notMem (by simp [hk])]
        rw [hstep i, hstep j, hij]
      rw [hf_wt (flipCoord x i) (flipCoord x j) hwt_eq]
    -- Pointwise lower bound `(∑_i |D_i f(x)|)^2 ≥ (n - wt x) * ∑_{x i = false} (D_i f x)^2 + wt x * ∑_{x i = true} (D_i f x)^2`:
    have hpt_S12 : ∀ x : Cube n,
        ∑ i : Fin n, (if x i = true then (wt x : ℝ) else ((n - wt x : ℕ) : ℝ)) *
          (GrossLSICut.deriv i f x) ^ 2 ≤ (∑ i : Fin n, |GrossLSICut.deriv i f x|) ^ 2 := by
      intro x
      let T := univ.filter (fun i : Fin n => x i = true)
      let F := univ.filter (fun i : Fin n => x i = false)
      have hTF : Disjoint T F := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; rw [a] at b; exact Bool.noConfusion b
      have hTFu : T ∪ F = univ := by
        ext i; simp only [T, F, mem_union, mem_filter, mem_univ, true_and, iff_true]
        cases x i <;> simp
      have hFcard : F.card = n - wt x := by
        have h := card_union_of_disjoint hTF
        rw [hTFu, card_univ, Fintype.card_fin] at h
        dsimp [wt, T] at h ⊢; omega
      have hsplit : ∑ i : Fin n, |GrossLSICut.deriv i f x| =
          (∑ i ∈ T, |GrossLSICut.deriv i f x|) + (∑ i ∈ F, |GrossLSICut.deriv i f x|) := by
        rw [← sum_union hTF, hTFu]
      have hsq_ge : (∑ i ∈ T, |GrossLSICut.deriv i f x|) ^ 2 +
          (∑ i ∈ F, |GrossLSICut.deriv i f x|) ^ 2 ≤
          (∑ i : Fin n, |GrossLSICut.deriv i f x|) ^ 2 := by
        rw [hsplit]
        have h1 : 0 ≤ ∑ i ∈ T, |GrossLSICut.deriv i f x| := sum_nonneg fun _ _ => abs_nonneg _
        have h2 : 0 ≤ ∑ i ∈ F, |GrossLSICut.deriv i f x| := sum_nonneg fun _ _ => abs_nonneg _
        nlinarith
      -- On `T`, all `|D_i f x|` are equal, so `(∑_{i ∈ T} |D_i f x|)^2 = |T| * ∑_{i ∈ T} (D_i f x)^2`:
      have hT_eq : (∑ i ∈ T, |GrossLSICut.deriv i f x|) ^ 2 =
          (T.card : ℝ) * ∑ i ∈ T, (GrossLSICut.deriv i f x) ^ 2 := by
        rcases eq_empty_or_nonempty T with hTe | ⟨i₀, hi₀⟩
        · rw [hTe]; simp
        · have hall : ∀ i ∈ T, |GrossLSICut.deriv i f x| = |GrossLSICut.deriv i₀ f x| := fun i hi =>
            hD_same_dir x i i₀ ((mem_filter.mp hi).2.trans (mem_filter.mp hi₀).2.symm)
          have h1 : ∑ i ∈ T, |GrossLSICut.deriv i f x| = (T.card : ℝ) * |GrossLSICut.deriv i₀ f x| := by
            rw [sum_congr rfl hall, sum_const, nsmul_eq_mul]
          have h2 : ∑ i ∈ T, (GrossLSICut.deriv i f x) ^ 2 =
              (T.card : ℝ) * (GrossLSICut.deriv i₀ f x) ^ 2 := by
            rw [sum_congr rfl (fun i hi => by rw [← sq_abs, hall i hi, sq_abs]), sum_const, nsmul_eq_mul]
          rw [h1, h2, mul_pow, sq_abs]; ring
      have hF_eq : (∑ i ∈ F, |GrossLSICut.deriv i f x|) ^ 2 =
          (F.card : ℝ) * ∑ i ∈ F, (GrossLSICut.deriv i f x) ^ 2 := by
        rcases eq_empty_or_nonempty F with hFe | ⟨i₀, hi₀⟩
        · rw [hFe]; simp
        · have hall : ∀ i ∈ F, |GrossLSICut.deriv i f x| = |GrossLSICut.deriv i₀ f x| := fun i hi =>
            hD_same_dir x i i₀ ((mem_filter.mp hi).2.trans (mem_filter.mp hi₀).2.symm)
          have h1 : ∑ i ∈ F, |GrossLSICut.deriv i f x| = (F.card : ℝ) * |GrossLSICut.deriv i₀ f x| := by
            rw [sum_congr rfl hall, sum_const, nsmul_eq_mul]
          have h2 : ∑ i ∈ F, (GrossLSICut.deriv i f x) ^ 2 =
              (F.card : ℝ) * (GrossLSICut.deriv i₀ f x) ^ 2 := by
            rw [sum_congr rfl (fun i hi => by rw [← sq_abs, hall i hi, sq_abs]), sum_const, nsmul_eq_mul]
          rw [h1, h2, mul_pow, sq_abs]; ring
      have hLHS_eq : ∑ i : Fin n, (if x i = true then (wt x : ℝ) else ((n - wt x : ℕ) : ℝ)) *
            (GrossLSICut.deriv i f x) ^ 2 =
          (T.card : ℝ) * (∑ i ∈ T, (GrossLSICut.deriv i f x) ^ 2) +
          (F.card : ℝ) * (∑ i ∈ F, (GrossLSICut.deriv i f x) ^ 2) := by
        rw [← hTFu, sum_union hTF, mul_sum, mul_sum]
        congr 1
        · refine sum_congr rfl fun i hi => by rw [if_pos (mem_filter.mp hi).2]
        · refine sum_congr rfl fun i hi => ?_
          have hf_i : x i = false := (mem_filter.mp hi).2
          rw [if_neg (by simp [hf_i]), hFcard]
      rw [hLHS_eq, ← hT_eq, ← hF_eq]
      exact hsq_ge
    -- Take `expect`, flip coordinate `i` to pair `x` and `flipCoord x i` (weight sum = `n + 1`!):
    have hS12_ge : (((n : ℝ) + 1) / 2) * totalInfluence f ≤ S12 f := by
      have hexp := expect_mono hpt_S12
      rw [expect_sum] at hexp
      -- Pair each `i` term with its `flipCoord x i` image:
      have hpair : ∀ i : Fin n,
          expect (fun x => (if x i = true then (wt x : ℝ) else ((n - wt x : ℕ) : ℝ)) *
            (GrossLSICut.deriv i f x) ^ 2) =
          (((n : ℝ) + 1) / 2) * influence i f := by
        intro i
        have hfl := expect_flipCoord i (fun x =>
          (if x i = true then (wt x : ℝ) else ((n - wt x : ℕ) : ℝ)) * (GrossLSICut.deriv i f x) ^ 2)
        have hsum_wt : ∀ x : Cube n,
            (if x i = true then (wt x : ℝ) else ((n - wt x : ℕ) : ℝ)) +
            (if flipCoord x i i = true then (wt (flipCoord x i) : ℝ) else ((n - wt (flipCoord x i) : ℕ) : ℝ)) =
            (n : ℝ) + 1 := by
          intro x
          have hstep : wt (flipCoord x i) = if x i = true then wt x - 1 else wt x + 1 := by
            dsimp [wt]
            by_cases hi : x i = true
            · rw [if_pos hi]
              have hset : univ.filter (fun a : Fin n => flipCoord x i a = true) =
                  (univ.filter (fun a : Fin n => x a = true)).erase i := by
                ext a; by_cases hai : a = i
                · subst hai; simp [flipCoord, hi]
                · simp only [mem_filter, mem_univ, true_and, mem_erase, hai, ne_eq, not_false_eq_true,
                    flipCoord_apply_ne x hai]
              rw [hset, card_erase_of_mem (mem_filter.mpr ⟨mem_univ i, hi⟩)]
            · rw [if_neg hi]
              have hif : x i = false := Bool.eq_false_iff.mpr hi
              have hset : univ.filter (fun a : Fin n => flipCoord x i a = true) =
                  insert i (univ.filter (fun a : Fin n => x a = true)) := by
                ext a; by_cases hai : a = i
                · subst hai; simp [flipCoord, hif]
                · simp only [mem_filter, mem_univ, true_and, mem_insert, hai, false_or,
                    flipCoord_apply_ne x hai]
              rw [hset, card_insert_of_notMem (by simp [hi])]
          have hwt_le : wt x ≤ n := by
            dsimp [wt]
            calc (univ.filter (fun a : Fin n => x a = true)).card ≤ (univ : Finset (Fin n)).card :=
                card_le_card (filter_subset _ _)
              _ = n := by simp
          cases hxi : x i
          · -- `x i = false`, so `flipCoord x i i = true` and `wt (flipCoord x i) = wt x + 1`:
            rw [flipCoord_apply_same, hxi]
            simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            rw [hstep, hxi]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Nat.cast_sub hwt_le]; push_cast; ring
          · -- `x i = true`, so `flipCoord x i i = false` and `wt (flipCoord x i) = wt x - 1`:
            have hwt_pos : 1 ≤ wt x := by
              dsimp [wt]; exact Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hxi⟩⟩
            rw [flipCoord_apply_same, hxi]
            simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true]
            rw [hstep, hxi]; simp only [↓reduceIte]
            have hsub1 : n - (wt x - 1) = n - wt x + 1 := by omega
            rw [hsub1, Nat.cast_add, Nat.cast_sub hwt_le]; push_cast; ring
        have havg : 2 * expect (fun x =>
            (if x i = true then (wt x : ℝ) else ((n - wt x : ℕ) : ℝ)) * (GrossLSICut.deriv i f x) ^ 2) =
            ((n : ℝ) + 1) * influence i f := by
          have hadd : expect (fun x =>
              (if x i = true then (wt x : ℝ) else ((n - wt x : ℕ) : ℝ)) * (GrossLSICut.deriv i f x) ^ 2) +
              expect (fun x =>
              (if flipCoord x i i = true then (wt (flipCoord x i) : ℝ) else ((n - wt (flipCoord x i) : ℕ) : ℝ)) *
                (GrossLSICut.deriv i f (flipCoord x i)) ^ 2) =
              expect (fun x => ((n : ℝ) + 1) * (GrossLSICut.deriv i f x) ^ 2) := by
            rw [← expect_add]
            refine GrossLSICut.expect_congr fun x => ?_
            rw [deriv_flipCoord, neg_sq, ← add_mul, hsum_wt x]
          rw [hfl, expect_const_mul] at hadd
          unfold influence
          linarith
        linarith
      simp_rw [hpair, ← mul_sum] at hexp
      exact hexp
    have hI_nn : 0 ≤ totalInfluence f := by
      unfold totalInfluence
      exact sum_nonneg fun i _ => expect_nonneg fun _ => sq_nonneg _
    nlinarith
  exact ⟨hpart1, hpart2⟩

end Standalone.BohnenblustHilleAndExactReduction

/-! ## Part VIII: Axiom Audit — Strictly Standard Lean 4 Axioms Only -/

#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_W1_pointwise_2cube
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_W1_laplacian_le_S12
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_W1_laplacian_eq_S12_boolean
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_A_LW_hypergraph_shearer
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_BH1_real
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_BH1_boolean
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_F2_boolean
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_BH2_boolean
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_LW2_boolean
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_A_BH3_boolean
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_A_BH4_boolean
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_A_BHm_boolean
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_A_MASTER_level_one
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_A_MASTER_level
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_A_MASTER_global_BH_le_4_LW
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_A_MASTER_binomial_L2
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_A_MASTER_noise_smoothed_BH
#print axioms Standalone.BohnenblustHilleAndExactReduction.lemma_C2_pbiased_khintchine
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_C_REC_all_real
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_C_REC_endpoint_one
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_C_LW3_boolean
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_C_LW4_boolean
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_C_MASTER4_beats_2m
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_C_MASTER4_noise_smoothed
#print axioms Standalone.BohnenblustHilleAndExactReduction.thm_real_symmetric_BH_le_2_S12
