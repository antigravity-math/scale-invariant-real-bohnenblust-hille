import Standalone.BohnenblustHilleAndExactReduction

/-!
# General-Real scale-invariant real Bohnenblust--Hille Tensorization Equivalence (scale-invariant real Bohnenblust--Hille to Fourier entropy--influence)

This module extends the Boolean-only tensorization of `LevelEntropy` to **all real** functions
`f : Cube n → ℝ` with `‖f‖₂² = 1`, formalizing the scale-invariant tensorization reduction:

1. `Jreal f := 𝔼_x[|f(x)| ∑_i |D_i f(x)|]` satisfies `I(f) ≤ Jreal f` for ALL real `f`,
   with exact equality `Jreal f = I(f)` for all Boolean `f : Cube n → {-1, 1}`.
2. Exact tensor-product identities for arbitrary real `f, g`:
   - `l2Sq (f ⊗ g) = l2Sq f * l2Sq g`
   - `totalInfluence (f ⊗ g) = l2Sq g * I(f) + l2Sq f * I(g)`
   - `Jreal (f ⊗ g) = l2Sq g * Jreal f + l2Sq f * Jreal g`
   - `S12 (f ⊗ g) = l2Sq g * S12 f + l2Sq f * S12 g + 2 * Jreal f * Jreal g`
   - `fourierEntropy (f ⊗ g) = fourierEntropy f + fourierEntropy g` (when `l2Sq = 1`).
3. Iterated `r`-fold real tensor powers `real_tensor_copies` preserve `l2Sq = 1`, scale
   `I`, `H`, `Jreal` linearly by `r`, and scale `S12 - Jreal^2` linearly by `r`:
   `S12(f^{\otimes r}) = r^2 Jreal(f)^2 + r (S12(f) - Jreal(f)^2)`.
4. General-real `entropy_BH_unit`: `I(f)^2 * exp (H(f)/I(f) - 1) ≤ BH f` for all unit-`L²` real `f`.
5. `real_BH_comparison_implies_real_FEI` & `real_BH_implies_real_FEI`:
   `BH g ≤ C₀ * S12 g` (for all unit-`L²` real `g`) implies
   `H(f) ≤ I(f) * (1 + log C₀ + 2 * log (Jreal f / I(f)))` for all unit-`L²` real `f`,
   and `H(f) ≤ (1 + log C₀) * I(f)` for all Boolean `f`.
-/

open scoped BigOperators
open Finset Standalone.GrossLSICut Standalone.HomogeneousDerivativeBounds
  Standalone.NoiseSmoothedConj43AndNonBooleanR11
  Standalone.BohnenblustHilleAndExactReduction

noncomputable section
namespace Standalone.RealBHTensorization

/-- Squared `L²` norm `l2Sq f = 𝔼_x[f(x)^2]`. -/
def l2Sq {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  expect (fun x => (f x) ^ 2)

/-- Cross-norm functional `Jreal f = 𝔼_x[|f(x)| * ∑_i |D_i f(x)|]`. -/
def Jreal {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  expect (fun x => |f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x|)

/-- Disjoint tensor product `(f ⊗ g)(x, y) = f(x) * g(y)` on `Cube (n + m)`. -/
def tensorProd {n m : ℕ} (f : Cube n → ℝ) (g : Cube m → ℝ) : Cube (n + m) → ℝ :=
  fun z => f (fun i => z (Fin.castAdd m i)) * g (fun j => z (Fin.natAdd n j))

lemma l2Sq_nonneg {n : ℕ} (f : Cube n → ℝ) : 0 ≤ l2Sq f :=
  expect_nonneg fun _ => sq_nonneg _

lemma Jreal_nonneg {n : ℕ} (f : Cube n → ℝ) : 0 ≤ Jreal f :=
  expect_nonneg fun _ => mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

/-- For every Boolean `f : Cube n → {-1, 1}`, `Jreal f = totalInfluence f`. -/
lemma Jreal_eq_totalInfluence_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    Jreal f = totalInfluence f := by
  unfold Jreal totalInfluence influence
  have hterm : ∀ x : Cube n,
      |f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x| =
        ∑ i : Fin n, (GrossLSICut.deriv i f x) ^ 2 := by
    intro x
    have hfx : |f x| = 1 := by
      rcases hf x with h | h <;> rw [h] <;> norm_num
    rw [hfx, one_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold GrossLSICut.deriv
    rcases hf x with ha | ha <;> rcases hf (flipCoord x i) with hb | hb <;>
      rw [ha, hb] <;> norm_num
  rw [GrossLSICut.expect_congr hterm, expect_sum]

/-- For EVERY real `f : Cube n → ℝ`, `totalInfluence f ≤ Jreal f`. -/
theorem totalInfluence_le_Jreal {n : ℕ} (f : Cube n → ℝ) :
    totalInfluence f ≤ Jreal f := by
  unfold totalInfluence influence Jreal
  have hJ : expect (fun x => |f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x|) =
      ∑ i : Fin n, expect (fun x => |f x| * |GrossLSICut.deriv i f x|) := by
    rw [← expect_sum]
    exact GrossLSICut.expect_congr fun x => mul_sum _ _ _
  rw [hJ]
  refine sum_le_sum fun i _ => ?_
  have hflip : expect (fun x => |f x| * |GrossLSICut.deriv i f x|) =
      expect (fun x => |f (flipCoord x i)| * |GrossLSICut.deriv i f x|) := by
    rw [← GrossLSICut.expect_flipCoord i (fun x => |f x| * |GrossLSICut.deriv i f x|)]
    exact GrossLSICut.expect_congr fun x => by rw [deriv_flipCoord, abs_neg]
  have havg : expect (fun x => |f x| * |GrossLSICut.deriv i f x|) =
      expect (fun x => ((|f x| + |f (flipCoord x i)|) / 2) * |GrossLSICut.deriv i f x|) := by
    have h2 : expect (fun x => ((|f x| + |f (flipCoord x i)|) / 2) * |GrossLSICut.deriv i f x|) =
        (expect (fun x => |f x| * |GrossLSICut.deriv i f x|) +
         expect (fun x => |f (flipCoord x i)| * |GrossLSICut.deriv i f x|)) / 2 := by
      have hrw : ∀ x : Cube n,
          ((|f x| + |f (flipCoord x i)|) / 2) * |GrossLSICut.deriv i f x| =
            (|f x| * |GrossLSICut.deriv i f x| +
             |f (flipCoord x i)| * |GrossLSICut.deriv i f x|) / 2 := fun _ => by ring
      rw [GrossLSICut.expect_congr hrw, expect_div_const, expect_add]
    rw [h2, ← hflip]; ring
  rw [havg]
  refine expect_mono fun x => ?_
  have hpt : |GrossLSICut.deriv i f x| ≤ (|f x| + |f (flipCoord x i)|) / 2 := by
    unfold GrossLSICut.deriv
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
  calc (GrossLSICut.deriv i f x) ^ 2
      = |GrossLSICut.deriv i f x| * |GrossLSICut.deriv i f x| := by rw [← sq_abs, sq]
    _ ≤ ((|f x| + |f (flipCoord x i)|) / 2) * |GrossLSICut.deriv i f x| :=
        mul_le_mul_of_nonneg_right hpt (abs_nonneg _)

lemma tensorProd_append {n m : ℕ} (f : Cube n → ℝ) (g : Cube m → ℝ) (x : Cube n) (y : Cube m) :
    tensorProd f g (Fin.append x y) = f x * g y := by
  unfold tensorProd
  simp only [Fin.append_left, Fin.append_right]

lemma l2Sq_tensorProd {n m : ℕ} (f : Cube n → ℝ) (g : Cube m → ℝ) :
    l2Sq (tensorProd f g) = l2Sq f * l2Sq g := by
  unfold l2Sq
  rw [expect_block]
  simp_rw [tensorProd_append, mul_pow, expect_const_mul, ← expect_mul_const]

lemma fourierCoeff_tensorProd {n m : ℕ} (f : Cube n → ℝ) (g : Cube m → ℝ)
    (S : Finset (Fin n)) (T : Finset (Fin m)) :
    GrossLSICut.fourierCoeff (tensorProd f g) (joinSet S T) =
      GrossLSICut.fourierCoeff f S * GrossLSICut.fourierCoeff g T := by
  rw [fourierCoeff_joinSet]
  simp_rw [tensorProd_append, fourierCoeff_const_mul]
  rw [mul_comm (GrossLSICut.fourierCoeff f S)]
  simp_rw [mul_comm _ (GrossLSICut.fourierCoeff g T)]
  rw [fourierCoeff_const_mul]

private lemma split_sum {n m : ℕ} (F : Finset (Fin (n + m)) → ℝ) :
    ∑ U, F U = ∑ S : Finset (Fin n), ∑ T : Finset (Fin m), F (joinSet S T) := by
  rw [← Fintype.sum_equiv (splitBlockFinsetEquiv n m)
    (fun p => F (joinSet p.1 p.2)) F (fun _ => rfl), Fintype.sum_prod_type]

private lemma joinSet_card {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) :
    ((joinSet S T).card : ℝ) = (S.card : ℝ) + (T.card : ℝ) := by
  rw [joinSet, card_union_of_disjoint (disjoint_joinSet S T), card_map, card_map, Nat.cast_add]

theorem totalInfluence_tensorProd {n m : ℕ} (f : Cube n → ℝ) (g : Cube m → ℝ) :
    totalInfluence (tensorProd f g) = l2Sq g * totalInfluence f + l2Sq f * totalInfluence g := by
  rw [totalInfluence_eq_sum_card_mul_sq, split_sum,
    totalInfluence_eq_sum_card_mul_sq f, totalInfluence_eq_sum_card_mul_sq g]
  have hparse_f : ∑ S : Finset (Fin n), (GrossLSICut.fourierCoeff f S) ^ 2 = l2Sq f :=
    parseval f
  have hparse_g : ∑ T : Finset (Fin m), (GrossLSICut.fourierCoeff g T) ^ 2 = l2Sq g :=
    parseval g
  have he (a b p q : ℝ) : (a + b) * (p * q) = (a * p) * q + p * (b * q) := by ring
  simp_rw [fourierCoeff_tensorProd, mul_pow, joinSet_card, he, sum_add_distrib, ← mul_sum]
  rw [← sum_mul, ← sum_mul, hparse_g, hparse_f]
  ring

theorem fourierEntropy_tensorProd {n m : ℕ} {f : Cube n → ℝ} {g : Cube m → ℝ}
    (hf : l2Sq f = 1) (hg : l2Sq g = 1) :
    fourierEntropy (tensorProd f g) = fourierEntropy f + fourierEntropy g := by
  unfold fourierEntropy
  rw [split_sum]
  have hparse_f : ∑ S : Finset (Fin n), (GrossLSICut.fourierCoeff f S) ^ 2 = 1 :=
    (parseval f).trans hf
  have hparse_g : ∑ T : Finset (Fin m), (GrossLSICut.fourierCoeff g T) ^ 2 = 1 :=
    (parseval g).trans hg
  simp_rw [fourierCoeff_tensorProd, mul_pow, eta_mul (sq_nonneg _) (sq_nonneg _),
    sum_add_distrib, ← mul_sum, ← sum_mul, hparse_f, hparse_g]
  ring

private lemma deriv_tensorProd_castAdd {n m : ℕ} (f : Cube n → ℝ) (g : Cube m → ℝ)
    (i : Fin n) (x : Cube n) (y : Cube m) :
    GrossLSICut.deriv (Fin.castAdd m i) (tensorProd f g) (Fin.append x y) =
      GrossLSICut.deriv i f x * g y := by
  unfold GrossLSICut.deriv tensorProd
  have h1 : (fun i' : Fin n => flipCoord (Fin.append x y) (Fin.castAdd m i) (Fin.castAdd m i')) =
      flipCoord x i := by
    ext i'
    unfold flipCoord
    by_cases hi : i' = i
    · subst hi; simp [Fin.append_left]
    · have hne : Fin.castAdd m i' ≠ Fin.castAdd m i := fun h => hi (Fin.castAdd_injective n m h)
      simp [hne, hi, Fin.append_left]
  have h2 : (fun j : Fin m => flipCoord (Fin.append x y) (Fin.castAdd m i) (Fin.natAdd n j)) = y := by
    ext j
    unfold flipCoord
    have hne : Fin.natAdd n j ≠ Fin.castAdd m i := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv; omega
    simp [hne, Fin.append_right]
  simp only [Fin.append_left, Fin.append_right, h1, h2]
  ring

private lemma deriv_tensorProd_natAdd {n m : ℕ} (f : Cube n → ℝ) (g : Cube m → ℝ)
    (j : Fin m) (x : Cube n) (y : Cube m) :
    GrossLSICut.deriv (Fin.natAdd n j) (tensorProd f g) (Fin.append x y) =
      f x * GrossLSICut.deriv j g y := by
  unfold GrossLSICut.deriv tensorProd
  have h1 : (fun i : Fin n => flipCoord (Fin.append x y) (Fin.natAdd n j) (Fin.castAdd m i)) = x := by
    ext i
    unfold flipCoord
    have hne : Fin.castAdd m i ≠ Fin.natAdd n j := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv; omega
    simp [hne, Fin.append_left]
  have h2 : (fun j' : Fin m => flipCoord (Fin.append x y) (Fin.natAdd n j) (Fin.natAdd n j')) =
      flipCoord y j := by
    ext j'
    unfold flipCoord
    by_cases hj : j' = j
    · subst hj; simp [Fin.append_right]
    · have hne : Fin.natAdd n j' ≠ Fin.natAdd n j := fun h => hj (Fin.natAdd_injective m n h)
      simp [hne, hj, Fin.append_right]
  simp only [Fin.append_left, Fin.append_right, h1, h2]
  ring

private lemma gradL1_tensorProd_append {n m : ℕ} (f : Cube n → ℝ) (g : Cube m → ℝ)
    (x : Cube n) (y : Cube m) :
    (∑ k : Fin (n + m), |GrossLSICut.deriv k (tensorProd f g) (Fin.append x y)|) =
      |g y| * (∑ i : Fin n, |GrossLSICut.deriv i f x|) +
      |f x| * (∑ j : Fin m, |GrossLSICut.deriv j g y|) := by
  rw [Fin.sum_univ_add]
  congr 1
  · simp_rw [deriv_tensorProd_castAdd, abs_mul, mul_comm _ |g y|, ← mul_sum]
  · simp_rw [deriv_tensorProd_natAdd, abs_mul, ← mul_sum]

theorem Jreal_tensorProd {n m : ℕ} (f : Cube n → ℝ) (g : Cube m → ℝ) :
    Jreal (tensorProd f g) = l2Sq g * Jreal f + l2Sq f * Jreal g := by
  unfold Jreal l2Sq
  rw [expect_block]
  have hpt : ∀ x : Cube n, ∀ y : Cube m,
      |tensorProd f g (Fin.append x y)| *
        (∑ k : Fin (n + m), |GrossLSICut.deriv k (tensorProd f g) (Fin.append x y)|) =
      (g y) ^ 2 * (|f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x|) +
      (f x) ^ 2 * (|g y| * ∑ j : Fin m, |GrossLSICut.deriv j g y|) := by
    intro x y
    rw [tensorProd_append, gradL1_tensorProd_append, abs_mul]
    have hgx : |g y| * |g y| = (g y) ^ 2 := by rw [← sq, sq_abs]
    have hfx : |f x| * |f x| = (f x) ^ 2 := by rw [← sq, sq_abs]
    linear_combination (|f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x|) * hgx +
      (|g y| * ∑ j : Fin m, |GrossLSICut.deriv j g y|) * hfx
  have hsum : expect (fun x : Cube n => expect (fun y : Cube m =>
      |tensorProd f g (Fin.append x y)| *
        (∑ k : Fin (n + m), |GrossLSICut.deriv k (tensorProd f g) (Fin.append x y)|))) =
      expect (fun x : Cube n => expect (fun y : Cube m =>
        (g y) ^ 2 * (|f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x|) +
        (f x) ^ 2 * (|g y| * ∑ j : Fin m, |GrossLSICut.deriv j g y|))) :=
    GrossLSICut.expect_congr fun x => GrossLSICut.expect_congr fun y => hpt x y
  rw [hsum]
  have hinner : ∀ x : Cube n,
      expect (fun y : Cube m =>
        (g y) ^ 2 * (|f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x|) +
        (f x) ^ 2 * (|g y| * ∑ j : Fin m, |GrossLSICut.deriv j g y|)) =
      expect (fun y : Cube m => (g y) ^ 2) * (|f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x|) +
      (f x) ^ 2 * expect (fun y : Cube m => |g y| * ∑ j : Fin m, |GrossLSICut.deriv j g y|) := by
    intro x
    rw [expect_add, expect_mul_const, expect_const_mul]
  rw [GrossLSICut.expect_congr hinner, expect_add, expect_mul_const, expect_const_mul]

theorem S12_tensorProd {n m : ℕ} (f : Cube n → ℝ) (g : Cube m → ℝ) :
    S12 (tensorProd f g) = l2Sq g * S12 f + l2Sq f * S12 g + 2 * Jreal f * Jreal g := by
  unfold S12 l2Sq Jreal
  rw [expect_block]
  have hpt : ∀ x : Cube n, ∀ y : Cube m,
      (∑ k : Fin (n + m), |GrossLSICut.deriv k (tensorProd f g) (Fin.append x y)|) ^ 2 =
      (g y) ^ 2 * (∑ i : Fin n, |GrossLSICut.deriv i f x|) ^ 2 +
      (f x) ^ 2 * (∑ j : Fin m, |GrossLSICut.deriv j g y|) ^ 2 +
      2 * (|f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x|) *
          (|g y| * ∑ j : Fin m, |GrossLSICut.deriv j g y|) := by
    intro x y
    rw [gradL1_tensorProd_append, add_sq, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hsum : expect (fun x : Cube n => expect (fun y : Cube m =>
      (∑ k : Fin (n + m), |GrossLSICut.deriv k (tensorProd f g) (Fin.append x y)|) ^ 2)) =
      expect (fun x : Cube n => expect (fun y : Cube m =>
        (g y) ^ 2 * (∑ i : Fin n, |GrossLSICut.deriv i f x|) ^ 2 +
        (f x) ^ 2 * (∑ j : Fin m, |GrossLSICut.deriv j g y|) ^ 2 +
        2 * (|f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x|) *
            (|g y| * ∑ j : Fin m, |GrossLSICut.deriv j g y|))) :=
    GrossLSICut.expect_congr fun x => GrossLSICut.expect_congr fun y => hpt x y
  rw [hsum]
  have hinner : ∀ x : Cube n,
      expect (fun y : Cube m =>
        (g y) ^ 2 * (∑ i : Fin n, |GrossLSICut.deriv i f x|) ^ 2 +
        (f x) ^ 2 * (∑ j : Fin m, |GrossLSICut.deriv j g y|) ^ 2 +
        2 * (|f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x|) *
            (|g y| * ∑ j : Fin m, |GrossLSICut.deriv j g y|)) =
      expect (fun y : Cube m => (g y) ^ 2) * (∑ i : Fin n, |GrossLSICut.deriv i f x|) ^ 2 +
      (f x) ^ 2 * expect (fun y : Cube m => (∑ j : Fin m, |GrossLSICut.deriv j g y|) ^ 2) +
      (2 * (|f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x|)) *
        expect (fun y : Cube m => |g y| * ∑ j : Fin m, |GrossLSICut.deriv j g y|) := by
    intro x
    rw [expect_add, expect_add, expect_mul_const, expect_const_mul, expect_const_mul]
  rw [GrossLSICut.expect_congr hinner, expect_add, expect_add,
    expect_const_mul, expect_mul_const,
    GrossLSICut.expect_congr (fun x => show (2 * (|f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x|)) * _ =
      (2 * expect (fun y : Cube m => |g y| * ∑ j : Fin m, |GrossLSICut.deriv j g y|)) *
        (|f x| * ∑ i : Fin n, |GrossLSICut.deriv i f x|) by ring),
    expect_const_mul]
  ring

/-- Iterated `r`-fold tensor power of any unit-`L²` real function `f : Cube n → ℝ`.
    Preserves `l2Sq = 1`, scales `I`, `H`, `Jreal` linearly in `r`, and scales
    `S12 - Jreal^2` linearly in `r`. -/
theorem real_tensor_copies {n : ℕ} {f : Cube n → ℝ} (hf : l2Sq f = 1) (r : ℕ) :
    ∃ g : Cube (n * r) → ℝ,
      l2Sq g = 1 ∧
      totalInfluence g = (r : ℝ) * totalInfluence f ∧
      fourierEntropy g = (r : ℝ) * fourierEntropy f ∧
      Jreal g = (r : ℝ) * Jreal f ∧
      S12 g = (r : ℝ) ^ 2 * (Jreal f) ^ 2 + (r : ℝ) * (S12 f - (Jreal f) ^ 2) := by
  induction r with
  | zero =>
    rw [Nat.mul_zero]
    let g : Cube 0 → ℝ := fun _ => 1
    have hl2 : l2Sq g = 1 := by
      unfold l2Sq GrossLSICut.expect
      simp [g]
    have hi : totalInfluence g = 0 :=
      (totalInfluence_eq_zero_iff_const _).mpr (fun _ _ => rfl)
    have hh : fourierEntropy g = 0 := fourierEntropy_const (Or.inl rfl)
    have hj : Jreal g = 0 := by
      unfold Jreal
      simp [GrossLSICut.expect]
    have hs : S12 g = 0 := by
      unfold S12
      simp [GrossLSICut.expect]
    exact ⟨g, hl2, by simpa, by simpa, by simpa, by simpa⟩
  | succ r ih =>
    obtain ⟨g, hgl2, hgi, hgh, hgj, hgs⟩ := ih
    rw [Nat.mul_succ]
    refine ⟨tensorProd g f, ?_, ?_, ?_, ?_, ?_⟩
    · rw [l2Sq_tensorProd, hgl2, hf, mul_one]
    · rw [totalInfluence_tensorProd, hgl2, hf, hgi, Nat.cast_succ]; ring
    · rw [fourierEntropy_tensorProd hgl2 hf, hgh, Nat.cast_succ]; ring
    · rw [Jreal_tensorProd, hgl2, hf, hgj, Nat.cast_succ]; ring
    · rw [S12_tensorProd, hgl2, hf, hgj, hgs, Nat.cast_succ]; ring

/-! ## General-Real `entropy_BH` and scale-invariant real Bohnenblust--Hille to Fourier entropy--influence -/

private lemma entropy_point_local {p w b : ℝ} (hp : 0 ≤ p) (hw : 0 < w) (hb : 0 < b)
    {r : ℝ} (hr : 0 < r) :
    eta p ≤ -(r + 1) * p * Real.log w + (r + 1) * p * Real.log b +
      (r + 1) * (p ^ (r / (r + 1)) * (w / b) - p) := by
  rcases hp.eq_or_lt with he | hp
  · rw [← he, eta_zero, Real.zero_rpow (by positivity : r / (r + 1) ≠ 0)]
    simp
  have ht := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hp (r / (r + 1)))
      (mul_pos (div_pos hb hw) hp))) hp.le
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hp,
      Real.log_mul (by positivity) hp.ne', Real.log_div hb.ne' hw.ne',
      mul_sub p _ 1, show p * (p ^ (r / (r + 1)) / (b / w * p)) =
        p ^ (r / (r + 1)) * (w / b) by field_simp] at ht
  have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ r + 1 by positivity)
  have hc : (r + 1) * (p * (r / (r + 1) * Real.log p - (Real.log b - Real.log w + Real.log p))) =
      eta p - (r + 1) * p * Real.log b + (r + 1) * p * Real.log w := by
    unfold eta; field_simp; ring
  rw [hc] at hu
  linarith

private lemma renyi_local {ι : Type*} (s : Finset ι) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    {r : ℝ} (hr : 0 < r) :
    let w := ∑ i ∈ s, p i
    let b := ∑ i ∈ s, p i ^ (r / (r + 1))
    ∑ i ∈ s, eta (p i) ≤ eta w + r * w * Real.log (b ^ ((r + 1) / r) / w) := by
  intro w b
  have hw : 0 ≤ w := sum_nonneg fun i _ => hp i
  rcases hw.eq_or_lt with he | hw
  · have h0 : ∀ i ∈ s, p i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp he.symm
    rw [sum_eq_zero (fun i hi => by rw [h0 i hi, eta_zero]), ← he, eta_zero]
    simp
  have hb : 0 < b := by
    obtain ⟨i, hi, hp'⟩ := (sum_pos_iff_of_nonneg (fun i _ => hp i)).mp hw
    exact sum_pos' (fun j _ => Real.rpow_nonneg (hp j) _)
      ⟨i, hi, Real.rpow_pos_of_pos hp' _⟩
  have h := sum_le_sum (s := s) (fun i _ => entropy_point_local (hp i) hw hb hr)
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum] at h
  change _ ≤ -(r + 1) * w * _ + (r + 1) * w * _ + (r + 1) * (b * (w / b) - w) at h
  rw [Real.log_div (by positivity) hw.ne', Real.log_rpow hb]
  rw [show b * (w / b) = w by field_simp, sub_self, mul_zero, add_zero] at h
  refine h.trans (le_of_eq ?_)
  unfold eta; field_simp; ring

private lemma eta_upper_local {p b : ℝ} (hp : 0 ≤ p) (hb : 0 < b) :
    eta p ≤ p * (Real.log b - 1) + 1 / b := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, eta_zero, zero_mul, zero_add]; positivity
  have ha := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hb) h)) h.le
  rw [Real.log_div (by positivity) h.ne', Real.log_div one_ne_zero hb.ne', Real.log_one,
    mul_sub p _ 1, show p * (1 / b / p) = 1 / b by field_simp] at ha
  unfold eta; linarith

private lemma sum_layers_local {n : ℕ} (g : Finset (Fin n) → ℝ) :
    ∑ m ∈ range (n + 1), ∑ S ∈ (univ : Finset (Fin n)).powersetCard m, g S = ∑ S, g S := by
  have he (m) : (univ : Finset (Fin n)).powersetCard m = univ.filter (fun S : Finset (Fin n) => S.card = m) := by
    ext S; simp [mem_powersetCard]
  simp only [he, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have h := card_le_univ S
  rw [Fintype.card_fin] at h
  simp [Nat.lt_succ_of_le h]

private lemma level_code_local {p I : ℝ} (hp : 0 ≤ p) (hI : 0 < I) (m : ℕ) :
    eta p ≤ p * (I - 1) + p * Real.log (m.factorial : ℝ) -
      Real.log I * (m * p) + (I ^ m / (m.factorial : ℝ)) / Real.exp I := by
  have hp' : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h := eta_upper_local hp (div_pos (Real.exp_pos I) (div_pos (pow_pos hI m) hp'))
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_div (by positivity) hp'.ne', Real.log_pow, one_div_div] at h
  exact h.trans_eq (by ring)

private lemma log_slope_local {r u w c : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hc : 0 < c) (hw' : 0 < w → 0 < u) (m : ℕ) (hm : (m : ℝ) = r) :
    r * w * Real.log (u / w) ≤
      (Real.log c - 1) * (r * w) - w * Real.log (m.factorial : ℝ) +
        r * (m.factorial : ℝ) ^ (1 / (m : ℝ)) * u / c := by
  have hfac_pos : 0 < (m.factorial : ℝ) ^ (1 / (m : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) _
  rcases hw.eq_or_lt with he | hw
  · rw [← he]; simp; positivity
  have hu' := hw' hw
  have hfac : Real.log ((m.factorial : ℝ) ^ (1 / (m : ℝ))) = (1 / r) * Real.log (m.factorial : ℝ) := by
    rw [Real.log_rpow (Nat.cast_pos.mpr (Nat.factorial_pos m)), hm]
  have ht := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos hu' hfac_pos) (mul_pos hc hw))) (mul_pos hr hw).le
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hu'.ne' hfac_pos.ne',
      Real.log_mul hc.ne' hw.ne', hfac, mul_sub (r * w) _ 1,
      show r * w * (u * (m.factorial : ℝ) ^ (1 / (m : ℝ)) / (c * w)) =
        r * (m.factorial : ℝ) ^ (1 / (m : ℝ)) * u / c by field_simp] at ht
  rw [Real.log_div hu'.ne' hw.ne']
  have hdiv : r * w * (1 / r * Real.log (m.factorial : ℝ)) = w * Real.log (m.factorial : ℝ) := by field_simp
  linarith

/-- General-real single-copy entropy bound for ANY unit-`L²` real function `f : Cube n → ℝ`. -/
theorem entropy_BH_unit {n : ℕ} {f : Cube n → ℝ} (hf : l2Sq f = 1)
    {c : ℝ} (hc : 0 < c) (hI : 0 < totalInfluence f) :
    fourierEntropy f ≤ Real.log c * totalInfluence f + BH f / (c * totalInfluence f) := by
  have hci : 0 < c * totalInfluence f := mul_pos hc hI
  let lvlMass (m : ℕ) := ∑ S ∈ (univ : Finset (Fin n)).powersetCard m, (GrossLSICut.fourierCoeff f S) ^ 2
  let lvlEnt (m : ℕ) := ∑ S ∈ (univ : Finset (Fin n)).powersetCard m, eta ((GrossLSICut.fourierCoeff f S) ^ 2)
  have hmass_nn (m : ℕ) : 0 ≤ lvlMass m := sum_nonneg fun _ _ => sq_nonneg _
  have hlevels_add : ∑ m ∈ range (n + 1), lvlMass m = 1 :=
    (sum_layers_local _).trans ((parseval f).trans hf)
  have hlevels_weighted : ∑ m ∈ range (n + 1), (m : ℝ) * lvlMass m = totalInfluence f := by
    rw [totalInfluence_eq_sum_card_mul_sq, ← sum_layers_local]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [(mem_powersetCard.mp hS).2]
  have hlevels_BH : ∑ m ∈ range (n + 1), BH_m m f = BH f := by
    rw [BH, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub (fun m => BH_m m f) (by omega)]
    simp [BH_m]
  have hlevel : ∀ m ∈ range (n + 1),
      lvlEnt m ≤ eta (lvlMass m) + ((Real.log (c * totalInfluence f) - 1) * ((m : ℝ) * lvlMass m) -
        lvlMass m * Real.log (m.factorial : ℝ) + BH_m m f / (c * totalInfluence f)) := by
    intro m _
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [lvlEnt, powersetCard_zero, sum_singleton, lvlMass,
        Nat.cast_zero, zero_mul, Nat.factorial_zero, Nat.cast_one, Real.log_one, mul_zero,
        sub_zero, BH_m, zero_div, zero_add, add_zero, le_refl]
    have hr : 0 < (m : ℝ) := by exact_mod_cast hm
    let p (S : Finset (Fin n)) := (GrossLSICut.fourierCoeff f S) ^ 2
    have hp : ∀ S, 0 ≤ p S := fun _ => sq_nonneg _
    let u := (∑ S ∈ (univ : Finset (Fin n)).powersetCard m, p S ^ ((m : ℝ) / ((m : ℝ) + 1))) ^
      (((m : ℝ) + 1) / (m : ℝ))
    have hu : 0 ≤ u := Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (hp _) _) _
    have hw' : 0 < lvlMass m → 0 < u := by
      intro hpos
      obtain ⟨S, hS, hs⟩ := (sum_pos_iff_of_nonneg (fun T _ => hp T)).mp hpos
      exact Real.rpow_pos_of_pos
        (sum_pos' (fun T _ => Real.rpow_nonneg (hp T) _) ⟨S, hS, Real.rpow_pos_of_pos hs _⟩) _
    have hren := renyi_local ((univ : Finset (Fin n)).powersetCard m) p hp hr
    have hBH_eq : BH_m m f = (m : ℝ) * (m.factorial : ℝ) ^ (1 / (m : ℝ)) * u := by
      unfold BH_m u
      congr 2
      refine sum_congr rfl fun S _ => ?_
      dsimp only [p]
      rw [← sq_abs (GrossLSICut.fourierCoeff f S), ← Real.rpow_natCast |GrossLSICut.fourierCoeff f S| 2,
        ← Real.rpow_mul (abs_nonneg _)]
      push_cast; rw [mul_div_assoc]
    rw [hBH_eq]
    exact hren.trans (add_le_add_right (log_slope_local hr hu (hmass_nn m) hci hw' m rfl) _)
  have hsum_lvl : fourierEntropy f ≤ (∑ m ∈ range (n + 1), eta (lvlMass m)) +
      ((Real.log (c * totalInfluence f) - 1) * totalInfluence f -
       (∑ m ∈ range (n + 1), lvlMass m * Real.log (m.factorial : ℝ)) +
        BH f / (c * totalInfluence f)) := by
    have h := sum_le_sum hlevel
    have hfent : ∑ m ∈ range (n + 1), lvlEnt m = fourierEntropy f := sum_layers_local _
    simp only [hfent, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum,
      hlevels_BH, hlevels_weighted] at h
    exact h
  have hpoiss : ∑ m ∈ range (n + 1), eta (lvlMass m) ≤ totalInfluence f +
      (∑ m ∈ range (n + 1), lvlMass m * Real.log (m.factorial : ℝ)) -
      Real.log (totalInfluence f) * totalInfluence f := by
    have h := sum_le_sum (s := range (n + 1)) fun m _ => level_code_local (hmass_nn m) hI m
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← sum_div,
      hlevels_add, hlevels_weighted, one_mul] at h
    have hsum := (div_le_one (Real.exp_pos (totalInfluence f))).mpr
      (Real.sum_le_exp_of_nonneg hI.le (n + 1))
    linarith only [h, hsum]
  rw [Real.log_mul hc.ne' hI.ne'] at hsum_lvl
  linarith only [hsum_lvl, hpoiss]

/-- General-real exponential lower bound `I(f)^2 exp(H(f)/I(f) - 1) ≤ BH f`
    for EVERY unit-`L²` real function `f : Cube n → ℝ`. -/
theorem BH_lower_unit {n : ℕ} {f : Cube n → ℝ} (hf : l2Sq f = 1) (hI : 0 < totalInfluence f) :
    Real.exp (fourierEntropy f / totalInfluence f - 1) * totalInfluence f ^ 2 ≤ BH f := by
  have h := entropy_BH_unit hf (Real.exp_pos (fourierEntropy f / totalInfluence f - 1)) hI
  rw [Real.log_exp, sub_mul, div_mul_cancel₀ _ hI.ne', one_mul] at h
  have ht := (le_div_iff₀ (mul_pos
    (Real.exp_pos (fourierEntropy f / totalInfluence f - 1)) hI)).mp
    (show totalInfluence f ≤ BH f / _ by linarith only [h])
  exact le_trans (le_of_eq (by ring)) ht

private lemma remove_error_local {a b : ℝ}
    (h : ∀ r : ℕ, 0 < r → (r : ℝ) * a ≤ b) : a ≤ 0 := by
  by_contra! ha
  obtain ⟨l, hl⟩ := exists_nat_gt (max 0 (b / a))
  have h1 := (max_lt_iff.mp hl).1
  have h2 := (div_lt_iff₀ ha).mp (max_lt_iff.mp hl).2
  exact h2.not_ge (h l (Nat.cast_pos.mp h1))

/-- **Scale-Invariant Real Bohnenblust--Hille Tensorization Reduction:**
    Any dimension-free real bound `BH g ≤ K * Jreal(g)^2 + L * (S12 g - Jreal(g)^2)`
    for unit-`L²` real functions implies real Fourier entropy--influence:
    `H(f) ≤ I(f) * (1 + log K + 2 * log (Jreal f / I(f)))`
    for EVERY unit-`L²` real `f` with `I(f) > 0`. -/
theorem real_BH_comparison_implies_real_FEI {K L : ℝ} (hK : 0 < K)
    (hB : ∀ {d : ℕ} (g : Cube d → ℝ), l2Sq g = 1 →
      BH g ≤ K * (Jreal g) ^ 2 + L * (S12 g - (Jreal g) ^ 2))
    {n : ℕ} {f : Cube n → ℝ} (hf : l2Sq f = 1) (hI : 0 < totalInfluence f) :
    fourierEntropy f ≤ totalInfluence f *
      (1 + Real.log K + 2 * Real.log (Jreal f / totalInfluence f)) := by
  set I := totalInfluence f
  set J := Jreal f
  have hIJ : I ≤ J := totalInfluence_le_Jreal f
  have hJ : 0 < J := lt_of_lt_of_le hI hIJ
  set v := S12 f - J ^ 2
  set K' : ℝ := K * (J / I) ^ 2
  have hK' : 0 < K' := mul_pos hK (sq_pos_of_pos (div_pos hJ hI))
  have hlogK' : Real.log K' = Real.log K + 2 * Real.log (J / I) := by
    dsimp [K']
    rw [Real.log_mul hK.ne' (sq_pos_of_pos (div_pos hJ hI)).ne', Real.log_pow]
    push_cast; ring
  have hsub : fourierEntropy f - (1 + Real.log K') * I ≤ 0 := by
    apply remove_error_local (b := L * v / (K' * I))
    intro r hr
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    obtain ⟨g, hgl2, hgi, hgh, hgj, hgs⟩ := real_tensor_copies hf r
    have hgi_pos : 0 < totalInfluence g := hgi.symm ▸ mul_pos hr' hI
    have h1 := entropy_BH_unit hgl2 hK' hgi_pos
    have h2 := hB g hgl2
    rw [hgs, hgj] at h2
    rw [hgh, hgi] at h1
    have hK'I : K' * ((r : ℝ) * I) ^ 2 = K * ((r : ℝ) * J) ^ 2 := by
      dsimp [K']; field_simp
    have h3 : BH g / (K' * ((r : ℝ) * I)) ≤ (r : ℝ) * I + L * v / (K' * I) := by
      calc BH g / (K' * ((r : ℝ) * I))
          ≤ (K * ((r : ℝ) * J) ^ 2 + L * ((r : ℝ) * v)) / (K' * ((r : ℝ) * I)) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact h2.trans_eq (by ring)
        _ = (K' * ((r : ℝ) * I) ^ 2 + L * ((r : ℝ) * v)) / (K' * ((r : ℝ) * I)) := by
            rw [hK'I]
        _ = (r : ℝ) * I + L * v / (K' * I) := by field_simp
    linarith only [h1, h3]
  rw [hlogK'] at hsub
  linarith

/-- Specialization of `real_BH_comparison_implies_real_FEI` to scale-invariant real Bohnenblust--Hille (`BH g ≤ C₀ * S12 g`). -/
theorem real_BH_implies_real_FEI {C₀ : ℝ} (hC : 0 < C₀)
    (hB : ∀ {d : ℕ} (g : Cube d → ℝ), l2Sq g = 1 → BH g ≤ C₀ * S12 g)
    {n : ℕ} {f : Cube n → ℝ} (hf : l2Sq f = 1) (hI : 0 < totalInfluence f) :
    fourierEntropy f ≤ totalInfluence f *
      (1 + Real.log C₀ + 2 * Real.log (Jreal f / totalInfluence f)) :=
  real_BH_comparison_implies_real_FEI (K := C₀) (L := C₀) hC
    (fun g hg => (hB g hg).trans_eq (by ring)) hf hI

/-- Specialization to Boolean `f : Cube n → {-1, 1}` recovers `H(f) ≤ (1 + log C₀) I(f)`
    because `Jreal f = totalInfluence f` on `{-1, 1}`. -/
theorem real_BH_implies_boolean_FEI {C₀ : ℝ} (hC : 0 < C₀)
    (hB : ∀ {d : ℕ} (g : Cube d → ℝ), l2Sq g = 1 → BH g ≤ C₀ * S12 g)
    {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    fourierEntropy f ≤ (1 + Real.log C₀) * totalInfluence f := by
  rcases (totalInfluence_nonneg f).eq_or_lt with he | hi
  · have hconst := (totalInfluence_eq_zero_iff_const f).mp he.symm
    let x : Cube n := fun _ => false
    have hh : fourierEntropy f = 0 := by
      calc fourierEntropy f
          = fourierEntropy (fun _ : Cube n => f x) := congrArg _ (funext fun y => hconst y x)
        _ = 0 := fourierEntropy_const (hf x)
    rw [hh, ← he, mul_zero]
  · have hl2 : l2Sq f = 1 := by
      unfold l2Sq
      rw [GrossLSICut.expect_congr (fun x => hf.sq_eq_one x), GrossLSICut.expect_const]
    have h := real_BH_implies_real_FEI hC hB hl2 hi
    rw [Jreal_eq_totalInfluence_boolean hf, div_self hi.ne', Real.log_one, mul_zero, add_zero] at h
    linarith

end Standalone.RealBHTensorization
end

#print axioms Standalone.RealBHTensorization.totalInfluence_le_Jreal
#print axioms Standalone.RealBHTensorization.S12_tensorProd
#print axioms Standalone.RealBHTensorization.real_tensor_copies
#print axioms Standalone.RealBHTensorization.entropy_BH_unit
#print axioms Standalone.RealBHTensorization.BH_lower_unit
#print axioms Standalone.RealBHTensorization.real_BH_comparison_implies_real_FEI
#print axioms Standalone.RealBHTensorization.real_BH_implies_real_FEI
#print axioms Standalone.RealBHTensorization.real_BH_implies_boolean_FEI
