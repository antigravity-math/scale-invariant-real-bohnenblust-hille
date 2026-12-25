import Mathlib

/-!
# Self-Contained Hypercube Gross Log-Sobolev, Edge Isoperimetry,
  Coordinate-Cut Entropy Bound, and Random-Restriction Entropy Reduction

This file is a 100% self-contained `Standalone` foundation (importing ONLY Mathlib, zero
external hypotheses, strictly `[propext, Classical.choice, Quot.sound]`).

Main verified theorems:
- `gross_lsi_one_bit` & `gross_lsi`: Hypercube Gross Log-Sobolev Inequality `Ent(v^2) ≤ 2 I(v)`.
- `hypercube_edge_isoperimetry`: Exact edge isoperimetry `2 η(p) ≤ (log 2) I(f)` (`I(f) ≥ 2 p log₂(1/p)`).
- `gross_lsi_cut_kl_bound`, `gross_lsi_cut_bound`, `gross_lsi_cut_symm` (coordinate-cut bound):
  `Δ(F; X, Y) ≤ 2 I_X + 2 I_Y(W_X ≠ ∅) + Q (1 - D_KL(w ‖ s)) ≤ 3 I_X + 2 I_Y(W_X ≠ ∅)` and `Δ(F) ≤ (5/2) I(F)`.
- `gross_lsi_cut_subset`: Arbitrary coordinate-subset cut `H(f) ≤ (5/2) I(f) + 𝔼_z[H(f_{A,z})] + 𝔼_z[H(f_{Aᶜ,z})]`.
- `random_restriction_entropy_reduction` (random-restriction reduction):
  `H(f) ≤ (5/2) L I(f) + 2^L 𝔼_{ρ ~ ℛ_{2^{-L}}}[H(f_ρ)]`.
- `entropyDecrement_le_const_mul_negProb` (1-bit entropy-decrement bound):
  For every Boolean `g : Cube (n + 1) → ℝ` with `q₀ = (1 - 𝔼[g]) / 2 = ℙ(g = -1)`,
  `Δ_i(g) ≤ (6 + 4 log 2 + 4 / e) q₀ < 10.25 q₀`.
-/

open scoped BigOperators
open Finset

namespace Standalone.GrossLSICut


/-- The `n`-dimensional Boolean hypercube `{-1, 1}^n`, indexed by `Fin n → Bool`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Standard sign encoding `false ↦ 1`, `true ↦ -1`. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma bitSign_false : bitSign false = 1 := rfl
@[simp] lemma bitSign_true : bitSign true = -1 := rfl

lemma bitSign_sq (b : Bool) : (bitSign b) ^ 2 = 1 := by
  cases b <;> norm_num

lemma bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> norm_num

lemma bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> norm_num

lemma bitSign_xor (a b : Bool) : bitSign (xor a b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> norm_num

lemma abs_bitSign (b : Bool) : |bitSign b| = 1 := by
  cases b <;> norm_num

lemma bitSign_ne_zero (b : Bool) : bitSign b ≠ 0 := by
  cases b <;> norm_num

/-- Flip the `i`-th coordinate of `x ∈ Cube n`. -/
def flipCoord {n : ℕ} (x : Cube n) (i : Fin n) : Cube n :=
  Function.update x i (!x i)

@[simp] lemma flipCoord_apply_same {n : ℕ} (x : Cube n) (i : Fin n) :
    flipCoord x i i = !x i := by
  simp [flipCoord]

lemma flipCoord_apply_ne {n : ℕ} (x : Cube n) {i j : Fin n} (h : j ≠ i) :
    flipCoord x i j = x j := by
  simp [flipCoord, h]

@[simp] lemma flipCoord_involutive {n : ℕ} (i : Fin n) (x : Cube n) :
    flipCoord (flipCoord x i) i = x := by
  ext j
  by_cases h : j = i
  · subst h; simp [flipCoord]
  · simp [flipCoord, h]

lemma flipCoord_comm {n : ℕ} (x : Cube n) (i j : Fin n) :
    flipCoord (flipCoord x i) j = flipCoord (flipCoord x j) i := by
  ext k
  by_cases h1 : k = j
  · subst h1
    by_cases h2 : k = i
    · subst h2; simp [flipCoord]
    · simp [flipCoord, h2]
  · by_cases h2 : k = i
    · subst h2; simp [flipCoord, h1]
    · simp [flipCoord, h1, h2]

/-- The flip map on coordinate `i` as an equivalence on `Cube n`. -/
def flipEquiv {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun x := flipCoord x i
  invFun x := flipCoord x i
  left_inv := flipCoord_involutive i
  right_inv := flipCoord_involutive i

/-! ### Uniform Expectation on `Cube n` -/

/-- Uniform expectation `𝔼_{x ∈ Cube n}[f(x)] = 2^{-n} ∑_x f(x)`. -/
noncomputable def expect {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x : Cube n, f x) / (2 : ℝ) ^ n

lemma card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

lemma expect_const {n : ℕ} (c : ℝ) : expect (fun _ : Cube n => c) = c := by
  unfold expect
  simp only [sum_const, card_univ, card_cube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]

lemma expect_zero {n : ℕ} : expect (fun _ : Cube n => (0 : ℝ)) = 0 :=
  expect_const 0

lemma expect_add {n : ℕ} (f g : Cube n → ℝ) :
    expect (fun x => f x + g x) = expect f + expect g := by
  unfold expect
  rw [sum_add_distrib, add_div]

lemma expect_sub {n : ℕ} (f g : Cube n → ℝ) :
    expect (fun x => f x - g x) = expect f - expect g := by
  unfold expect
  rw [sum_sub_distrib, sub_div]

lemma expect_neg {n : ℕ} (f : Cube n → ℝ) :
    expect (fun x => -f x) = -expect f := by
  unfold expect
  rw [sum_neg_distrib, neg_div]

lemma expect_const_mul {n : ℕ} (c : ℝ) (f : Cube n → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  unfold expect
  rw [← mul_sum, mul_div_assoc]

lemma expect_mul_const {n : ℕ} (f : Cube n → ℝ) (c : ℝ) :
    expect (fun x => f x * c) = expect f * c := by
  unfold expect
  rw [← sum_mul, div_mul_eq_mul_div]

lemma expect_div_const {n : ℕ} (f : Cube n → ℝ) (c : ℝ) :
    expect (fun x => f x / c) = expect f / c := by
  simp only [div_eq_mul_inv, expect_mul_const]

lemma expect_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cube n → ℝ) :
    expect (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expect (f i) := by
  unfold expect
  rw [sum_comm, sum_div]

lemma expect_nonneg {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ expect f := by
  unfold expect
  exact div_nonneg (sum_nonneg fun x _ => hf x) (by positivity)

lemma expect_mono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) :
    expect f ≤ expect g := by
  unfold expect
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

lemma expect_flipCoord {n : ℕ} (i : Fin n) (f : Cube n → ℝ) :
    expect (fun x => f (flipCoord x i)) = expect f := by
  unfold expect
  congr 1
  exact Fintype.sum_equiv (flipEquiv i) _ _ (fun _ => rfl)

lemma expect_congr {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x = g x) :
    expect f = expect g := by
  unfold expect
  congr 1
  exact sum_congr rfl fun x _ => h x

/-! ### Walsh Characters and Orthonormality -/

/-- Walsh character `χ_S(x) = ∏_{i ∈ S} bitSign (x i)`. -/
def walsh {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, bitSign (x i)

@[simp] lemma walsh_empty {n : ℕ} (x : Cube n) : walsh ∅ x = 1 := by
  simp [walsh]

lemma walsh_sq {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : (walsh S x) ^ 2 = 1 := by
  unfold walsh
  rw [← prod_pow]
  exact prod_eq_one fun i _ => bitSign_sq (x i)

lemma walsh_mul_self {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walsh S x * walsh S x = 1 := by
  simpa [sq] using walsh_sq S x

lemma walsh_insert {n : ℕ} {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) (x : Cube n) :
    walsh (insert i S) x = bitSign (x i) * walsh S x := by
  simp [walsh, prod_insert hi]

lemma walsh_xor {n : ℕ} (S : Finset (Fin n)) (x y : Cube n) :
    walsh S (fun i => xor (x i) (y i)) = walsh S x * walsh S y := by
  unfold walsh
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => bitSign_xor (x i) (y i)

lemma walsh_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    walsh S x * walsh T x = walsh (symmDiff S T) x := by
  have hS : walsh S x = walsh (S \ T) x * walsh (S ∩ T) x := by
    unfold walsh
    rw [← prod_union (disjoint_sdiff_inter S T), sdiff_union_inter]
  have hT : walsh T x = walsh (T \ S) x * walsh (S ∩ T) x := by
    unfold walsh
    rw [inter_comm, ← prod_union (disjoint_sdiff_inter T S), sdiff_union_inter]
  have hSD : walsh (symmDiff S T) x = walsh (S \ T) x * walsh (T \ S) x := by
    unfold walsh
    rw [symmDiff_def, sup_eq_union, prod_union disjoint_sdiff_sdiff]
  rw [hS, hT, hSD]
  calc
    walsh (S \ T) x * walsh (S ∩ T) x * (walsh (T \ S) x * walsh (S ∩ T) x)
        = walsh (S \ T) x * walsh (T \ S) x * (walsh (S ∩ T) x * walsh (S ∩ T) x) := by ring
    _ = walsh (S \ T) x * walsh (T \ S) x := by rw [walsh_mul_self, mul_one]

lemma walsh_flipCoord {n : ℕ} (S : Finset (Fin n)) (x : Cube n) (i : Fin n) :
    walsh S (flipCoord x i) = if i ∈ S then -walsh S x else walsh S x := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    unfold walsh
    rw [← mul_prod_erase S _ hi, ← mul_prod_erase S _ hi]
    rw [flipCoord_apply_same, bitSign_not, neg_mul]
    congr 2
    exact prod_congr rfl fun j hj => by
      rw [flipCoord_apply_ne x (ne_of_mem_erase hj)]
  · simp only [hi, ↓reduceIte]
    unfold walsh
    exact prod_congr rfl fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [flipCoord_apply_ne x hji]

lemma expect_walsh {n : ℕ} (S : Finset (Fin n)) :
    expect (walsh S) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte]
    rw [expect_congr walsh_empty, expect_const]
  · simp only [hS, ↓reduceIte]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hflip : expect (walsh S) = -expect (walsh S) := by
      calc
        expect (walsh S) = expect (fun x => walsh S (flipCoord x i)) :=
          (expect_flipCoord i (walsh S)).symm
        _ = expect (fun x => -walsh S x) := by
          apply expect_congr; intro x; simp [walsh_flipCoord, hi]
        _ = -expect (walsh S) := expect_neg _
    linarith

lemma walsh_orthonormal {n : ℕ} (S T : Finset (Fin n)) :
    expect (fun x => walsh S x * walsh T x) = if S = T then 1 else 0 := by
  have h1 : expect (fun x => walsh S x * walsh T x) = expect (walsh (symmDiff S T)) :=
    expect_congr fun x => walsh_mul S T x
  have h2 : symmDiff S T = ∅ ↔ S = T := by
    rw [← bot_eq_empty, symmDiff_eq_bot]
  rw [h1, expect_walsh]
  simp [h2]

lemma sum_prod_univ {n : ℕ} (g : Fin n → ℝ) :
    ∑ S : Finset (Fin n), ∏ i ∈ S, g i = ∏ i : Fin n, (1 + g i) := by
  have h := Fintype.prod_add g (fun _ : Fin n => (1 : ℝ))
  simp only [prod_const_one, mul_one] at h
  rw [← h]
  exact prod_congr rfl fun i _ => add_comm _ _

lemma sum_walsh_mul_walsh {n : ℕ} (x y : Cube n) :
    ∑ S : Finset (Fin n), walsh S x * walsh S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h1 : ∑ S : Finset (Fin n), walsh S x * walsh S y =
      ∏ i : Fin n, (1 + bitSign (xor (x i) (y i))) := by
    calc
      ∑ S : Finset (Fin n), walsh S x * walsh S y
          = ∑ S : Finset (Fin n), ∏ i ∈ S, bitSign (xor (x i) (y i)) := by
            refine sum_congr rfl fun S _ => ?_
            rw [← walsh_xor]; rfl
      _ = ∏ i : Fin n, (1 + bitSign (xor (x i) (y i))) := sum_prod_univ _
  rw [h1]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Bool.xor_self, bitSign_false]
    norm_num
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (mem_univ i) ?_
    have hxor : xor (x i) (y i) = true := by
      cases hx : x i <;> cases hy : y i <;> simp_all
    simp [hxor]

/-! ### Fourier Coefficients, Inversion, Plancherel, and Parseval -/

/-- Fourier–Walsh coefficient `f̂(S) = 𝔼_x[f(x) χ_S(x)]`. -/
noncomputable def fourierCoeff {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  expect (fun x => f x * walsh S x)

lemma fourierCoeff_empty {n : ℕ} (f : Cube n → ℝ) :
    fourierCoeff f ∅ = expect f := by
  unfold fourierCoeff
  exact expect_congr fun x => by simp

lemma fourierCoeff_add {n : ℕ} (f g : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x + g x) S = fourierCoeff f S + fourierCoeff g S := by
  unfold fourierCoeff
  rw [← expect_add]
  exact expect_congr fun x => by ring

lemma fourierCoeff_sub {n : ℕ} (f g : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x - g x) S = fourierCoeff f S - fourierCoeff g S := by
  unfold fourierCoeff
  rw [← expect_sub]
  exact expect_congr fun x => by ring

lemma fourierCoeff_neg {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => -f x) S = -fourierCoeff f S := by
  unfold fourierCoeff
  rw [← expect_neg]
  exact expect_congr fun x => by ring

lemma fourierCoeff_const_mul {n : ℕ} (c : ℝ) (f : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => c * f x) S = c * fourierCoeff f S := by
  unfold fourierCoeff
  rw [← expect_const_mul]
  exact expect_congr fun x => by ring

lemma fourierCoeff_const {n : ℕ} (c : ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun _ : Cube n => c) S = if S = ∅ then c else 0 := by
  unfold fourierCoeff
  rw [expect_const_mul, expect_walsh]
  split_ifs <;> ring

lemma fourierCoeff_walsh {n : ℕ} (T S : Finset (Fin n)) :
    fourierCoeff (walsh T) S = if T = S then 1 else 0 :=
  walsh_orthonormal T S

/-- Walsh–Fourier inversion formula: `f(x) = ∑_S f̂(S) χ_S(x)`. -/
theorem walsh_inversion {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    ∑ S : Finset (Fin n), fourierCoeff f S * walsh S x = f x := by
  unfold fourierCoeff expect
  simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  have hinner : ∀ y : Cube n,
      ∑ S : Finset (Fin n), f y * walsh S y * walsh S x =
        if y = x then f y * (2 : ℝ) ^ n else 0 := by
    intro y
    have hmul : ∑ S : Finset (Fin n), f y * walsh S y * walsh S x =
        f y * ∑ S : Finset (Fin n), walsh S y * walsh S x := by
      rw [mul_sum]
      exact sum_congr rfl fun S _ => by ring
    rw [hmul, sum_walsh_mul_walsh]
    split_ifs <;> ring
  simp_rw [hinner]
  rw [sum_ite_eq' univ x (fun y => f y * (2 : ℝ) ^ n)]
  simp only [mem_univ, ↓reduceIte]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]

/-- Plancherel identity: `𝔼[f g] = ∑_S f̂(S) ĝ(S)`. -/
theorem plancherel {n : ℕ} (f g : Cube n → ℝ) :
    expect (fun x => f x * g x) = ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S := by
  calc
    expect (fun x => f x * g x)
        = expect (fun x => (∑ S : Finset (Fin n), fourierCoeff f S * walsh S x) * g x) := by
          refine expect_congr fun x => ?_
          rw [walsh_inversion]
    _ = expect (fun x => ∑ S : Finset (Fin n), fourierCoeff f S * (g x * walsh S x)) := by
          refine expect_congr fun x => ?_
          rw [sum_mul]
          exact sum_congr rfl fun S _ => by ring
    _ = ∑ S : Finset (Fin n), expect (fun x => fourierCoeff f S * (g x * walsh S x)) :=
          expect_sum _ _
    _ = ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S := by
          refine sum_congr rfl fun S _ => ?_
          rw [expect_const_mul]
          rfl

/-- Parseval identity: `∑_S f̂(S)^2 = 𝔼[f^2]`. -/
theorem parseval {n : ℕ} (f : Cube n → ℝ) :
    ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = expect (fun x => (f x) ^ 2) := by
  have h := plancherel f f
  simp only [← sq] at h
  exact h.symm

/-! ### Booleanity -/

/-- A function `f : Cube n → ℝ` is Boolean if it takes values in `{-1, 1}`. -/
def IsBoolean {n : ℕ} (f : Cube n → ℝ) : Prop :=
  ∀ x : Cube n, f x = 1 ∨ f x = -1

lemma isBoolean_iff_sq_eq_one {n : ℕ} (f : Cube n → ℝ) :
    IsBoolean f ↔ ∀ x : Cube n, (f x) ^ 2 = 1 := by
  constructor
  · intro hf x
    rcases hf x with h | h <;> simp [h]
  · intro h x
    exact sq_eq_one_iff.mp (h x)

lemma IsBoolean.sq_eq_one {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) (x : Cube n) :
    (f x) ^ 2 = 1 :=
  (isBoolean_iff_sq_eq_one f).mp hf x

lemma IsBoolean.abs_eq_one {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) (x : Cube n) :
    |f x| = 1 := by
  rcases hf x with h | h <;> simp [h]

lemma isBoolean_walsh {n : ℕ} (S : Finset (Fin n)) : IsBoolean (walsh S) :=
  (isBoolean_iff_sq_eq_one (walsh S)).mpr (walsh_sq S)

lemma isBoolean_const_one (n : ℕ) : IsBoolean (fun _ : Cube n => (1 : ℝ)) :=
  fun _ => Or.inl rfl

lemma isBoolean_const_neg_one (n : ℕ) : IsBoolean (fun _ : Cube n => (-1 : ℝ)) :=
  fun _ => Or.inr rfl

/-- Parseval identity for Boolean functions: `∑_S f̂(S)^2 = 1`. -/
theorem parseval_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
  rw [parseval, expect_congr (fun x => hf.sq_eq_one x), expect_const]

lemma fourierCoeff_sq_le_one {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) (S : Finset (Fin n)) :
    (fourierCoeff f S) ^ 2 ≤ 1 := by
  rw [← parseval_boolean hf]
  exact single_le_sum (fun T _ => sq_nonneg (fourierCoeff f T)) (mem_univ S)

/-! ### Coordinate Derivative, Coordinate Influence, and Total Influence -/

/-- Discrete coordinate derivative (Laplacian convention): `D_i f(x) = (f(x) - f(x^{⊕ i})) / 2`. -/
noncomputable def deriv {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  (f x - f (flipCoord x i)) / 2

lemma deriv_flipCoord {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    deriv i f (flipCoord x i) = -deriv i f x := by
  unfold deriv
  rw [flipCoord_involutive]
  ring

lemma deriv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Cube n) :
    deriv i (fun _ => c) x = 0 := by
  simp [deriv]

lemma deriv_add {n : ℕ} (i : Fin n) (f g : Cube n → ℝ) (x : Cube n) :
    deriv i (fun y => f y + g y) x = deriv i f x + deriv i g x := by
  unfold deriv; ring

lemma deriv_sub {n : ℕ} (i : Fin n) (f g : Cube n → ℝ) (x : Cube n) :
    deriv i (fun y => f y - g y) x = deriv i f x - deriv i g x := by
  unfold deriv; ring

lemma deriv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    deriv i (fun y => c * f y) x = c * deriv i f x := by
  unfold deriv; ring

lemma deriv_walsh {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (x : Cube n) :
    deriv i (walsh S) x = if i ∈ S then walsh S x else 0 := by
  unfold deriv
  rw [walsh_flipCoord]
  split_ifs <;> ring

lemma fourierCoeff_deriv {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (deriv i f) S = if i ∈ S then fourierCoeff f S else 0 := by
  unfold fourierCoeff deriv
  have hsplit : expect (fun x => (f x - f (flipCoord x i)) / 2 * walsh S x) =
      (expect (fun x => f x * walsh S x) - expect (fun x => f (flipCoord x i) * walsh S x)) / 2 := by
    rw [← expect_sub, ← expect_div_const]
    exact expect_congr fun x => by ring
  rw [hsplit]
  have hflip : expect (fun x => f (flipCoord x i) * walsh S x) =
      if i ∈ S then -expect (fun x => f x * walsh S x) else expect (fun x => f x * walsh S x) := by
    calc
      expect (fun x => f (flipCoord x i) * walsh S x)
          = expect (fun x => f (flipCoord (flipCoord x i) i) * walsh S (flipCoord x i)) :=
            (expect_flipCoord i _).symm
      _ = expect (fun x => f x * (if i ∈ S then -walsh S x else walsh S x)) := by
            refine expect_congr fun x => ?_
            rw [flipCoord_involutive, walsh_flipCoord]
      _ = if i ∈ S then -expect (fun x => f x * walsh S x)
          else expect (fun x => f x * walsh S x) := by
            split_ifs
            · rw [← expect_neg]; exact expect_congr fun x => by ring
            · rfl
  rw [hflip]
  split_ifs <;> ring

/-- Coordinate influence `I_i(f) = 𝔼[(D_i f)^2]`. -/
noncomputable def influence {n : ℕ} (i : Fin n) (f : Cube n → ℝ) : ℝ :=
  expect (fun x => (deriv i f x) ^ 2)

/-- Total influence (Dirichlet energy) `I(f) = ∑_i I_i(f)`. -/
noncomputable def totalInfluence {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, influence i f

lemma influence_nonneg {n : ℕ} (i : Fin n) (f : Cube n → ℝ) : 0 ≤ influence i f :=
  expect_nonneg fun _ => sq_nonneg _

lemma totalInfluence_nonneg {n : ℕ} (f : Cube n → ℝ) : 0 ≤ totalInfluence f :=
  sum_nonneg fun i _ => influence_nonneg i f

lemma influence_const {n : ℕ} (i : Fin n) (c : ℝ) : influence i (fun _ : Cube n => c) = 0 := by
  unfold influence
  simp [deriv_const, expect_zero]

lemma totalInfluence_const {n : ℕ} (c : ℝ) : totalInfluence (fun _ : Cube n => c) = 0 := by
  unfold totalInfluence
  simp [influence_const]

/-- Fourier formula for coordinate influence: `I_i(f) = ∑_{S ∋ i} f̂(S)^2`. -/
theorem influence_eq_sum_fourierCoeff_sq {n : ℕ} (i : Fin n) (f : Cube n → ℝ) :
    influence i f = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S), (fourierCoeff f S) ^ 2 := by
  unfold influence
  rw [← parseval (deriv i f)]
  simp_rw [fourierCoeff_deriv]
  rw [sum_filter]
  exact sum_congr rfl fun S _ => by split_ifs <;> ring

/-- Self-adjointness identity: `𝔼[f · D_i f] = I_i(f)`. -/
theorem expect_mul_deriv {n : ℕ} (i : Fin n) (f : Cube n → ℝ) :
    expect (fun x => f x * deriv i f x) = influence i f := by
  rw [plancherel, influence_eq_sum_fourierCoeff_sq]
  simp_rw [fourierCoeff_deriv]
  rw [sum_filter]
  exact sum_congr rfl fun S _ => by split_ifs <;> ring

/-- Fourier formula for total influence: `I(f) = ∑_S |S| f̂(S)^2`. -/
theorem totalInfluence_eq_sum_card_mul_sq {n : ℕ} (f : Cube n → ℝ) :
    totalInfluence f = ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
  unfold totalInfluence
  simp_rw [influence_eq_sum_fourierCoeff_sq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have hcount : ∑ i : Fin n, (if i ∈ S then (fourierCoeff f S) ^ 2 else 0) =
      ∑ _i ∈ S, (fourierCoeff f S) ^ 2 := by
    rw [← sum_filter]
    congr 1
    ext i
    simp
  rw [hcount, sum_const, nsmul_eq_mul]

lemma influence_le_one_of_boolean {n : ℕ} (i : Fin n) {f : Cube n → ℝ} (hf : IsBoolean f) :
    influence i f ≤ 1 := by
  rw [influence_eq_sum_fourierCoeff_sq, ← parseval_boolean hf]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun S _ _ => sq_nonneg _)

/-- For Boolean `f`, `(D_i f(x))^2 ∈ {0, 1}` is the indicator of `f(x) ≠ f(x^{⊕ i})`. -/
lemma deriv_sq_eq_indicator_of_boolean {n : ℕ} (i : Fin n) {f : Cube n → ℝ} (hf : IsBoolean f)
    (x : Cube n) :
    (deriv i f x) ^ 2 = if f x = f (flipCoord x i) then 0 else 1 := by
  unfold deriv
  rcases hf x with h1 | h1 <;> rcases hf (flipCoord x i) with h2 | h2 <;>
    simp [h1, h2] <;> norm_num

lemma totalInfluence_eq_zero_iff_const {n : ℕ} (f : Cube n → ℝ) :
    totalInfluence f = 0 ↔ ∀ x y : Cube n, f x = f y := by
  constructor
  · intro hI
    have hcoeff : ∀ S : Finset (Fin n), S ≠ ∅ → fourierCoeff f S = 0 := by
      intro S hS
      rw [totalInfluence_eq_sum_card_mul_sq] at hI
      have hterm : (S.card : ℝ) * (fourierCoeff f S) ^ 2 = 0 := by
        have hle := single_le_sum (f := fun T : Finset (Fin n) => (T.card : ℝ) * (fourierCoeff f T) ^ 2)
          (fun T _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (mem_univ S)
        have hge : 0 ≤ (S.card : ℝ) * (fourierCoeff f S) ^ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        linarith
      have hpos : (S.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)).ne'
      have hsq : (fourierCoeff f S) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hpos
      exact sq_eq_zero_iff.mp hsq
    intro x y
    rw [← walsh_inversion f x, ← walsh_inversion f y]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; simp
    · simp [hcoeff S hS]
  · intro hconst
    unfold totalInfluence
    refine sum_eq_zero fun i _ => ?_
    unfold influence
    have hzero : ∀ x : Cube n, (deriv i f x) ^ 2 = 0 := by
      intro x
      unfold deriv
      rw [hconst x (flipCoord x i)]
      ring
    rw [expect_congr hzero, expect_zero]

/-! ### Shannon Entropy Function `η` and Full Fourier Entropy `H(f)` -/

/-- Shannon entropy summand `η(t) = -t log t` (in nats; note `η(0) = 0` since `0 * log 0 = 0`). -/
noncomputable def eta (t : ℝ) : ℝ := -t * Real.log t

@[simp] lemma eta_zero : eta 0 = 0 := by
  simp [eta]

@[simp] lemma eta_one : eta 1 = 0 := by
  simp [eta]

lemma eta_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ eta t := by
  unfold eta
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp
  · have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0 ht1
    nlinarith

/-- Full Fourier entropy `H(f) = ∑_S η(f̂(S)^2) = ∑_S (-f̂(S)^2 log(f̂(S)^2))` in nats. -/
noncomputable def fourierEntropy {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), eta ((fourierCoeff f S) ^ 2)

theorem fourierEntropy_nonneg {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    0 ≤ fourierEntropy f := by
  unfold fourierEntropy
  exact sum_nonneg fun S _ => eta_nonneg (sq_nonneg _) (fourierCoeff_sq_le_one hf S)

theorem fourierEntropy_walsh {n : ℕ} (S : Finset (Fin n)) :
    fourierEntropy (walsh S) = 0 := by
  unfold fourierEntropy
  refine sum_eq_zero fun T _ => ?_
  rw [fourierCoeff_walsh]
  split_ifs <;> simp

theorem fourierEntropy_const {n : ℕ} {c : ℝ} (hc : c = 1 ∨ c = -1) :
    fourierEntropy (fun _ : Cube n => c) = 0 := by
  unfold fourierEntropy
  refine sum_eq_zero fun S _ => ?_
  rw [fourierCoeff_const]
  split_ifs
  · rcases hc with rfl | rfl <;> simp
  · simp


def liftSet {n : ℕ} (i : Fin (n + 1)) (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S.map (Fin.succAboveEmb i)

lemma not_mem_liftSet {n : ℕ} (i : Fin (n + 1)) (S : Finset (Fin n)) :
    i ∉ liftSet i S := by
  simp only [liftSet, mem_map, Fin.succAboveEmb_apply]
  rintro ⟨j, _, hj⟩
  exact Fin.succAbove_ne i j hj

lemma mem_liftSet_succAbove {n : ℕ} (i : Fin (n + 1)) (S : Finset (Fin n)) (j : Fin n) :
    i.succAbove j ∈ liftSet i S ↔ j ∈ S := by
  simp [liftSet]

lemma card_liftSet {n : ℕ} (i : Fin (n + 1)) (S : Finset (Fin n)) :
    (liftSet i S).card = S.card := by
  simp [liftSet]

lemma card_insert_liftSet {n : ℕ} (i : Fin (n + 1)) (S : Finset (Fin n)) :
    (insert i (liftSet i S)).card = S.card + 1 := by
  rw [card_insert_of_notMem (not_mem_liftSet i S), card_liftSet]

/-- Equivalence splitting `Finset (Fin (n + 1))` by membership of `i`. -/
def splitFinsetEquiv {n : ℕ} (i : Fin (n + 1)) :
    Finset (Fin n) × Bool ≃ Finset (Fin (n + 1)) where
  toFun p := if p.2 then insert i (liftSet i p.1) else liftSet i p.1
  invFun U := (univ.filter (fun j : Fin n => i.succAbove j ∈ U), decide (i ∈ U))
  left_inv := by
    rintro ⟨S, b⟩
    ext1
    · ext j
      cases b <;> simp [mem_liftSet_succAbove, Fin.succAbove_ne]
    · cases b <;> simp [not_mem_liftSet]
  right_inv := by
    intro U
    by_cases hi : i ∈ U
    · simp only [hi, decide_true, ↓reduceIte]
      ext k
      by_cases hki : k = i
      · subst hki; simp [hi]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simp [Fin.succAbove_ne, mem_liftSet_succAbove]
    · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
      ext k
      by_cases hki : k = i
      · subst hki; simp [hi, not_mem_liftSet]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simp [mem_liftSet_succAbove]

/-- Split a sum over all subsets of `Fin (n + 1)` into pairs `(S', insert i S')`. -/
theorem sum_finset_split {n : ℕ} {α : Type*} [AddCommMonoid α]
    (i : Fin (n + 1)) (g : Finset (Fin (n + 1)) → α) :
    ∑ U : Finset (Fin (n + 1)), g U =
      ∑ S : Finset (Fin n), (g (liftSet i S) + g (insert i (liftSet i S))) := by
  rw [← Fintype.sum_equiv (splitFinsetEquiv i) (fun p => g (splitFinsetEquiv i p)) g (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  simp [splitFinsetEquiv, add_comm]

/-- Sum over subsets containing `i` reindexed by `S : Finset (Fin n)`. -/
theorem sum_finset_mem_split {n : ℕ} {α : Type*} [AddCommMonoid α]
    (i : Fin (n + 1)) (g : Finset (Fin (n + 1)) → α) :
    ∑ U ∈ univ.filter (fun U : Finset (Fin (n + 1)) => i ∈ U), g U =
      ∑ S : Finset (Fin n), g (insert i (liftSet i S)) := by
  rw [sum_filter, sum_finset_split i]
  refine sum_congr rfl fun S _ => ?_
  simp [not_mem_liftSet]

/-- Restrict `f : Cube (n + 1) → ℝ` by fixing coordinate `i` to `b : Bool`. -/
def restrictBit {n : ℕ} (i : Fin (n + 1)) (b : Bool) (f : Cube (n + 1) → ℝ) : Cube n → ℝ :=
  fun x => f (Fin.insertNth i b x)

lemma IsBoolean.restrictBit {n : ℕ} {f : Cube (n + 1) → ℝ} (hf : IsBoolean f)
    (i : Fin (n + 1)) (b : Bool) : IsBoolean (restrictBit i b f) :=
  fun x => hf (Fin.insertNth i b x)

/-- Equivalence splitting `Cube (n + 1)` into `Cube n × Bool` at coordinate `i`. -/
def splitCubeEquiv {n : ℕ} (i : Fin (n + 1)) : Cube n × Bool ≃ Cube (n + 1) where
  toFun p := Fin.insertNth i p.2 p.1
  invFun y := (Fin.removeNth i y, y i)
  left_inv := by
    rintro ⟨x, b⟩
    ext1
    · simp [Fin.removeNth_insertNth]
    · simp [Fin.insertNth_apply_same]
  right_inv := by
    intro y
    exact Fin.insertNth_self_removeNth i y

lemma expect_split {n : ℕ} (i : Fin (n + 1)) (f : Cube (n + 1) → ℝ) :
    expect f = (expect (restrictBit i false f) + expect (restrictBit i true f)) / 2 := by
  unfold expect restrictBit
  rw [← Fintype.sum_equiv (splitCubeEquiv i) (fun p => f (splitCubeEquiv i p)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hbool : ∀ x : Cube n, ∑ b : Bool, f (Fin.insertNth i b x) =
      f (Fin.insertNth i false x) + f (Fin.insertNth i true x) := by
    intro x
    simp [add_comm]
  simp_rw [splitCubeEquiv, Equiv.coe_fn_mk, hbool]
  rw [sum_add_distrib, pow_succ]
  ring

lemma walsh_liftSet_insertNth {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (S : Finset (Fin n)) (x : Cube n) :
    walsh (liftSet i S) (Fin.insertNth i b x) = walsh S x := by
  unfold walsh liftSet
  rw [prod_map]
  refine prod_congr rfl fun j _ => ?_
  simp [Fin.insertNth_apply_succAbove]

lemma walsh_insert_liftSet_insertNth {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (S : Finset (Fin n)) (x : Cube n) :
    walsh (insert i (liftSet i S)) (Fin.insertNth i b x) = bitSign b * walsh S x := by
  rw [walsh_insert (not_mem_liftSet i S), Fin.insertNth_apply_same, walsh_liftSet_insertNth]

/-! ### 1. Exact 1-Bit Restriction Walsh Identity -/

lemma fourierCoeff_liftSet_eq_avg {n : ℕ} (i : Fin (n + 1)) (f : Cube (n + 1) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff f (liftSet i S) =
      (fourierCoeff (restrictBit i false f) S + fourierCoeff (restrictBit i true f) S) / 2 := by
  unfold fourierCoeff
  rw [expect_split i]
  congr 1
  congr 1 <;> refine expect_congr fun x => ?_
  · simp [restrictBit, walsh_liftSet_insertNth]
  · simp [restrictBit, walsh_liftSet_insertNth]

lemma fourierCoeff_insert_liftSet_eq_half_diff {n : ℕ} (i : Fin (n + 1)) (f : Cube (n + 1) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff f (insert i (liftSet i S)) =
      (fourierCoeff (restrictBit i false f) S - fourierCoeff (restrictBit i true f) S) / 2 := by
  unfold fourierCoeff
  rw [expect_split i]
  have h1 : expect (restrictBit i false (fun y => f y * walsh (insert i (liftSet i S)) y)) =
      expect (fun x => restrictBit i false f x * walsh S x) := by
    refine expect_congr fun x => ?_
    simp [restrictBit, walsh_insert_liftSet_insertNth]
  have h2 : expect (restrictBit i true (fun y => f y * walsh (insert i (liftSet i S)) y)) =
      -expect (fun x => restrictBit i true f x * walsh S x) := by
    rw [← expect_neg]
    refine expect_congr fun x => ?_
    simp [restrictBit, walsh_insert_liftSet_insertNth]
  rw [h1, h2]
  ring

/-- **Exact 1-Bit Restriction Walsh Identity**:
    `f̂_{x_i = +1}(S) = f̂(S') + f̂(S' ∪ {i})` and `f̂_{x_i = -1}(S) = f̂(S') - f̂(S' ∪ {i})`. -/
theorem fourierCoeff_restrictBit {n : ℕ} (i : Fin (n + 1)) (b : Bool) (f : Cube (n + 1) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (restrictBit i b f) S =
      fourierCoeff f (liftSet i S) + bitSign b * fourierCoeff f (insert i (liftSet i S)) := by
  have hadd := fourierCoeff_liftSet_eq_avg i f S
  have hsub := fourierCoeff_insert_liftSet_eq_half_diff i f S
  cases b <;> simp only [bitSign_false, bitSign_true] <;> linarith

theorem fourierCoeff_restrictBit_false {n : ℕ} (i : Fin (n + 1)) (f : Cube (n + 1) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (restrictBit i false f) S =
      fourierCoeff f (liftSet i S) + fourierCoeff f (insert i (liftSet i S)) := by
  simpa using fourierCoeff_restrictBit i false f S

theorem fourierCoeff_restrictBit_true {n : ℕ} (i : Fin (n + 1)) (f : Cube (n + 1) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (restrictBit i true f) S =
      fourierCoeff f (liftSet i S) - fourierCoeff f (insert i (liftSet i S)) := by
  have h := fourierCoeff_restrictBit i true f S
  simp only [bitSign_true] at h
  linarith

/-- Exact 1-bit influence recursion: `I(f) = I_i(f) + ½ (I(f|_{x_i=+1}) + I(f|_{x_i=-1}))`. -/
theorem totalInfluence_split {n : ℕ} (i : Fin (n + 1)) (f : Cube (n + 1) → ℝ) :
    totalInfluence f =
      influence i f +
        (totalInfluence (restrictBit i false f) + totalInfluence (restrictBit i true f)) / 2 := by
  rw [totalInfluence_eq_sum_card_mul_sq, totalInfluence_eq_sum_card_mul_sq,
    totalInfluence_eq_sum_card_mul_sq, influence_eq_sum_fourierCoeff_sq]
  rw [sum_finset_split i, sum_finset_mem_split i, ← sum_add_distrib, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [card_liftSet, card_insert_liftSet, Nat.cast_add, Nat.cast_one,
    fourierCoeff_restrictBit_false, fourierCoeff_restrictBit_true]
  ring

/-! ### 2. Exact 1-Bit Entropy Decrement Bound (`S2` / `N14.28`) -/

/-- One-bit Fourier entropy decrement `Δ_i(f) = H(f) - ½ (H(f|_{x_i=+1}) + H(f|_{x_i=-1}))`. -/
noncomputable def entropyDecrement {n : ℕ} (i : Fin (n + 1)) (f : Cube (n + 1) → ℝ) : ℝ :=
  fourierEntropy f -
    (fourierEntropy (restrictBit i false f) + fourierEntropy (restrictBit i true f)) / 2

/-- Conditional spectral bit entropy `H(B_i | T_i) = H(W) - H(W \ {i})`. -/
noncomputable def condBitEntropy {n : ℕ} (i : Fin (n + 1)) (f : Cube (n + 1) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n),
    (eta ((fourierCoeff f (liftSet i S)) ^ 2) +
      eta ((fourierCoeff f (insert i (liftSet i S))) ^ 2) -
      eta ((fourierCoeff f (liftSet i S)) ^ 2 + (fourierCoeff f (insert i (liftSet i S))) ^ 2))

/-- Mutual information between the spectral law and the coordinate pin (Jensen–Shannon divergence). -/
noncomputable def pinMutualInfo {n : ℕ} (i : Fin (n + 1)) (f : Cube (n + 1) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n),
    (eta ((fourierCoeff f (liftSet i S)) ^ 2 + (fourierCoeff f (insert i (liftSet i S))) ^ 2) -
      (eta ((fourierCoeff f (liftSet i S) + fourierCoeff f (insert i (liftSet i S))) ^ 2) +
        eta ((fourierCoeff f (liftSet i S) - fourierCoeff f (insert i (liftSet i S))) ^ 2)) / 2)

/-- Exact identity `Δ_i(f) = H(B_i | T_i) + I(T_i; X_i)`. -/
theorem entropyDecrement_eq_condBitEntropy_add_pinMutualInfo {n : ℕ} (i : Fin (n + 1))
    (f : Cube (n + 1) → ℝ) :
    entropyDecrement i f = condBitEntropy i f + pinMutualInfo i f := by
  unfold entropyDecrement condBitEntropy pinMutualInfo fourierEntropy
  rw [sum_finset_split i, ← sum_add_distrib, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_restrictBit_false, fourierCoeff_restrictBit_true]
  ring

/-- Multiplicative identity `η(a * b) = a * η(b) + b * η(a)` for `a, b ≥ 0`. -/
lemma eta_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    eta (a * b) = a * eta b + b * eta a := by
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp [eta]
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · simp [eta]
    · unfold eta
      rw [Real.log_mul hapos.ne' hbpos.ne']
      ring

/-- Elementary binary entropy bound: `η(p) + η(q) - η(p + q) ≤ (p + q) log 2` for `p, q ≥ 0`. -/
lemma eta_add_eta_sub_eta_add_le_log_two {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    eta p + eta q - eta (p + q) ≤ (p + q) * Real.log 2 := by
  have hterm : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      u * Real.log (u + v) - u * Real.log u - u * Real.log 2 ≤ (u + v) / 2 - u := by
    intro u v hu hv
    rcases eq_or_lt_of_le hu with rfl | hupos
    · simp; linarith
    · have h2u : 0 < 2 * u := by linarith
      have huv : 0 < u + v := by linarith
      have hlog : Real.log ((u + v) / (2 * u)) ≤ (u + v) / (2 * u) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos huv h2u)
      have hmul := mul_le_mul_of_nonneg_left hlog hu
      rw [Real.log_div huv.ne' h2u.ne', Real.log_mul (by norm_num) hupos.ne'] at hmul
      have hrhs : u * ((u + v) / (2 * u) - 1) = (u + v) / 2 - u := by
        field_simp [hupos.ne']
      linarith
  have h1 := hterm p q hp hq
  have h2 := hterm q p hq hp
  rw [add_comm q p] at h2
  unfold eta
  linarith


/-- The 1-bit calculus gap function on `[0, 1]`:
    `g(u) = (1 - √(1 - u^2)) - ½ ((1 + u) log(1 + u) + (1 - u) log(1 - u))`. -/
noncomputable def lsiGap (u : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - u ^ 2)) - ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2

lemma lsiGap_zero : lsiGap 0 = 0 := by
  simp [lsiGap]

/-- First derivative of `lsiGap` on `[0, 1)`: `u / √(1 - u^2) - ½ (log(1 + u) - log(1 - u))`. -/
noncomputable def lsiGapDeriv (u : ℝ) : ℝ :=
  u / Real.sqrt (1 - u ^ 2) - (Real.log (1 + u) - Real.log (1 - u)) / 2

lemma hasDerivAt_lsiGap {u : ℝ} (hu0 : -1 < u) (hu1 : u < 1) :
    HasDerivAt lsiGap (lsiGapDeriv u) u := by
  have h1u : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have hd_inner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * u) u := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    exact (hasDerivAt_const u (1 : ℝ)).fun_sub hpow
  have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((0 - 2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u :=
    hd_inner.sqrt h1u2.ne'
  have hd_left : HasDerivAt (fun t : ℝ => 1 - Real.sqrt (1 - t ^ 2))
      (0 - (0 - 2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u :=
    (hasDerivAt_const u (1 : ℝ)).fun_sub hd_sqrt
  have hd_p : HasDerivAt (fun t : ℝ => 1 + t) (0 + 1) u :=
    (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
  have hd_m : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) u :=
    (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have hd_lp : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((0 + 1) / (1 + u)) u :=
    hd_p.log h1u.ne'
  have hd_lm : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((0 - 1) / (1 - u)) u :=
    hd_m.log h1mu.ne'
  have hd_t1 := hd_p.fun_mul hd_lp
  have hd_t2 := hd_m.fun_mul hd_lm
  have hd_right := (hd_t1.fun_add hd_t2).div_const 2
  refine (hd_left.fun_sub hd_right).congr_deriv ?_
  unfold lsiGapDeriv
  have hsq_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1u2).ne'
  field_simp [h1u.ne', h1mu.ne', hsq_ne]
  ring

lemma hasDerivAt_lsiGapDeriv {u : ℝ} (hu0 : -1 < u) (hu1 : u < 1) :
    HasDerivAt lsiGapDeriv
      (1 / ((1 - u ^ 2) * Real.sqrt (1 - u ^ 2)) - 1 / (1 - u ^ 2)) u := by
  have h1u : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1u2
  have hd_inner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * u) u := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    exact (hasDerivAt_const u (1 : ℝ)).fun_sub hpow
  have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((0 - 2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u :=
    hd_inner.sqrt h1u2.ne'
  have hd_quot : HasDerivAt (fun t : ℝ => t / Real.sqrt (1 - t ^ 2))
      ((1 * Real.sqrt (1 - u ^ 2) - u * ((0 - 2 * u) / (2 * Real.sqrt (1 - u ^ 2)))) /
        (Real.sqrt (1 - u ^ 2)) ^ 2) u :=
    (hasDerivAt_id u).fun_div hd_sqrt hsq_pos.ne'
  have hd_p : HasDerivAt (fun t : ℝ => 1 + t) (0 + 1) u :=
    (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
  have hd_m : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) u :=
    (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have hd_log := ((hd_p.log h1u.ne').fun_sub (hd_m.log h1mu.ne')).div_const 2
  refine (hd_quot.fun_sub hd_log).congr_deriv ?_
  have hsq2 : (Real.sqrt (1 - u ^ 2)) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u2.le
  have hsq3 : (Real.sqrt (1 - u ^ 2)) ^ 3 = (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) := by
    rw [pow_succ, hsq2]
  field_simp [h1u.ne', h1mu.ne', h1u2.ne', hsq_pos.ne']
  rw [hsq3, hsq2]
  ring

lemma lsiGap_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ lsiGap u := by
  rcases eq_or_lt_of_le hu1 with rfl | hlt1
  · unfold lsiGap
    simp only [one_pow, sub_self, Real.sqrt_zero, sub_zero, Real.log_zero, mul_zero, add_zero]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    norm_num
    linarith
  · have hderiv_mono : MonotoneOn lsiGapDeriv (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · intro t ht
        exact (hasDerivAt_lsiGapDeriv (by linarith [ht.1]) ht.2).continuousAt.continuousWithinAt
      · rw [interior_Ico]
        intro t ht
        exact (hasDerivAt_lsiGapDeriv (by linarith [ht.1]) ht.2).differentiableAt.differentiableWithinAt
      · rw [interior_Ico]
        intro t ht
        rw [(hasDerivAt_lsiGapDeriv (by linarith [ht.1]) ht.2).deriv]
        have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have hsq_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t2
        have hsq_le : Real.sqrt (1 - t ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_one]; nlinarith [sq_nonneg t]
        have hden : (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) ≤ 1 - t ^ 2 := by nlinarith
        have hdiv : 1 / (1 - t ^ 2) ≤ 1 / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) :=
          one_div_le_one_div_of_le (mul_pos h1t2 hsq_pos) hden
        linarith
    have hgap_mono : MonotoneOn lsiGap (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · intro t ht
        exact (hasDerivAt_lsiGap (by linarith [ht.1]) ht.2).continuousAt.continuousWithinAt
      · rw [interior_Ico]
        intro t ht
        exact (hasDerivAt_lsiGap (by linarith [ht.1]) ht.2).differentiableAt.differentiableWithinAt
      · rw [interior_Ico]
        intro t ht
        rw [(hasDerivAt_lsiGap (by linarith [ht.1]) ht.2).deriv]
        have h0 : lsiGapDeriv 0 = 0 := by simp [lsiGapDeriv]
        rw [← h0]
        exact hderiv_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
    rw [← lsiGap_zero]
    exact hgap_mono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hlt1⟩ hu0

/-- **1-Bit Gross Log-Sobolev Inequality**:
    For all `a, b : ℝ`, `η((a^2 + b^2) / 2) - ½ (η(a^2) + η(b^2)) ≤ (a - b)^2 / 2`. -/
theorem gross_lsi_one_bit (a b : ℝ) :
    eta ((a ^ 2 + b ^ 2) / 2) - (eta (a ^ 2) + eta (b ^ 2)) / 2 ≤ (a - b) ^ 2 / 2 := by
  have hstep : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ x →
      eta ((x ^ 2 + y ^ 2) / 2) - (eta (x ^ 2) + eta (y ^ 2)) / 2 ≤ (x - y) ^ 2 / 2 := by
    intro x y hx hy hyx
    set m := (x ^ 2 + y ^ 2) / 2
    by_cases hm : m = 0
    · have hm0 : (x ^ 2 + y ^ 2) / 2 = 0 := hm
      have hx0 : x = 0 := by nlinarith
      have hy0 : y = 0 := by nlinarith
      subst hx0; subst hy0; simp [eta, m]
    · have hm_pos : 0 < m := lt_of_le_of_ne (by positivity) (Ne.symm hm)
      have hxy_ne : x ^ 2 + y ^ 2 ≠ 0 := by
        have : 0 < (x ^ 2 + y ^ 2) / 2 := hm_pos
        linarith
      set u := (x ^ 2 - y ^ 2) / (2 * m)
      have hu0 : 0 ≤ u := div_nonneg (by nlinarith) (by positivity)
      have hu1 : u ≤ 1 := by
        rw [div_le_one (by positivity)]
        dsimp [m]; nlinarith [sq_nonneg y]
      have h1pu : 1 + u = x ^ 2 / m := by
        dsimp [u, m]; field_simp [hxy_ne]; ring
      have h1mu : 1 - u = y ^ 2 / m := by
        dsimp [u, m]; field_simp [hxy_ne]; ring
      have hsqrt : Real.sqrt (1 - u ^ 2) = x * y / m := by
        have h1 : 1 - u ^ 2 = (x * y / m) ^ 2 := by
          calc
            1 - u ^ 2 = (1 + u) * (1 - u) := by ring
            _ = (x ^ 2 / m) * (y ^ 2 / m) := by rw [h1pu, h1mu]
            _ = (x * y / m) ^ 2 := by ring
        rw [h1, Real.sqrt_sq (by positivity)]
      have hgap := lsiGap_nonneg hu0 hu1
      unfold lsiGap at hgap
      rw [hsqrt, h1pu, h1mu] at hgap
      have hmul := mul_le_mul_of_nonneg_left hgap hm_pos.le
      rw [mul_zero] at hmul
      have hlhs_eq :
          m * (1 - x * y / m) = (x - y) ^ 2 / 2 := by
        dsimp [m]; field_simp [hxy_ne]; ring
      have hlog_eq : ∀ z : ℝ,
          m * (z ^ 2 / m * Real.log (z ^ 2 / m)) = z ^ 2 * Real.log (z ^ 2) - z ^ 2 * Real.log m := by
        intro z
        by_cases hz : z = 0
        · subst hz; simp
        · have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
          rw [Real.log_div hz2 hm_pos.ne']
          field_simp [hm_pos.ne']
      have hrhs_eq :
          m * ((x ^ 2 / m * Real.log (x ^ 2 / m) + y ^ 2 / m * Real.log (y ^ 2 / m)) / 2) =
            eta m - (eta (x ^ 2) + eta (y ^ 2)) / 2 := by
        have h1 := hlog_eq x
        have h2 := hlog_eq y
        unfold eta
        have hdist :
            m * ((x ^ 2 / m * Real.log (x ^ 2 / m) + y ^ 2 / m * Real.log (y ^ 2 / m)) / 2) =
              (m * (x ^ 2 / m * Real.log (x ^ 2 / m)) + m * (y ^ 2 / m * Real.log (y ^ 2 / m))) / 2 := by
          ring
        rw [hdist, h1, h2]
        dsimp [m]
        ring
      have hdist_sub :
          m * (1 - x * y / m - (x ^ 2 / m * Real.log (x ^ 2 / m) + y ^ 2 / m * Real.log (y ^ 2 / m)) / 2) =
            m * (1 - x * y / m) -
              m * ((x ^ 2 / m * Real.log (x ^ 2 / m) + y ^ 2 / m * Real.log (y ^ 2 / m)) / 2) := by
        ring
      rw [hdist_sub, hlhs_eq, hrhs_eq] at hmul
      linarith
  have habs : (|a| - |b|) ^ 2 ≤ (a - b) ^ 2 := by
    have h : a * b ≤ |a| * |b| := by
      rw [← abs_mul]; exact le_abs_self _
    have hsqa : |a| ^ 2 = a ^ 2 := sq_abs a
    have hsqb : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith
  rcases le_total |b| |a| with hba | hab
  · have h := hstep |a| |b| (abs_nonneg a) (abs_nonneg b) hba
    simp only [sq_abs] at h
    linarith
  · have h := hstep |b| |a| (abs_nonneg b) (abs_nonneg a) hab
    simp only [sq_abs] at h
    have heq : (b ^ 2 + a ^ 2) / 2 = (a ^ 2 + b ^ 2) / 2 := by ring
    have heq2 : eta (b ^ 2) + eta (a ^ 2) = eta (a ^ 2) + eta (b ^ 2) := by ring
    have heq3 : (|b| - |a|) ^ 2 = (|a| - |b|) ^ 2 := by ring
    rw [heq, heq2, heq3] at h
    linarith

/-- Sharpened 1-bit entropy decrement bound via 1-bit Gross LSI (`2 I_i` instead of `4 I_i`):
    `Δ_i(f) ≤ H(B_i | T_i) + 2 I_i(f)`. -/
theorem entropyDecrement_le_condBitEntropy_add_two_influence {n : ℕ}
    (i : Fin (n + 1)) (f : Cube (n + 1) → ℝ) :
    entropyDecrement i f ≤ condBitEntropy i f + 2 * influence i f := by
  rw [entropyDecrement_eq_condBitEntropy_add_pinMutualInfo,
    influence_eq_sum_fourierCoeff_sq, sum_finset_mem_split i, mul_sum]
  gcongr
  unfold pinMutualInfo
  refine sum_le_sum fun S _ => ?_
  have h := gross_lsi_one_bit
    (fourierCoeff f (liftSet i S) + fourierCoeff f (insert i (liftSet i S)))
    (fourierCoeff f (liftSet i S) - fourierCoeff f (insert i (liftSet i S)))
  have h1 : ((fourierCoeff f (liftSet i S) + fourierCoeff f (insert i (liftSet i S))) ^ 2 +
      (fourierCoeff f (liftSet i S) - fourierCoeff f (insert i (liftSet i S))) ^ 2) / 2 =
      (fourierCoeff f (liftSet i S)) ^ 2 + (fourierCoeff f (insert i (liftSet i S))) ^ 2 := by ring
  have h2 : ((fourierCoeff f (liftSet i S) + fourierCoeff f (insert i (liftSet i S))) -
      (fourierCoeff f (liftSet i S) - fourierCoeff f (insert i (liftSet i S)))) ^ 2 / 2 =
      2 * (fourierCoeff f (insert i (liftSet i S))) ^ 2 := by ring
  rw [h1, h2] at h
  exact h

/-- `Φ`-entropy functional `Ent(v^2) = 𝔼[v^2 log(v^2)] - 𝔼[v^2] log(𝔼[v^2])
    = η(𝔼[v^2]) - 𝔼[η(v^2)]`. -/
noncomputable def phiEntropy {m : ℕ} (v : Cube m → ℝ) : ℝ :=
  eta (expect (fun x => (v x) ^ 2)) - expect (fun x => eta ((v x) ^ 2))

/-- Elementary Gibbs / log-sum inequality for `t ≥ 0`, `q > 0`: `t log(t / q) ≥ t - q`,
    rewritten in `eta` form: `η(t) + t log q ≤ q - t`. -/
lemma log_sum_pointwise {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) :
    t - q ≤ t * Real.log t - t * Real.log q := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hq htpos)
    have hmul := mul_le_mul_of_nonneg_left h ht
    rw [Real.log_div hq.ne' htpos.ne'] at hmul
    have hrhs : t * (q / t - 1) = q - t := by field_simp [htpos.ne']
    linarith

/-- One-bit tensorization of `Φ`-entropy (log-sum convexity):
    for `h₀, h₁ ≥ 0`, `Ent₁(𝔼 h₀, 𝔼 h₁) ≤ 𝔼[Ent₁(h₀, h₁)]`. -/
lemma phiEntropy_one_bit_jensen {m : ℕ} {h₀ h₁ : Cube m → ℝ}
    (hh₀ : ∀ x, 0 ≤ h₀ x) (hh₁ : ∀ x, 0 ≤ h₁ x) :
    eta ((expect h₀ + expect h₁) / 2) - (eta (expect h₀) + eta (expect h₁)) / 2 ≤
      expect (fun x => eta ((h₀ x + h₁ x) / 2) - (eta (h₀ x) + eta (h₁ x)) / 2) := by
  set A := expect h₀
  set B := expect h₁
  set M := (A + B) / 2
  have hA0 : 0 ≤ A := expect_nonneg hh₀
  have hB0 : 0 ≤ B := expect_nonneg hh₁
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · have h0zero : ∀ x, h₀ x = 0 := by
      intro x
      have hsum0 : ∑ y : Cube m, h₀ y = 0 := by
        have : A = (∑ y : Cube m, h₀ y) / (2 : ℝ) ^ m := rfl
        rw [← hAeq] at this
        have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h2] at this
        linarith
      have hle := single_le_sum (fun y _ => hh₀ y) (mem_univ x)
      linarith [hh₀ x]
    have hsimp : ∀ x, eta ((h₀ x + h₁ x) / 2) - (eta (h₀ x) + eta (h₁ x)) / 2 =
        h₁ x * (Real.log 2 / 2) := by
      intro x
      rw [h0zero x, zero_add, eta_zero, zero_add]
      unfold eta
      by_cases hx : h₁ x = 0
      · rw [hx]; simp
      · rw [Real.log_div hx (by norm_num : (2 : ℝ) ≠ 0)]; ring
    have hlhs : eta ((A + B) / 2) - (eta A + eta B) / 2 = B * (Real.log 2 / 2) := by
      rw [← hAeq, zero_add, eta_zero, zero_add]
      unfold eta
      by_cases hB : B = 0
      · rw [hB]; simp
      · rw [Real.log_div hB (by norm_num : (2 : ℝ) ≠ 0)]; ring
    rw [hlhs, expect_congr hsimp, expect_mul_const]
  · rcases eq_or_lt_of_le hB0 with hBeq | hBpos
    · have h1zero : ∀ x, h₁ x = 0 := by
        intro x
        have hsum0 : ∑ y : Cube m, h₁ y = 0 := by
          have : B = (∑ y : Cube m, h₁ y) / (2 : ℝ) ^ m := rfl
          rw [← hBeq] at this
          have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [h2] at this
          linarith
        have hle := single_le_sum (fun y _ => hh₁ y) (mem_univ x)
        linarith [hh₁ x]
      have hsimp : ∀ x, eta ((h₀ x + h₁ x) / 2) - (eta (h₀ x) + eta (h₁ x)) / 2 =
          h₀ x * (Real.log 2 / 2) := by
        intro x
        rw [h1zero x, add_zero, eta_zero, add_zero]
        unfold eta
        by_cases hx : h₀ x = 0
        · rw [hx]; simp
        · rw [Real.log_div hx (by norm_num : (2 : ℝ) ≠ 0)]; ring
      have hlhs : eta ((A + B) / 2) - (eta A + eta B) / 2 = A * (Real.log 2 / 2) := by
        rw [← hBeq, add_zero, eta_zero, add_zero]
        unfold eta
        by_cases hA : A = 0
        · rw [hA]; simp
        · rw [Real.log_div hA (by norm_num : (2 : ℝ) ≠ 0)]; ring
      rw [hlhs, expect_congr hsimp, expect_mul_const]
    · have hMpos : 0 < M := by dsimp [M]; linarith
      have hpt : ∀ x : Cube m,
          (h₀ x - ((h₀ x + h₁ x) / 2) * A / M) / 2 + (h₁ x - ((h₀ x + h₁ x) / 2) * B / M) / 2 ≤
            (eta ((h₀ x + h₁ x) / 2) - (eta (h₀ x) + eta (h₁ x)) / 2) -
              (h₀ x * (Real.log A - Real.log M) / 2 + h₁ x * (Real.log B - Real.log M) / 2) := by
        intro x
        set mx := (h₀ x + h₁ x) / 2
        have hmx_def : mx = (h₀ x + h₁ x) / 2 := rfl
        by_cases hmx : mx = 0
        · have hx0 : h₀ x = 0 := by linarith [hh₀ x, hh₁ x]
          have hx1 : h₁ x = 0 := by linarith [hh₀ x, hh₁ x]
          simp [mx, hx0, hx1]
        · have hmx_pos : 0 < mx := lt_of_le_of_ne (by linarith [hh₀ x, hh₁ x]) (Ne.symm hmx)
          have hq0 : 0 < mx * A / M := div_pos (mul_pos hmx_pos hApos) hMpos
          have hq1 : 0 < mx * B / M := div_pos (mul_pos hmx_pos hBpos) hMpos
          have hg0 := log_sum_pointwise (hh₀ x) hq0
          have hg1 := log_sum_pointwise (hh₁ x) hq1
          rw [Real.log_div (mul_pos hmx_pos hApos).ne' hMpos.ne',
            Real.log_mul hmx_pos.ne' hApos.ne'] at hg0
          rw [Real.log_div (mul_pos hmx_pos hBpos).ne' hMpos.ne',
            Real.log_mul hmx_pos.ne' hBpos.ne'] at hg1
          unfold eta
          have hcomb : (h₀ x + h₁ x) * Real.log mx = 2 * mx * Real.log mx := by
            rw [hmx_def]; ring
          linarith
      have hexp := expect_mono hpt
      have hlhs0 : expect (fun x =>
          (h₀ x - ((h₀ x + h₁ x) / 2) * A / M) / 2 +
            (h₁ x - ((h₀ x + h₁ x) / 2) * B / M) / 2) = 0 := by
        rw [expect_add, expect_div_const, expect_div_const, expect_sub, expect_sub]
        have hM_avg : expect (fun x => (h₀ x + h₁ x) / 2) = M := by
          rw [expect_div_const, expect_add]
        have hm1 : expect (fun x => (h₀ x + h₁ x) / 2 * A / M) = A := by
          rw [expect_div_const, expect_mul_const, hM_avg]
          field_simp [hMpos.ne']
        have hm2 : expect (fun x => (h₀ x + h₁ x) / 2 * B / M) = B := by
          rw [expect_div_const, expect_mul_const, hM_avg]
          field_simp [hMpos.ne']
        rw [hm1, hm2]
        change (A - A) / 2 + (B - B) / 2 = 0
        ring
      have hrhs_eq : expect (fun x =>
          (eta ((h₀ x + h₁ x) / 2) - (eta (h₀ x) + eta (h₁ x)) / 2) -
            (h₀ x * (Real.log A - Real.log M) / 2 + h₁ x * (Real.log B - Real.log M) / 2)) =
          expect (fun x => eta ((h₀ x + h₁ x) / 2) - (eta (h₀ x) + eta (h₁ x)) / 2) -
            (eta M - (eta A + eta B) / 2) := by
        rw [expect_sub, expect_add, expect_div_const, expect_div_const,
          expect_mul_const, expect_mul_const]
        congr 1
        unfold eta
        change A * (Real.log A - Real.log M) / 2 + B * (Real.log B - Real.log M) / 2 =
          -M * Real.log M - (-A * Real.log A + -B * Real.log B) / 2
        dsimp [M]
        ring
      rw [hlhs0, hrhs_eq] at hexp
      linarith

/-- **Hypercube Gross Log-Sobolev Inequality**:
    For every `m : ℕ` and `v : Cube m → ℝ`, `Ent(v^2) ≤ 2 I(v)`. -/
theorem gross_lsi : ∀ {m : ℕ} (v : Cube m → ℝ), phiEntropy v ≤ 2 * totalInfluence v
  | 0, v => by
    have hconst : ∀ x : Cube 0, v x = v (fun i => i.elim0) := by
      intro x; congr 1; ext i; exact i.elim0
    unfold phiEntropy
    have h1 : expect (fun x : Cube 0 => (v x) ^ 2) = (v (fun i => i.elim0)) ^ 2 := by
      rw [expect_congr (fun x => by rw [hconst x]), expect_const]
    have h2 : expect (fun x : Cube 0 => eta ((v x) ^ 2)) = eta ((v (fun i => i.elim0)) ^ 2) := by
      rw [expect_congr (fun x => by rw [hconst x]), expect_const]
    rw [h1, h2, sub_self]
    exact mul_nonneg (by norm_num) (totalInfluence_nonneg v)
  | m + 1, v => by
    set v₀ := restrictBit 0 false v
    set v₁ := restrictBit 0 true v
    have hsplit : phiEntropy v =
        (phiEntropy v₀ + phiEntropy v₁) / 2 +
          (eta ((expect (fun x => (v₀ x) ^ 2) + expect (fun x => (v₁ x) ^ 2)) / 2) -
            (eta (expect (fun x => (v₀ x) ^ 2)) + eta (expect (fun x => (v₁ x) ^ 2))) / 2) := by
      unfold phiEntropy
      have h1 : expect (fun x => (v x) ^ 2) =
          (expect (fun x => (v₀ x) ^ 2) + expect (fun x => (v₁ x) ^ 2)) / 2 :=
        expect_split 0 (fun x => (v x) ^ 2)
      have h2 : expect (fun x => eta ((v x) ^ 2)) =
          (expect (fun x => eta ((v₀ x) ^ 2)) + expect (fun x => eta ((v₁ x) ^ 2))) / 2 :=
        expect_split 0 (fun x => eta ((v x) ^ 2))
      rw [h1, h2]; ring
    have hjensen := phiEntropy_one_bit_jensen (h₀ := fun x => (v₀ x) ^ 2)
      (h₁ := fun x => (v₁ x) ^ 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    have h1bit : expect (fun x => eta (((v₀ x) ^ 2 + (v₁ x) ^ 2) / 2) -
        (eta ((v₀ x) ^ 2) + eta ((v₁ x) ^ 2)) / 2) ≤ 2 * influence 0 v := by
      have hle : expect (fun x => eta (((v₀ x) ^ 2 + (v₁ x) ^ 2) / 2) -
          (eta ((v₀ x) ^ 2) + eta ((v₁ x) ^ 2)) / 2) ≤
          expect (fun x => (v₀ x - v₁ x) ^ 2 / 2) :=
        expect_mono fun x => gross_lsi_one_bit (v₀ x) (v₁ x)
      have hI0 : influence 0 v = expect (fun x => (v₀ x - v₁ x) ^ 2 / 4) := by
        unfold influence
        rw [expect_split 0]
        have hfalse : ∀ x : Cube m,
            restrictBit 0 false (fun y => (deriv 0 v y) ^ 2) x = (v₀ x - v₁ x) ^ 2 / 4 := by
          intro x
          unfold restrictBit deriv
          dsimp only
          have hflip : flipCoord (Fin.insertNth 0 false x) 0 = Fin.insertNth 0 true x := by
            ext j
            refine Fin.cases ?_ ?_ j
            · simp [flipCoord]
            · intro k; simp [flipCoord]
          rw [hflip]; dsimp [v₀, v₁, restrictBit]; ring
        have htrue : ∀ x : Cube m,
            restrictBit 0 true (fun y => (deriv 0 v y) ^ 2) x = (v₀ x - v₁ x) ^ 2 / 4 := by
          intro x
          unfold restrictBit deriv
          dsimp only
          have hflip : flipCoord (Fin.insertNth 0 true x) 0 = Fin.insertNth 0 false x := by
            ext j
            refine Fin.cases ?_ ?_ j
            · simp [flipCoord]
            · intro k; simp [flipCoord]
          rw [hflip]; dsimp [v₀, v₁, restrictBit]; ring
        rw [expect_congr hfalse, expect_congr htrue]
        ring
      have hmul2 : expect (fun x => (v₀ x - v₁ x) ^ 2 / 2) = 2 * influence 0 v := by
        rw [hI0, ← expect_const_mul]
        exact expect_congr fun x => by ring
      linarith
    have ih₀ := gross_lsi v₀
    have ih₁ := gross_lsi v₁
    have hI := totalInfluence_split 0 v
    linarith

/-! ### Master Conditioning Inequality -/

/-- Combine subsets `S ⊆ Fin m` and `T ⊆ Fin k` into `Fin (m + k)`. -/
def joinSet {m k : ℕ} (S : Finset (Fin m)) (T : Finset (Fin k)) : Finset (Fin (m + k)) :=
  S.map (Fin.castAddEmb k) ∪ T.map (Fin.natAddEmb m)

lemma disjoint_joinSet {m k : ℕ} (S : Finset (Fin m)) (T : Finset (Fin k)) :
    Disjoint (S.map (Fin.castAddEmb k)) (T.map (Fin.natAddEmb m)) := by
  rw [Finset.disjoint_left]
  intro u hu hv
  simp only [mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at hu hv
  rcases hu with ⟨a, _, rfl⟩
  rcases hv with ⟨b, _, h⟩
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

/-- Equivalence `Finset (Fin m) × Finset (Fin k) ≃ Finset (Fin (m + k))`. -/
def splitBlockFinsetEquiv (m k : ℕ) :
    Finset (Fin m) × Finset (Fin k) ≃ Finset (Fin (m + k)) where
  toFun p := joinSet p.1 p.2
  invFun U :=
    (univ.filter (fun i : Fin m => Fin.castAdd k i ∈ U),
      univ.filter (fun j : Fin k => Fin.natAdd m j ∈ U))
  left_inv := by
    rintro ⟨S, T⟩
    ext1
    · ext i
      simp only [mem_filter, mem_univ, true_and, joinSet, mem_union, mem_map,
        Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      constructor
      · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
        · exact (Fin.castAdd_injective m k h) ▸ ha
        · have hv := congrArg Fin.val h; simp at hv; omega
      · intro hi; exact Or.inl ⟨i, hi, rfl⟩
    · ext j
      simp only [mem_filter, mem_univ, true_and, joinSet, mem_union, mem_map,
        Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      constructor
      · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
        · have hv := congrArg Fin.val h; simp at hv; omega
        · exact (Fin.natAdd_injective k m h) ▸ hb
      · intro hj; exact Or.inr ⟨j, hj, rfl⟩
  right_inv := by
    intro U
    ext u
    simp only [joinSet, mem_union, mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply,
      mem_filter, mem_univ, true_and]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) u
    · constructor
      · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
        · exact (Fin.castAdd_injective m k h) ▸ ha
        · have hv := congrArg Fin.val h; simp at hv; omega
      · intro hi; exact Or.inl ⟨i, hi, rfl⟩
    · constructor
      · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
        · have hv := congrArg Fin.val h; simp at hv; omega
        · exact (Fin.natAdd_injective k m h) ▸ hb
      · intro hj; exact Or.inr ⟨j, hj, rfl⟩

/-- Equivalence `Cube m × Cube k ≃ Cube (m + k)` via `Fin.append`. -/
def splitBlockCubeEquiv (m k : ℕ) : Cube m × Cube k ≃ Cube (m + k) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd k i), fun j => z (Fin.natAdd m j))
  left_inv := by
    rintro ⟨x, y⟩
    ext1
    · ext i; simp [Fin.append_left]
    · ext j; simp [Fin.append_right]
  right_inv := by
    intro z
    ext u
    refine Fin.addCases (fun i => ?_) (fun j => ?_) u
    · simp [Fin.append_left]
    · simp [Fin.append_right]

lemma walsh_joinSet_append {m k : ℕ} (S : Finset (Fin m)) (T : Finset (Fin k))
    (x : Cube m) (y : Cube k) :
    walsh (joinSet S T) (Fin.append x y) = walsh S x * walsh T y := by
  unfold walsh joinSet
  rw [prod_union (disjoint_joinSet S T), prod_map, prod_map]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    simp [Fin.append_left]
  · refine prod_congr rfl fun j _ => ?_
    simp [Fin.append_right]

lemma expect_block {m k : ℕ} (F : Cube (m + k) → ℝ) :
    expect F = expect (fun x : Cube m => expect (fun y : Cube k => F (Fin.append x y))) := by
  unfold expect
  rw [← Fintype.sum_equiv (splitBlockCubeEquiv m k) (fun p => F (splitBlockCubeEquiv m k p)) F
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [splitBlockCubeEquiv, Equiv.coe_fn_mk, ← sum_div, div_div, ← pow_add, add_comm k m]

/-- Block Fourier factorization: `F̂(S ⊕ T) = (x ↦ f̂_x(T))̂(S)`. -/
lemma fourierCoeff_joinSet {m k : ℕ} (F : Cube (m + k) → ℝ)
    (S : Finset (Fin m)) (T : Finset (Fin k)) :
    fourierCoeff F (joinSet S T) =
      fourierCoeff (fun x : Cube m => fourierCoeff (fun y : Cube k => F (Fin.append x y)) T) S := by
  unfold fourierCoeff
  rw [expect_block]
  refine expect_congr fun x => ?_
  rw [← expect_mul_const]
  refine expect_congr fun y => ?_
  rw [walsh_joinSet_append]
  ring

/-- Slice function `f_x(y) = F(x, y)`. -/
def sliceBlock {m k : ℕ} (F : Cube (m + k) → ℝ) (x : Cube m) : Cube k → ℝ :=
  fun y => F (Fin.append x y)

/-- Total influence of the `X`-block coordinates: `I_X(F) = ∑_{i : Fin m} I_i(F)`. -/
noncomputable def blockInfluenceX {m k : ℕ} (F : Cube (m + k) → ℝ) : ℝ :=
  ∑ i : Fin m, influence (Fin.castAdd k i) F

/-- Marginal `Y`-frequency weight `p_Y(T) = ∑_{S ⊆ [m]} F̂(S ⊕ T)^2`. -/
noncomputable def marginalYWeight {m k : ℕ} (F : Cube (m + k) → ℝ) (T : Finset (Fin k)) : ℝ :=
  ∑ S : Finset (Fin m), (fourierCoeff F (joinSet S T)) ^ 2

/-- Cut entropy decrement `Δ(F; B, C) := H(F) - 𝔼_Y[H(F_Y)] - 𝔼_X[H(F_X)]`. -/
noncomputable def cutDelta {m k : ℕ} (F : Cube (m + k) → ℝ) : ℝ :=
  fourierEntropy F
    - expect (fun y : Cube k => fourierEntropy (fun x : Cube m => F (Fin.append x y)))
    - expect (fun x : Cube m => fourierEntropy (fun y : Cube k => F (Fin.append x y)))

/-- Left-block spectral mass `∑_{S ≠ ∅, T} F̂(S, T)^2 = 𝔼_Y[Var(F_Y)]`. -/
noncomputable def cutLeftMass {m k : ℕ} (F : Cube (m + k) → ℝ) : ℝ :=
  ∑ S ∈ univ.erase ∅, ∑ T : Finset (Fin k), (fourierCoeff F (joinSet S T)) ^ 2

/-- Cross-cut spectral mass `c_u^{cross}(F; B, C) := ∑_{S ≠ ∅, T ≠ ∅} F̂(S, T)^2`. -/
noncomputable def cutCrossMass {m k : ℕ} (F : Cube (m + k) → ℝ) : ℝ :=
  ∑ S ∈ univ.erase ∅, ∑ T ∈ univ.erase ∅, (fourierCoeff F (joinSet S T)) ^ 2

/-- Kullback–Leibler divergence `D_KL(w ‖ s) := ∑_{w_i ≠ 0} w_i log(w_i / s_i)`. -/
noncomputable def klDiv {ι : Type*} [Fintype ι] (w s : ι → ℝ) : ℝ :=
  ∑ i : ι, if w i = 0 then 0 else w i * Real.log (w i / s i)

/-- Gibbs' inequality: `D_KL(w ‖ s) ≥ 0` for probability distributions `w, s` with `supp(w) ⊆ supp(s)`. -/
lemma klDiv_nonneg {ι : Type*} [Fintype ι] {w s : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hs0 : ∀ i, 0 ≤ s i)
    (hw1 : ∑ i, w i = 1) (hs1 : ∑ i, s i = 1)
    (habs : ∀ i, w i ≠ 0 → 0 < s i) :
    0 ≤ klDiv w s := by
  unfold klDiv
  have hterm : ∀ i : ι, w i - s i ≤ if w i = 0 then 0 else w i * Real.log (w i / s i) := by
    intro i
    by_cases hwi : w i = 0
    · rw [if_pos hwi, hwi, zero_sub]; linarith [hs0 i]
    · rw [if_neg hwi]
      have hwpos : 0 < w i := lt_of_le_of_ne (hw0 i) (Ne.symm hwi)
      have hspos : 0 < s i := habs i hwi
      have hlog := Real.log_le_sub_one_of_pos (div_pos hspos hwpos)
      rw [Real.log_div hspos.ne' hwpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hwpos.le
      have h1 : w i * (s i / w i - 1) = s i - w i := by field_simp [hwpos.ne']
      rw [h1] at hmul
      rw [Real.log_div hwpos.ne' hspos.ne']
      linarith
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hterm i
  rw [sum_sub_distrib, hw1, hs1, sub_self] at hsum
  exact hsum


lemma fourierCoeff_joinSet_expect {m k : ℕ} (F : Cube (m + k) → ℝ)
    (S : Finset (Fin m)) (T : Finset (Fin k)) :
    fourierCoeff F (joinSet S T) =
      expect (fun x : Cube m => expect (fun y : Cube k => F (Fin.append x y) * (walsh S x * walsh T y))) := by
  rw [fourierCoeff_joinSet]; unfold fourierCoeff
  refine expect_congr fun x => ?_
  rw [← expect_mul_const]; exact expect_congr fun y => by ring


/-- Helper: `influence`, `totalInfluence`, and `fourierEntropy` are invariant under `Fin.cast`. -/
lemma influence_cast {n m : ℕ} (h : m = n) (i : Fin m) (f : Cube m → ℝ) :
    influence (Fin.cast h i) (fun z : Cube n => f (z ∘ Fin.cast h)) = influence i f := by
  subst h; rfl

lemma totalInfluence_cast {n m : ℕ} (h : m = n) (f : Cube m → ℝ) :
    totalInfluence (fun z : Cube n => f (z ∘ Fin.cast h)) = totalInfluence f := by
  subst h; rfl

lemma fourierEntropy_cast {n m : ℕ} (h : m = n) (f : Cube m → ℝ) :
    fourierEntropy (fun z : Cube n => f (z ∘ Fin.cast h)) = fourierEntropy f := by
  subst h; rfl


/-! ## Part I: Gross Log-Sobolev (Fourier Form) & Exact Hypercube Edge Isoperimetry -/

/-- Fourier-spectrum form of the Hypercube Gross Log-Sobolev Inequality (`FEI.gross_lsi`):
    `Ent(h^2) ≤ 2 ∑_S |S| ĥ(S)^2` for every real-valued `h : Cube m → ℝ`. -/
theorem gross_lsi_fourier {m : ℕ} (h : Cube m → ℝ) :
    phiEntropy h ≤ 2 * ∑ S : Finset (Fin m), (S.card : ℝ) * (fourierCoeff h S) ^ 2 := by
  rw [← totalInfluence_eq_sum_card_mul_sq]
  exact gross_lsi h

/-- Elementary inequality `η(u) ≤ 1 - u` for `u ∈ [0, 1]`. -/
lemma eta_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : eta u ≤ 1 - u := by
  rcases eq_or_lt_of_le hu0 with rfl | hupos
  · simp [eta]
  · have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hupos)
    rw [Real.log_div one_ne_zero hupos.ne', Real.log_one, zero_sub] at h
    have hmul := mul_le_mul_of_nonneg_left h hupos.le
    have h1 : u * (1 / u - 1) = 1 - u := by field_simp [hupos.ne']
    rw [h1] at hmul
    unfold eta
    linarith

/-- Auxiliary 1D function for 1-bit edge isoperimetry:
    `f(u) = (1 + u) log(1 + u) + (1 - u) log(1 - u) - (2 log 2) u`. -/
private noncomputable def isoGap (u : ℝ) : ℝ :=
  (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - 2 * Real.log 2 * u

private lemma hasDerivAt_isoGap {u : ℝ} (hu0 : -1 < u) (hu1 : u < 1) :
    HasDerivAt isoGap (Real.log (1 + u) - Real.log (1 - u) - 2 * Real.log 2) u := by
  have h1u : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have hp : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
  have hm : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have h1 := hp.fun_mul (hp.log h1u.ne')
  have h2 := hm.fun_mul (hm.log h1mu.ne')
  have h3 : HasDerivAt (fun t : ℝ => 2 * Real.log 2 * t) (2 * Real.log 2) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.log 2)
  refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_
  field_simp [h1u.ne', h1mu.ne']
  ring

private lemma continuous_isoGap : Continuous isoGap := by
  unfold isoGap
  have hc1 : Continuous (fun u : ℝ => (1 + u) * Real.log (1 + u)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have hc2 : Continuous (fun u : ℝ => (1 - u) * Real.log (1 - u)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hc3 : Continuous (fun u : ℝ => 2 * Real.log 2 * u) :=
    continuous_const.mul continuous_id
  exact (hc1.add hc2).sub hc3

/-- 1-bit isoperimetry inequality: `(1 + u) log(1 + u) + (1 - u) log(1 - u) ≤ (2 log 2) u`
    for all `u ∈ [0, 1]`. -/
lemma one_bit_isoperimetry_gap {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) ≤ 2 * Real.log 2 * u := by
  suffices h : isoGap u ≤ 0 by unfold isoGap at h; linarith
  have hlog4 : 2 * Real.log 2 = Real.log 4 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]; norm_num
  rcases le_total u (3 / 5 : ℝ) with hle | hge
  · have hanti : AntitoneOn isoGap (Set.Icc 0 (3 / 5 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (3 / 5 : ℝ))
      · exact continuous_isoGap.continuousOn
      · rw [interior_Icc]
        intro t ht
        exact (hasDerivAt_isoGap (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hasDerivAt_isoGap (by linarith [ht.1]) (by linarith [ht.2])).deriv, hlog4]
        have h1t : 0 < 1 + t := by linarith [ht.1]
        have h1mt : 0 < 1 - t := by linarith [ht.2]
        rw [← Real.log_div h1t.ne' h1mt.ne']
        have hrat : (1 + t) / (1 - t) ≤ 4 := by
          rw [div_le_iff₀ h1mt]; linarith [ht.2]
        have hlog_le : Real.log ((1 + t) / (1 - t)) ≤ Real.log 4 :=
          Real.log_le_log (div_pos h1t h1mt) hrat
        linarith
    have h0 : isoGap 0 = 0 := by simp [isoGap]
    rw [← h0]
    exact hanti ⟨le_rfl, by norm_num⟩ ⟨hu0, hle⟩ hu0
  · have hmono : MonotoneOn isoGap (Set.Icc (3 / 5 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (3 / 5 : ℝ) 1)
      · exact continuous_isoGap.continuousOn
      · rw [interior_Icc]
        intro t ht
        exact (hasDerivAt_isoGap (by linarith [ht.1]) ht.2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hasDerivAt_isoGap (by linarith [ht.1]) ht.2).deriv, hlog4]
        have h1t : 0 < 1 + t := by linarith [ht.1]
        have h1mt : 0 < 1 - t := by linarith [ht.2]
        rw [← Real.log_div h1t.ne' h1mt.ne']
        have hrat : (4 : ℝ) ≤ (1 + t) / (1 - t) := by
          rw [le_div_iff₀ h1mt]; linarith [ht.1]
        have hlog_le : Real.log 4 ≤ Real.log ((1 + t) / (1 - t)) :=
          Real.log_le_log (by norm_num) hrat
        linarith
    have h1 : isoGap 1 = 0 := by
      unfold isoGap
      norm_num
    rw [← h1]
    exact hmono ⟨hge, hu1⟩ ⟨by norm_num, le_rfl⟩ hu1

/-- Midpoint `η`-gap for 1-bit edge isoperimetry:
    `2 η((a + b) / 2) - η(a) - η(b) ≤ (log 2) |a - b|` for all `a, b ≥ 0`. -/
lemma eta_midpoint_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * eta ((a + b) / 2) - eta a - eta b ≤ Real.log 2 * |a - b| := by
  have hordered : ∀ x y : ℝ, 0 ≤ y → y ≤ x →
      2 * eta ((x + y) / 2) - eta x - eta y ≤ Real.log 2 * (x - y) := by
    intro x y hy hyx
    set m := (x + y) / 2
    by_cases hm : m = 0
    · have hx0 : x = 0 := by dsimp [m] at hm; linarith
      have hy0 : y = 0 := by dsimp [m] at hm; linarith
      subst hx0; subst hy0; rw [hm]; simp [eta]
    · have hm_pos : 0 < m := lt_of_le_of_ne (by dsimp [m]; linarith) (Ne.symm hm)
      have hm_ne : x + y ≠ 0 := by dsimp [m] at hm_pos; linarith
      set u := (x - y) / (2 * m)
      have hu0 : 0 ≤ u := div_nonneg (by linarith) (by positivity)
      have hu1 : u ≤ 1 := by
        rw [div_le_one (by positivity)]; dsimp [m]; linarith
      have hx_eq : x = m * (1 + u) := by dsimp [u, m]; field_simp [hm_ne]; ring
      have hy_eq : y = m * (1 - u) := by dsimp [u, m]; field_simp [hm_ne]; ring
      have hsub_eq : x - y = 2 * m * u := by rw [hx_eq, hy_eq]; ring
      have h1pu : 0 ≤ 1 + u := by linarith
      have h1mu : 0 ≤ 1 - u := by linarith
      have h_eta_x : eta x = m * eta (1 + u) + (1 + u) * eta m := by
        rw [hx_eq]; exact eta_mul hm_pos.le h1pu
      have h_eta_y : eta y = m * eta (1 - u) + (1 - u) * eta m := by
        rw [hy_eq]; exact eta_mul hm_pos.le h1mu
      have hlhs : 2 * eta m - eta x - eta y =
          m * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) := by
        rw [h_eta_x, h_eta_y]; unfold eta; ring
      have hgap := one_bit_isoperimetry_gap hu0 hu1
      have hmul := mul_le_mul_of_nonneg_left hgap hm_pos.le
      rw [hlhs, hsub_eq]
      linarith
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (by linarith)]
    exact hordered a b hb hba
  · rw [abs_of_nonpos (by linarith)]
    have h := hordered b a ha hab
    have hadd : (b + a) / 2 = (a + b) / 2 := by ring
    rw [hadd] at h
    linarith

lemma expect_le_one_of_isBoolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    expect f ≤ 1 := by
  calc
    expect f ≤ expect (fun _ : Cube n => (1 : ℝ)) :=
      expect_mono fun x => by rcases hf x with h | h <;> linarith
    _ = 1 := expect_const 1

lemma neg_one_le_expect_of_isBoolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    -1 ≤ expect f := by
  calc
    (-1 : ℝ) = expect (fun _ : Cube n => (-1 : ℝ)) := (expect_const (-1)).symm
    _ ≤ expect f := expect_mono fun x => by rcases hf x with h | h <;> linarith

/-- **Exact Hypercube Edge Isoperimetry**:
    For every Boolean `f : Cube n → ℝ` with `p := (1 - 𝔼[f]) / 2 = ℙ(f = -1)`,
    `2 η(p) ≤ (log 2) I(f)` (equivalently `I(f) ≥ 2 p log₂(1 / p)`). -/
theorem hypercube_edge_isoperimetry :
    ∀ {n : ℕ} {f : Cube n → ℝ} (_ : IsBoolean f),
      2 * eta ((1 - expect f) / 2) ≤ Real.log 2 * totalInfluence f
  | 0, f, hf => by
      have hconst : ∀ x : Cube 0, f x = f Fin.elim0 := fun x => by
        congr 1; ext i; exact Fin.elim0 i
      have hexp : expect f = f Fin.elim0 := by
        rw [expect_congr hconst, expect_const]
      rw [hexp]
      rcases hf Fin.elim0 with h | h
      · rw [h]; norm_num [eta]
        exact mul_nonneg (Real.log_nonneg (by norm_num)) (totalInfluence_nonneg f)
      · rw [h]; norm_num [eta]
        exact mul_nonneg (Real.log_nonneg (by norm_num)) (totalInfluence_nonneg f)
  | n + 1, f, hf => by
      set f₀ := restrictBit 0 false f
      set f₁ := restrictBit 0 true f
      have hf₀ : IsBoolean f₀ := fun x => hf _
      have hf₁ : IsBoolean f₁ := fun x => hf _
      set p₀ := (1 - expect f₀) / 2
      set p₁ := (1 - expect f₁) / 2
      have hp₀_ge : 0 ≤ p₀ := by
        have h := expect_le_one_of_isBoolean hf₀; dsimp [p₀]; linarith
      have hp₁_ge : 0 ≤ p₁ := by
        have h := expect_le_one_of_isBoolean hf₁; dsimp [p₁]; linarith
      have hp_eq : (1 - expect f) / 2 = (p₀ + p₁) / 2 := by
        have hs := expect_split 0 f
        dsimp [p₀, p₁, f₀, f₁]; linarith
      have hI0 : |p₀ - p₁| ≤ influence 0 f := by
        have hsub : p₀ - p₁ = expect (fun x : Cube n => (f₁ x - f₀ x) / 2) := by
          rw [expect_div_const, expect_sub]; dsimp [p₀, p₁]; ring
        have hpt_abs : ∀ x : Cube n, |(f₁ x - f₀ x) / 2| = ((f₁ x - f₀ x) / 2) ^ 2 := by
          intro x
          rcases hf₀ x with h0 | h0 <;> rcases hf₁ x with h1 | h1 <;> rw [h0, h1] <;> norm_num
        have habs_le : |expect (fun x : Cube n => (f₁ x - f₀ x) / 2)| ≤
            expect (fun x : Cube n => |(f₁ x - f₀ x) / 2|) := by
          unfold expect
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
          exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
        have hI0_eq : influence 0 f = expect (fun x : Cube n => ((f₁ x - f₀ x) / 2) ^ 2) := by
          unfold influence
          rw [expect_split 0 (fun z => (deriv 0 f z) ^ 2)]
          have hfalse : ∀ x : Cube n,
              (deriv 0 f (Fin.insertNth 0 false x)) ^ 2 = ((f₁ x - f₀ x) / 2) ^ 2 := by
            intro x; unfold deriv
            have hflip : flipCoord (Fin.insertNth 0 false x) 0 = Fin.insertNth 0 true x := by
              ext j; refine Fin.cases (by simp [flipCoord]) (fun k => by simp [flipCoord]) j
            rw [hflip]; dsimp [f₀, f₁, restrictBit]; ring
          have htrue : ∀ x : Cube n,
              (deriv 0 f (Fin.insertNth 0 true x)) ^ 2 = ((f₁ x - f₀ x) / 2) ^ 2 := by
            intro x; unfold deriv
            have hflip : flipCoord (Fin.insertNth 0 true x) 0 = Fin.insertNth 0 false x := by
              ext j; refine Fin.cases (by simp [flipCoord]) (fun k => by simp [flipCoord]) j
            rw [hflip]; dsimp [f₀, f₁, restrictBit]
          have h1 : expect (restrictBit 0 false fun z => (deriv 0 f z) ^ 2) =
              expect (fun x : Cube n => ((f₁ x - f₀ x) / 2) ^ 2) := expect_congr hfalse
          have h2 : expect (restrictBit 0 true fun z => (deriv 0 f z) ^ 2) =
              expect (fun x : Cube n => ((f₁ x - f₀ x) / 2) ^ 2) := expect_congr htrue
          rw [h1, h2]; ring
        rw [hsub, hI0_eq, ← expect_congr hpt_abs]
        exact habs_le
      have ih₀ : 2 * eta p₀ ≤ Real.log 2 * totalInfluence f₀ := hypercube_edge_isoperimetry hf₀
      have ih₁ : 2 * eta p₁ ≤ Real.log 2 * totalInfluence f₁ := hypercube_edge_isoperimetry hf₁
      have hgap := eta_midpoint_gap hp₀_ge hp₁_ge
      have hIsplit : totalInfluence f = influence 0 f + (totalInfluence f₀ + totalInfluence f₁) / 2 :=
        totalInfluence_split 0 f
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hI0_mul : Real.log 2 * |p₀ - p₁| ≤ Real.log 2 * influence 0 f :=
        mul_le_mul_of_nonneg_left hI0 hlog2
      have hlog_split : Real.log 2 * totalInfluence f =
          Real.log 2 * influence 0 f + (Real.log 2 * totalInfluence f₀ + Real.log 2 * totalInfluence f₁) / 2 := by
        rw [hIsplit]; ring
      rw [hp_eq]
      linarith

/-! ## Part II: Universal 8-Line Gross-LSI Cut Theorem (coordinate-cut form) -/

/-- Total influence of the `Y`-block coordinates: `I_Y(F) = ∑_{j : Fin k} I_{m+j}(F)`. -/
noncomputable def blockInfRight {m k : ℕ} (F : Cube (m + k) → ℝ) : ℝ :=
  ∑ j : Fin k, influence (Fin.natAdd m j) F

/-- Right-block influence restricted to nonempty left frequencies:
    `I_Y(F; W_X ≠ ∅) = ∑_{S ≠ ∅, T} |T| F̂(S, T)^2`. -/
noncomputable def blockInfRightNonempty {m k : ℕ} (F : Cube (m + k) → ℝ) : ℝ :=
  ∑ S ∈ univ.erase ∅, ∑ T : Finset (Fin k), (T.card : ℝ) * (fourierCoeff F (joinSet S T)) ^ 2

/-- Left-block influence restricted to nonempty right frequencies:
    `I_X(F; W_Y ≠ ∅) = ∑_{T ≠ ∅, S} |S| F̂(S, T)^2`. -/
noncomputable def blockInfLeftNonempty {m k : ℕ} (F : Cube (m + k) → ℝ) : ℝ :=
  ∑ T ∈ univ.erase ∅, ∑ S : Finset (Fin m), (S.card : ℝ) * (fourierCoeff F (joinSet S T)) ^ 2

lemma blockInfluenceX_add_blockInfRight {m k : ℕ} (F : Cube (m + k) → ℝ) :
    blockInfluenceX F + blockInfRight F = totalInfluence F := by
  unfold blockInfluenceX blockInfRight totalInfluence
  rw [Fin.sum_univ_add]

lemma blockInfluenceX_eq_sum_card {m k : ℕ} (F : Cube (m + k) → ℝ) :
    blockInfluenceX F =
      ∑ T : Finset (Fin k), ∑ S : Finset (Fin m), (S.card : ℝ) * (fourierCoeff F (joinSet S T)) ^ 2 := by
  unfold blockInfluenceX
  have h1 : ∀ i : Fin m, influence (Fin.castAdd k i) F =
      ∑ S : Finset (Fin m), ∑ T : Finset (Fin k),
        if i ∈ S then (fourierCoeff F (joinSet S T)) ^ 2 else 0 := by
    intro i
    rw [influence_eq_sum_fourierCoeff_sq, sum_filter,
      ← Fintype.sum_equiv (splitBlockFinsetEquiv m k)
        (fun p => if Fin.castAdd k i ∈ joinSet p.1 p.2 then (fourierCoeff F (joinSet p.1 p.2)) ^ 2 else 0)
        (fun U => if Fin.castAdd k i ∈ U then (fourierCoeff F U) ^ 2 else 0)
        (fun _ => rfl),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
    have hmem : Fin.castAdd k i ∈ joinSet S T ↔ i ∈ S := by
      simp only [joinSet, mem_union, mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      constructor
      · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
        · exact (Fin.castAdd_injective m k h) ▸ ha
        · have hv := congrArg Fin.val h; simp at hv; omega
      · intro hi; exact Or.inl ⟨i, hi, rfl⟩
    simp only [hmem]
  simp_rw [h1]
  rw [sum_comm]
  trans ∑ S : Finset (Fin m), ∑ T : Finset (Fin k), (S.card : ℝ) * (fourierCoeff F (joinSet S T)) ^ 2
  · refine sum_congr rfl fun S _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hfilt : (univ.filter (fun i : Fin m => i ∈ S)) = S := by ext i; simp
    rw [hfilt]
  · exact sum_comm

lemma blockInfRight_eq_sum_card {m k : ℕ} (F : Cube (m + k) → ℝ) :
    blockInfRight F =
      ∑ S : Finset (Fin m), ∑ T : Finset (Fin k), (T.card : ℝ) * (fourierCoeff F (joinSet S T)) ^ 2 := by
  unfold blockInfRight
  have h1 : ∀ j : Fin k, influence (Fin.natAdd m j) F =
      ∑ S : Finset (Fin m), ∑ T : Finset (Fin k),
        if j ∈ T then (fourierCoeff F (joinSet S T)) ^ 2 else 0 := by
    intro j
    rw [influence_eq_sum_fourierCoeff_sq, sum_filter,
      ← Fintype.sum_equiv (splitBlockFinsetEquiv m k)
        (fun p => if Fin.natAdd m j ∈ joinSet p.1 p.2 then (fourierCoeff F (joinSet p.1 p.2)) ^ 2 else 0)
        (fun U => if Fin.natAdd m j ∈ U then (fourierCoeff F U) ^ 2 else 0)
        (fun _ => rfl),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
    have hmem : Fin.natAdd m j ∈ joinSet S T ↔ j ∈ T := by
      simp only [joinSet, mem_union, mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      constructor
      · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
        · have hv := congrArg Fin.val h; simp at hv; omega
        · exact (Fin.natAdd_injective k m h) ▸ hb
      · intro hj; exact Or.inr ⟨j, hj, rfl⟩
    simp only [hmem]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hfilt : (univ.filter (fun j : Fin k => j ∈ T)) = T := by ext j; simp
  rw [hfilt]

lemma blockInfRightNonempty_le {m k : ℕ} (F : Cube (m + k) → ℝ) :
    blockInfRightNonempty F ≤ blockInfRight F := by
  rw [blockInfRight_eq_sum_card, ← add_sum_erase _ _ (mem_univ ∅)]
  unfold blockInfRightNonempty
  have h0 : 0 ≤ ∑ T : Finset (Fin k), (T.card : ℝ) * (fourierCoeff F (joinSet ∅ T)) ^ 2 :=
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

lemma cutLeftMass_le_blockInfluenceX {m k : ℕ} (F : Cube (m + k) → ℝ) :
    cutLeftMass F ≤ blockInfluenceX F := by
  rw [blockInfluenceX_eq_sum_card, sum_comm, ← add_sum_erase _ _ (mem_univ ∅)]
  unfold cutLeftMass
  simp only [card_empty, Nat.cast_zero, zero_mul, sum_const_zero, zero_add]
  refine sum_le_sum fun S hS => sum_le_sum fun T _ => ?_
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hS))
  nlinarith [sq_nonneg (fourierCoeff F (joinSet S T))]

/-- Core 1-slice Gross-LSI + `η`-bound for any real function `h : Cube m → ℝ`:
    `η((𝔼 h)^2) - 𝔼[η(h^2)] ≤ 2 I(h) + b + (if s = 0 then 0 else b log s)`,
    where `s = 𝔼[h^2]` and `b = s - (𝔼 h)^2 = Var(h)`. -/
lemma slice_eta_gap_le_gross_lsi {m : ℕ} (h : Cube m → ℝ) :
    let a := (expect h) ^ 2
    let s := expect (fun x => (h x) ^ 2)
    let b := s - a
    eta a - expect (fun x => eta ((h x) ^ 2)) ≤
      2 * totalInfluence h + b + (if s = 0 then 0 else b * Real.log s) := by
  intro a s b
  have hs0 : 0 ≤ s := expect_nonneg fun _ => sq_nonneg _
  have ha0 : 0 ≤ a := sq_nonneg _
  have ha_le_s : a ≤ s := by
    have hvar : 0 ≤ expect (fun x => (h x - expect h) ^ 2) := expect_nonneg fun _ => sq_nonneg _
    have hexp : expect (fun x => (h x - expect h) ^ 2) = s - a := by
      have hpt : ∀ x, (h x - expect h) ^ 2 = (h x) ^ 2 - 2 * expect h * h x + (expect h) ^ 2 :=
        fun x => by ring
      rw [expect_congr hpt, expect_add, expect_sub, expect_const_mul, expect_const]
      dsimp [s, a]; ring
    linarith
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  by_cases hs : s = 0
  · have ha_eq0 : a = 0 := by linarith
    have hb_eq0 : b = 0 := by dsimp [b]; linarith
    have hzero : ∀ x : Cube m, (h x) ^ 2 = 0 := by
      intro x
      have hsum0 : ∑ y : Cube m, (h y) ^ 2 = 0 := by
        have hdef : s = (∑ y : Cube m, (h y) ^ 2) / (2 : ℝ) ^ m := rfl
        rw [hs] at hdef
        have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h2] at hdef
        linarith
      have hle := single_le_sum (fun y _ => sq_nonneg (h y)) (mem_univ x)
      linarith [sq_nonneg (h x)]
    rw [if_pos hs, ha_eq0, hb_eq0, eta_zero, expect_congr (fun x => by rw [hzero x, eta_zero]),
      expect_const, sub_zero, add_zero, add_zero]
    exact mul_nonneg (by norm_num) (totalInfluence_nonneg h)
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    rw [if_neg hs]
    have hlsi := gross_lsi h
    unfold phiEntropy at hlsi
    have hdiff_le : eta a - eta s ≤ b + b * Real.log s := by
      have hu0 : 0 ≤ a / s := div_nonneg ha0 hs_pos.le
      have hu1 : a / s ≤ 1 := (div_le_one hs_pos).mpr ha_le_s
      have hsplit : eta a = s * eta (a / s) + (a / s) * eta s := by
        have h1 : a = s * (a / s) := by field_simp [hs_pos.ne']
        conv_lhs => rw [h1]
        exact eta_mul hs_pos.le hu0
      have heta_u := eta_le_one_sub hu0 hu1
      have hmul := mul_le_mul_of_nonneg_left heta_u hs_pos.le
      have hsm : s * (1 - a / s) = b := by dsimp [b]; field_simp [hs_pos.ne']
      have hcoeff : (a / s - 1) * eta s = b * Real.log s := by
        unfold eta; dsimp [b]; field_simp [hs_pos.ne']; ring
      rw [hsplit]
      linarith
    linarith

/-- Subadditivity of joint `η`-entropy for any nonnegative matrix `c : α × β → ℝ`
    with total mass `Q = ∑_{a, b} c a b > 0`:
    `∑_a ∑_b η(c a b) ≤ ∑_a η(∑_b c a b) + ∑_b η(∑_a c a b) - η(Q)`. -/
lemma joint_eta_subadditive {α β : Type*} [Fintype α] [Fintype β]
    {c : α → β → ℝ} (hc : ∀ a b, 0 ≤ c a b)
    (hQ : 0 < ∑ a : α, ∑ b : β, c a b) :
    ∑ a : α, ∑ b : β, eta (c a b) ≤
      (∑ a : α, eta (∑ b : β, c a b)) + (∑ b : β, eta (∑ a : α, c a b)) -
        eta (∑ a : α, ∑ b : β, c a b) := by
  set Q := ∑ a : α, ∑ b : β, c a b
  let p : α → ℝ := fun a => ∑ b : β, c a b
  let b_marg : β → ℝ := fun b => ∑ a : α, c a b
  let q_j : α × β → ℝ := fun ab => c ab.1 ab.2 / Q
  let q_p : α × β → ℝ := fun ab => (p ab.1 / Q) * (b_marg ab.2 / Q)
  have hkl : 0 ≤ klDiv q_j q_p := by
    apply klDiv_nonneg
    · intro ab; exact div_nonneg (hc ab.1 ab.2) hQ.le
    · intro ab
      exact mul_nonneg (div_nonneg (sum_nonneg fun _ _ => hc _ _) hQ.le)
        (div_nonneg (sum_nonneg fun _ _ => hc _ _) hQ.le)
    · rw [Fintype.sum_prod_type]
      dsimp [q_j]; simp_rw [← sum_div]; exact div_self hQ.ne'
    · rw [Fintype.sum_prod_type]
      dsimp [q_p]
      simp_rw [← mul_sum, ← sum_mul, ← sum_div]
      have hp1 : ∑ a : α, p a = Q := rfl
      have hb1 : ∑ b : β, b_marg b = Q := sum_comm
      rw [hp1, hb1, div_self hQ.ne', one_mul]
    · intro ab hne
      have hcab_pos : 0 < c ab.1 ab.2 := by
        have h0 : c ab.1 ab.2 ≠ 0 := by
          intro h0; apply hne; dsimp [q_j]; rw [h0, zero_div]
        exact lt_of_le_of_ne (hc ab.1 ab.2) (Ne.symm h0)
      have hp_pos : 0 < p ab.1 := lt_of_lt_of_le hcab_pos
        (single_le_sum (fun b _ => hc ab.1 b) (mem_univ ab.2))
      have hb_pos : 0 < b_marg ab.2 := lt_of_lt_of_le hcab_pos
        (single_le_sum (fun a _ => hc a ab.2) (mem_univ ab.1))
      exact mul_pos (div_pos hp_pos hQ) (div_pos hb_pos hQ)
  have hQ_kl : Q * klDiv q_j q_p =
      (∑ a : α, eta (p a)) + (∑ b : β, eta (b_marg b)) - eta Q -
        ∑ a : α, ∑ b : β, eta (c a b) := by
    unfold klDiv
    rw [Fintype.sum_prod_type, mul_sum]
    have hterm : ∀ a : α, Q * (∑ b : β, if q_j (a, b) = 0 then 0 else q_j (a, b) * Real.log (q_j (a, b) / q_p (a, b))) =
        ∑ b : β, (if c a b = 0 then 0 else
          c a b * Real.log (c a b) - c a b * Real.log (p a) - c a b * Real.log (b_marg b) + c a b * Real.log Q) := by
      intro a
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      by_cases hcab : c a b = 0
      · have hq0 : q_j (a, b) = 0 := by dsimp [q_j]; rw [hcab, zero_div]
        rw [if_pos hq0, if_pos hcab, mul_zero]
      · have hcab_pos : 0 < c a b := lt_of_le_of_ne (hc a b) (Ne.symm hcab)
        have hq_pos : 0 < q_j (a, b) := div_pos hcab_pos hQ
        have hp_pos : 0 < p a := lt_of_lt_of_le hcab_pos
          (single_le_sum (fun b' _ => hc a b') (mem_univ b))
        have hb_pos : 0 < b_marg b := lt_of_lt_of_le hcab_pos
          (single_le_sum (fun a' _ => hc a' b) (mem_univ a))
        rw [if_neg hq_pos.ne', if_neg hcab]
        have hqp_eq : q_j (a, b) / q_p (a, b) = (c a b * Q) / (p a * b_marg b) := by
          dsimp [q_j, q_p]; field_simp [hQ.ne', hp_pos.ne', hb_pos.ne']
        have hQmul : Q * q_j (a, b) = c a b := by dsimp [q_j]; field_simp [hQ.ne']
        rw [← mul_assoc, hQmul, hqp_eq,
          Real.log_div (mul_pos hcab_pos hQ).ne' (mul_pos hp_pos hb_pos).ne',
          Real.log_mul hcab_pos.ne' hQ.ne',
          Real.log_mul hp_pos.ne' hb_pos.ne']
        ring
    simp_rw [hterm]
    have hsplit : ∀ a : α, ∑ b : β, (if c a b = 0 then 0 else
        c a b * Real.log (c a b) - c a b * Real.log (p a) - c a b * Real.log (b_marg b) + c a b * Real.log Q) =
        (∑ b : β, -eta (c a b)) - (p a * Real.log (p a)) - (∑ b : β, c a b * Real.log (b_marg b)) +
          p a * Real.log Q := by
      intro a
      have hpt : ∀ b : β, (if c a b = 0 then 0 else
          c a b * Real.log (c a b) - c a b * Real.log (p a) - c a b * Real.log (b_marg b) + c a b * Real.log Q) =
          -eta (c a b) - c a b * Real.log (p a) - c a b * Real.log (b_marg b) + c a b * Real.log Q := by
        intro b
        by_cases hcab : c a b = 0
        · rw [if_pos hcab, hcab]; simp [eta]
        · rw [if_neg hcab]; unfold eta; ring
      simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← sum_mul]
      rfl
    simp_rw [hsplit]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
    have h1 : ∑ a : α, ∑ b : β, -eta (c a b) = -∑ a : α, ∑ b : β, eta (c a b) := by
      simp_rw [sum_neg_distrib]
    have h2 : ∑ a : α, p a * Real.log (p a) = -∑ a : α, eta (p a) := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun a _ => by unfold eta; ring
    have h3 : ∑ a : α, ∑ b : β, c a b * Real.log (b_marg b) = -∑ b : β, eta (b_marg b) := by
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_mul]; unfold eta; dsimp [b_marg]; ring
    have h4 : ∑ a : α, p a * Real.log Q = -eta Q := by
      rw [← sum_mul]; unfold eta; dsimp [p, Q]; ring
    rw [h1, h2, h3, h4]
    ring
  have hQkl0 : 0 ≤ Q * klDiv q_j q_p := mul_nonneg hQ.le hkl
  linarith

/-- **Universal 8-Line Gross-LSI Cut Theorem (coordinate-cut KL form)**:
    For every Boolean `F : Cube (m + k) → ℝ` with `Q := cutLeftMass F > 0`,
    `Δ(F) ≤ 2 I_X(F) + 2 I_Y(F; W_X ≠ ∅) + Q (1 - D_KL(w ‖ s))`,
    where `s(T) = ∑_S F̂(S, T)^2` and `w(T) = (∑_{S ≠ ∅} F̂(S, T)^2) / Q`. -/
theorem gross_lsi_cut_kl_bound {m k : ℕ} {F : Cube (m + k) → ℝ} (hF : IsBoolean F)
    (hQ : 0 < cutLeftMass F) :
    let Q := cutLeftMass F
    let s : Finset (Fin k) → ℝ := marginalYWeight F
    let w : Finset (Fin k) → ℝ :=
      fun T => (∑ S ∈ univ.erase ∅, (fourierCoeff F (joinSet S T)) ^ 2) / Q
    cutDelta F ≤
      2 * blockInfluenceX F + 2 * blockInfRightNonempty F + Q * (1 - klDiv w s) := by
  intro Q s w
  let c : {S : Finset (Fin m) // S ≠ ∅} → Finset (Fin k) → ℝ :=
    fun S T => (fourierCoeff F (joinSet S.1 T)) ^ 2
  have hc_nonneg : ∀ S T, 0 ≤ c S T := fun _ _ => sq_nonneg _
  have hsum_c : ∑ S : {S : Finset (Fin m) // S ≠ ∅}, ∑ T : Finset (Fin k), c S T = Q := by
    dsimp [Q, cutLeftMass, c]
    rw [← sum_attach (univ.erase (∅ : Finset (Fin m)))]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun S => by simp)
      (fun S => ∑ T, (fourierCoeff F (joinSet S.1 T)) ^ 2)
      (fun S => ∑ T, (fourierCoeff F (joinSet S.1 T)) ^ 2) (fun _ => rfl)
  -- Step 1: Joint entropy subadditivity on S ≠ ∅
  have hsubadd := joint_eta_subadditive hc_nonneg (hsum_c.symm ▸ hQ)
  rw [hsum_c] at hsubadd
  let p : Finset (Fin m) → ℝ := fun S => ∑ T : Finset (Fin k), (fourierCoeff F (joinSet S T)) ^ 2
  let b : Finset (Fin k) → ℝ := fun T => ∑ S ∈ univ.erase ∅, (fourierCoeff F (joinSet S T)) ^ 2
  have hsub1 : ∑ S : {S : Finset (Fin m) // S ≠ ∅}, ∑ T : Finset (Fin k), eta (c S T) =
      ∑ S ∈ univ.erase ∅, ∑ T : Finset (Fin k), eta ((fourierCoeff F (joinSet S T)) ^ 2) := by
    rw [← sum_attach (univ.erase (∅ : Finset (Fin m)))]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun S => by simp) _ _ (fun _ => rfl)
  have hsub2 : ∑ S : {S : Finset (Fin m) // S ≠ ∅}, eta (∑ T : Finset (Fin k), c S T) =
      ∑ S ∈ univ.erase ∅, eta (p S) := by
    rw [← sum_attach (univ.erase (∅ : Finset (Fin m)))]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun S => by simp) _ _ (fun _ => rfl)
  have hsub3 : ∀ T : Finset (Fin k), ∑ S : {S : Finset (Fin m) // S ≠ ∅}, c S T = b T := by
    intro T; dsimp [b, c]
    rw [← sum_attach (univ.erase (∅ : Finset (Fin m)))]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun S => by simp) _ _ (fun _ => rfl)
  simp_rw [hsub3] at hsubadd
  rw [hsub1, hsub2] at hsubadd
  -- Step 2: Term (I) via X-Gross-LSI on h_T(x) = f̂_x(T)
  have hterm1 : (∑ T : Finset (Fin k), eta ((fourierCoeff F (joinSet ∅ T)) ^ 2)) -
      expect (fun x : Cube m => fourierEntropy (fun y : Cube k => F (Fin.append x y))) ≤
      2 * blockInfluenceX F + Q + ∑ T : Finset (Fin k), if s T = 0 then 0 else b T * Real.log (s T) := by
    unfold fourierEntropy
    rw [expect_sum, ← sum_sub_distrib]
    have hpt : ∀ T : Finset (Fin k),
        eta ((fourierCoeff F (joinSet ∅ T)) ^ 2) -
          expect (fun x : Cube m => eta ((fourierCoeff (fun y : Cube k => F (Fin.append x y)) T) ^ 2)) ≤
        2 * totalInfluence (fun x : Cube m => fourierCoeff (fun y : Cube k => F (Fin.append x y)) T) +
          b T + (if s T = 0 then 0 else b T * Real.log (s T)) := by
      intro T
      let hT : Cube m → ℝ := fun x => fourierCoeff (fun y : Cube k => F (Fin.append x y)) T
      have ha_eq : (expect hT) ^ 2 = (fourierCoeff F (joinSet ∅ T)) ^ 2 := by
        rw [fourierCoeff_joinSet F ∅ T, fourierCoeff_empty]
      have hs_eq : expect (fun x => (hT x) ^ 2) = s T := by
        rw [← parseval hT]; dsimp [s, marginalYWeight]
        refine sum_congr rfl fun S _ => ?_; rw [fourierCoeff_joinSet F S T]
      have hb_eq : s T - (fourierCoeff F (joinSet ∅ T)) ^ 2 = b T := by
        dsimp [s, marginalYWeight, b]
        rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin m)))]; ring
      have hslice := slice_eta_gap_le_gross_lsi hT
      dsimp only at hslice
      rw [ha_eq, hs_eq, hb_eq] at hslice
      exact hslice
    have hsum := sum_le_sum fun T (_ : T ∈ univ) => hpt T
    simp_rw [sum_add_distrib, ← mul_sum] at hsum
    have hIX : ∑ T : Finset (Fin k),
        totalInfluence (fun x : Cube m => fourierCoeff (fun y : Cube k => F (Fin.append x y)) T) =
        blockInfluenceX F := by
      rw [blockInfluenceX_eq_sum_card]
      refine sum_congr rfl fun T _ => ?_
      rw [totalInfluence_eq_sum_card_mul_sq]
      refine sum_congr rfl fun S _ => ?_
      rw [fourierCoeff_joinSet F S T]
    have hb_sum : ∑ T : Finset (Fin k), b T = Q := by
      dsimp [b, Q, cutLeftMass]; exact sum_comm
    rw [hIX, hb_sum] at hsum
    exact hsum
  -- Step 3: KL identity ∑_T η(b T) - η(Q) + ∑_{s T ≠ 0} b T log(s T) = - Q * klDiv w s
  have hkl_eq : (∑ T : Finset (Fin k), eta (b T)) - eta Q +
      (∑ T : Finset (Fin k), if s T = 0 then 0 else b T * Real.log (s T)) =
      -(Q * klDiv w s) := by
    have hb_sum : ∑ T : Finset (Fin k), b T = Q := by dsimp [b, Q, cutLeftMass]; exact sum_comm
    have hQ_eta : eta Q = ∑ T : Finset (Fin k), -(b T * Real.log Q) := by
      rw [sum_neg_distrib, ← sum_mul, hb_sum]; unfold eta; ring
    rw [hQ_eta, ← sum_sub_distrib, ← sum_add_distrib]
    unfold klDiv
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun T _ => ?_
    have hb0 : 0 ≤ b T := sum_nonneg fun _ _ => sq_nonneg _
    have hs_ge_b : b T ≤ s T := by
      dsimp [s, marginalYWeight, b]
      rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin m)))]
      linarith [sq_nonneg (fourierCoeff F (joinSet ∅ T))]
    by_cases hbT : b T = 0
    · have hw0 : w T = 0 := by dsimp [w]; change b T / Q = 0; rw [hbT, zero_div]
      rw [hbT, eta_zero, if_pos hw0]
      split_ifs <;> ring
    · have hb_pos : 0 < b T := lt_of_le_of_ne hb0 (Ne.symm hbT)
      have hs_pos : 0 < s T := lt_of_lt_of_le hb_pos hs_ge_b
      have hw_pos : 0 < w T := div_pos hb_pos hQ
      rw [if_neg hs_pos.ne', if_neg hw_pos.ne']
      have hw_eq : w T = b T / Q := rfl
      have hQw : Q * w T = b T := by rw [hw_eq, mul_div_cancel₀ _ hQ.ne']
      rw [← mul_assoc, hQw, hw_eq, Real.log_div hw_pos.ne' hs_pos.ne',
        Real.log_div hb_pos.ne' hQ.ne']
      unfold eta; ring
  -- Step 4: Term (II) via Y-Gross-LSI on g_S(y) = f̂_y(S)
  have hterm2 : (∑ S ∈ univ.erase ∅, eta (p S)) -
      expect (fun y : Cube k => fourierEntropy (fun x : Cube m => F (Fin.append x y))) ≤
      2 * blockInfRightNonempty F := by
    have hH_ge : expect (fun y : Cube k =>
        ∑ S ∈ univ.erase ∅, eta ((fourierCoeff (fun x : Cube m => F (Fin.append x y)) S) ^ 2)) ≤
        expect (fun y : Cube k => fourierEntropy (fun x : Cube m => F (Fin.append x y))) := by
      refine expect_mono fun y => ?_
      unfold fourierEntropy
      rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin m)))]
      have hη0 : 0 ≤ eta ((fourierCoeff (fun x : Cube m => F (Fin.append x y)) ∅) ^ 2) := by
        apply eta_nonneg (sq_nonneg _)
        rw [fourierCoeff_empty]
        have hby : IsBoolean (fun x : Cube m => F (Fin.append x y)) := fun x => hF _
        have hle := expect_le_one_of_isBoolean hby
        have hge := neg_one_le_expect_of_isBoolean hby
        nlinarith
      linarith
    have hlsi_sum : (∑ S ∈ univ.erase ∅, eta (p S)) -
        expect (fun y : Cube k =>
          ∑ S ∈ univ.erase ∅, eta ((fourierCoeff (fun x : Cube m => F (Fin.append x y)) S) ^ 2)) ≤
        2 * blockInfRightNonempty F := by
      rw [expect_sum, ← sum_sub_distrib]
      have hpt : ∀ S ∈ univ.erase (∅ : Finset (Fin m)),
          eta (p S) - expect (fun y : Cube k => eta ((fourierCoeff (fun x : Cube m => F (Fin.append x y)) S) ^ 2)) ≤
          2 * ∑ T : Finset (Fin k), (T.card : ℝ) * (fourierCoeff F (joinSet S T)) ^ 2 := by
        intro S _
        let gS : Cube k → ℝ := fun y => fourierCoeff (fun x : Cube m => F (Fin.append x y)) S
        have hgS_fc : ∀ T : Finset (Fin k), fourierCoeff gS T = fourierCoeff F (joinSet S T) := by
          intro T
          rw [fourierCoeff_joinSet_expect]
          unfold fourierCoeff gS
          trans expect (fun y : Cube k => expect (fun x : Cube m => F (Fin.append x y) * (walsh S x * walsh T y)))
          · refine expect_congr fun y => ?_
            unfold fourierCoeff
            rw [← expect_mul_const]; exact expect_congr fun x => by ring
          · unfold expect
            rw [← sum_div, ← sum_div, div_div, div_div,
              mul_comm ((2 : ℝ) ^ k) ((2 : ℝ) ^ m)]
            congr 1; exact sum_comm
        have hp_eq : p S = expect (fun y : Cube k => (gS y) ^ 2) := by
          rw [← parseval gS]; dsimp [p]
          refine sum_congr rfl fun T _ => by rw [hgS_fc T]
        have hlsi := gross_lsi_fourier gS
        unfold phiEntropy at hlsi
        rw [hp_eq]
        simp_rw [hgS_fc] at hlsi
        exact hlsi
      have hsum := sum_le_sum hpt
      rw [← mul_sum] at hsum
      exact hsum
    linarith
  -- Step 5: Combine everything
  have hHF : fourierEntropy F =
      (∑ T : Finset (Fin k), eta ((fourierCoeff F (joinSet ∅ T)) ^ 2)) +
      ∑ S ∈ univ.erase ∅, ∑ T : Finset (Fin k), eta ((fourierCoeff F (joinSet S T)) ^ 2) := by
    unfold fourierEntropy
    rw [← Fintype.sum_equiv (splitBlockFinsetEquiv m k)
        (fun p => eta ((fourierCoeff F (joinSet p.1 p.2)) ^ 2))
        (fun U => eta ((fourierCoeff F U) ^ 2)) (fun _ => rfl),
      Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin m)))]
  unfold cutDelta
  rw [hHF]
  linarith

/-- **Universal 8-Line Gross-LSI Cut Theorem (coordinate-cut simple form)**:
    For every Boolean `F : Cube (m + k) → ℝ` (no `Q > 0` hypothesis needed):
    `Δ(F) ≤ 3 I_X(F) + 2 I_Y(F; W_X ≠ ∅)`. -/
theorem gross_lsi_cut_bound {m k : ℕ} {F : Cube (m + k) → ℝ} (hF : IsBoolean F) :
    cutDelta F ≤ 3 * blockInfluenceX F + 2 * blockInfRightNonempty F := by
  have hQ0 : 0 ≤ cutLeftMass F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hQ0 with hQeq | hQpos
  · -- When Q = 0, F̂(S, T) = 0 for all S ≠ ∅, so F does not depend on X
    have hcoeff0 : ∀ S ∈ univ.erase (∅ : Finset (Fin m)), ∀ T : Finset (Fin k),
        fourierCoeff F (joinSet S T) = 0 := by
      intro S hS T
      have hsq0 : (fourierCoeff F (joinSet S T)) ^ 2 = 0 := by
        have h1 : (fourierCoeff F (joinSet S T)) ^ 2 ≤
            ∑ T' : Finset (Fin k), (fourierCoeff F (joinSet S T')) ^ 2 :=
          single_le_sum (f := fun T' => (fourierCoeff F (joinSet S T')) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ T)
        have h2 : ∑ T' : Finset (Fin k), (fourierCoeff F (joinSet S T')) ^ 2 ≤ cutLeftMass F :=
          single_le_sum (f := fun S' => ∑ T' : Finset (Fin k), (fourierCoeff F (joinSet S' T')) ^ 2)
            (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hS
        linarith [sq_nonneg (fourierCoeff F (joinSet S T))]
      exact sq_eq_zero_iff.mp hsq0
    have hFx_fc : ∀ (x : Cube m) (T : Finset (Fin k)),
        fourierCoeff (fun y : Cube k => F (Fin.append x y)) T = fourierCoeff F (joinSet ∅ T) := by
      intro x T
      let hT : Cube m → ℝ := fun x' => fourierCoeff (fun y : Cube k => F (Fin.append x' y)) T
      have hinv := walsh_inversion hT x
      rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin m)))] at hinv
      have hrest : ∑ S ∈ univ.erase ∅, fourierCoeff hT S * walsh S x = 0 := by
        refine sum_eq_zero fun S hS => ?_
        have hfc : fourierCoeff hT S = fourierCoeff F (joinSet S T) := (fourierCoeff_joinSet F S T).symm
        rw [hfc, hcoeff0 S hS T, zero_mul]
      rw [hrest, add_zero, walsh_empty, mul_one, ← fourierCoeff_joinSet F ∅ T] at hinv
      exact hinv.symm
    have hDelta0 : cutDelta F ≤ 0 := by
      unfold cutDelta
      have hHF : fourierEntropy F = ∑ T : Finset (Fin k), eta ((fourierCoeff F (joinSet ∅ T)) ^ 2) := by
        unfold fourierEntropy
        rw [← Fintype.sum_equiv (splitBlockFinsetEquiv m k)
            (fun p => eta ((fourierCoeff F (joinSet p.1 p.2)) ^ 2))
            (fun U => eta ((fourierCoeff F U) ^ 2)) (fun _ => rfl),
          Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin m)))]
        have h0 : ∑ S ∈ univ.erase ∅, ∑ T : Finset (Fin k), eta ((fourierCoeff F (joinSet S T)) ^ 2) = 0 :=
          sum_eq_zero fun S hS => sum_eq_zero fun T _ => by rw [hcoeff0 S hS T]; simp [eta]
        rw [h0, add_zero]
      have hHx : expect (fun x : Cube m => fourierEntropy (fun y : Cube k => F (Fin.append x y))) =
          fourierEntropy F := by
        rw [hHF]
        have hpt : ∀ x : Cube m, fourierEntropy (fun y : Cube k => F (Fin.append x y)) =
            ∑ T : Finset (Fin k), eta ((fourierCoeff F (joinSet ∅ T)) ^ 2) := by
          intro x; unfold fourierEntropy
          refine sum_congr rfl fun T _ => by rw [hFx_fc x T]
        rw [expect_congr hpt, expect_const]
      have hHy_ge0 : 0 ≤ expect (fun y : Cube k => fourierEntropy (fun x : Cube m => F (Fin.append x y))) :=
        expect_nonneg fun y => fourierEntropy_nonneg (fun x => hF _)
      linarith
    have hrhs0 : 0 ≤ 3 * blockInfluenceX F + 2 * blockInfRightNonempty F := by
      have h1 : 0 ≤ blockInfluenceX F := sum_nonneg fun _ _ => influence_nonneg _ _
      have h2 : 0 ≤ blockInfRightNonempty F :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      linarith
    linarith
  · have hkl := gross_lsi_cut_kl_bound hF hQpos
    dsimp only at hkl
    set Q := cutLeftMass F
    let s : Finset (Fin k) → ℝ := marginalYWeight F
    let w : Finset (Fin k) → ℝ :=
      fun T => (∑ S ∈ univ.erase ∅, (fourierCoeff F (joinSet S T)) ^ 2) / Q
    have hkl0 : 0 ≤ klDiv w s := by
      apply klDiv_nonneg
      · intro T; exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hQpos.le
      · intro T; exact sum_nonneg fun _ _ => sq_nonneg _
      · dsimp [w]; rw [← sum_div, sum_comm]; exact div_self hQpos.ne'
      · dsimp [s, marginalYWeight]
        rw [sum_comm]
        have hprod : ∑ S : Finset (Fin m), ∑ T : Finset (Fin k), (fourierCoeff F (joinSet S T)) ^ 2 =
            ∑ p : Finset (Fin m) × Finset (Fin k), (fourierCoeff F (joinSet p.1 p.2)) ^ 2 :=
          (Fintype.sum_prod_type (f := fun p : Finset (Fin m) × Finset (Fin k) =>
            (fourierCoeff F (joinSet p.1 p.2)) ^ 2)).symm
        rw [hprod, Fintype.sum_equiv (splitBlockFinsetEquiv m k)
            (fun p => (fourierCoeff F (joinSet p.1 p.2)) ^ 2)
            (fun U => (fourierCoeff F U) ^ 2) (fun _ => rfl)]
        exact parseval_boolean hF
      · intro T hwne
        have hb0 : 0 ≤ ∑ S ∈ univ.erase ∅, (fourierCoeff F (joinSet S T)) ^ 2 :=
          sum_nonneg fun _ _ => sq_nonneg _
        have hbne : (∑ S ∈ univ.erase ∅, (fourierCoeff F (joinSet S T)) ^ 2) ≠ 0 := by
          intro h0; apply hwne; dsimp [w]; rw [h0, zero_div]
        have hb_pos : 0 < ∑ S ∈ univ.erase ∅, (fourierCoeff F (joinSet S T)) ^ 2 :=
          lt_of_le_of_ne hb0 (Ne.symm hbne)
        dsimp [s, marginalYWeight]
        rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin m)))]
        linarith [sq_nonneg (fourierCoeff F (joinSet ∅ T))]
    have hQle : Q ≤ blockInfluenceX F := cutLeftMass_le_blockInfluenceX F
    nlinarith

/-- Helper: swapping the two blocks `Cube (m + k) ≃ Cube (k + m)`. -/
def swapBlockEquiv (m k : ℕ) : Fin (k + m) ≃ Fin (m + k) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin k) (Fin m))).trans finSumFinEquiv

lemma swapBlockEquiv_castAdd {m k : ℕ} (j : Fin k) :
    swapBlockEquiv m k (Fin.castAdd m j) = Fin.natAdd m j := by
  simp [swapBlockEquiv]

lemma swapBlockEquiv_natAdd {m k : ℕ} (i : Fin m) :
    swapBlockEquiv m k (Fin.natAdd k i) = Fin.castAdd k i := by
  simp [swapBlockEquiv]

/-- Coordinate relabeling invariance of `fourierCoeff`, `fourierEntropy`, `influence`, and `totalInfluence`. -/
lemma fourierCoeff_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) (f : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun z : Cube n => f (z ∘ e.symm)) (S.map e.symm.toEmbedding) = fourierCoeff f S := by
  unfold fourierCoeff expect
  congr 1
  let eC : Cube n ≃ Cube n :=
    ⟨fun z => z ∘ e.symm, fun x => x ∘ e,
     fun z => by ext i; simp, fun x => by ext i; simp⟩
  refine Fintype.sum_equiv eC _ _ fun z => ?_
  dsimp [eC]
  congr 1
  unfold walsh
  rw [prod_map]
  refine prod_congr rfl fun i _ => ?_
  simp

lemma fourierEntropy_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) (f : Cube n → ℝ) :
    fourierEntropy (fun z : Cube n => f (z ∘ e.symm)) = fourierEntropy f := by
  unfold fourierEntropy
  let eS : Finset (Fin n) ≃ Finset (Fin n) :=
    ⟨fun S => S.map e.symm.toEmbedding, fun T => T.map e.toEmbedding,
     fun S => by ext i; simp, fun T => by ext i; simp⟩
  refine (Fintype.sum_equiv eS
    (fun S => eta ((fourierCoeff f S) ^ 2))
    (fun T => eta ((fourierCoeff (fun z => f (z ∘ e.symm)) T) ^ 2))
    fun S => by dsimp [eS]; rw [fourierCoeff_comp_equiv]).symm

lemma influence_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) (f : Cube n → ℝ) (v : Fin n) :
    influence v (fun z : Cube n => f (z ∘ e.symm)) = influence (e v) f := by
  unfold influence expect
  congr 1
  let eC : Cube n ≃ Cube n :=
    ⟨fun z => z ∘ e.symm, fun x => x ∘ e,
     fun z => by ext j; simp, fun x => by ext j; simp⟩
  refine Fintype.sum_equiv eC _ _ fun z => ?_
  dsimp [eC, deriv]
  have hflip : (flipCoord z v) ∘ e.symm = flipCoord (z ∘ e.symm) (e v) := by
    ext j
    by_cases hj : j = e v
    · subst hj; simp [flipCoord]
    · have hne : e.symm j ≠ v := fun h => hj (by rw [← h, e.apply_symm_apply])
      simp [flipCoord, hj, hne]
  rw [hflip]

lemma totalInfluence_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) (f : Cube n → ℝ) :
    totalInfluence (fun z : Cube n => f (z ∘ e.symm)) = totalInfluence f := by
  unfold totalInfluence
  exact Fintype.sum_equiv e
    (fun v => influence v (fun z => f (z ∘ e.symm)))
    (fun j => influence j f)
    fun v => influence_comp_equiv e f v

/-- **Symmetrized Universal Gross-LSI Cut Theorem (coordinate-cut form)**:
    For every Boolean `F : Cube (m + k) → ℝ`, `Δ(F) ≤ (5 / 2) I(F)`. -/
theorem gross_lsi_cut_symm {m k : ℕ} {F : Cube (m + k) → ℝ} (hF : IsBoolean F) :
    cutDelta F ≤ (5 / 2 : ℝ) * totalInfluence F := by
  have h1 : cutDelta F ≤ 3 * blockInfluenceX F + 2 * blockInfRight F :=
    (gross_lsi_cut_bound hF).trans (by linarith [blockInfRightNonempty_le F])
  -- Define F' on Cube (k + m) by swapping blocks
  let F' : Cube (k + m) → ℝ := fun w => F (w ∘ (swapBlockEquiv m k).symm)
  have hF' : IsBoolean F' := fun w => hF _
  have hF'_append : ∀ (y : Cube k) (x : Cube m), F' (Fin.append y x) = F (Fin.append x y) := by
    intro y x
    dsimp [F']
    congr 1; ext u
    refine Fin.addCases (fun i => ?_) (fun j => ?_) u
    · have hs : (swapBlockEquiv m k).symm (Fin.castAdd k i) = Fin.natAdd k i :=
        (swapBlockEquiv m k).symm_apply_eq.mpr (swapBlockEquiv_natAdd i).symm
      simp [Function.comp, hs, Fin.append_left, Fin.append_right]
    · have hs : (swapBlockEquiv m k).symm (Fin.natAdd m j) = Fin.castAdd m j :=
        (swapBlockEquiv m k).symm_apply_eq.mpr (swapBlockEquiv_castAdd j).symm
      simp [Function.comp, hs, Fin.append_left, Fin.append_right]
  let e : Fin (m + k) ≃ Fin (m + k) :=
    (finCongr (add_comm m k)).trans (swapBlockEquiv m k)
  have hcast : F' = fun w => (fun z : Cube (m + k) => F (z ∘ e.symm)) (w ∘ Fin.cast (add_comm m k)) := by
    ext w; dsimp [F', e]; rfl
  have hH_eq : fourierEntropy F' = fourierEntropy F := by
    rw [hcast, fourierEntropy_cast (add_comm m k) (fun z : Cube (m + k) => F (z ∘ e.symm)),
      fourierEntropy_comp_equiv]
  have hDelta_eq : cutDelta F' = cutDelta F := by
    unfold cutDelta
    rw [hH_eq]
    have h1eq : (fun x : Cube m => fourierEntropy (fun y : Cube k => F' (Fin.append y x))) =
        fun x : Cube m => fourierEntropy (fun y : Cube k => F (Fin.append x y)) := by
      ext x; congr 1; ext y; exact hF'_append y x
    have h2eq : (fun y : Cube k => fourierEntropy (fun x : Cube m => F' (Fin.append y x))) =
        fun y : Cube k => fourierEntropy (fun x : Cube m => F (Fin.append x y)) := by
      ext y; congr 1; ext x; exact hF'_append y x
    rw [h1eq, h2eq]; ring
  have hInf_eq : blockInfluenceX F' = blockInfRight F ∧ blockInfRight F' = blockInfluenceX F := by
    constructor
    · unfold blockInfluenceX blockInfRight
      refine sum_congr rfl fun j _ => ?_
      have hidx : Fin.castAdd m j = Fin.cast (add_comm m k) (Fin.cast (add_comm k m) (Fin.castAdd m j)) := by
        apply Fin.ext; rfl
      rw [hcast, hidx,
        influence_cast (add_comm m k) (Fin.cast (add_comm k m) (Fin.castAdd m j))
          (fun z : Cube (m + k) => F (z ∘ e.symm)),
        influence_comp_equiv]
      congr 1
      dsimp [e]
      have h1 : (finCongr (add_comm m k)) (Fin.cast (add_comm k m) (Fin.castAdd m j)) = Fin.castAdd m j := by
        apply Fin.ext; rfl
      rw [h1, swapBlockEquiv_castAdd]
    · unfold blockInfRight blockInfluenceX
      refine sum_congr rfl fun i _ => ?_
      have hidx : Fin.natAdd k i = Fin.cast (add_comm m k) (Fin.cast (add_comm k m) (Fin.natAdd k i)) := by
        apply Fin.ext; rfl
      rw [hcast, hidx,
        influence_cast (add_comm m k) (Fin.cast (add_comm k m) (Fin.natAdd k i))
          (fun z : Cube (m + k) => F (z ∘ e.symm)),
        influence_comp_equiv]
      congr 1
      dsimp [e]
      have h1 : (finCongr (add_comm m k)) (Fin.cast (add_comm k m) (Fin.natAdd k i)) = Fin.natAdd k i := by
        apply Fin.ext; rfl
      rw [h1, swapBlockEquiv_natAdd]
  have h2 : cutDelta F ≤ 3 * blockInfRight F + 2 * blockInfluenceX F := by
    rw [← hDelta_eq, ← hInf_eq.1, ← hInf_eq.2]
    exact (gross_lsi_cut_bound hF').trans (by linarith [blockInfRightNonempty_le F'])
  rw [← blockInfluenceX_add_blockInfRight F]
  linarith

/-! ## Part III: Arbitrary Subset Cut & Random-Restriction Entropy Reduction -/

/-- Subcube restriction of `f : Cube n → ℝ` keeping coordinates in `A` free and fixing
    coordinates outside `A` to `z`:
    `(restrictSubcube f A z)(x) = f(if i ∈ A then x i else z i)`.
    Keeping the domain as `Cube n` preserves Fourier entropy and all influences on `A`
    identically while avoiding dimension-cast overhead. -/
def restrictSubcube {n : ℕ} (f : Cube n → ℝ) (A : Finset (Fin n)) (z : Cube n) : Cube n → ℝ :=
  fun x => f (fun i => if i ∈ A then x i else z i)

lemma isBoolean_restrictSubcube {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f)
    (A : Finset (Fin n)) (z : Cube n) : IsBoolean (restrictSubcube f A z) :=
  fun _ => hf _

lemma restrictSubcube_univ {n : ℕ} (f : Cube n → ℝ) (z : Cube n) :
    restrictSubcube f univ z = f := by
  ext x; simp [restrictSubcube]

lemma restrictSubcube_comp {n : ℕ} (f : Cube n → ℝ) (A B : Finset (Fin n)) (z₁ z₂ : Cube n) :
    restrictSubcube (restrictSubcube f A z₁) B z₂ =
      restrictSubcube f (A ∩ B) (fun i => if i ∈ A then z₂ i else z₁ i) := by
  ext x; unfold restrictSubcube; congr 1; ext i
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]

/-- Fourier coefficient of `restrictSubcube f A z` vanishes outside `A`. -/
lemma fourierCoeff_restrictSubcube_eq_zero_of_not_subset {n : ℕ} (f : Cube n → ℝ)
    (A : Finset (Fin n)) (z : Cube n) {S : Finset (Fin n)} (hS : ¬ S ⊆ A) :
    fourierCoeff (restrictSubcube f A z) S = 0 := by
  rw [Finset.not_subset] at hS
  rcases hS with ⟨j, hjS, hjA⟩
  unfold fourierCoeff
  have hneg : expect (fun x : Cube n => restrictSubcube f A z x * walsh S x) =
      -expect (fun x : Cube n => restrictSubcube f A z x * walsh S x) := by
    rw [← expect_neg]
    have hbij : expect (fun x : Cube n => restrictSubcube f A z x * walsh S x) =
        expect (fun x : Cube n => restrictSubcube f A z (flipCoord x j) * walsh S (flipCoord x j)) :=
      (expect_flipCoord j (fun x => restrictSubcube f A z x * walsh S x)).symm
    rw [hbij]
    refine expect_congr fun x => ?_
    have hfix : restrictSubcube f A z (flipCoord x j) = restrictSubcube f A z x := by
      unfold restrictSubcube; congr 1; ext i
      by_cases hi : i ∈ A
      · have hne : i ≠ j := fun h => hjA (h ▸ hi)
        simp [hi, flipCoord, hne]
      · simp [hi]
    rw [hfix, walsh_flipCoord S x j, if_pos hjS]; ring
  linarith

/-- For a block function `F : Cube (m + k) → ℝ`, restricting to the left `m` coordinates
    (`A = univ.map (Fin.castAddEmb k)`) has the exact same Fourier entropy as the `m`-dimensional
    slice `x ↦ F(x, y)`. -/
lemma fourierEntropy_restrictSubcube_left {m k : ℕ} (F : Cube (m + k) → ℝ) (x₀ : Cube m) (y : Cube k) :
    fourierEntropy (restrictSubcube F (univ.map (Fin.castAddEmb k)) (Fin.append x₀ y)) =
      fourierEntropy (fun x : Cube m => F (Fin.append x y)) := by
  set A : Finset (Fin (m + k)) := univ.map (Fin.castAddEmb k)
  let fR := restrictSubcube F A (Fin.append x₀ y)
  have hfR_append : ∀ (x : Cube m) (y' : Cube k), fR (Fin.append x y') = F (Fin.append x y) := by
    intro x y'
    dsimp [fR, restrictSubcube]; congr 1; ext u
    refine Fin.addCases (fun i => ?_) (fun j => ?_) u
    · have hi : Fin.castAdd k i ∈ A := mem_map.mpr ⟨i, mem_univ i, rfl⟩
      simp [hi, Fin.append_left]
    · have hj : Fin.natAdd m j ∉ A := by
        simp only [A, mem_map, Fin.castAddEmb_apply, not_exists, not_and]
        intro i _ h; have hv := congrArg Fin.val h; simp at hv; omega
      simp [hj, Fin.append_right]
  have hfc : ∀ (S : Finset (Fin m)) (T : Finset (Fin k)),
      fourierCoeff fR (joinSet S T) =
        if T = ∅ then fourierCoeff (fun x : Cube m => F (Fin.append x y)) S else 0 := by
    intro S T
    by_cases hT : T = ∅
    · subst hT; rw [if_pos rfl, fourierCoeff_joinSet_expect]
      simp_rw [hfR_append, walsh_empty, mul_one, expect_const]
      rfl
    · rw [if_neg hT]
      apply fourierCoeff_restrictSubcube_eq_zero_of_not_subset
      rcases nonempty_iff_ne_empty.mpr hT with ⟨j, hj⟩
      rw [Finset.not_subset]
      refine ⟨Fin.natAdd m j, ?_, ?_⟩
      · simp [joinSet, hj]
      · simp only [A, mem_map, Fin.castAddEmb_apply, not_exists, not_and]
        intro i _ h; have hv := congrArg Fin.val h; simp at hv; omega
  unfold fourierEntropy
  rw [← Fintype.sum_equiv (splitBlockFinsetEquiv m k)
      (fun p => eta ((fourierCoeff fR (joinSet p.1 p.2)) ^ 2))
      (fun U => eta ((fourierCoeff fR U) ^ 2)) (fun _ => rfl),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin k)))]
  have hrest : ∑ T ∈ univ.erase ∅, eta ((fourierCoeff fR (joinSet S T)) ^ 2) = 0 :=
    sum_eq_zero fun T hT => by rw [hfc S T, if_neg (ne_of_mem_erase hT)]; simp [eta]
  rw [hrest, add_zero, hfc S ∅, if_pos rfl]

/-- Symmetrically, restricting to the right `k` coordinates (`Aᶜ`) has the exact same Fourier
    entropy as the `k`-dimensional slice `y ↦ F(x, y)`. -/
lemma fourierEntropy_restrictSubcube_right {m k : ℕ} (F : Cube (m + k) → ℝ) (x : Cube m) (y₀ : Cube k) :
    fourierEntropy (restrictSubcube F (univ.map (Fin.castAddEmb k))ᶜ (Fin.append x y₀)) =
      fourierEntropy (fun y : Cube k => F (Fin.append x y)) := by
  set A : Finset (Fin (m + k)) := univ.map (Fin.castAddEmb k)
  let fR := restrictSubcube F Aᶜ (Fin.append x y₀)
  have hfR_append : ∀ (x' : Cube m) (y : Cube k), fR (Fin.append x' y) = F (Fin.append x y) := by
    intro x' y
    dsimp [fR, restrictSubcube]; congr 1; ext u
    refine Fin.addCases (fun i => ?_) (fun j => ?_) u
    · have hi : Fin.castAdd k i ∉ Aᶜ := by
        rw [mem_compl, not_not]; exact mem_map.mpr ⟨i, mem_univ i, rfl⟩
      simp [hi, Fin.append_left]
    · have hj : Fin.natAdd m j ∈ Aᶜ := by
        rw [mem_compl]; simp only [A, mem_map, Fin.castAddEmb_apply, not_exists, not_and]
        intro i _ h; have hv := congrArg Fin.val h; simp at hv; omega
      simp [hj, Fin.append_right]
  have hfc : ∀ (S : Finset (Fin m)) (T : Finset (Fin k)),
      fourierCoeff fR (joinSet S T) =
        if S = ∅ then fourierCoeff (fun y : Cube k => F (Fin.append x y)) T else 0 := by
    intro S T
    by_cases hS : S = ∅
    · subst hS; rw [if_pos rfl, fourierCoeff_joinSet_expect]
      simp_rw [hfR_append, walsh_empty, one_mul, expect_const]
      rfl
    · rw [if_neg hS]
      apply fourierCoeff_restrictSubcube_eq_zero_of_not_subset
      rcases nonempty_iff_ne_empty.mpr hS with ⟨i, hi⟩
      rw [Finset.not_subset]
      refine ⟨Fin.castAdd k i, ?_, ?_⟩
      · simp [joinSet, hi]
      · rw [mem_compl, not_not]; exact mem_map.mpr ⟨i, mem_univ i, rfl⟩
  unfold fourierEntropy
  rw [← Fintype.sum_equiv (splitBlockFinsetEquiv m k)
      (fun p => eta ((fourierCoeff fR (joinSet p.1 p.2)) ^ 2))
      (fun U => eta ((fourierCoeff fR U) ^ 2)) (fun _ => rfl),
    Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin m)))]
  have hrest : ∑ S ∈ univ.erase ∅, ∑ T : Finset (Fin k), eta ((fourierCoeff fR (joinSet S T)) ^ 2) = 0 :=
    sum_eq_zero fun S hS => sum_eq_zero fun T _ => by rw [hfc S T, if_neg (ne_of_mem_erase hS)]; simp [eta]
  rw [hrest, add_zero]
  refine sum_congr rfl fun T _ => by rw [hfc ∅ T, if_pos rfl]

/-- **Arbitrary-Subset Symmetrized Gross-LSI Cut Bound**:
    For every Boolean `f : Cube n → ℝ` and every coordinate subset `A : Finset (Fin n)`:
    `H(f) ≤ (5 / 2) I(f) + 𝔼_z[H(f_{A,z})] + 𝔼_z[H(f_{Aᶜ,z})]`. -/
theorem gross_lsi_cut_subset {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) (A : Finset (Fin n)) :
    fourierEntropy f ≤
      (5 / 2 : ℝ) * totalInfluence f +
      expect (fun z : Cube n => fourierEntropy (restrictSubcube f A z)) +
      expect (fun z : Cube n => fourierEntropy (restrictSubcube f Aᶜ z)) := by
  set m := A.card
  set k := Aᶜ.card
  have hmk : m + k = n := by
    have h := card_add_card_compl A
    rw [Fintype.card_fin] at h
    exact h
  let eA : Fin m ≃ {i : Fin n // i ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let eAc : Fin k ≃ {i : Fin n // i ∈ Aᶜ} := (Fintype.equivFinOfCardEq (Fintype.card_coe Aᶜ)).symm
  let eSum : Fin m ⊕ Fin k ≃ Fin n :=
    { toFun := Sum.elim (fun i => (eA i).1) (fun j => (eAc j).1)
      invFun := fun u => if hu : u ∈ A then Sum.inl (eA.symm ⟨u, hu⟩)
                         else Sum.inr (eAc.symm ⟨u, mem_compl.mpr hu⟩)
      left_inv := by
        rintro (i | j)
        · simp
        · have hj : (eAc j).1 ∉ A := mem_compl.mp (eAc j).2
          simp [hj]
      right_inv := by
        intro u
        by_cases hu : u ∈ A <;> simp [hu] }
  let e : Fin (m + k) ≃ Fin n := finSumFinEquiv.symm.trans eSum
  let F : Cube (m + k) → ℝ := fun w => f (w ∘ e.symm)
  have hF : IsBoolean F := fun w => hf _
  have he_left : ∀ i : Fin m, e (Fin.castAdd k i) ∈ A := fun i => by
    dsimp [e, eSum]; simp
  have he_right : ∀ j : Fin k, e (Fin.natAdd m j) ∉ A := fun j => by
    dsimp [e, eSum]; simpa using mem_compl.mp (eAc j).2
  have hmemA : ∀ u : Fin (m + k), e u ∈ A ↔ u ∈ univ.map (Fin.castAddEmb k) := by
    intro u
    refine Fin.addCases (fun i => ?_) (fun j => ?_) u
    · simp [he_left i]
    · simp only [he_right j, false_iff, mem_map, mem_univ, true_and, Fin.castAddEmb_apply, not_exists]
      intro i h; have hv := congrArg Fin.val h; simp at hv; omega
  have hcut := gross_lsi_cut_symm hF
  unfold cutDelta at hcut
  -- Relate H(F), I(F), and slice entropies back to f via e' : Fin n ≃ Fin n
  let e' : Fin n ≃ Fin n := (finCongr hmk.symm).trans e
  have hF_eq : F = fun w => (fun z : Cube n => f (z ∘ e'.symm)) (w ∘ Fin.cast hmk.symm) := by
    ext w; dsimp [F, e']; rfl
  have hHF : fourierEntropy F = fourierEntropy f := by
    rw [hF_eq, fourierEntropy_cast hmk.symm (fun z : Cube n => f (z ∘ e'.symm)),
      fourierEntropy_comp_equiv]
  have hIF : totalInfluence F = totalInfluence f := by
    rw [hF_eq, totalInfluence_cast hmk.symm (fun z : Cube n => f (z ∘ e'.symm)),
      totalInfluence_comp_equiv]
  have hLeft : expect (fun z : Cube n => fourierEntropy (restrictSubcube f A z)) =
      expect (fun y : Cube k => fourierEntropy (fun x : Cube m => F (Fin.append x y))) := by
    have hbij : expect (fun z : Cube n => fourierEntropy (restrictSubcube f A z)) =
        expect (fun w : Cube (m + k) => fourierEntropy (restrictSubcube F (univ.map (Fin.castAddEmb k)) w)) := by
      unfold expect
      have hden : (2 : ℝ) ^ n = (2 : ℝ) ^ (m + k) := by rw [hmk]
      rw [hden]; congr 1
      let eC : Cube (m + k) ≃ Cube n :=
        ⟨fun w => w ∘ e.symm, fun z => z ∘ e,
         fun w => by ext u; simp, fun z => by ext u; simp⟩
      refine (Fintype.sum_equiv eC _ _ fun w => ?_).symm
      dsimp [eC]
      have hsub : restrictSubcube F (univ.map (Fin.castAddEmb k)) w =
          fun x => (fun z' : Cube n => restrictSubcube f A (w ∘ e.symm) (z' ∘ e'.symm)) (x ∘ Fin.cast hmk.symm) := by
        ext x; dsimp [F, restrictSubcube, e']; congr 1; ext u
        have hu : u ∈ A ↔ e.symm u ∈ univ.map (Fin.castAddEmb k) := by
          simpa using hmemA (e.symm u)
        by_cases h1 : u ∈ A
        · have h2 : e.symm u ∈ univ.map (Fin.castAddEmb k) := hu.mp h1
          simp [h1, h2, Function.comp]
        · have h2 : e.symm u ∉ univ.map (Fin.castAddEmb k) := fun h => h1 (hu.mpr h)
          simp [h1, h2, Function.comp]
      rw [hsub, fourierEntropy_cast hmk.symm (fun z' : Cube n => restrictSubcube f A (w ∘ e.symm) (z' ∘ e'.symm)),
        fourierEntropy_comp_equiv]
    rw [hbij, expect_block]
    have hpt : ∀ x₀ : Cube m,
        expect (fun y : Cube k =>
          fourierEntropy (restrictSubcube F (univ.map (Fin.castAddEmb k)) (Fin.append x₀ y))) =
        expect (fun y : Cube k => fourierEntropy (fun x : Cube m => F (Fin.append x y))) :=
      fun x₀ => expect_congr fun y => fourierEntropy_restrictSubcube_left F x₀ y
    rw [expect_congr hpt, expect_const]
  have hRight : expect (fun z : Cube n => fourierEntropy (restrictSubcube f Aᶜ z)) =
      expect (fun x : Cube m => fourierEntropy (fun y : Cube k => F (Fin.append x y))) := by
    have hbij : expect (fun z : Cube n => fourierEntropy (restrictSubcube f Aᶜ z)) =
        expect (fun w : Cube (m + k) => fourierEntropy (restrictSubcube F (univ.map (Fin.castAddEmb k))ᶜ w)) := by
      unfold expect
      have hden : (2 : ℝ) ^ n = (2 : ℝ) ^ (m + k) := by rw [hmk]
      rw [hden]; congr 1
      let eC : Cube (m + k) ≃ Cube n :=
        ⟨fun w => w ∘ e.symm, fun z => z ∘ e,
         fun w => by ext u; simp, fun z => by ext u; simp⟩
      refine (Fintype.sum_equiv eC _ _ fun w => ?_).symm
      dsimp [eC]
      have hsub : restrictSubcube F (univ.map (Fin.castAddEmb k))ᶜ w =
          fun x => (fun z' : Cube n => restrictSubcube f Aᶜ (w ∘ e.symm) (z' ∘ e'.symm)) (x ∘ Fin.cast hmk.symm) := by
        ext x; dsimp [F, restrictSubcube, e']; congr 1; ext u
        have hu : u ∈ Aᶜ ↔ e.symm u ∈ (univ.map (Fin.castAddEmb k))ᶜ := by
          simp only [mem_compl]; exact not_congr (by simpa using hmemA (e.symm u))
        by_cases h1 : u ∈ Aᶜ
        · have h2 : e.symm u ∈ (univ.map (Fin.castAddEmb k))ᶜ := hu.mp h1
          simp [h1, h2, Function.comp]
        · have h2 : e.symm u ∉ (univ.map (Fin.castAddEmb k))ᶜ := fun h => h1 (hu.mpr h)
          simp [h1, h2, Function.comp]
      rw [hsub, fourierEntropy_cast hmk.symm (fun z' : Cube n => restrictSubcube f Aᶜ (w ∘ e.symm) (z' ∘ e'.symm)),
        fourierEntropy_comp_equiv]
    rw [hbij, expect_block]
    refine expect_congr fun x => ?_
    rw [expect_congr (fun y₀ => fourierEntropy_restrictSubcube_right F x y₀), expect_const]
  rw [hHF, hIF] at hcut
  rw [hLeft, hRight]
  linarith

/-- Independent Bernoulli(`q`) probability mass of alive subset `A : Finset (Fin n)`:
    `probAlive q A = q^{|A|} (1 - q)^{n - |A|}`. -/
noncomputable def probAlive {n : ℕ} (q : ℝ) (A : Finset (Fin n)) : ℝ :=
  q ^ A.card * (1 - q) ^ (n - A.card)

/-- Expected Fourier entropy under random restriction `ρ ~ ℛ_q` (each coordinate kept alive
    independently with probability `q`, otherwise fixed uniformly in `Cube n`). -/
noncomputable def randomRestrictionEntropy {n : ℕ} (q : ℝ) (f : Cube n → ℝ) : ℝ :=
  ∑ A : Finset (Fin n), probAlive q A * expect (fun z : Cube n => fourierEntropy (restrictSubcube f A z))

lemma probAlive_nonneg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (A : Finset (Fin n)) :
    0 ≤ probAlive q A :=
  mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)

lemma probAlive_one {n : ℕ} (A : Finset (Fin n)) :
    probAlive 1 A = if A = univ then 1 else 0 := by
  unfold probAlive
  by_cases hA : A = univ
  · subst hA; simp
  · rw [if_neg hA]
    have hlt : A.card < n := by
      have h := Finset.card_lt_card (ssubset_univ_iff.mpr hA)
      simpa using h
    have hne : n - A.card ≠ 0 := by omega
    simp [hne]

lemma probAlive_half {n : ℕ} (A : Finset (Fin n)) :
    probAlive (1 / 2 : ℝ) A = (1 / 2 : ℝ) ^ n := by
  unfold probAlive
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, ← pow_add]
  have hle : A.card ≤ n := by simpa using card_le_univ A
  congr 1; omega

lemma sum_probAlive {n : ℕ} (q : ℝ) :
    ∑ A : Finset (Fin n), probAlive q A = 1 := by
  induction n with
  | zero =>
      have huniq : (univ : Finset (Finset (Fin 0))) = {∅} := by
        ext A; simp only [mem_univ, mem_singleton, true_iff]; exact Finset.eq_empty_of_isEmpty A
      rw [huniq, sum_singleton]; simp [probAlive]
  | succ n ih =>
      let e : (Bool × Finset (Fin n)) ≃ Finset (Fin (n + 1)) :=
        ⟨fun p => if p.1 then insert 0 (p.2.map (Fin.succEmb n)) else p.2.map (Fin.succEmb n),
         fun A => (0 ∈ A, (A.erase 0).preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective n h)),
         by
           rintro ⟨b, S⟩
           ext1
           · cases b <;> simp
           · cases b <;> ext i <;> simp,
         by
           intro A; ext i
           by_cases h0 : (0 : Fin (n + 1)) ∈ A
           · simp only [h0, decide_true, ↓reduceIte]
             refine Fin.cases (by simp [h0]) (fun j => ?_) i
             simp only [mem_insert, Fin.succ_ne_zero, false_or, mem_map]
             constructor
             · rintro ⟨a, ha, h⟩
               have ha' : a.succ ∈ A := (Finset.mem_erase.mp (Finset.mem_preimage.mp ha)).2
               exact (Fin.succ_injective n h) ▸ ha'
             · intro hj
               exact ⟨j, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, hj⟩), rfl⟩
           · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
             refine Fin.cases (by simp [h0]) (fun j => ?_) i
             simp only [mem_map]
             constructor
             · rintro ⟨a, ha, h⟩
               have ha' : a.succ ∈ A := (Finset.mem_erase.mp (Finset.mem_preimage.mp ha)).2
               exact (Fin.succ_injective n h) ▸ ha'
             · intro hj
               exact ⟨j, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, hj⟩), rfl⟩⟩
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue : ∀ S : Finset (Fin n), probAlive q (e (true, S)) = q * probAlive q S := by
        intro S; dsimp [e, probAlive]
        have hnot : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by simp
        rw [card_insert_of_notMem hnot, card_map, pow_succ]
        have hsub : n + 1 - (S.card + 1) = n - S.card := by omega
        rw [hsub]; ring
      have hfalse : ∀ S : Finset (Fin n), probAlive q (e (false, S)) = (1 - q) * probAlive q S := by
        intro S; dsimp [e, probAlive]
        rw [card_map]
        have hle : S.card ≤ n := by simpa using card_le_univ S
        have hsub : n + 1 - S.card = (n - S.card) + 1 := by omega
        rw [hsub, pow_succ]; ring
      simp_rw [htrue, hfalse, ← mul_sum, ih]
      ring

/-- Law of intersection of two independent Bernoulli subsets:
    if `A ~ Bern(p)^n` and `B ~ Bern(q)^n` independently, then `A ∩ B ~ Bern(p q)^n`. -/
lemma sum_probAlive_inter {n : ℕ} (p q : ℝ) (C : Finset (Fin n)) :
    ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      (if A ∩ B = C then probAlive p A * probAlive q B else 0) = probAlive (p * q) C := by
  induction n with
  | zero =>
      have hC : C = ∅ := Finset.eq_empty_of_isEmpty C
      subst hC
      have huniq : (univ : Finset (Finset (Fin 0))) = {∅} := by
        ext A; simp only [mem_univ, mem_singleton, true_iff]; exact Finset.eq_empty_of_isEmpty A
      rw [huniq, sum_singleton, sum_singleton]; simp [probAlive]
  | succ n ih =>
      let e : (Bool × Finset (Fin n)) ≃ Finset (Fin (n + 1)) :=
        ⟨fun r => if r.1 then insert 0 (r.2.map (Fin.succEmb n)) else r.2.map (Fin.succEmb n),
         fun A => (0 ∈ A, (A.erase 0).preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective n h)),
         by
           rintro ⟨b, S⟩; ext1
           · cases b <;> simp
           · cases b <;> ext i <;> simp,
         by
           intro A; ext i
           by_cases h0 : (0 : Fin (n + 1)) ∈ A
           · simp only [h0, decide_true, ↓reduceIte]
             refine Fin.cases (by simp [h0]) (fun j => ?_) i
             simp only [mem_insert, Fin.succ_ne_zero, false_or, mem_map]
             constructor
             · rintro ⟨a, ha, h⟩
               have ha' : a.succ ∈ A := (Finset.mem_erase.mp (Finset.mem_preimage.mp ha)).2
               exact (Fin.succ_injective n h) ▸ ha'
             · intro hj
               exact ⟨j, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, hj⟩), rfl⟩
           · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
             refine Fin.cases (by simp [h0]) (fun j => ?_) i
             simp only [mem_map]
             constructor
             · rintro ⟨a, ha, h⟩
               have ha' : a.succ ∈ A := (Finset.mem_erase.mp (Finset.mem_preimage.mp ha)).2
               exact (Fin.succ_injective n h) ▸ ha'
             · intro hj
               exact ⟨j, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, hj⟩), rfl⟩⟩
      have htrue : ∀ (r : ℝ) (S : Finset (Fin n)), probAlive r (e (true, S)) = r * probAlive r S := by
        intro r S; dsimp [e, probAlive]
        have hnot : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by simp
        rw [card_insert_of_notMem hnot, card_map, pow_succ]
        have hsub : n + 1 - (S.card + 1) = n - S.card := by omega
        rw [hsub]; ring
      have hfalse : ∀ (r : ℝ) (S : Finset (Fin n)), probAlive r (e (false, S)) = (1 - r) * probAlive r S := by
        intro r S; dsimp [e, probAlive]
        rw [card_map]
        have hle : S.card ≤ n := by simpa using card_le_univ S
        have hsub : n + 1 - S.card = (n - S.card) + 1 := by omega
        rw [hsub, pow_succ]; ring
      have hinter : ∀ (b₁ b₂ : Bool) (S₁ S₂ : Finset (Fin n)),
          e (b₁, S₁) ∩ e (b₂, S₂) = e (b₁ && b₂, S₁ ∩ S₂) := by
        intro b₁ b₂ S₁ S₂; ext i
        cases b₁ <;> cases b₂ <;> refine Fin.cases (by simp [e]) (fun j => by simp [e]) i
      obtain ⟨bC, SC, hC⟩ : ∃ bC SC, C = e (bC, SC) := ⟨(e.symm C).1, (e.symm C).2, (e.apply_symm_apply C).symm⟩
      subst hC
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [hinter, e.injective.eq_iff, Prod.mk.injEq]
      cases bC
      · -- 0 ∉ C: three cases (true, false), (false, true), (false, false)
        simp only [Fintype.sum_bool, Bool.true_and, Bool.false_and, Bool.true_eq_false,
          false_and, true_and, ↓reduceIte, sum_const_zero, zero_add]
        simp_rw [htrue, hfalse]
        have hfac : ∀ (c : ℝ),
            ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
              (if S₁ ∩ S₂ = SC then c * (probAlive p S₁ * probAlive q S₂) else 0) =
            c * probAlive (p * q) SC := by
          intro c
          have h1 : ∀ S₁ S₂ : Finset (Fin n),
              (if S₁ ∩ S₂ = SC then c * (probAlive p S₁ * probAlive q S₂) else 0) =
              c * (if S₁ ∩ S₂ = SC then probAlive p S₁ * probAlive q S₂ else 0) :=
            fun S₁ S₂ => by split_ifs <;> ring
          simp_rw [h1, ← mul_sum, ih SC]
        have ha1 : ∀ S₁ S₂ : Finset (Fin n),
            (p * probAlive p S₁) * ((1 - q) * probAlive q S₂) = (p * (1 - q)) * (probAlive p S₁ * probAlive q S₂) :=
          fun _ _ => by ring
        have ha2 : ∀ S₁ S₂ : Finset (Fin n),
            ((1 - p) * probAlive p S₁) * (q * probAlive q S₂) = ((1 - p) * q) * (probAlive p S₁ * probAlive q S₂) :=
          fun _ _ => by ring
        have ha3 : ∀ S₁ S₂ : Finset (Fin n),
            ((1 - p) * probAlive p S₁) * ((1 - q) * probAlive q S₂) = ((1 - p) * (1 - q)) * (probAlive p S₁ * probAlive q S₂) :=
          fun _ _ => by ring
        simp_rw [ha1, ha2, ha3, sum_add_distrib, hfac]
        ring
      · -- 0 ∈ C: only (true, true)
        simp only [Fintype.sum_bool, Bool.true_and, Bool.false_and, Bool.false_eq_true,
          false_and, true_and, ↓reduceIte, sum_const_zero, add_zero]
        simp_rw [htrue]
        have ha : ∀ S₁ S₂ : Finset (Fin n),
            (if S₁ ∩ S₂ = SC then (p * probAlive p S₁) * (q * probAlive q S₂) else 0) =
            (p * q) * (if S₁ ∩ S₂ = SC then probAlive p S₁ * probAlive q S₂ else 0) :=
          fun S₁ S₂ => by split_ifs <;> ring
        simp_rw [ha, ← mul_sum, ih SC]

/-- Expected influence of coordinate `i` under `restrictSubcube f A z`:
    equals `influence i f` if `i ∈ A`, and `0` if `i ∉ A`. -/
lemma expect_influence_restrictSubcube {n : ℕ} (f : Cube n → ℝ) (A : Finset (Fin n)) (i : Fin n) :
    expect (fun z : Cube n => influence i (restrictSubcube f A z)) =
      if i ∈ A then influence i f else 0 := by
  by_cases hi : i ∈ A
  · rw [if_pos hi]
    unfold influence
    have hpt : ∀ z x : Cube n,
        (deriv i (restrictSubcube f A z) x) ^ 2 =
          (deriv i f (fun j => if j ∈ A then x j else z j)) ^ 2 := by
      intro z x; unfold deriv restrictSubcube
      have hflip : (fun j => if j ∈ A then flipCoord x i j else z j) =
          flipCoord (fun j => if j ∈ A then x j else z j) i := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hi, flipCoord]
        · by_cases hjA : j ∈ A <;> simp [hj, hjA, flipCoord]
      rw [hflip]
    simp_rw [hpt]
    let eSwap : Cube n × Cube n ≃ Cube n × Cube n :=
      ⟨fun p => (fun j => if j ∈ A then p.2 j else p.1 j, fun j => if j ∈ A then p.1 j else p.2 j),
       fun p => (fun j => if j ∈ A then p.2 j else p.1 j, fun j => if j ∈ A then p.1 j else p.2 j),
       fun ⟨z, x⟩ => by ext1 <;> (ext j; by_cases hj : j ∈ A <;> simp [hj]),
       fun ⟨z, x⟩ => by ext1 <;> (ext j; by_cases hj : j ∈ A <;> simp [hj])⟩
    unfold expect
    rw [← sum_div, div_div]
    dsimp only
    rw [← Fintype.sum_prod_type (f := fun p : Cube n × Cube n => (deriv i f (fun j => if j ∈ A then p.2 j else p.1 j)) ^ 2)]
    rw [← Fintype.sum_equiv eSwap _ _ (fun _ => rfl), Fintype.sum_prod_type]
    dsimp [eSwap]
    have hsimp : ∀ x y : Cube n,
        (fun j => if j ∈ A then (if j ∈ A then x j else y j) else (if j ∈ A then y j else x j)) = x :=
      fun x y => by ext j; by_cases hj : j ∈ A <;> simp [hj]
    simp_rw [hsimp, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [← mul_sum]
    field_simp [h2]
  · rw [if_neg hi]
    have h0 : ∀ z : Cube n, influence i (restrictSubcube f A z) = 0 := by
      intro z; unfold influence
      have hpt : ∀ x : Cube n, (deriv i (restrictSubcube f A z) x) ^ 2 = 0 := by
        intro x; unfold deriv restrictSubcube
        have hfix : (fun j => if j ∈ A then flipCoord x i j else z j) =
            fun j => if j ∈ A then x j else z j := by
          ext j
          by_cases hjA : j ∈ A
          · have hne : j ≠ i := fun h => hi (h ▸ hjA)
            simp [hjA, flipCoord, hne]
          · simp [hjA]
        rw [hfix, sub_self, zero_div, zero_pow two_ne_zero]
      rw [expect_congr hpt, expect_const]
    rw [expect_congr h0, expect_const]

lemma expect_totalInfluence_restrictSubcube {n : ℕ} (f : Cube n → ℝ) (A : Finset (Fin n)) :
    expect (fun z : Cube n => totalInfluence (restrictSubcube f A z)) =
      ∑ i ∈ A, influence i f := by
  unfold totalInfluence
  rw [expect_sum]
  simp_rw [expect_influence_restrictSubcube, ← sum_filter]
  have hfilt : univ.filter (fun i : Fin n => i ∈ A) = A := by ext i; simp
  rw [hfilt]

/-- Measure-preservation of blending two independent uniform strings `z₁, z₂` across `A`. -/
lemma expect_blend_eq {n : ℕ} (A : Finset (Fin n)) (g : Cube n → ℝ) :
    expect (fun z₁ : Cube n => expect (fun z₂ : Cube n => g (fun i => if i ∈ A then z₂ i else z₁ i))) =
      expect g := by
  let eSwap : Cube n × Cube n ≃ Cube n × Cube n :=
    ⟨fun p => (fun j => if j ∈ A then p.2 j else p.1 j, fun j => if j ∈ A then p.1 j else p.2 j),
     fun p => (fun j => if j ∈ A then p.2 j else p.1 j, fun j => if j ∈ A then p.1 j else p.2 j),
     fun ⟨z₁, z₂⟩ => by ext1 <;> (ext j; by_cases hj : j ∈ A <;> simp [hj]),
     fun ⟨z₁, z₂⟩ => by ext1 <;> (ext j; by_cases hj : j ∈ A <;> simp [hj])⟩
  unfold expect
  rw [← sum_div, div_div]
  dsimp only
  rw [← Fintype.sum_prod_type (f := fun p : Cube n × Cube n => g (fun j => if j ∈ A then p.2 j else p.1 j))]
  rw [← Fintype.sum_equiv eSwap _ _ (fun _ => rfl), Fintype.sum_prod_type]
  dsimp [eSwap]
  have hsimp : ∀ x y : Cube n,
      (fun j => if j ∈ A then (if j ∈ A then x j else y j) else (if j ∈ A then y j else x j)) = x :=
    fun x y => by ext j; by_cases hj : j ∈ A <;> simp [hj]
  simp_rw [hsimp, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [← mul_sum]
  field_simp [h2]

/-- Single-level (`L = 1`) random-restriction entropy reduction:
    `H(f) ≤ (5 / 2) I(f) + 2 𝔼_{ρ ~ ℛ_{1/2}}[H(f_ρ)]`. -/
lemma random_restriction_entropy_step {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    fourierEntropy f ≤
      (5 / 2 : ℝ) * totalInfluence f + 2 * randomRestrictionEntropy (1 / 2 : ℝ) f := by
  have havg : ∑ A : Finset (Fin n), probAlive (1 / 2 : ℝ) A * fourierEntropy f ≤
      ∑ A : Finset (Fin n), probAlive (1 / 2 : ℝ) A *
        ((5 / 2 : ℝ) * totalInfluence f +
          expect (fun z => fourierEntropy (restrictSubcube f A z)) +
          expect (fun z => fourierEntropy (restrictSubcube f Aᶜ z))) := by
    refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (gross_lsi_cut_subset hf A)
      (probAlive_nonneg (by norm_num) (by norm_num) A)
  rw [← sum_mul, sum_probAlive, one_mul] at havg
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, sum_probAlive, one_mul] at havg
  have hcompl : ∑ A : Finset (Fin n), probAlive (1 / 2 : ℝ) A *
      expect (fun z => fourierEntropy (restrictSubcube f Aᶜ z)) =
      randomRestrictionEntropy (1 / 2 : ℝ) f := by
    unfold randomRestrictionEntropy
    let eC : Finset (Fin n) ≃ Finset (Fin n) :=
      ⟨compl, compl, compl_compl, compl_compl⟩
    refine Fintype.sum_equiv eC _ _ fun A => ?_
    dsimp [eC]
    rw [probAlive_half A, probAlive_half Aᶜ]
  rw [hcompl] at havg
  unfold randomRestrictionEntropy at havg ⊢
  linarith

/-- **Universal 6-Line Random-Restriction Entropy Reduction (random-restriction reduction)**:
    For every Boolean `f : Cube n → ℝ` and every `L : ℕ`,
    `H(f) ≤ (5 / 2) L I(f) + 2^L 𝔼_{ρ ~ ℛ_{2^{-L}}}[H(f_ρ)]`. -/
theorem random_restriction_entropy_reduction {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    ∀ L : ℕ,
      fourierEntropy f ≤
        (5 / 2 : ℝ) * (L : ℝ) * totalInfluence f +
          (2 : ℝ) ^ L * randomRestrictionEntropy ((1 / 2 : ℝ) ^ L) f
  | 0 => by
      simp only [Nat.cast_zero, mul_zero, zero_mul, pow_zero, one_mul, zero_add]
      unfold randomRestrictionEntropy
      simp_rw [probAlive_one]
      have hsum : ∑ A : Finset (Fin n), (if A = univ then (1 : ℝ) else 0) *
          expect (fun z => fourierEntropy (restrictSubcube f A z)) =
          expect (fun z => fourierEntropy (restrictSubcube f univ z)) := by
        rw [← add_sum_erase _ _ (mem_univ (univ : Finset (Fin n)))]
        have h0 : ∑ A ∈ univ.erase univ, (if A = univ then (1 : ℝ) else 0) *
            expect (fun z => fourierEntropy (restrictSubcube f A z)) = 0 :=
          sum_eq_zero fun A hA => by rw [if_neg (ne_of_mem_erase hA), zero_mul]
        rw [h0, add_zero, if_pos rfl, one_mul]
      rw [hsum]
      simp_rw [restrictSubcube_univ, expect_const]
      exact le_rfl
  | L + 1 => by
      have hstep := random_restriction_entropy_step hf
      -- Apply IH to every slice restrictSubcube f A z
      have hih : randomRestrictionEntropy (1 / 2 : ℝ) f ≤
          (5 / 2 : ℝ) * (L : ℝ) * ((1 / 2 : ℝ) * totalInfluence f) +
            (2 : ℝ) ^ L * randomRestrictionEntropy ((1 / 2 : ℝ) ^ (L + 1)) f := by
        unfold randomRestrictionEntropy
        have h1 : ∀ A : Finset (Fin n),
            expect (fun z : Cube n => fourierEntropy (restrictSubcube f A z)) ≤
              (5 / 2 : ℝ) * (L : ℝ) * expect (fun z : Cube n => totalInfluence (restrictSubcube f A z)) +
              (2 : ℝ) ^ L * ∑ B : Finset (Fin n), probAlive ((1 / 2 : ℝ) ^ L) B *
                expect (fun z : Cube n => fourierEntropy (restrictSubcube f (A ∩ B) z)) := by
          intro A
          have hpt : ∀ z : Cube n,
              fourierEntropy (restrictSubcube f A z) ≤
                (5 / 2 : ℝ) * (L : ℝ) * totalInfluence (restrictSubcube f A z) +
                (2 : ℝ) ^ L * randomRestrictionEntropy ((1 / 2 : ℝ) ^ L) (restrictSubcube f A z) :=
            fun z => random_restriction_entropy_reduction (isBoolean_restrictSubcube hf A z) L
          have hexp := expect_mono hpt
          rw [expect_add, expect_const_mul, expect_const_mul] at hexp
          refine hexp.trans (le_of_eq ?_)
          congr 2
          unfold randomRestrictionEntropy
          rw [expect_sum]
          refine sum_congr rfl fun B _ => ?_
          rw [expect_const_mul]
          congr 1
          simp_rw [restrictSubcube_comp]
          exact expect_blend_eq A (fun w => fourierEntropy (restrictSubcube f (A ∩ B) w))
        have hsum := sum_le_sum fun A (_ : A ∈ univ) =>
          mul_le_mul_of_nonneg_left (h1 A) (probAlive_nonneg (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) A)
        simp_rw [mul_add, sum_add_distrib] at hsum
        -- Simplify the influence sum
        have hI_sum : ∑ A : Finset (Fin n), probAlive (1 / 2 : ℝ) A *
            ((5 / 2 : ℝ) * (L : ℝ) * expect (fun z => totalInfluence (restrictSubcube f A z))) =
            (5 / 2 : ℝ) * (L : ℝ) * ((1 / 2 : ℝ) * totalInfluence f) := by
          simp_rw [expect_totalInfluence_restrictSubcube]
          have h2 : ∑ A : Finset (Fin n), probAlive (1 / 2 : ℝ) A * ∑ i ∈ A, influence i f =
              (1 / 2 : ℝ) * totalInfluence f := by
            have hswap : ∑ A : Finset (Fin n), probAlive (1 / 2 : ℝ) A * ∑ i ∈ A, influence i f =
                ∑ i : Fin n, (∑ A : Finset (Fin n), if i ∈ A then probAlive (1 / 2 : ℝ) A else 0) * influence i f := by
              simp_rw [mul_sum]
              trans ∑ A : Finset (Fin n), ∑ i : Fin n, if i ∈ A then probAlive (1 / 2 : ℝ) A * influence i f else 0
              · refine sum_congr rfl fun A _ => ?_
                rw [← sum_filter]; congr 1; ext i; simp
              · rw [sum_comm]
                refine sum_congr rfl fun i _ => ?_
                rw [sum_mul]; refine sum_congr rfl fun A _ => by split_ifs <;> ring
            rw [hswap]
            unfold totalInfluence
            rw [mul_sum]
            refine sum_congr rfl fun i _ => ?_
            congr 1
            have hhalf_i : (∑ A : Finset (Fin n), if i ∈ A then probAlive (1 / 2 : ℝ) A else 0) +
                (∑ A : Finset (Fin n), if i ∈ Aᶜ then probAlive (1 / 2 : ℝ) A else 0) = 1 := by
              rw [← sum_add_distrib]
              trans ∑ A : Finset (Fin n), probAlive (1 / 2 : ℝ) A
              · refine sum_congr rfl fun A _ => ?_
                by_cases hi : i ∈ A <;> simp [hi]
              · exact sum_probAlive (1 / 2 : ℝ)
            have hsym_i : ∑ A : Finset (Fin n), (if i ∈ Aᶜ then probAlive (1 / 2 : ℝ) A else 0) =
                ∑ A : Finset (Fin n), (if i ∈ A then probAlive (1 / 2 : ℝ) A else 0) := by
              let eC : Finset (Fin n) ≃ Finset (Fin n) := ⟨compl, compl, compl_compl, compl_compl⟩
              refine Fintype.sum_equiv eC _ _ fun A => ?_
              dsimp [eC]; rw [probAlive_half A, probAlive_half Aᶜ]
            linarith
          calc
            ∑ A : Finset (Fin n), probAlive (1 / 2 : ℝ) A *
                ((5 / 2 : ℝ) * (L : ℝ) * ∑ i ∈ A, influence i f)
                = (5 / 2 : ℝ) * (L : ℝ) *
                    ∑ A : Finset (Fin n), probAlive (1 / 2 : ℝ) A * ∑ i ∈ A, influence i f := by
                  rw [mul_sum]; refine sum_congr rfl fun A _ => by ring
            _ = (5 / 2 : ℝ) * (L : ℝ) * ((1 / 2 : ℝ) * totalInfluence f) := by rw [h2]
        -- Simplify the restriction entropy sum via sum_probAlive_inter
        have hR_sum : ∑ A : Finset (Fin n), probAlive (1 / 2 : ℝ) A *
            ((2 : ℝ) ^ L * ∑ B : Finset (Fin n), probAlive ((1 / 2 : ℝ) ^ L) B *
              expect (fun z : Cube n => fourierEntropy (restrictSubcube f (A ∩ B) z))) =
            (2 : ℝ) ^ L * ∑ C : Finset (Fin n), probAlive ((1 / 2 : ℝ) ^ (L + 1)) C *
              expect (fun z : Cube n => fourierEntropy (restrictSubcube f C z)) := by
          have hpull : ∑ A : Finset (Fin n), probAlive (1 / 2 : ℝ) A *
              ((2 : ℝ) ^ L * ∑ B : Finset (Fin n), probAlive ((1 / 2 : ℝ) ^ L) B *
                expect (fun z : Cube n => fourierEntropy (restrictSubcube f (A ∩ B) z))) =
              (2 : ℝ) ^ L * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
                (probAlive (1 / 2 : ℝ) A * probAlive ((1 / 2 : ℝ) ^ L) B) *
                  expect (fun z : Cube n => fourierEntropy (restrictSubcube f (A ∩ B) z)) := by
            rw [mul_sum]
            refine sum_congr rfl fun A _ => ?_
            simp_rw [mul_sum]
            refine sum_congr rfl fun B _ => by ring
          rw [hpull]; congr 1
          have hgroup : ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
              (probAlive (1 / 2 : ℝ) A * probAlive ((1 / 2 : ℝ) ^ L) B) *
                expect (fun z : Cube n => fourierEntropy (restrictSubcube f (A ∩ B) z)) =
              ∑ C : Finset (Fin n),
                (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
                  if A ∩ B = C then probAlive (1 / 2 : ℝ) A * probAlive ((1 / 2 : ℝ) ^ L) B else 0) *
                  expect (fun z : Cube n => fourierEntropy (restrictSubcube f C z)) := by
            have h1 : ∀ A B : Finset (Fin n),
                (probAlive (1 / 2 : ℝ) A * probAlive ((1 / 2 : ℝ) ^ L) B) *
                  expect (fun z : Cube n => fourierEntropy (restrictSubcube f (A ∩ B) z)) =
                ∑ C : Finset (Fin n),
                  (if A ∩ B = C then probAlive (1 / 2 : ℝ) A * probAlive ((1 / 2 : ℝ) ^ L) B else 0) *
                    expect (fun z : Cube n => fourierEntropy (restrictSubcube f C z)) := by
              intro A B
              rw [← add_sum_erase _ _ (mem_univ (A ∩ B))]
              have h0 : ∑ C ∈ univ.erase (A ∩ B),
                  (if A ∩ B = C then probAlive (1 / 2 : ℝ) A * probAlive ((1 / 2 : ℝ) ^ L) B else 0) *
                    expect (fun z : Cube n => fourierEntropy (restrictSubcube f C z)) = 0 :=
                sum_eq_zero fun C hC => by rw [if_neg (Ne.symm (ne_of_mem_erase hC)), zero_mul]
              rw [h0, add_zero, if_pos rfl]
            simp_rw [h1]
            calc
              ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), ∑ C : Finset (Fin n),
                  (if A ∩ B = C then probAlive (1 / 2 : ℝ) A * probAlive ((1 / 2 : ℝ) ^ L) B else 0) *
                    expect (fun z : Cube n => fourierEntropy (restrictSubcube f C z))
                  = ∑ A : Finset (Fin n), ∑ C : Finset (Fin n), ∑ B : Finset (Fin n),
                      (if A ∩ B = C then probAlive (1 / 2 : ℝ) A * probAlive ((1 / 2 : ℝ) ^ L) B else 0) *
                        expect (fun z : Cube n => fourierEntropy (restrictSubcube f C z)) :=
                    sum_congr rfl fun A _ => sum_comm
              _ = ∑ C : Finset (Fin n), ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
                    (if A ∩ B = C then probAlive (1 / 2 : ℝ) A * probAlive ((1 / 2 : ℝ) ^ L) B else 0) *
                      expect (fun z : Cube n => fourierEntropy (restrictSubcube f C z)) := sum_comm
              _ = ∑ C : Finset (Fin n),
                    (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
                      if A ∩ B = C then probAlive (1 / 2 : ℝ) A * probAlive ((1 / 2 : ℝ) ^ L) B else 0) *
                      expect (fun z : Cube n => fourierEntropy (restrictSubcube f C z)) := by
                    refine sum_congr rfl fun C _ => ?_
                    rw [sum_mul]; refine sum_congr rfl fun A _ => by rw [sum_mul]
          rw [hgroup]
          refine sum_congr rfl fun C _ => ?_
          rw [sum_probAlive_inter, ← pow_succ']
        rw [hI_sum, hR_sum] at hsum
        exact hsum
      have hpow : (2 : ℝ) * ((2 : ℝ) ^ L * randomRestrictionEntropy ((1 / 2 : ℝ) ^ (L + 1)) f) =
          (2 : ℝ) ^ (L + 1) * randomRestrictionEntropy ((1 / 2 : ℝ) ^ (L + 1)) f := by
        rw [← mul_assoc, ← pow_succ']
      have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith [hstep, hih, hpow]


/-! ## Part IV: Sharpened 1-Bit `q₀`-Entropy Decrement Bound -/

/-- Elementary `η(t) - η(t + u) ≤ u` for `t, u ≥ 0` with `t + u ≤ 1`. -/
lemma eta_sub_eta_add_le {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t + u ≤ 1) :
    eta t - eta (t + u) ≤ u := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [eta_zero, zero_add, zero_sub]
    have hnn : 0 ≤ eta u := eta_nonneg hu (by linarith)
    linarith
  · have htupos : 0 < t + u := by linarith
    have hlog1 : Real.log ((t + u) / t) ≤ (t + u) / t - 1 :=
      Real.log_le_sub_one_of_pos (div_pos htupos htpos)
    rw [Real.log_div htupos.ne' htpos.ne'] at hlog1
    have hmul := mul_le_mul_of_nonneg_left hlog1 htpos.le
    have hrhs : t * ((t + u) / t - 1) = u := by field_simp [htpos.ne']; ring
    rw [hrhs] at hmul
    have hlog2 : Real.log (t + u) ≤ 0 := Real.log_nonpos htupos.le htu
    have hmul2 : u * Real.log (t + u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu hlog2
    unfold eta
    linarith

/-- Elementary bound `η(r) ≤ 1 / e` for all `r ≥ 0`. -/
lemma eta_le_inv_exp_one {r : ℝ} (hr : 0 ≤ r) : eta r ≤ 1 / Real.exp 1 := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [eta_zero]; positivity
  · have he : 0 < Real.exp 1 := Real.exp_pos 1
    have h := Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr he) hrpos)
    rw [Real.log_div (one_div_pos.mpr he).ne' hrpos.ne', Real.log_div one_ne_zero he.ne',
      Real.log_one, Real.log_exp] at h
    have hmul := mul_le_mul_of_nonneg_left h hrpos.le
    have hrhs : r * (1 / Real.exp 1 / r - 1) = 1 / Real.exp 1 - r := by
      field_simp [hrpos.ne', he.ne']
    rw [hrhs] at hmul
    unfold eta
    linarith

/-- Elementary bound `η(r^2) ≤ (2 / e) * |r|` for all `r : ℝ`. -/
lemma eta_sq_le_two_div_exp_mul_abs (r : ℝ) : eta (r ^ 2) ≤ (2 / Real.exp 1) * |r| := by
  have hr : 0 ≤ |r| := abs_nonneg r
  have heq : eta (r ^ 2) = 2 * |r| * eta |r| := by
    rw [← sq_abs r]; unfold eta
    by_cases h0 : |r| = 0
    · rw [h0]; simp
    · rw [Real.log_pow]; push_cast; ring
  rw [heq]
  have h1 := eta_le_inv_exp_one hr
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * |r|)
  have hring : 2 * |r| * (1 / Real.exp 1) = (2 / Real.exp 1) * |r| := by ring
  linarith

/-- Coordinate influence is at most `2 * ℙ(g = -1)` for every Boolean `g`. -/
lemma influence_le_two_mul_negProb {n : ℕ} {g : Cube n → ℝ} (hg : IsBoolean g) (i : Fin n) :
    influence i g ≤ 2 * ((1 - expect g) / 2) := by
  have hpt : ∀ x : Cube n,
      (deriv i g x) ^ 2 ≤ (1 - g x) / 2 + (1 - g (flipCoord x i)) / 2 := by
    intro x; unfold deriv
    rcases hg x with h1 | h1 <;> rcases hg (flipCoord x i) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  have hexp := expect_mono hpt
  rw [expect_add, expect_flipCoord i (fun x => (1 - g x) / 2)] at hexp
  have h1 : expect (fun x => (1 - g x) / 2) = (1 - expect g) / 2 := by
    rw [expect_div_const, expect_sub, expect_const]
  rw [h1] at hexp
  unfold influence
  linarith

/-- **Sharpened 1-Bit `q₀`-Entropy Decrement Bound**:
    For every Boolean `g : Cube (n + 1) → ℝ` with `q₀ := (1 - 𝔼[g]) / 2 = ℙ(g = -1)` and
    every coordinate `i : Fin (n + 1)`:
    `Δ_i(g) ≤ (6 + 4 * log 2 + 4 / e) * q₀` (`< 10.25 * q₀`). -/
theorem entropyDecrement_le_const_mul_negProb {n : ℕ} (i : Fin (n + 1))
    {g : Cube (n + 1) → ℝ} (hg : IsBoolean g) :
    entropyDecrement i g ≤ (6 + 4 * Real.log 2 + 4 / Real.exp 1) * ((1 - expect g) / 2) := by
  set q := (1 - expect g) / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith [expect_le_one_of_isBoolean hg]
  have hq1 : q ≤ 1 := by dsimp [q]; linarith [neg_one_le_expect_of_isBoolean hg]
  have hstep := entropyDecrement_le_condBitEntropy_add_two_influence i g
  have hI_le : influence i g ≤ 2 * q := influence_le_two_mul_negProb hg i
  -- Split condBitEntropy into S = ∅ and S ≠ ∅
  unfold condBitEntropy at hstep
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))] at hstep
  -- S ≠ ∅ sum ≤ (4 log 2) q
  have hrest_le : ∑ S ∈ univ.erase (∅ : Finset (Fin n)),
      (eta ((fourierCoeff g (liftSet i S)) ^ 2) + eta ((fourierCoeff g (insert i (liftSet i S))) ^ 2) -
        eta ((fourierCoeff g (liftSet i S)) ^ 2 + (fourierCoeff g (insert i (liftSet i S))) ^ 2)) ≤
      (4 * Real.log 2) * q := by
    have h1 : ∑ S ∈ univ.erase (∅ : Finset (Fin n)),
        (eta ((fourierCoeff g (liftSet i S)) ^ 2) + eta ((fourierCoeff g (insert i (liftSet i S))) ^ 2) -
          eta ((fourierCoeff g (liftSet i S)) ^ 2 + (fourierCoeff g (insert i (liftSet i S))) ^ 2)) ≤
        ∑ S ∈ univ.erase (∅ : Finset (Fin n)),
          ((fourierCoeff g (liftSet i S)) ^ 2 + (fourierCoeff g (insert i (liftSet i S))) ^ 2) * Real.log 2 :=
      sum_le_sum fun S _ => eta_add_eta_sub_eta_add_le_log_two (sq_nonneg _) (sq_nonneg _)
    rw [← sum_mul] at h1
    have hsum_le : ∑ S ∈ univ.erase (∅ : Finset (Fin n)),
        ((fourierCoeff g (liftSet i S)) ^ 2 + (fourierCoeff g (insert i (liftSet i S))) ^ 2) ≤ 4 * q := by
      have hp := parseval_boolean hg
      rw [sum_finset_split i, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))] at hp
      have hl0 : liftSet i (∅ : Finset (Fin n)) = ∅ := by simp [liftSet]
      rw [hl0, fourierCoeff_empty] at hp
      have hvar : 1 - (expect g) ^ 2 = 4 * q * (1 - q) := by dsimp [q]; ring
      nlinarith [sq_nonneg (fourierCoeff g (insert i ∅))]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact h1.trans (by nlinarith)
  -- S = ∅ term ≤ (2 + 4 / e) q
  have hzero_le :
      eta ((fourierCoeff g (liftSet i ∅)) ^ 2) + eta ((fourierCoeff g (insert i (liftSet i ∅))) ^ 2) -
        eta ((fourierCoeff g (liftSet i ∅)) ^ 2 + (fourierCoeff g (insert i (liftSet i ∅))) ^ 2) ≤
      (2 + 4 / Real.exp 1) * q := by
    set a := fourierCoeff g (liftSet i ∅)
    set d := fourierCoeff g (insert i (liftSet i ∅))
    have hsum_le1 : a ^ 2 + d ^ 2 ≤ 1 := by
      have hp := parseval_boolean hg
      rw [sum_finset_split i, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))] at hp
      have hnn : 0 ≤ ∑ S ∈ univ.erase (∅ : Finset (Fin n)),
          ((fourierCoeff g (liftSet i S)) ^ 2 + (fourierCoeff g (insert i (liftSet i S))) ^ 2) :=
        sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hsub_le : eta (a ^ 2) - eta (a ^ 2 + d ^ 2) ≤ d ^ 2 :=
      eta_sub_eta_add_le (sq_nonneg a) (sq_nonneg d) hsum_le1
    -- Bound |d| ≤ min(1, 2 q) using d = q₀ - q₁ where q₀, q₁ ∈ [0, 1] and (q₀ + q₁)/2 = q
    set g₀ := restrictBit i false g
    set g₁ := restrictBit i true g
    have hg₀ : IsBoolean g₀ := fun x => hg _
    have hg₁ : IsBoolean g₁ := fun x => hg _
    set q₀ := (1 - expect g₀) / 2
    set q₁ := (1 - expect g₁) / 2
    have hq₀0 : 0 ≤ q₀ := by dsimp [q₀]; linarith [expect_le_one_of_isBoolean hg₀]
    have hq₀1 : q₀ ≤ 1 := by dsimp [q₀]; linarith [neg_one_le_expect_of_isBoolean hg₀]
    have hq₁0 : 0 ≤ q₁ := by dsimp [q₁]; linarith [expect_le_one_of_isBoolean hg₁]
    have hq₁1 : q₁ ≤ 1 := by dsimp [q₁]; linarith [neg_one_le_expect_of_isBoolean hg₁]
    have hq_avg : (q₀ + q₁) / 2 = q := by
      have hs := expect_split i g
      dsimp [q, q₀, q₁, g₀, g₁]; linarith
    have hd_eq : d = q₁ - q₀ := by
      dsimp [d]
      rw [fourierCoeff_insert_liftSet_eq_half_diff i g ∅, fourierCoeff_empty, fourierCoeff_empty]
      dsimp [q₀, q₁, g₀, g₁]; ring
    have hd_abs_2q : |d| ≤ 2 * q := by
      rw [hd_eq, abs_le]; constructor <;> linarith
    have hd_abs_1 : |d| ≤ 1 := by
      rw [hd_eq, abs_le]; constructor <;> linarith
    have hd2_le : d ^ 2 ≤ 2 * q := by
      rw [← sq_abs d, sq]
      nlinarith [abs_nonneg d]
    have heta_d : eta (d ^ 2) ≤ (4 / Real.exp 1) * q := by
      have h1 := eta_sq_le_two_div_exp_mul_abs d
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      have h2 : (2 / Real.exp 1) * |d| ≤ (2 / Real.exp 1) * (2 * q) :=
        mul_le_mul_of_nonneg_left hd_abs_2q (by positivity)
      have hring : (2 / Real.exp 1) * (2 * q) = (4 / Real.exp 1) * q := by ring
      linarith
    linarith
  linarith

/-! ## Axiom Verification -/
#print axioms Standalone.GrossLSICut.gross_lsi_one_bit
#print axioms Standalone.GrossLSICut.gross_lsi
#print axioms Standalone.GrossLSICut.gross_lsi_fourier
#print axioms Standalone.GrossLSICut.hypercube_edge_isoperimetry
#print axioms Standalone.GrossLSICut.gross_lsi_cut_kl_bound
#print axioms Standalone.GrossLSICut.gross_lsi_cut_bound
#print axioms Standalone.GrossLSICut.gross_lsi_cut_symm
#print axioms Standalone.GrossLSICut.gross_lsi_cut_subset
#print axioms Standalone.GrossLSICut.random_restriction_entropy_reduction
#print axioms Standalone.GrossLSICut.entropyDecrement_le_const_mul_negProb

end Standalone.GrossLSICut
