import Standalone.BohnenblustHilleAndExactReduction

/-!
# Unconditional All-Real Inhomogeneous degree-2 real Bohnenblust--Hille, degree-3 real Bohnenblust--Hille, and degree-4 real Bohnenblust--Hille

100% self-contained, zero-external-hypothesis, standard-axiom Lean 4.33.1 formalization of
the degree-2, 3, and 4 scale-invariant real Bohnenblust--Hille bounds:

1. **`thm_real_BH2_unconditional`**: For ALL `n : ℕ` and ALL real `f : Cube n → ℝ`,
   `BH_m 2 f ≤ 180 * S12 f` (exact constant `< 179.92`).
2. **`thm_biased_BH2_bound` & `thm_biased_F2_bound`**: For ALL `n : ℕ`, `f : Cube n → ℝ`,
   `x : Cube n`, and `q ∈ (0, 1]`, `BH_2(f; ν_{√(1-q), x}) ≤ K_2(q) * S_{1,2}^{(D)}(f; ν_{√(1-q), x})`,
   whence `F_m 2 q f ≤ q * K_2(q) * S12 f`.
3. **`thm_real_BH3_unconditional`**: Combining `q = 2/3` with `thm_C_REC_endpoint_one`,
   `BH_m 3 f ≤ 1627 * S12 f` (exact constant `< 1626.30`).
4. **`thm_real_BH4_unconditional`**: Combining `q = 1/2` with `thm_C_REC_endpoint_one` (`q₂ = 3/4`)
   and `thm_C_REC_all_real` (`q₁ = q₃ = 1/2`), `BH_m 4 f ≤ 8841 * S12 f` (exact constant `< 8840.69`).
-/

open scoped BigOperators
open Finset

namespace Standalone.RealBH234Unconditional

open Standalone.GrossLSICut
open Standalone.HomogeneousDerivativeBounds
open Standalone.NoiseSmoothedConj43AndNonBooleanR11
open Standalone.BohnenblustHilleAndExactReduction

noncomputable section

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

/-! ## Part I: Matrix Splitting, `BH_2` Biased Bridge, and `S_{1,2}^{(D)}` -/

private def rootSign (t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ ((1 : ℝ) / 3) else -((-t) ^ ((1 : ℝ) / 3))

private lemma rootSign_zero : rootSign 0 = 0 := by
  simp [rootSign]

private lemma rootSign_mul (t : ℝ) : rootSign t * t = |t| ^ ((4 : ℝ) / 3) := by
  unfold rootSign
  split_ifs with ht
  · rw [abs_of_nonneg ht]
    have h := Real.rpow_add_of_nonneg ht (by norm_num : (0 : ℝ) ≤ 1 / 3) zero_le_one
    rw [Real.rpow_one, show (1 : ℝ) / 3 + 1 = 4 / 3 by norm_num] at h
    exact h.symm
  · rw [abs_of_neg (by linarith : t < 0)]
    have h := Real.rpow_add_of_nonneg (show 0 ≤ -t by linarith)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) zero_le_one
    rw [Real.rpow_one, show (1 : ℝ) / 3 + 1 = 4 / 3 by norm_num] at h
    rw [h, neg_mul, mul_neg]

private lemma rootSign_four (t : ℝ) : rootSign t ^ 4 = |t| ^ ((4 : ℝ) / 3) := by
  have hh : |rootSign t| = |t| ^ ((1 : ℝ) / 3) := by
    unfold rootSign
    split_ifs with ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (Real.rpow_nonneg ht _)]
    · rw [abs_of_neg (by linarith : t < 0), abs_neg,
        abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ -t by linarith) _)]
  rw [← Even.pow_abs (show Even 4 by decide), hh,
    ← Real.rpow_natCast _ 4, ← Real.rpow_mul (abs_nonneg _)]
  congr 1; norm_num

def biasedPair {n : ℕ} (q : ℝ) (x : Cube n) (f : Cube n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else biasedFourierCoeff q x f {i, j}

def biasedSpectrum {n : ℕ} (q : ℝ) (x : Cube n) (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |biasedPair q x f i j| ^ ((4 : ℝ) / 3)

lemma biasedPair_symm {n : ℕ} (q : ℝ) (x : Cube n) (f : Cube n → ℝ) (i j : Fin n) :
    biasedPair q x f i j = biasedPair q x f j i := by
  unfold biasedPair
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), Finset.pair_comm]

lemma biasedSpectrum_nonneg {n : ℕ} (q : ℝ) (x : Cube n) (f : Cube n → ℝ) :
    0 ≤ biasedSpectrum q x f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

def biasedEdges {n : ℕ} (b : Mat n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, b i j ^ 4

lemma biasedEdges_nonneg {n : ℕ} (b : Mat n) : 0 ≤ biasedEdges b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

def biasedPairForm {n : ℕ} (q : ℝ) (x : Cube n) (f : Cube n → ℝ) (b : Mat n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, b i j * biasedPair q x f i j

private lemma holder_two_mat {n : ℕ} {a b : Mat n} (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, 0 ≤ b i j)
    {θ : ℝ} (ht : 0 < θ) (ht' : θ < 1) :
    (∑ i : Fin n, ∑ j : Fin n, a i j ^ θ * b i j ^ (1 - θ)) ≤
      (∑ i : Fin n, ∑ j : Fin n, a i j) ^ θ * (∑ i : Fin n, ∑ j : Fin n, b i j) ^ (1 - θ) := by
  apply le_trans (sum_le_sum fun i _ => finset_holder_rpow univ
    (fun j _ => ha i j) (fun j _ => hb i j) ht ht')
  exact finset_holder_rpow univ (fun i _ => sum_nonneg fun j _ => ha i j)
    (fun i _ => sum_nonneg fun j _ => hb i j) ht ht'

lemma holder_biasedPairForm {n : ℕ} (q : ℝ) (x : Cube n) (f : Cube n → ℝ) (b : Mat n) :
    |biasedPairForm q x f b| ≤
      biasedEdges b ^ ((1 : ℝ) / 4) * biasedSpectrum q x f ^ ((3 : ℝ) / 4) := by
  have hh := holder_two_mat (a := fun i j => b i j ^ 4)
    (b := fun i j => |biasedPair q x f i j| ^ ((4 : ℝ) / 3))
    (fun _ _ => by positivity) (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hh
  refine le_trans ?_ hh
  unfold biasedPairForm
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine sum_congr rfl fun j _ => ?_
  rw [abs_mul, ← Real.rpow_mul (abs_nonneg _),
    show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, Real.rpow_one,
    ← Even.pow_abs (show Even 4 by decide), ← Real.rpow_natCast |b i j| 4,
    ← Real.rpow_mul (abs_nonneg _)]
  norm_num

private lemma orient_mat {n : ℕ} {c : Mat n} (hd : ∀ i, c i i = 0)
    (hs : ∀ i j, c i j = c j i) (he : biasedEdges c = 1) :
    ∃ a : Mat n, (∀ i, a i i = 0) ∧ (∀ i, ∑ j : Fin n, a i j ^ 2 ≤ 1) ∧
      biasedEdges a ≤ 16 ∧ (∀ i j, a i j + a j i = 2 * c i j) := by
  let d : Fin n → ℝ := fun i => Real.sqrt (∑ j : Fin n, c i j ^ 4)
  have hd0 : ∀ i, 0 ≤ d i := fun i => Real.sqrt_nonneg _
  have hd2 : ∀ i, d i ^ 2 = ∑ j : Fin n, c i j ^ 4 := fun i =>
    Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)
  have htotal : ∑ i : Fin n, d i ^ 2 = 1 := by simp_rw [hd2]; exact he
  have hle : ∀ i j, c i j ^ 4 ≤ d i ^ 2 := fun i j => by
    rw [hd2]
    exact single_le_sum (f := fun j => c i j ^ 4) (fun _ _ => by positivity) (mem_univ j)
  have hzero : ∀ i, d i = 0 → ∀ j, c i j = 0 := by
    intro i hi j
    have h := hle i j; rw [hi] at h
    by_contra hn
    have hp := pow_pos (sq_pos_of_ne_zero hn) 2
    nlinarith
  let a : Mat n := fun i j => 2 * c i j * (d j / (d i + d j))
  have hcap : ∀ i, ∑ j : Fin n, a i j ^ 2 ≤ 1 := by
    intro i
    rcases (hd0 i).eq_or_lt with hi | hi
    · simp [a, hzero i hi.symm]
    have hrow : (∑ j : Fin n, c i j ^ 2 * d j) ^ 2 ≤ d i ^ 2 := by
      have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun j => c i j ^ 2) d
      rw [htotal, mul_one] at h
      rw [hd2]
      exact h.trans_eq (sum_congr rfl fun j _ => by ring)
    apply le_of_mul_le_mul_left _ hi
    rw [mul_sum, mul_one]
    refine le_trans (b := ∑ j : Fin n, c i j ^ 2 * d j) (sum_le_sum fun j _ => ?_) ?_
    · dsimp only [a]
      have hj := hd0 j
      rw [mul_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (c i j)) hj) (sq_nonneg (d i - d j))]
    · nlinarith
  have ha4 : biasedEdges a ≤ 16 := by
    calc biasedEdges a
        ≤ ∑ i : Fin n, ∑ j : Fin n, 16 * c i j ^ 4 := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          have hi := hd0 i
          have hj := hd0 j
          have hdiv : d j / (d i + d j) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
          dsimp only [a]
          rw [mul_pow, mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hdiv)
      _ = 16 := by
          simp only [← mul_sum]; change 16 * biasedEdges c = 16; rw [he, mul_one]
  refine ⟨a, by simp [a, hd], hcap, ha4, ?_⟩
  intro i j
  dsimp only [a]
  rw [hs j i]
  rcases (hd0 i).eq_or_lt with hi | hi
  · simp [hzero i hi.symm]
  · have hj := hd0 j
    rw [add_comm (d j) (d i)]
    field_simp
    ring

lemma extremal_biased_assignment {n : ℕ} (q : ℝ) (x : Cube n) (f : Cube n → ℝ)
    (hs : 0 < biasedSpectrum q x f) :
    ∃ b : Mat n, (∀ i, b i i = 0) ∧ (∀ i, ∑ j : Fin n, b i j ^ 2 ≤ 1) ∧
      biasedEdges b ≤ 16 ∧ biasedPairForm q x f b = biasedSpectrum q x f ^ ((3 : ℝ) / 4) := by
  let D : ℝ := biasedSpectrum q x f ^ ((1 : ℝ) / 4)
  have hD : 0 < D := Real.rpow_pos_of_pos hs _
  let c : Mat n := fun i j => rootSign (biasedPair q x f i j) / D
  have hc_diag : ∀ i, c i i = 0 := fun i => by simp [c, biasedPair, rootSign_zero]
  have hc_sym : ∀ i j, c i j = c j i := fun i j => by dsimp [c]; rw [biasedPair_symm]
  have hc_ed : biasedEdges c = 1 := by
    have hD4 : D ^ 4 = biasedSpectrum q x f := by
      dsimp [D]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hs.le]
      norm_num
    simp only [biasedEdges, c, div_pow, hD4, rootSign_four, ← sum_div]
    exact div_self hs.ne'
  have hc_pair : biasedPairForm q x f c = biasedSpectrum q x f ^ ((3 : ℝ) / 4) := by
    simp only [biasedPairForm, c, div_mul_eq_mul_div, rootSign_mul, ← sum_div]
    change biasedSpectrum q x f / D = _
    rw [div_eq_iff hD.ne']
    dsimp [D]
    rw [← Real.rpow_add hs, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
  obtain ⟨b, h0, hcap, hed, hp⟩ := orient_mat hc_diag hc_sym hc_ed
  refine ⟨b, h0, hcap, hed, ?_⟩
  rw [← hc_pair]
  have h : biasedPairForm q x f b + biasedPairForm q x f b = 2 * biasedPairForm q x f c := by
    unfold biasedPairForm
    nth_rw 2 [sum_comm]
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [biasedPair_symm q x f j i, ← add_mul, hp]; ring
  linarith

lemma biasedSpectrum_eq_two_mul_sum {n : ℕ} (q : ℝ) (x : Cube n) (f : Cube n → ℝ) :
    biasedSpectrum q x f =
      2 * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
        |biasedFourierCoeff q x f S| ^ ((4 : ℝ) / 3) := by
  unfold biasedSpectrum
  let g : Finset (Fin n) → ℝ := fun S => |biasedFourierCoeff q x f S| ^ ((4 : ℝ) / 3)
  have h1 : ∑ i : Fin n, ∑ j : Fin n, |biasedPair q x f i j| ^ ((4 : ℝ) / 3) =
      ∑ i : Fin n, ∑ j ∈ univ.erase i, g {i, j} := by
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase univ _ (mem_univ i)]
    have hdiag : |biasedPair q x f i i| ^ ((4 : ℝ) / 3) = 0 := by
      simp [biasedPair, Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0)]
    rw [hdiag, zero_add]
    refine sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (mem_erase.mp hj).1.symm
    simp [biasedPair, g, hij]
  rw [h1]
  -- Count pairs via `Finset.powersetCard 2`:
  have h2 : ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, g S =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
        (∑ i ∈ S, ∑ j ∈ S.erase i, (1 / 2 : ℝ) * g {i, j}) := by
    refine sum_congr rfl fun S hS => ?_
    rcases Finset.card_eq_two.mp (mem_powersetCard.mp hS).2 with ⟨a, b, hab, rfl⟩
    have ha : ({a, b} : Finset (Fin n)).erase a = {b} := by
      ext z; simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩; exact absurd rfl hne; rfl
      · rintro rfl; exact ⟨hab.symm, Or.inr rfl⟩
    have hb : ({a, b} : Finset (Fin n)).erase b = {a} := by
      ext z; simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩; rfl; exact absurd rfl hne
      · rintro rfl; exact ⟨hab, Or.inl rfl⟩
    rw [sum_pair hab, ha, hb, sum_singleton, sum_singleton, Finset.pair_comm b a]
    ring
  rw [h2, mul_sum]
  -- Flatten `∑ S ∈ powersetCard 2, ∑ i ∈ S, ∑ j ∈ S.erase i, g {i, j}` into `∑ i, ∑ j ≠ i, g {i, j}`:
  have h3 : (∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
      2 * ∑ i ∈ S, ∑ j ∈ S.erase i, (1 / 2 : ℝ) * g {i, j}) =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
        ∑ i ∈ S, ∑ j ∈ S.erase i, g {i, j} := by
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => by ring
  rw [h3]
  symm
  let p : Fin n × Fin n → Finset (Fin n) := fun ij => {ij.1, ij.2}
  let offDiagSet : Finset (Fin n × Fin n) := univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2)
  have hoff : ∑ i : Fin n, ∑ j ∈ univ.erase i, g {i, j} =
      ∑ ij ∈ offDiagSet, g {ij.1, ij.2} := by
    have : ∀ i : Fin n, ∑ j ∈ univ.erase i, g {i, j} =
        ∑ j : Fin n, if i ≠ j then g {i, j} else 0 := by
      intro i
      rw [← sum_filter]
      congr 1; ext j; simp [ne_comm]
    simp_rw [this]
    have hprod : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then g {i, j} else 0) =
        ∑ ij : Fin n × Fin n, if ij.1 ≠ ij.2 then g {ij.1, ij.2} else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod, ← sum_filter]
  rw [hoff]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := offDiagSet)
    (t := (univ : Finset (Fin n)).powersetCard 2)
    (fun ij hij => mem_powersetCard.mpr ⟨subset_univ _, card_pair (mem_filter.mp hij).2⟩)
    (fun ij => g {ij.1, ij.2})
  rw [← hfib]
  refine sum_congr rfl fun S hS => ?_
  rcases Finset.card_eq_two.mp (mem_powersetCard.mp hS).2 with ⟨a, b, hab, rfl⟩
  have ha : ({a, b} : Finset (Fin n)).erase a = {b} := by
    ext z; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩; exact absurd rfl hne; rfl
    · rintro rfl; exact ⟨hab.symm, Or.inr rfl⟩
  have hb : ({a, b} : Finset (Fin n)).erase b = {a} := by
    ext z; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩; rfl; exact absurd rfl hne
    · rintro rfl; exact ⟨hab, Or.inl rfl⟩
  have hfib_eq : offDiagSet.filter (fun ij => p ij = ({a, b} : Finset (Fin n))) =
      {(a, b), (b, a)} := by
    ext ⟨u, v⟩
    simp only [mem_filter, offDiagSet, mem_univ, true_and, mem_insert, mem_singleton,
      Prod.mk.injEq, p]
    constructor
    · rintro ⟨huv, heq⟩
      have hu : u ∈ ({a, b} : Finset (Fin n)) := by rw [← heq]; simp
      have hv : v ∈ ({a, b} : Finset (Fin n)) := by rw [← heq]; simp
      rcases mem_insert.mp hu with rfl | hu'
      · left; refine ⟨rfl, ?_⟩
        rcases mem_insert.mp hv with rfl | hv'
        · exact absurd rfl huv
        · exact mem_singleton.mp hv'
      · right; refine ⟨mem_singleton.mp hu', ?_⟩
        rcases mem_insert.mp hv with rfl | hv'
        · rfl
        · rw [mem_singleton.mp hu', mem_singleton.mp hv'] at huv
          exact absurd rfl huv
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hab, rfl⟩
      · exact ⟨hab.symm, Finset.pair_comm _ _⟩
  rw [hfib_eq, sum_pair (fun h => hab (Prod.mk.inj h).1), sum_pair hab, ha, hb,
    sum_singleton, sum_singleton]

lemma F_m_2_eq_expect_biasedSpectrum {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : Cube n → ℝ) :
    F_m 2 q f = expect (fun x => biasedSpectrum q x f ^ ((3 : ℝ) / 2)) := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · unfold F_m
    simp only [Nat.cast_ofNat, Nat.factorial_two, one_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul]
    have hspec0 : ∀ x : Cube n, biasedSpectrum 0 x f = 0 := by
      intro x
      unfold biasedSpectrum biasedPair biasedFourierCoeff biasedWalsh
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · simp [Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0)]
      · have hzero : ∀ y : Cube n, ∏ k ∈ ({i, j} : Finset (Fin n)),
            (bitSign (y k) - Real.sqrt (1 - 0) * bitSign (x k)) / Real.sqrt 0 = 0 := by
          intro y
          simp [Real.sqrt_zero, div_zero, prod_insert (by simp [hij] : i ∉ ({j} : Finset (Fin n)))]
        simp [Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0), hzero]
    simp [hspec0, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0), GrossLSICut.expect_const]
  · unfold F_m
    have hcoef : ((2 : ℕ) : ℝ) * ((2 : ℕ).factorial : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) =
        2 * Real.sqrt 2 := by
      simp [Nat.factorial, Real.sqrt_eq_rpow]
    have hexp1 : (2 * ((2 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) + 1) = (4 : ℝ) / 3 := by norm_num
    have hexp2 : (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 := by norm_num
    rw [hcoef, hexp1, hexp2, ← expect_const_mul]
    refine expect_congr fun x => ?_
    rw [biasedSpectrum_eq_two_mul_sum, Real.mul_rpow (by norm_num)
      (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
    have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h2]
    have hsum : ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
          |biasedFourierCoeff q x f S| ^ ((4 : ℝ) / 3) =
        q ^ ((4 : ℝ) / 3) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2,
          |uR q S f x| ^ ((4 : ℝ) / 3) := by
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [biasedFourierCoeff_eq_uR hqpos hq1 x f S, (mem_powersetCard.mp hS).2,
        Real.sq_sqrt hqpos.le, abs_mul, abs_of_nonneg hqpos.le,
        Real.mul_rpow hqpos.le (abs_nonneg _)]
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg hqpos.le _)
      (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hqpos.le, show (4 : ℝ) / 3 * (3 / 2) = 2 by norm_num,
      Real.rpow_two]
    ring

lemma biasedSpectrum_one_eq_BH_m {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    biasedSpectrum 1 x f ^ ((3 : ℝ) / 2) = BH_m 2 f := by
  have h1 : biasedFourierCoeff 1 x f = GrossLSICut.fourierCoeff f := by
    funext S
    unfold biasedFourierCoeff biasedWalsh GrossLSICut.fourierCoeff GrossLSICut.expect walsh
    have hker : ∀ y : Cube n, noiseKernel (Real.sqrt (1 - 1)) x y = ((2 : ℝ) ^ n)⁻¹ := by
      intro y
      unfold noiseKernel
      simp [Real.sqrt_zero, prod_const, card_univ, Fintype.card_fin]
    simp_rw [hker, sub_self, Real.sqrt_zero, zero_mul, sub_zero, Real.sqrt_one, div_one]
    have hrw : (∑ y : Cube n, ((2 : ℝ) ^ n)⁻¹ * f y * ∏ i ∈ S, bitSign (y i)) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ y : Cube n, f y * ∏ i ∈ S, bitSign (y i) := by
      rw [mul_sum]; refine sum_congr rfl fun y _ => by ring
    rw [hrw, inv_mul_eq_div]
  unfold BH_m
  have hcoef : ((2 : ℕ) : ℝ) * ((2 : ℕ).factorial : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) =
      2 * Real.sqrt 2 := by
    simp [Nat.factorial, Real.sqrt_eq_rpow]
  have hexp1 : (2 * ((2 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) + 1) = (4 : ℝ) / 3 := by norm_num
  have hexp2 : (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 := by norm_num
  rw [hcoef, hexp1, hexp2, biasedSpectrum_eq_two_mul_sum,
    Real.mul_rpow (by norm_num) (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
  have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [h2, h1]

def S12D {n : ℕ} (q : ℝ) (x : Cube n) (f : Cube n → ℝ) : ℝ :=
  q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
    (∑ i : Fin n, |GrossLSICut.deriv i f y|) ^ 2

lemma S12D_nonneg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : Cube n) (f : Cube n → ℝ) :
    0 ≤ S12D q x f := by
  have hρ : |Real.sqrt (1 - q)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith)
  exact mul_nonneg hq0 (sum_nonneg fun y _ => mul_nonneg (noiseKernel_nonneg hρ x y) (sq_nonneg _))

lemma expect_S12D {n : ℕ} (q : ℝ) (f : Cube n → ℝ) :
    expect (fun x => S12D q x f) = q * S12 f := by
  unfold S12D S12
  rw [expect_const_mul, expect_noiseKernel_sum]

lemma S12D_one_eq_S12 {n : ℕ} (x : Cube n) (f : Cube n → ℝ) :
    S12D 1 x f = S12 f := by
  unfold S12D S12 GrossLSICut.expect
  have hker : ∀ y : Cube n, noiseKernel (Real.sqrt (1 - 1)) x y = ((2 : ℝ) ^ n)⁻¹ := by
    intro y
    unfold noiseKernel
    simp [Real.sqrt_zero, prod_const, card_univ, Fintype.card_fin, inv_pow]
  simp_rw [hker, one_mul, ← mul_sum, inv_mul_eq_div]

/-! ## Part II: Unified Biased Riesz-Product Engine -/

def nuBit (q : ℝ) (s_x b : Bool) : ℝ :=
  (1 + Real.sqrt (1 - q) * bitSign s_x * bitSign b) / 2

def phiBit (q : ℝ) (s_x b : Bool) : ℝ :=
  (bitSign b - Real.sqrt (1 - q) * bitSign s_x) / Real.sqrt q

lemma nuBit_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s_x b : Bool) :
    0 ≤ nuBit q s_x b := by
  unfold nuBit
  have hρ : |Real.sqrt (1 - q)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hmul : |Real.sqrt (1 - q) * bitSign s_x * bitSign b| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_bitSign, abs_bitSign, mul_one, mul_one]
    exact hρ
  linarith [(abs_le.mp hmul).1]

lemma nuBit_sum {q : ℝ} (s_x : Bool) :
    nuBit q s_x false + nuBit q s_x true = 1 := by
  unfold nuBit; simp [bitSign]; ring

lemma nuBit_phiBit_sum {q : ℝ} (hq0 : 0 < q) (s_x : Bool) :
    nuBit q s_x false * phiBit q s_x false + nuBit q s_x true * phiBit q s_x true = 0 := by
  unfold nuBit phiBit
  have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  cases s_x <;> simp [bitSign] <;> field_simp [hsq] <;> ring

lemma nuBit_phiBit_sq_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (s_x : Bool) :
    nuBit q s_x false * phiBit q s_x false ^ 2 +
      nuBit q s_x true * phiBit q s_x true ^ 2 = 1 := by
  unfold nuBit phiBit
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hρ2 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  cases s_x <;> simp [bitSign] <;> field_simp [hsq_ne] <;> nlinarith [hsq, hρ2]

lemma noiseKernel_eq_prod_nuBit {n : ℕ} (q : ℝ) (x y : Cube n) :
    noiseKernel (Real.sqrt (1 - q)) x y = ∏ i : Fin n, nuBit q (x i) (y i) := rfl

lemma biasedWalsh_singleton {n : ℕ} (q : ℝ) (x : Cube n) (i : Fin n) (y : Cube n) :
    biasedWalsh q x {i} y = phiBit q (x i) (y i) := by
  unfold biasedWalsh phiBit; simp

lemma nuBit_phiBit_deriv_pair {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (s_x b : Bool) :
    nuBit q s_x b * phiBit q s_x b = Real.sqrt q * bitSign b / 2 := by
  unfold nuBit phiBit
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hρ2 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  cases s_x <;> cases b <;> simp [bitSign] <;> field_simp [hsq_ne] <;> nlinarith [hsq, hρ2]

lemma sum_nu_mul_phi_U_le {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : Cube n)
    (f U : Cube n → ℝ) (i : Fin n) (hU : ∀ y, U (flipCoord y i) = U y) :
    |∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y * phiBit q (x i) (y i) * U y| ≤
      Real.sqrt q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
        |GrossLSICut.deriv i f y| * |U y| := by
  have hρ : |Real.sqrt (1 - q)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith)
  let ν_rest : Cube n → ℝ := fun y =>
    ∏ j ∈ univ.erase i, nuBit q (x j) (y j)
  have hν_split : ∀ y : Cube n,
      noiseKernel (Real.sqrt (1 - q)) x y = nuBit q (x i) (y i) * ν_rest y := by
    intro y
    rw [noiseKernel_eq_prod_nuBit, ← Finset.mul_prod_erase univ _ (mem_univ i)]
  have hν_flip : ∀ y : Cube n, ν_rest (flipCoord y i) = ν_rest y := by
    intro y
    refine prod_congr rfl fun j hj => ?_
    simp [flipCoord, (mem_erase.mp hj).1]
  have hν_add : ∀ y : Cube n,
      noiseKernel (Real.sqrt (1 - q)) x y + noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) =
        ν_rest y := by
    intro y
    rw [hν_split y, hν_split (flipCoord y i), hν_flip y, ← add_mul]
    have hsum : nuBit q (x i) (y i) + nuBit q (x i) (flipCoord y i i) = 1 := by
      cases hy : y i <;> simp [flipCoord, hy, nuBit_sum]
      rw [add_comm]; exact nuBit_sum (x i)
    rw [hsum, one_mul]
  have h2_lhs : 2 * ∑ y : Cube n,
      noiseKernel (Real.sqrt (1 - q)) x y * f y * phiBit q (x i) (y i) * U y =
      ∑ y : Cube n, ν_rest y * (Real.sqrt q * bitSign (y i) * GrossLSICut.deriv i f y) * U y := by
    have hflip_sum := Fintype.sum_equiv (flipEquiv i)
      (fun y => noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) * f (flipCoord y i) *
        phiBit q (x i) (flipCoord y i i) * U (flipCoord y i))
      (fun y => noiseKernel (Real.sqrt (1 - q)) x y * f y * phiBit q (x i) (y i) * U y)
      (fun _ => rfl)
    have hadd : 2 * ∑ y : Cube n,
        noiseKernel (Real.sqrt (1 - q)) x y * f y * phiBit q (x i) (y i) * U y =
        ∑ y : Cube n, (noiseKernel (Real.sqrt (1 - q)) x y * f y * phiBit q (x i) (y i) * U y +
          noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) * f (flipCoord y i) *
            phiBit q (x i) (flipCoord y i i) * U (flipCoord y i)) := by
      rw [sum_add_distrib, ← hflip_sum]; ring
    rw [hadd]
    refine sum_congr rfl fun y _ => ?_
    rw [hν_split y, hν_split (flipCoord y i), hν_flip y, hU y]
    have hp1 : nuBit q (x i) (y i) * phiBit q (x i) (y i) = Real.sqrt q * bitSign (y i) / 2 :=
      nuBit_phiBit_deriv_pair hq0 hq1 (x i) (y i)
    have hp2 : nuBit q (x i) (flipCoord y i i) * phiBit q (x i) (flipCoord y i i) =
        -(Real.sqrt q * bitSign (y i) / 2) := by
      rw [nuBit_phiBit_deriv_pair hq0 hq1]
      cases hy : y i <;> simp [flipCoord, hy, bitSign] <;> ring
    have hderiv : bitSign (y i) * GrossLSICut.deriv i f y =
        bitSign (y i) * (f y - f (flipCoord y i)) / 2 := by
      unfold GrossLSICut.deriv; ring
    calc (nuBit q (x i) (y i) * ν_rest y) * f y * phiBit q (x i) (y i) * U y +
          (nuBit q (x i) (flipCoord y i i) * ν_rest y) * f (flipCoord y i) *
            phiBit q (x i) (flipCoord y i i) * U y
        = ν_rest y * U y * ((nuBit q (x i) (y i) * phiBit q (x i) (y i)) * f y +
            (nuBit q (x i) (flipCoord y i i) * phiBit q (x i) (flipCoord y i i)) *
              f (flipCoord y i)) := by ring
      _ = ν_rest y * U y * ((Real.sqrt q * bitSign (y i) / 2) * f y +
            -(Real.sqrt q * bitSign (y i) / 2) * f (flipCoord y i)) := by rw [hp1, hp2]
      _ = ν_rest y * (Real.sqrt q * (bitSign (y i) * (f y - f (flipCoord y i)) / 2)) * U y := by
          ring
      _ = ν_rest y * (Real.sqrt q * bitSign (y i) * GrossLSICut.deriv i f y) * U y := by
          rw [← hderiv]; ring
  have h2_rhs : 2 * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
        |GrossLSICut.deriv i f y| * |U y| =
      ∑ y : Cube n, ν_rest y * |GrossLSICut.deriv i f y| * |U y| := by
    have hflip_sum := Fintype.sum_equiv (flipEquiv i)
      (fun y => noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) *
        |GrossLSICut.deriv i f (flipCoord y i)| * |U (flipCoord y i)|)
      (fun y => noiseKernel (Real.sqrt (1 - q)) x y * |GrossLSICut.deriv i f y| * |U y|)
      (fun _ => rfl)
    have hadd : 2 * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          |GrossLSICut.deriv i f y| * |U y| =
        ∑ y : Cube n, (noiseKernel (Real.sqrt (1 - q)) x y * |GrossLSICut.deriv i f y| * |U y| +
          noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) *
            |GrossLSICut.deriv i f (flipCoord y i)| * |U (flipCoord y i)|) := by
      rw [sum_add_distrib, ← hflip_sum]; ring
    rw [hadd]
    refine sum_congr rfl fun y _ => ?_
    rw [deriv_flipCoord, abs_neg, hU y, ← hν_add y]
    ring
  have hν_nn : ∀ y, 0 ≤ ν_rest y := fun y => prod_nonneg fun j _ => nuBit_nonneg hq0.le hq1 (x j) (y j)
  have hle : |2 * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y *
      phiBit q (x i) (y i) * U y| ≤
      2 * (Real.sqrt q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
        |GrossLSICut.deriv i f y| * |U y|) := by
    rw [h2_lhs, mul_left_comm, h2_rhs, mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hν_nn y),
      abs_of_nonneg (Real.sqrt_nonneg q), abs_bitSign, mul_one]
    exact le_of_eq (by ring)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
  linarith

lemma valid_biased_initial {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : Cube n)
    (f : Cube n → ℝ) :
    biasedSpectrum q x f ^ ((3 : ℝ) / 4) ≤
      ((n : ℝ) ^ 2) ^ ((3 : ℝ) / 4) * Real.sqrt (S12D q x f) := by
  have hρ : |Real.sqrt (1 - q)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hpair_le : ∀ i j : Fin n, |biasedPair q x f i j| ≤ Real.sqrt (S12D q x f) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [biasedPair, Real.sqrt_nonneg]
    · unfold biasedPair
      rw [if_neg hij]
      have hfc : biasedFourierCoeff q x f {i, j} =
          ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y *
            phiBit q (x i) (y i) * phiBit q (x j) (y j) := by
        unfold biasedFourierCoeff biasedWalsh
        refine sum_congr rfl fun y _ => ?_
        rw [prod_pair hij]
        simp [phiBit, mul_assoc]
      rw [hfc]
      have hU : ∀ y, phiBit q (x j) (flipCoord y i j) = phiBit q (x j) (y j) := by
        intro y; simp [flipCoord, Ne.symm hij]
      have h1 := sum_nu_mul_phi_U_le hq0 hq1 x f (fun y => phiBit q (x j) (y j)) i hU
      have hcs : ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          |GrossLSICut.deriv i f y| * |phiBit q (x j) (y j)| ≤
          Real.sqrt (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            (GrossLSICut.deriv i f y) ^ 2) *
          Real.sqrt (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            (phiBit q (x j) (y j)) ^ 2) := by
        have hcs' := sum_mul_sq_le_sq_mul_sq (univ : Finset (Cube n))
          (fun y => Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) * |GrossLSICut.deriv i f y|)
          (fun y => Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) * |phiBit q (x j) (y j)|)
        have hL : ∑ y : Cube n,
            (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) * |GrossLSICut.deriv i f y|) *
            (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) * |phiBit q (x j) (y j)|) =
            ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
              |GrossLSICut.deriv i f y| * |phiBit q (x j) (y j)| := by
          refine sum_congr rfl fun y _ => ?_
          rw [show (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) * |GrossLSICut.deriv i f y|) *
              (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) * |phiBit q (x j) (y j)|) =
              (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y)) ^ 2 *
                |GrossLSICut.deriv i f y| * |phiBit q (x j) (y j)| by ring,
            Real.sq_sqrt (noiseKernel_nonneg hρ x y)]
        have hR1 : ∑ y : Cube n,
            (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) * |GrossLSICut.deriv i f y|) ^ 2 =
            ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
              (GrossLSICut.deriv i f y) ^ 2 := by
          refine sum_congr rfl fun y _ => ?_
          rw [mul_pow, Real.sq_sqrt (noiseKernel_nonneg hρ x y), sq_abs]
        have hR2 : ∑ y : Cube n,
            (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) * |phiBit q (x j) (y j)|) ^ 2 =
            ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * (phiBit q (x j) (y j)) ^ 2 := by
          refine sum_congr rfl fun y _ => ?_
          rw [mul_pow, Real.sq_sqrt (noiseKernel_nonneg hρ x y), sq_abs]
        rw [hL, hR1, hR2] at hcs'
        have hsq := Real.sqrt_le_sqrt hcs'
        have hsq_nn : 0 ≤ ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            |GrossLSICut.deriv i f y| * |phiBit q (x j) (y j)| :=
          sum_nonneg fun y _ => mul_nonneg (mul_nonneg (noiseKernel_nonneg hρ x y) (abs_nonneg _)) (abs_nonneg _)
        rw [Real.sqrt_mul (sum_nonneg fun y _ => mul_nonneg (noiseKernel_nonneg hρ x y) (sq_nonneg _)),
          Real.sqrt_sq hsq_nn] at hsq
        exact hsq
      have hphi_sq : ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (phiBit q (x j) (y j)) ^ 2 = 1 := by
        have h := biasedWalsh_orthonormal hq0 hq1 x {j} {j}
        rw [if_pos rfl] at h
        calc ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * (phiBit q (x j) (y j)) ^ 2
            = ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
                biasedWalsh q x {j} y * biasedWalsh q x {j} y := by
              refine sum_congr rfl fun y _ => ?_
              rw [biasedWalsh_singleton]; ring
          _ = 1 := h
      have hderiv_le : ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (GrossLSICut.deriv i f y) ^ 2 ≤
          ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            (∑ k : Fin n, |GrossLSICut.deriv k f y|) ^ 2 := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (noiseKernel_nonneg hρ x y)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (single_le_sum (f := fun k => |GrossLSICut.deriv k f y|)
            (fun _ _ => abs_nonneg _) (mem_univ i)) 2
      rw [hphi_sq, Real.sqrt_one, mul_one] at hcs
      refine h1.trans ((mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg q)).trans ?_)
      rw [← Real.sqrt_mul hq0.le]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hderiv_le hq0.le)
  have hspec : biasedSpectrum q x f ≤ (n : ℝ) ^ 2 * S12D q x f ^ ((2 : ℝ) / 3) := by
    have hterm : ∀ i j : Fin n, |biasedPair q x f i j| ^ ((4 : ℝ) / 3) ≤
        S12D q x f ^ ((2 : ℝ) / 3) := by
      intro i j
      have h1 := Real.rpow_le_rpow (abs_nonneg _) (hpair_le i j) (by norm_num : (0 : ℝ) ≤ 4 / 3)
      refine h1.trans (le_of_eq ?_)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (S12D_nonneg hq0.le hq1 x f)]
      congr 1; norm_num
    calc biasedSpectrum q x f
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, S12D q x f ^ ((2 : ℝ) / 3) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
      _ = (n : ℝ) ^ 2 * S12D q x f ^ ((2 : ℝ) / 3) := by
          simp [sq, mul_assoc]
  have hpow := Real.rpow_le_rpow (biasedSpectrum_nonneg q x f) hspec
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (S12D_nonneg hq0.le hq1 x f) _),
    ← Real.rpow_mul (S12D_nonneg hq0.le hq1 x f),
    show (2 : ℝ) / 3 * (3 / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hpow
  exact hpow

/-! ### Complex Product Expansion & Random Restriction under Biased Measure -/

def cAtom (c : ℝ) (φ : Bool → ℝ) (b : Bool) : ℂ :=
  1 + ((c * φ b : ℝ) : ℂ) * Complex.I

def cPoly {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → Bool → ℝ) (S : Finset (Fin n)) (x : Cube n) : ℂ :=
  ∏ i ∈ S, cAtom (a i) (φ i) (x i)

def cRemPoly {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → Bool → ℝ) (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  (cPoly a φ S x).re - 1

lemma cAtom_normSq (c : ℝ) (φ : Bool → ℝ) (b : Bool) :
    Complex.normSq (cAtom c φ b) = 1 + (c * φ b) ^ 2 := by
  simp [cAtom, Complex.normSq_apply]; ring

lemma cPoly_normSq {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → Bool → ℝ) (S : Finset (Fin n)) (x : Cube n) :
    Complex.normSq (cPoly a φ S x) = ∏ i ∈ S, (1 + (a i * φ i (x i)) ^ 2) := by
  unfold cPoly
  rw [map_prod]
  exact prod_congr rfl fun _ _ => cAtom_normSq _ _ _

lemma cPoly_norm_le_exp {n : ℕ} {a : Fin n → ℝ} {φ : Fin n → Bool → ℝ}
    {S : Finset (Fin n)} {x : Cube n} {B : ℝ}
    (hB : ∑ i ∈ S, (a i * φ i (x i)) ^ 2 ≤ B) :
    ‖cPoly a φ S x‖ ≤ Real.exp (B / 2) := by
  have h1 : Complex.normSq (cPoly a φ S x) ≤ Real.exp B := by
    rw [cPoly_normSq]
    calc ∏ i ∈ S, (1 + (a i * φ i (x i)) ^ 2)
        ≤ ∏ i ∈ S, Real.exp ((a i * φ i (x i)) ^ 2) :=
          prod_le_prod (fun i _ => by positivity)
            (fun i _ => by linarith [Real.add_one_le_exp ((a i * φ i (x i)) ^ 2)])
      _ = Real.exp (∑ i ∈ S, (a i * φ i (x i)) ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp B := Real.exp_le_exp.mpr hB
  rw [Complex.normSq_eq_norm_sq] at h1
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (norm_nonneg _)] at h2
  calc ‖cPoly a φ S x‖ ≤ Real.sqrt (Real.exp B) := h2
    _ = Real.sqrt (Real.exp (B / 2) * Real.exp (B / 2)) := by rw [← Real.exp_add, add_halves]
    _ = Real.exp (B / 2) := Real.sqrt_mul_self (Real.exp_nonneg _)

lemma cPoly_im {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → Bool → ℝ) (S : Finset (Fin n)) (x : Cube n) :
    (cPoly a φ S x).im =
      ∑ j ∈ S, a j * φ j (x j) * (cPoly a φ (S.filter (· < j)) x).re := by
  induction S using Finset.induction_on_max with
  | empty => simp [cPoly]
  | insert j S hj ih =>
    have hj' : j ∉ S := fun h => lt_irrefl _ (hj j h)
    have h1 : (insert j S).filter (· < j) = S := by
      rw [filter_insert, if_neg (lt_irrefl j)]
      exact filter_true_of_mem hj
    have h2 : ∀ k ∈ S, (insert j S).filter (· < k) = S.filter (· < k) := by
      intro k hk; rw [filter_insert, if_neg (not_lt.mpr (hj k hk).le)]
    have h3 : cPoly a φ (insert j S) x = cAtom (a j) (φ j) (x j) * cPoly a φ S x := by
      unfold cPoly; exact prod_insert hj'
    rw [h3, sum_insert hj', h1, sum_congr rfl (fun k (hk : k ∈ S) =>
      congrArg (fun A => a k * φ k (x k) * (cPoly a φ A x).re) (h2 k hk)), ← ih]
    simp [cAtom, Complex.mul_im]; ring

def beforeIdx {n : ℕ} (i j : Fin n) : Finset (Fin n) :=
  (univ.filter (· < j)).erase i

lemma beforeIdx_out {n : ℕ} (i j : Fin n) : i ∉ beforeIdx i j ∧ j ∉ beforeIdx i j := by
  simp [beforeIdx]

def biasedMainRow {n : ℕ} (q : ℝ) (x : Cube n) (τ : ℝ) (b : Mat n) (i : Fin n) (y : Cube n) : ℝ :=
  phiBit q (x i) (y i) *
    (cPoly (fun j => τ * b i j) (fun j => phiBit q (x j)) univ y).im / τ

def biasedU {n : ℕ} (q : ℝ) (x : Cube n) (τ : ℝ) (b : Mat n) (i : Fin n) (y : Cube n) : ℝ :=
  (cPoly (fun j => τ * b i j) (fun j => phiBit q (x j)) univ y).im / τ

lemma biasedMainRow_eq_phi_mul_U {n : ℕ} (q : ℝ) (x : Cube n) (τ : ℝ) (b : Mat n) (i : Fin n)
    (y : Cube n) :
    biasedMainRow q x τ b i y = phiBit q (x i) (y i) * biasedU q x τ b i y := by
  unfold biasedMainRow biasedU; ring

lemma biasedU_flip {n : ℕ} (q : ℝ) (x : Cube n) (τ : ℝ) {b : Mat n} (hb : ∀ k, b k k = 0)
    (i : Fin n) (y : Cube n) :
    biasedU q x τ b i (flipCoord y i) = biasedU q x τ b i y := by
  unfold biasedU cPoly
  have hp : ∏ j : Fin n, cAtom (τ * b i j) (phiBit q (x j)) (flipCoord y i j) =
      ∏ j : Fin n, cAtom (τ * b i j) (phiBit q (x j)) (y j) := by
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [hb, cAtom]
    · simp [flipCoord, hj]
  rw [hp]

lemma biasedU_bound {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : Cube n)
    {τ : ℝ} (hτ : 0 < τ) {b : Mat n} (hb_row : ∀ i, ∑ j : Fin n, b i j ^ 2 ≤ 1)
    (i : Fin n) (y : Cube n) :
    |biasedU q x τ b i y| ≤
      Real.exp ((τ ^ 2 / q * (1 + Real.sqrt (1 - q)) ^ 2) / 2) / τ := by
  have hρ_nn : 0 ≤ Real.sqrt (1 - q) := Real.sqrt_nonneg _
  have hphi_le : ∀ j, (phiBit q (x j) (y j)) ^ 2 ≤ (1 + Real.sqrt (1 - q)) ^ 2 / q := by
    intro j
    unfold phiBit
    rw [div_pow, Real.sq_sqrt hq0.le]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    rw [← sq_abs (bitSign (y j) - Real.sqrt (1 - q) * bitSign (x j))]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |bitSign (y j) - Real.sqrt (1 - q) * bitSign (x j)|
        ≤ |bitSign (y j)| + |Real.sqrt (1 - q) * bitSign (x j)| := abs_sub _ _
      _ = 1 + Real.sqrt (1 - q) := by
          rw [abs_bitSign, abs_mul, abs_bitSign, mul_one, abs_of_nonneg hρ_nn]
  have hsum : ∑ j : Fin n, (τ * b i j * phiBit q (x j) (y j)) ^ 2 ≤
      τ ^ 2 / q * (1 + Real.sqrt (1 - q)) ^ 2 := by
    calc ∑ j : Fin n, (τ * b i j * phiBit q (x j) (y j)) ^ 2
        ≤ ∑ j : Fin n, (τ * b i j) ^ 2 * ((1 + Real.sqrt (1 - q)) ^ 2 / q) := by
          refine sum_le_sum fun j _ => ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (hphi_le j) (sq_nonneg _)
      _ = τ ^ 2 * ((1 + Real.sqrt (1 - q)) ^ 2 / q) * ∑ j : Fin n, b i j ^ 2 := by
          simp_rw [mul_pow, ← sum_mul, ← mul_sum]; ring
      _ ≤ τ ^ 2 * ((1 + Real.sqrt (1 - q)) ^ 2 / q) * 1 :=
          mul_le_mul_of_nonneg_left (hb_row i) (by positivity)
      _ = τ ^ 2 / q * (1 + Real.sqrt (1 - q)) ^ 2 := by ring
  have him := (Complex.abs_im_le_norm _).trans (cPoly_norm_le_exp hsum)
  unfold biasedU
  rw [abs_div, abs_of_pos hτ]
  exact div_le_div_of_nonneg_right him hτ.le

lemma biased_pair_main {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : Cube n)
    (f : Cube n → ℝ) {τ : ℝ} (hτ : 0 < τ) {b : Mat n}
    (hb_diag : ∀ i, b i i = 0) (hb_row : ∀ i, ∑ j : Fin n, b i j ^ 2 ≤ 1) :
    (∑ i : Fin n, ∑ y : Cube n,
      noiseKernel (Real.sqrt (1 - q)) x y * f y * biasedMainRow q x τ b i y) ≤
      (Real.exp ((τ ^ 2 / q * (1 + Real.sqrt (1 - q)) ^ 2) / 2) / τ) * Real.sqrt (S12D q x f) := by
  set U_ub : ℝ := Real.exp ((τ ^ 2 / q * (1 + Real.sqrt (1 - q)) ^ 2) / 2) / τ
  have hρ : |Real.sqrt (1 - q)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hterm : ∀ i : Fin n,
      ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y * biasedMainRow q x τ b i y ≤
        U_ub * Real.sqrt q * ∑ y : Cube n,
          noiseKernel (Real.sqrt (1 - q)) x y * |GrossLSICut.deriv i f y| := by
    intro i
    have h1 : ∀ y, noiseKernel (Real.sqrt (1 - q)) x y * f y * biasedMainRow q x τ b i y =
        noiseKernel (Real.sqrt (1 - q)) x y * f y * phiBit q (x i) (y i) *
          biasedU q x τ b i y := fun y => by
      rw [biasedMainRow_eq_phi_mul_U]; ring
    simp_rw [h1]
    refine (le_abs_self _).trans ?_
    refine (sum_nu_mul_phi_U_le hq0 hq1 x f (biasedU q x τ b i) i
      (biasedU_flip q x τ hb_diag i)).trans ?_
    have h2 : ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
        |GrossLSICut.deriv i f y| * |biasedU q x τ b i y| ≤
        ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * |GrossLSICut.deriv i f y| * U_ub := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (biasedU_bound hq0 hq1 x hτ hb_row i y)
        (mul_nonneg (noiseKernel_nonneg hρ x y) (abs_nonneg _))
    rw [← sum_mul] at h2
    calc Real.sqrt q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            |GrossLSICut.deriv i f y| * |biasedU q x τ b i y|
        ≤ Real.sqrt q * ((∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            |GrossLSICut.deriv i f y|) * U_ub) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg q)
      _ = U_ub * Real.sqrt q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            |GrossLSICut.deriv i f y| := by ring
  calc ∑ i : Fin n, ∑ y : Cube n,
          noiseKernel (Real.sqrt (1 - q)) x y * f y * biasedMainRow q x τ b i y
      ≤ ∑ i : Fin n, U_ub * Real.sqrt q *
          ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * |GrossLSICut.deriv i f y| :=
        sum_le_sum fun i _ => hterm i
    _ = U_ub * Real.sqrt q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          ∑ i : Fin n, |GrossLSICut.deriv i f y| := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun y _ => by rw [← mul_sum]
    _ ≤ U_ub * Real.sqrt (S12D q x f) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hjens := weighted_rpow_ge_rpow_weighted (univ : Finset (Cube n))
          (w := fun y => noiseKernel (Real.sqrt (1 - q)) x y)
          (g := fun y => ∑ i : Fin n, |GrossLSICut.deriv i f y|)
          (fun y _ => noiseKernel_nonneg hρ x y) (sum_noiseKernel _ x)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)
        have h2 : ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) := fun z => Real.rpow_two z
        simp_rw [h2] at hjens
        have hsq := Real.sqrt_le_sqrt hjens
        rw [Real.sqrt_sq (sum_nonneg fun y _ => mul_nonneg (noiseKernel_nonneg hρ x y)
          (sum_nonneg fun _ _ => abs_nonneg _))] at hsq
        calc Real.sqrt q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
                ∑ i : Fin n, |GrossLSICut.deriv i f y|
            ≤ Real.sqrt q * Real.sqrt (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
                (∑ i : Fin n, |GrossLSICut.deriv i f y|) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg q)
          _ = Real.sqrt (S12D q x f) := by
              rw [← Real.sqrt_mul hq0.le]; rfl

def blend {n : ℕ} (s z y : Cube n) : Cube n :=
  fun i => if s i then y i else z i

def restrict {n : ℕ} (f : Cube n → ℝ) (s z : Cube n) : Cube n → ℝ :=
  fun y => f (blend s z y)

lemma blend_swap {n : ℕ} (s : Cube n) (v : Cube n × Cube n) :
    (blend s (blend s v.1 v.2) (blend s v.2 v.1),
     blend s (blend s v.2 v.1) (blend s v.1 v.2)) = v := by
  rcases v with ⟨z, y⟩
  apply Prod.ext <;> funext i <;> simp only [blend] <;> split_ifs <;> rfl

lemma biased_blend_law {n : ℕ} (q : ℝ) (x s : Cube n) (g : Cube n → ℝ) :
    ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
      (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * g (blend s z y)) =
      ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * g y := by
  let ν : Cube n → ℝ := fun u => noiseKernel (Real.sqrt (1 - q)) x u
  have hker_swap : ∀ z y : Cube n, ν z * ν y = ν (blend s z y) * ν (blend s y z) := by
    intro z y
    simp only [ν, noiseKernel_eq_prod_nuBit, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases hs : s i <;> simp [blend, hs, mul_comm]
  let e : (Cube n × Cube n) ≃ (Cube n × Cube n) :=
    ⟨(fun v => (blend s v.1 v.2, blend s v.2 v.1)),
     (fun v => (blend s v.1 v.2, blend s v.2 v.1)), blend_swap s, blend_swap s⟩
  calc ∑ z : Cube n, ν z * ∑ y : Cube n, ν y * g (blend s z y)
      = ∑ v : Cube n × Cube n, ν (blend s v.1 v.2) * ν (blend s v.2 v.1) * g (blend s v.1 v.2) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => by
          rw [← mul_assoc, hker_swap z y]
    _ = ∑ v : Cube n × Cube n, ν v.1 * ν v.2 * g v.1 :=
        Fintype.sum_equiv e _ (fun v => ν v.1 * ν v.2 * g v.1) (fun _ => rfl)
    _ = (∑ y : Cube n, ν y) * (∑ z : Cube n, ν z * g z) := by
        rw [Fintype.sum_prod_type]
        calc ∑ z : Cube n, ∑ y : Cube n, ν z * ν y * g z
            = ∑ z : Cube n, (ν z * g z) * ∑ y : Cube n, ν y :=
              sum_congr rfl fun z _ => by
                rw [mul_sum]
                exact sum_congr rfl fun y _ => by ring
          _ = (∑ y : Cube n, ν y) * (∑ z : Cube n, ν z * g z) := by
              rw [← sum_mul, mul_comm]
    _ = ∑ y : Cube n, ν y * g y := by
        rw [show (∑ y : Cube n, ν y) = 1 from sum_noiseKernel _ x, one_mul]

lemma blend_flip {n : ℕ} (s z y : Cube n) (i : Fin n) :
    blend s z (flipCoord y i) = if s i then flipCoord (blend s z y) i else blend s z y := by
  funext j
  by_cases h : j = i
  · subst h; cases hs : s j <;> simp [blend, flipCoord, hs]
  · cases hs : s i <;> simp [blend, flipCoord, hs, h]

lemma S12D_restrict_mean_le_half {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : Cube n)
    (f : Cube n → ℝ) :
    expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
      S12D q x (restrict f s z)) ≤ (1 / 2) * S12D q x f := by
  have hρ : |Real.sqrt (1 - q)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hpt : ∀ s z y : Cube n,
      (∑ i : Fin n, |GrossLSICut.deriv i (restrict f s z) y|) ^ 2 =
        (∑ i : Fin n, (if s i then (1 : ℝ) else 0) * |GrossLSICut.deriv i f (blend s z y)|) ^ 2 := by
    intro s z y
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold GrossLSICut.deriv restrict
    rw [blend_flip]
    cases hs : s i <;> simp
  have hswap : ∀ s : Cube n,
      (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * S12D q x (restrict f s z)) =
      q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
        (∑ i : Fin n, (if s i then (1 : ℝ) else 0) * |GrossLSICut.deriv i f y|) ^ 2 := by
    intro s
    unfold S12D
    simp_rw [hpt, mul_left_comm _ q _, ← mul_sum]
    congr 1
    exact biased_blend_law q x s (fun u => (∑ i : Fin n, (if s i then (1 : ℝ) else 0) *
      |GrossLSICut.deriv i f u|) ^ 2)
  simp_rw [hswap]
  rw [expect_const_mul, expect_sum]
  simp_rw [expect_const_mul]
  rw [show (1 / 2 : ℝ) * S12D q x f =
      q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
        ((1 / 2 : ℝ) * (∑ i : Fin n, |GrossLSICut.deriv i f y|) ^ 2) by
    unfold S12D
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ) q, mul_assoc, mul_sum]
    exact congrArg (q * ·) (sum_congr rfl fun y _ => by ring)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
    (noiseKernel_nonneg hρ x y)) hq0
  have hexp_sq : expect (fun s : Cube n =>
      (∑ i : Fin n, (if s i then (1 : ℝ) else 0) * |GrossLSICut.deriv i f y|) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        expect (fun s : Cube n => if s i ∧ s j then (1 : ℝ) else 0) *
          (|GrossLSICut.deriv i f y| * |GrossLSICut.deriv j f y|) := by
    have hsq : ∀ s : Cube n,
        (∑ i : Fin n, (if s i then (1 : ℝ) else 0) * |GrossLSICut.deriv i f y|) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (if s i ∧ s j then (1 : ℝ) else 0) *
            (|GrossLSICut.deriv i f y| * |GrossLSICut.deriv j f y|) := by
      intro s
      rw [sq, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      cases hi : s i <;> cases hj : s j <;> simp
    simp_rw [hsq, expect_sum, expect_mul_const]
  have hmean_flag : ∀ i j : Fin n,
      expect (fun s : Cube n => if s i ∧ s j then (1 : ℝ) else 0) ≤ 1 / 2 := by
    intro i j
    have hhalf : expect (fun s : Cube n => if s i then (1 : ℝ) else 0) = 1 / 2 := by
      have hflip : ∑ s : Cube n, (if s i then (1 : ℝ) else 0) =
          ∑ s : Cube n, (if s i then (0 : ℝ) else 1) := by
        refine Fintype.sum_equiv (flipEquiv i) _ _ fun s => ?_
        have hf : flipCoord s i i = !s i := by unfold flipCoord; simp
        change (if s i then (1 : ℝ) else 0) = if flipCoord s i i then (0 : ℝ) else 1
        rw [hf]
        cases s i <;> simp
      have hsum : (∑ s : Cube n, if s i then (1 : ℝ) else 0) +
          (∑ s : Cube n, if s i then (0 : ℝ) else 1) = (2 : ℝ) ^ n := by
        rw [← sum_add_distrib]
        calc ∑ s : Cube n, ((if s i then (1 : ℝ) else 0) + if s i then (0 : ℝ) else 1)
            = ∑ _s : Cube n, (1 : ℝ) := sum_congr rfl fun s _ => by cases s i <;> norm_num
          _ = (2 : ℝ) ^ n := by simp [Fintype.card_fun, Fintype.card_bool]
      unfold GrossLSICut.expect
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [div_eq_iff h2n.ne']
      linarith
    refine (expect_mono fun s => ?_).trans hhalf.le
    by_cases hi : s i <;> by_cases hj : s j <;> simp [hi, hj]
  rw [hexp_sq]
  calc ∑ i : Fin n, ∑ j : Fin n,
          expect (fun s : Cube n => if s i ∧ s j then (1 : ℝ) else 0) *
            (|GrossLSICut.deriv i f y| * |GrossLSICut.deriv j f y|)
      ≤ ∑ i : Fin n, ∑ j : Fin n,
          (1 / 2 : ℝ) * (|GrossLSICut.deriv i f y| * |GrossLSICut.deriv j f y|) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hmean_flag i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = 1 / 2 * (∑ i : Fin n, |GrossLSICut.deriv i f y|) ^ 2 := by
        simp_rw [← mul_sum, sq, sum_mul]

def thinBiased {n : ℕ} (τ : ℝ) (s : Cube n) (c : Fin n → ℝ) (k : Fin n) : ℝ :=
  if s k then 0 else 2 * τ * c k

def flagBiased {n : ℕ} (s : Cube n) (i j : Fin n) : ℝ :=
  if s i ∧ s j then 1 else 0

def errMatBiased {n : ℕ} (q : ℝ) (x : Cube n) (τ : ℝ) (b : Mat n) (s z : Cube n) : Mat n :=
  fun i j => b i j * (flagBiased s i j *
    cRemPoly (thinBiased τ s (b i)) (fun k => phiBit q (x k)) (beforeIdx i j) z)

private lemma cmean_prod_complex {n : ℕ} (d : Fin n → Bool → ℂ) :
    ((∑ s : Cube n, ∏ i : Fin n, d i (s i)) / (2 : ℂ) ^ n) =
      ∏ i : Fin n, ((d i true + d i false) / 2) := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) d, prod_div_distrib, prod_const,
    card_univ, Fintype.card_fin]
  simp only [Fintype.sum_bool]

private lemma cmean_subprod_complex {n : ℕ} (S : Finset (Fin n)) (d : Fin n → Bool → ℂ) :
    ((∑ s : Cube n, ∏ i ∈ S, d i (s i)) / (2 : ℂ) ^ n) =
      ∏ i ∈ S, ((d i true + d i false) / 2) := by
  let k : Fin n → Bool → ℂ := fun i b => if i ∈ S then d i b else 1
  have he : ∀ s : Cube n, (∏ i ∈ S, d i (s i)) = ∏ i : Fin n, k i (s i) := by
    intro s; unfold k; rw [prod_ite_mem, univ_inter]
  simp_rw [he]
  rw [cmean_prod_complex]
  have h : ∀ i, (k i true + k i false) / 2 = if i ∈ S then (d i true + d i false) / 2 else 1 := by
    intro i; unfold k; split_ifs <;> norm_num
  simp only [h, prod_ite_mem, univ_inter]

private lemma expect_thin_cPoly {n : ℕ} (q : ℝ) (x : Cube n) (τ : ℝ)
    {i j : Fin n} (hij : i ≠ j) (c : Fin n → ℝ) {S : Finset (Fin n)}
    (hi : i ∉ S) (hj : j ∉ S) (z : Cube n) :
    ((∑ s : Cube n, (flagBiased s i j : ℂ) *
        cPoly (thinBiased τ s c) (fun k => phiBit q (x k)) S z) / (2 : ℂ) ^ n) =
      (1 / 4 : ℂ) * cPoly (fun k => τ * c k) (fun k => phiBit q (x k)) S z := by
  let d : Fin n → Bool → ℂ := fun k bk =>
    if k = i ∨ k = j then (if bk then 1 else 0)
    else cAtom (if bk then 0 else 2 * τ * c k) (phiBit q (x k)) (z k)
  have h1 : ∀ s : Cube n, (flagBiased s i j : ℂ) *
      cPoly (thinBiased τ s c) (fun k => phiBit q (x k)) S z =
      ∏ k ∈ insert i (insert j S), d k (s k) := by
    intro s
    rw [prod_insert (by simp [hi, hij] : i ∉ insert j S), prod_insert hj, ← mul_assoc]
    congr 1
    · cases hi' : s i <;> cases hj' : s j <;> simp [flagBiased, d, hi', hj']
    · refine prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := fun h => hi (h ▸ hk)
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simp [d, hki, hkj, thinBiased, cPoly]
  simp_rw [h1]
  rw [cmean_subprod_complex _ d, prod_insert (by simp [hi, hij] : i ∉ insert j S),
    prod_insert hj, ← mul_assoc]
  congr 1
  · simp [d]; norm_num
  · refine prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    simp [d, hki, hkj, cAtom, cPoly]; ring

lemma expect_errMatBiased {n : ℕ} (q : ℝ) (x : Cube n) (τ : ℝ) {i j : Fin n} (hij : i ≠ j)
    (b : Mat n) (z : Cube n) :
    expect (fun s => errMatBiased q x τ b s z i j) =
      (1 / 4) * b i j *
        cRemPoly (fun k => τ * b i k) (fun k => phiBit q (x k)) (beforeIdx i j) z := by
  have h1 := congrArg Complex.re
    (expect_thin_cPoly q x τ hij (b i) (beforeIdx_out i j).1 (beforeIdx_out i j).2 z)
  have h2 := congrArg Complex.re
    (expect_thin_cPoly q x τ hij (b i) (S := ∅) (notMem_empty _) (notMem_empty _) z)
  have hcre : ∀ g : Cube n → ℂ,
      ((∑ s : Cube n, g s) / (2 : ℂ) ^ n).re = expect (fun s => (g s).re) := by
    intro g
    unfold GrossLSICut.expect
    rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.re_sum]
  rw [hcre] at h1 h2
  simp only [cPoly, prod_empty, Complex.one_re, mul_one] at h2
  have h2' : expect (fun s => flagBiased s i j) = 1 / 4 := by
    simpa [Complex.mul_re] using h2
  have h1' : expect (fun s => flagBiased s i j *
      (cPoly (thinBiased τ s (b i)) (fun k => phiBit q (x k)) (beforeIdx i j) z).re) =
      (1 / 4) * (cPoly (fun k => τ * b i k) (fun k => phiBit q (x k)) (beforeIdx i j) z).re := by
    simpa [Complex.mul_re] using h1
  unfold errMatBiased cRemPoly
  simp only [mul_sub, mul_one, expect_const_mul, expect_sub]
  rw [h1', h2']; ring

private lemma thin_cRemPoly_blend {n : ℕ} (q : ℝ) (x s z y : Cube n) (τ : ℝ)
    (c : Fin n → ℝ) (S : Finset (Fin n)) :
    cRemPoly (thinBiased τ s c) (fun k => phiBit q (x k)) S (blend s z y) =
      cRemPoly (thinBiased τ s c) (fun k => phiBit q (x k)) S z := by
  have he : cPoly (thinBiased τ s c) (fun k => phiBit q (x k)) S (blend s z y) =
      cPoly (thinBiased τ s c) (fun k => phiBit q (x k)) S z := by
    refine prod_congr rfl fun j _ => ?_
    cases h : s j <;> simp [cAtom, blend, thinBiased, h]
  unfold cRemPoly; rw [he]

private lemma errMatBiased_blend {n : ℕ} (q : ℝ) (x s z y : Cube n) (τ : ℝ)
    (b : Mat n) (i j : Fin n) :
    errMatBiased q x τ b s z i j * (phiBit q (x i) (y i) * phiBit q (x j) (y j)) =
      errMatBiased q x τ b s (blend s z y) i j *
        (phiBit q (x i) (blend s z y i) * phiBit q (x j) (blend s z y j)) := by
  unfold errMatBiased
  rw [thin_cRemPoly_blend]
  cases hi : s i <;> cases hj : s j <;> simp [flagBiased, hi, hj, blend]

lemma biased_restrict_identity {n : ℕ} (q : ℝ) (x : Cube n) (f : Cube n → ℝ) (τ : ℝ)
    {b : Mat n} (hb : ∀ i, b i i = 0) (s : Cube n) (i j : Fin n) :
    (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
      errMatBiased q x τ b s z i j * biasedPair q x (restrict f s z) i j) =
      ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        errMatBiased q x τ b s z i j * (phiBit q (x i) (z i) * phiBit q (x j) (z j)) * f z := by
  by_cases h : i = j
  · subst h; simp [errMatBiased, hb]
  · have hlaw := biased_blend_law q x s (fun z => errMatBiased q x τ b s z i j *
        (phiBit q (x i) (z i) * phiBit q (x j) (z j)) * f z)
    simp_rw [← mul_assoc] at hlaw ⊢
    rw [← hlaw]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_assoc]
    congr 1
    unfold biasedPair biasedFourierCoeff biasedWalsh
    rw [if_neg h, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have hwal : ∀ k : Fin n,
        (bitSign (y k) - Real.sqrt (1 - q) * bitSign (x k)) / Real.sqrt q =
          phiBit q (x k) (y k) := fun _ => rfl
    rw [prod_pair h, hwal i, hwal j, restrict]
    have hbl := errMatBiased_blend q x s z y τ b i j
    linear_combination f (blend s z y) * noiseKernel (Real.sqrt (1 - q)) x y * hbl

lemma biased_mainRow_representation {n : ℕ} (q : ℝ) (x : Cube n) (f : Cube n → ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) {b : Mat n} (hb : ∀ i, b i i = 0) :
    (∑ i : Fin n, ∑ y : Cube n,
      noiseKernel (Real.sqrt (1 - q)) x y * f y * biasedMainRow q x τ b i y) =
      biasedPairForm q x f b +
        4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          biasedPairForm q x (restrict f s z) (errMatBiased q x τ b s z)) := by
  have hdecomp : ∀ i y,
      biasedMainRow q x τ b i y =
        ∑ j : Fin n, b i j * (phiBit q (x i) (y i) * phiBit q (x j) (y j)) *
          (1 + cRemPoly (fun k => τ * b i k) (fun k => phiBit q (x k)) (beforeIdx i j) y) := by
    intro i y
    unfold biasedMainRow
    rw [cPoly_im, mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    have he : cPoly (fun k => τ * b i k) (fun k => phiBit q (x k)) (beforeIdx i j) y =
        cPoly (fun k => τ * b i k) (fun k => phiBit q (x k)) (univ.filter (· < j)) y := by
      unfold cPoly beforeIdx
      exact prod_erase _ (by simp [cAtom, hb])
    unfold cRemPoly
    rw [he]
    field_simp [hτ]; ring
  have hpair : ∀ i j : Fin n,
      (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y *
        (b i j * (phiBit q (x i) (y i) * phiBit q (x j) (y j)) *
          (1 + cRemPoly (fun k => τ * b i k) (fun k => phiBit q (x k)) (beforeIdx i j) y))) =
      b i j * biasedPair q x f i j +
        4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          (errMatBiased q x τ b s z i j * biasedPair q x (restrict f s z) i j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [hb, errMatBiased, biasedPair, GrossLSICut.expect_const]
    · have hid : expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          (errMatBiased q x τ b s z i j * biasedPair q x (restrict f s z) i j)) =
          ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            ((1 / 4) * b i j *
              cRemPoly (fun k => τ * b i k) (fun k => phiBit q (x k)) (beforeIdx i j) z) *
              (phiBit q (x i) (z i) * phiBit q (x j) (z j)) * f z := by
        have hrew : ∀ s, (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              (errMatBiased q x τ b s z i j * biasedPair q x (restrict f s z) i j)) =
            ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              errMatBiased q x τ b s z i j * (phiBit q (x i) (z i) * phiBit q (x j) (z j)) * f z := by
          intro s
          rw [← biased_restrict_identity q x f τ hb s i j]
          refine sum_congr rfl fun z _ => by ring
        simp_rw [hrew, expect_sum, expect_mul_const, expect_const_mul, expect_errMatBiased q x τ hij b]
      rw [hid]
      unfold biasedPair biasedFourierCoeff biasedWalsh
      rw [if_neg hij]
      have hwal : ∀ z : Cube n,
          (∏ k ∈ ({i, j} : Finset (Fin n)),
            (bitSign (z k) - Real.sqrt (1 - q) * bitSign (x k)) / Real.sqrt q) =
          phiBit q (x i) (z i) * phiBit q (x j) (z j) := by
        intro z; rw [prod_pair hij]; rfl
      simp_rw [hwal, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => by ring
  unfold biasedPairForm
  simp_rw [hdecomp]
  have hswap1 : ∀ i : Fin n,
      (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y *
        ∑ j : Fin n, b i j * (phiBit q (x i) (y i) * phiBit q (x j) (y j)) *
          (1 + cRemPoly (fun k => τ * b i k) (fun k => phiBit q (x k)) (beforeIdx i j) y)) =
      ∑ j : Fin n, ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y *
        (b i j * (phiBit q (x i) (y i) * phiBit q (x j) (y j)) *
          (1 + cRemPoly (fun k => τ * b i k) (fun k => phiBit q (x k)) (beforeIdx i j) y)) := by
    intro i
    simp_rw [mul_sum]
    exact sum_comm
  simp_rw [hswap1, hpair, sum_add_distrib, ← mul_sum]
  congr 1
  simp_rw [← expect_sum]
  refine congrArg (4 * ·) (expect_congr fun s => ?_)
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ z : Cube n,
          noiseKernel (Real.sqrt (1 - q)) x z *
            (errMatBiased q x τ b s z i j * biasedPair q x (restrict f s z) i j)
      = ∑ i : Fin n, ∑ z : Cube n, ∑ j : Fin n,
          noiseKernel (Real.sqrt (1 - q)) x z *
            (errMatBiased q x τ b s z i j * biasedPair q x (restrict f s z) i j) :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ z : Cube n, ∑ i : Fin n, ∑ j : Fin n,
          noiseKernel (Real.sqrt (1 - q)) x z *
            (errMatBiased q x τ b s z i j * biasedPair q x (restrict f s z) i j) := sum_comm
    _ = ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          ∑ i : Fin n, ∑ j : Fin n,
            errMatBiased q x τ b s z i j * biasedPair q x (restrict f s z) i j := by
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [mul_sum]

theorem biased_bootstrap_step {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : Cube n)
    {τ U_ub E_ub K : ℝ} (hτ : 0 < τ) (hU : 0 ≤ U_ub) (hE : 0 ≤ E_ub) (hK : 0 ≤ K)
    (hU_bound : U_ub = Real.exp ((τ ^ 2 / q * (1 + Real.sqrt (1 - q)) ^ 2) / 2) / τ)
    (hE_bound : ∀ b : Mat n, (∀ i, b i i = 0) → (∀ i, ∑ j : Fin n, b i j ^ 2 ≤ 1) →
      ∀ i j s, ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        cRemPoly (thinBiased τ s (b i)) (fun k => phiBit q (x k)) (beforeIdx i j) z ^ 4 ≤
        E_ub ^ 4)
    (hK_valid : ∀ g : Cube n → ℝ, biasedSpectrum q x g ^ ((3 : ℝ) / 4) ≤ K * Real.sqrt (S12D q x g)) :
    ∀ f : Cube n → ℝ,
      biasedSpectrum q x f ^ ((3 : ℝ) / 4) ≤ (U_ub + 4 * E_ub * K) * Real.sqrt (S12D q x f) := by
  intro f
  have hρ : |Real.sqrt (1 - q)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith)
  rcases (biasedSpectrum_nonneg q x f).eq_or_lt with he | hs
  · rw [← he, Real.zero_rpow (by norm_num : (3 : ℝ) / 4 ≠ 0)]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  obtain ⟨b, hb_diag, hb_row, hb_ed, hb_pair⟩ := extremal_biased_assignment q x f hs
  have hmain := biased_pair_main hq0 hq1 x f hτ hb_diag hb_row
  rw [← hU_bound, biased_mainRow_representation q x f hτ.ne' hb_diag, hb_pair] at hmain
  -- Bound the error expectation `4 * expect (∑ z, ν z * |biasedPairForm ...|)`:
  have herr_pt : ∀ s z : Cube n,
      |biasedPairForm q x (restrict f s z) (errMatBiased q x τ b s z)| ≤
        K * (biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 4) *
          Real.sqrt (S12D q x (restrict f s z))) := by
    intro s z
    refine (holder_biasedPairForm q x (restrict f s z) (errMatBiased q x τ b s z)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hK_valid (restrict f s z))
      (Real.rpow_nonneg (biasedEdges_nonneg _) _)
  have herr_cs1 : ∀ s : Cube n,
      (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        |biasedPairForm q x (restrict f s z) (errMatBiased q x τ b s z)|) ≤
      K * (Real.sqrt (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 2)) *
        Real.sqrt (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          S12D q x (restrict f s z))) := by
    intro s
    have h1 : (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          |biasedPairForm q x (restrict f s z) (errMatBiased q x τ b s z)|) ≤
        K * ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          (biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 4) *
            Real.sqrt (S12D q x (restrict f s z))) := by
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [mul_left_comm K]
      exact mul_le_mul_of_nonneg_left (herr_pt s z) (noiseKernel_nonneg hρ x z)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Cube n))
      (fun z => Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) *
        biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 4))
      (fun z => Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) *
        Real.sqrt (S12D q x (restrict f s z)))
    have hL : ∑ z : Cube n,
        (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) *
          biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 4)) *
        (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) *
          Real.sqrt (S12D q x (restrict f s z))) =
        ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          (biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 4) *
            Real.sqrt (S12D q x (restrict f s z))) := by
      refine sum_congr rfl fun z _ => ?_
      rw [show (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) *
            biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 4)) *
          (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) *
            Real.sqrt (S12D q x (restrict f s z))) =
          (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z)) ^ 2 *
            (biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 4) *
              Real.sqrt (S12D q x (restrict f s z))) by ring,
        Real.sq_sqrt (noiseKernel_nonneg hρ x z)]
    have hR1 : ∑ z : Cube n,
        (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) *
          biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 4)) ^ 2 =
        ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 2) := by
      refine sum_congr rfl fun z _ => ?_
      rw [mul_pow, Real.sq_sqrt (noiseKernel_nonneg hρ x z),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (biasedEdges_nonneg _)]
      congr 2; norm_num
    have hR2 : ∑ z : Cube n,
        (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) *
          Real.sqrt (S12D q x (restrict f s z))) ^ 2 =
        ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * S12D q x (restrict f s z) := by
      refine sum_congr rfl fun z _ => ?_
      rw [mul_pow, Real.sq_sqrt (noiseKernel_nonneg hρ x z),
        Real.sq_sqrt (S12D_nonneg hq0.le hq1 x _)]
    rw [hL, hR1, hR2] at hcs
    have hsq := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_mul (sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ x z)
        (Real.rpow_nonneg (biasedEdges_nonneg _) _)),
      Real.sqrt_sq (sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ x z)
        (mul_nonneg (Real.rpow_nonneg (biasedEdges_nonneg _) _) (Real.sqrt_nonneg _)))] at hsq
    exact hsq
  -- Now Cauchy–Schwarz over `s : Cube n`:
  have herr_cs2 : expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        |biasedPairForm q x (restrict f s z) (errMatBiased q x τ b s z)|) ≤
      K * (Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 2))) *
        Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          S12D q x (restrict f s z)))) := by
    refine (expect_mono herr_cs1).trans ?_
    rw [expect_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Cube n))
      (fun s => Real.sqrt (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 2)))
      (fun s => Real.sqrt (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        S12D q x (restrict f s z)))
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsq := Real.sqrt_le_sqrt hcs
    simp_rw [Real.sq_sqrt (sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ x z)
        (Real.rpow_nonneg (biasedEdges_nonneg _) _)),
      Real.sq_sqrt (sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ x z)
        (S12D_nonneg hq0.le hq1 x _))] at hsq
    rw [Real.sqrt_mul (sum_nonneg fun s _ => sum_nonneg fun z _ =>
        mul_nonneg (noiseKernel_nonneg hρ x z) (Real.rpow_nonneg (biasedEdges_nonneg _) _)),
      Real.sqrt_sq (sum_nonneg fun s _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hsq
    unfold GrossLSICut.expect
    rw [Real.sqrt_div (sum_nonneg fun s _ => sum_nonneg fun z _ =>
        mul_nonneg (noiseKernel_nonneg hρ x z) (Real.rpow_nonneg (biasedEdges_nonneg _) _)),
      Real.sqrt_div (sum_nonneg fun s _ => sum_nonneg fun z _ =>
        mul_nonneg (noiseKernel_nonneg hρ x z) (S12D_nonneg hq0.le hq1 x _)),
      div_mul_div_comm, ← Real.sqrt_mul h2n.le, ← sq, Real.sqrt_sq h2n.le]
    exact div_le_div_of_nonneg_right hsq h2n.le
  -- Bound `expect (∑ z, ν z * biasedEdges^(1/2)) ≤ (expect (∑ z, ν z * biasedEdges))^(1/2)`:
  have hed_jens : expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 2)) ≤
      Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        biasedEdges (errMatBiased q x τ b s z))) := by
    have hin : ∀ s : Cube n, (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 2)) ≤
        (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          biasedEdges (errMatBiased q x τ b s z)) ^ ((1 : ℝ) / 2) := by
      intro s
      have hw := weighted_rpow_ge_rpow_weighted (univ : Finset (Cube n))
        (w := fun z => noiseKernel (Real.sqrt (1 - q)) x z)
        (g := fun z => biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 2))
        (fun z _ => noiseKernel_nonneg hρ x z) (sum_noiseKernel _ x)
        (fun _ _ => Real.rpow_nonneg (biasedEdges_nonneg _) _) (by norm_num : (1 : ℝ) ≤ 2)
      have hrw : ∀ z, (biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) =
          biasedEdges (errMatBiased q x τ b s z) := fun z => by
        rw [← Real.rpow_mul (biasedEdges_nonneg _)]; norm_num
      simp_rw [hrw] at hw
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ x z)
          (Real.rpow_nonneg (biasedEdges_nonneg _) _)) _)
        hw (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul (sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ x z)
          (Real.rpow_nonneg (biasedEdges_nonneg _) _)),
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hpow
      exact hpow
    calc expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 2))
        ≤ expect (fun s => (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedEdges (errMatBiased q x τ b s z)) ^ ((1 : ℝ) / 2)) := expect_mono hin
      _ ≤ (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedEdges (errMatBiased q x τ b s z))) ^ ((1 : ℝ) / 2) :=
          expect_rpow_le_rpow_expect
            (fun s => sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ x z)
              (biasedEdges_nonneg _))
            (by norm_num) (by norm_num)
      _ = Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedEdges (errMatBiased q x τ b s z))) := (Real.sqrt_eq_rpow _).symm
  -- Bound `expect (∑ z, ν z * biasedEdges) ≤ 4 * E_ub^4`:
  have hed_bound : expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        biasedEdges (errMatBiased q x τ b s z)) ≤ 4 * E_ub ^ 4 := by
    have hsplit : expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          biasedEdges (errMatBiased q x τ b s z)) =
        ∑ i : Fin n, ∑ j : Fin n, b i j ^ 4 *
          expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            flagBiased s i j ^ 4 *
              cRemPoly (thinBiased τ s (b i)) (fun k => phiBit q (x k)) (beforeIdx i j) z ^ 4) := by
      unfold biasedEdges errMatBiased
      simp_rw [mul_sum, expect_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp_rw [← expect_sum]
      rw [← expect_const_mul]
      refine expect_congr fun s => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => by ring
    rw [hsplit]
    have hterm : ∀ i j : Fin n,
        b i j ^ 4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          flagBiased s i j ^ 4 *
            cRemPoly (thinBiased τ s (b i)) (fun k => phiBit q (x k)) (beforeIdx i j) z ^ 4) ≤
          b i j ^ 4 * ((1 / 4) * E_ub ^ 4) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp [hb_diag]
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hfl_eq : ∀ s : Cube n, flagBiased s i j ^ 4 = flagBiased s i j := fun s => by
          unfold flagBiased; split_ifs <;> norm_num
        have hpt_s : ∀ s : Cube n,
            (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * flagBiased s i j ^ 4 *
              cRemPoly (thinBiased τ s (b i)) (fun k => phiBit q (x k)) (beforeIdx i j) z ^ 4) ≤
            flagBiased s i j * E_ub ^ 4 := by
          intro s
          rw [hfl_eq]
          have hpull : (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * flagBiased s i j *
              cRemPoly (thinBiased τ s (b i)) (fun k => phiBit q (x k)) (beforeIdx i j) z ^ 4) =
              flagBiased s i j * ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                cRemPoly (thinBiased τ s (b i)) (fun k => phiBit q (x k)) (beforeIdx i j) z ^ 4 := by
            rw [mul_sum]
            refine sum_congr rfl fun z _ => by ring
          rw [hpull]
          have hfl_nn : 0 ≤ flagBiased s i j := by unfold flagBiased; split_ifs <;> norm_num
          exact mul_le_mul_of_nonneg_left (hE_bound b hb_diag hb_row i j s) hfl_nn
        have hex_fl : expect (fun s : Cube n => flagBiased s i j) = 1 / 4 := by
          have h2 := congrArg Complex.re
            (expect_thin_cPoly q x τ hij (b i) (S := ∅) (notMem_empty _) (notMem_empty _) x)
          have hcre : ∀ g : Cube n → ℂ,
              ((∑ s : Cube n, g s) / (2 : ℂ) ^ n).re = expect (fun s => (g s).re) := by
            intro g
            unfold GrossLSICut.expect
            rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_pow, Complex.div_ofReal_re,
              Complex.re_sum]
          rw [hcre] at h2
          simp only [cPoly, prod_empty, Complex.one_re, mul_one] at h2
          simpa [Complex.mul_re] using h2
        calc expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                flagBiased s i j ^ 4 *
                  cRemPoly (thinBiased τ s (b i)) (fun k => phiBit q (x k)) (beforeIdx i j) z ^ 4)
            ≤ expect (fun s => flagBiased s i j * E_ub ^ 4) := expect_mono hpt_s
          _ = expect (fun s => flagBiased s i j) * E_ub ^ 4 := expect_mul_const _ _
          _ = (1 / 4) * E_ub ^ 4 := by rw [hex_fl]
    calc ∑ i : Fin n, ∑ j : Fin n, b i j ^ 4 *
            expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              flagBiased s i j ^ 4 *
                cRemPoly (thinBiased τ s (b i)) (fun k => phiBit q (x k)) (beforeIdx i j) z ^ 4)
        ≤ ∑ i : Fin n, ∑ j : Fin n, b i j ^ 4 * ((1 / 4) * E_ub ^ 4) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
      _ = biasedEdges b * ((1 / 4) * E_ub ^ 4) := by
          unfold biasedEdges
          simp_rw [← sum_mul]
      _ ≤ 16 * ((1 / 4) * E_ub ^ 4) := mul_le_mul_of_nonneg_right hb_ed (by positivity)
      _ = 4 * E_ub ^ 4 := by ring
  -- Combine all bounds:
  have herr_total : 4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        |biasedPairForm q x (restrict f s z) (errMatBiased q x τ b s z)|) ≤
      4 * E_ub * K * Real.sqrt (S12D q x f) := by
    have hsqrt_ed : Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 2))) ≤
        Real.sqrt 2 * E_ub := by
      have h1 : expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 2)) ≤ 2 * E_ub ^ 2 := by
        refine hed_jens.trans ?_
        have hsq := Real.sqrt_le_sqrt hed_bound
        refine hsq.trans (le_of_eq ?_)
        rw [show (4 : ℝ) * E_ub ^ 4 = (2 * E_ub ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have hsq := Real.sqrt_le_sqrt h1
      refine hsq.trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hE]
    have hsqrt_s12 : Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          S12D q x (restrict f s z))) ≤
        Real.sqrt (1 / 2) * Real.sqrt (S12D q x f) := by
      have hsq := Real.sqrt_le_sqrt (S12D_restrict_mean_le_half hq0.le hq1 x f)
      refine hsq.trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by norm_num)]
    have hprod : Real.sqrt 2 * E_ub * (Real.sqrt (1 / 2) * Real.sqrt (S12D q x f)) =
        E_ub * Real.sqrt (S12D q x f) := by
      have h2half : Real.sqrt 2 * Real.sqrt (1 / 2) = 1 := by
        rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one]
      calc Real.sqrt 2 * E_ub * (Real.sqrt (1 / 2) * Real.sqrt (S12D q x f))
          = (Real.sqrt 2 * Real.sqrt (1 / 2)) * E_ub * Real.sqrt (S12D q x f) := by ring
        _ = E_ub * Real.sqrt (S12D q x f) := by rw [h2half, one_mul]
    calc 4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            |biasedPairForm q x (restrict f s z) (errMatBiased q x τ b s z)|)
        ≤ 4 * (K * (Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedEdges (errMatBiased q x τ b s z) ^ ((1 : ℝ) / 2))) *
          Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            S12D q x (restrict f s z))))) := mul_le_mul_of_nonneg_left herr_cs2 (by norm_num)
      _ ≤ 4 * (K * (Real.sqrt 2 * E_ub * (Real.sqrt (1 / 2) * Real.sqrt (S12D q x f)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK) (by norm_num)
          exact mul_le_mul hsqrt_ed hsqrt_s12 (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * E_ub * K * Real.sqrt (S12D q x f) := by rw [hprod]; ring
  have hneg : -(4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        |biasedPairForm q x (restrict f s z) (errMatBiased q x τ b s z)|)) ≤
      4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        biasedPairForm q x (restrict f s z) (errMatBiased q x τ b s z)) := by
    rw [show -(4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        |biasedPairForm q x (restrict f s z) (errMatBiased q x τ b s z)|)) =
        4 * expect (fun s => -(∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          |biasedPairForm q x (restrict f s z) (errMatBiased q x τ b s z)|)) by rw [expect_neg]; ring]
    refine mul_le_mul_of_nonneg_left (expect_mono fun s => ?_) (by norm_num)
    rw [← sum_neg_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_abs_le _) (noiseKernel_nonneg hρ x z)
  linarith

open Filter Topology in
theorem biased_bootstrap_limit {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : Cube n)
    {τ U_ub E_ub : ℝ} (hτ : 0 < τ) (hU : 0 ≤ U_ub) (hE : 0 ≤ E_ub) (h4E : 4 * E_ub < 1)
    (hU_bound : U_ub = Real.exp ((τ ^ 2 / q * (1 + Real.sqrt (1 - q)) ^ 2) / 2) / τ)
    (hE_bound : ∀ b : Mat n, (∀ i, b i i = 0) → (∀ i, ∑ j : Fin n, b i j ^ 2 ≤ 1) →
      ∀ i j s, ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        cRemPoly (thinBiased τ s (b i)) (fun k => phiBit q (x k)) (beforeIdx i j) z ^ 4 ≤
        E_ub ^ 4)
    (f : Cube n → ℝ) :
    biasedSpectrum q x f ^ ((3 : ℝ) / 2) ≤ (U_ub / (1 - 4 * E_ub)) ^ 2 * S12D q x f := by
  set K_lim : ℝ := U_ub / (1 - 4 * E_ub)
  have h1m4E : 0 < 1 - 4 * E_ub := by linarith
  have hK_nn : 0 ≤ K_lim := div_nonneg hU h1m4E.le
  set A : ℝ := ((n : ℝ) ^ 2) ^ ((3 : ℝ) / 4)
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hiter : ∀ k : ℕ, ∀ g : Cube n → ℝ,
      biasedSpectrum q x g ^ ((3 : ℝ) / 4) ≤
        (K_lim + A * (4 * E_ub) ^ k) * Real.sqrt (S12D q x g) := by
    intro k
    induction k with
    | zero =>
      intro g
      have h0 := valid_biased_initial hq0 hq1 x g
      refine h0.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      dsimp [A]; rw [pow_zero, mul_one]; linarith
    | succ k ih =>
      intro g
      have hstep := biased_bootstrap_step hq0 hq1 x hτ hU hE
        (add_nonneg hK_nn (mul_nonneg hA_nn (pow_nonneg (by positivity) k)))
        hU_bound hE_bound ih g
      refine hstep.trans (le_of_eq ?_)
      congr 1
      have hK_eq : U_ub + 4 * E_ub * K_lim = K_lim := by
        dsimp [K_lim]; field_simp [h1m4E.ne']; ring
      calc U_ub + 4 * E_ub * (K_lim + A * (4 * E_ub) ^ k)
          = (U_ub + 4 * E_ub * K_lim) + A * ((4 * E_ub) ^ k * (4 * E_ub)) := by ring
        _ = K_lim + A * (4 * E_ub) ^ (k + 1) := by rw [hK_eq, pow_succ]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 4 * E_ub) h4E
  have hlim : Tendsto (fun k : ℕ => (K_lim + A * (4 * E_ub) ^ k) * Real.sqrt (S12D q x f))
      atTop (𝓝 (K_lim * Real.sqrt (S12D q x f))) := by
    simpa using (tendsto_const_nhds (x := K_lim) |>.add (ht.const_mul A)).mul_const
      (Real.sqrt (S12D q x f))
  have h34 : biasedSpectrum q x f ^ ((3 : ℝ) / 4) ≤ K_lim * Real.sqrt (S12D q x f) :=
    ge_of_tendsto hlim (Eventually.of_forall fun k => hiter k f)
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (biasedSpectrum_nonneg q x f) _) h34 2
  rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (biasedSpectrum_nonneg q x f),
    Real.sq_sqrt (S12D_nonneg hq0.le hq1 x f)] at hsq
  norm_num at hsq
  exact hsq

/-! ## Part III: Elementary `L⁴` Bounds on `E_{ij}` (Polar Split & Finset 8th-Moment Induction) -/

private lemma polar_atom (w : ℝ) :
    (1 : ℂ) + (w : ℂ) * Complex.I =
      (Real.sqrt (1 + w ^ 2) : ℂ) *
        ((Real.cos (Real.arctan w) : ℂ) + (Real.sin (Real.arctan w) : ℂ) * Complex.I) := by
  have hpos : 0 < Real.sqrt (1 + w ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.cos_arctan, Real.sin_arctan]
  apply Complex.ext <;> simp <;> field_simp [hpos.ne']

private lemma polar_cPoly {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) :
    (∏ k ∈ S, ((1 : ℂ) + (w k : ℂ) * Complex.I)) =
      ((∏ k ∈ S, Real.sqrt (1 + w k ^ 2)) : ℂ) *
        ((Real.cos (∑ k ∈ S, Real.arctan (w k)) : ℂ) +
          (Real.sin (∑ k ∈ S, Real.arctan (w k)) : ℂ) * Complex.I) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, ih, prod_insert ha, sum_insert ha, polar_atom (w a)]
    have hcos := Real.cos_add (Real.arctan (w a)) (∑ k ∈ S, Real.arctan (w k))
    have hsin := Real.sin_add (Real.arctan (w a)) (∑ k ∈ S, Real.arctan (w k))
    apply Complex.ext <;> simp [hcos, hsin] <;> ring

private lemma sub_rpow4_le_add {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A - B) ^ 4 ≤ A ^ 4 + B ^ 4 := by
  rcases le_total B A with hBA | hAB
  · have h1 : 0 ≤ A - B := by linarith
    have h2 : A - B ≤ A := by linarith
    have hpow := pow_le_pow_left₀ h1 h2 4
    linarith [pow_nonneg hB 4]
  · have h1 : 0 ≤ B - A := by linarith
    have h2 : B - A ≤ B := by linarith
    have hpow := pow_le_pow_left₀ h1 h2 4
    have hsq : (A - B) ^ 4 = (B - A) ^ 4 := by ring
    linarith [pow_nonneg hA 4]

private lemma prod_one_add_sq_le_exp {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) :
    1 ≤ (∏ k ∈ S, Real.sqrt (1 + w k ^ 2)) ∧
      (∏ k ∈ S, Real.sqrt (1 + w k ^ 2)) ≤ Real.exp ((∑ k ∈ S, w k ^ 2) / 2) := by
  constructor
  · induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [prod_insert ha]
      have ha1 : 1 ≤ Real.sqrt (1 + w a ^ 2) :=
        Real.one_le_sqrt.mpr (by linarith [sq_nonneg (w a)])
      nlinarith
  · have h1 : (∏ k ∈ S, Real.sqrt (1 + w k ^ 2)) ^ 2 ≤ Real.exp (∑ k ∈ S, w k ^ 2) := by
      rw [← prod_pow]
      calc ∏ k ∈ S, Real.sqrt (1 + w k ^ 2) ^ 2
          = ∏ k ∈ S, (1 + w k ^ 2) :=
            prod_congr rfl fun k _ => Real.sq_sqrt (by linarith [sq_nonneg (w k)])
        _ ≤ ∏ k ∈ S, Real.exp (w k ^ 2) :=
            prod_le_prod (fun k _ => by positivity)
              (fun k _ => by linarith [Real.add_one_le_exp (w k ^ 2)])
        _ = Real.exp (∑ k ∈ S, w k ^ 2) := (Real.exp_sum _ _).symm
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (prod_nonneg fun k _ => Real.sqrt_nonneg _)] at h2
    calc ∏ k ∈ S, Real.sqrt (1 + w k ^ 2)
        ≤ Real.sqrt (Real.exp (∑ k ∈ S, w k ^ 2)) := h2
      _ = Real.sqrt (Real.exp ((∑ k ∈ S, w k ^ 2) / 2) * Real.exp ((∑ k ∈ S, w k ^ 2) / 2)) := by
          rw [← Real.exp_add, add_halves]
      _ = Real.exp ((∑ k ∈ S, w k ^ 2) / 2) := Real.sqrt_mul_self (Real.exp_nonneg _)

lemma pointwise_cRemPoly_rpow4_le {n : ℕ} (a : Fin n → ℝ) (φ : Fin n → Bool → ℝ)
    (S : Finset (Fin n)) (z : Cube n) {R_max : ℝ}
    (hR_max : Real.exp ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) / 2) ≤ R_max) :
    cRemPoly a φ S z ^ 4 ≤
      (Real.exp ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) / 2) - 1) ^ 4 +
        (R_max ^ 4 / 16) * (∑ k ∈ S, Real.arctan (a k * φ k (z k))) ^ 8 := by
  let w : Fin n → ℝ := fun k => a k * φ k (z k)
  let R0 : ℝ := ∏ k ∈ S, Real.sqrt (1 + w k ^ 2)
  let Θ : ℝ := ∑ k ∈ S, Real.arctan (w k)
  have hpol := polar_cPoly w S
  have hre : cRemPoly a φ S z = (R0 - 1) - 2 * R0 * Real.sin (Θ / 2) ^ 2 := by
    unfold cRemPoly cPoly
    have hc : (∏ k ∈ S, cAtom (a k) (φ k) (z k)).re = R0 * Real.cos Θ := by
      have hrw : (∏ k ∈ S, cAtom (a k) (φ k) (z k)) =
          ∏ k ∈ S, ((1 : ℂ) + (w k : ℂ) * Complex.I) := rfl
      rw [hrw, hpol, ← Complex.ofReal_prod]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one, R0, Θ]
      ring
    rw [hc]
    have hcos : Real.cos Θ = 1 - 2 * Real.sin (Θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (Θ / 2)
      rw [show 2 * (Θ / 2) = Θ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (Θ / 2)]
    rw [hcos]; ring
  have hR0 := prod_one_add_sq_le_exp w S
  have hR0_ge1 : 1 ≤ R0 := hR0.1
  have hR0_le : R0 ≤ Real.exp ((∑ k ∈ S, w k ^ 2) / 2) := hR0.2
  have hR0_le_max : R0 ≤ R_max := hR0_le.trans hR_max
  have hsub := sub_rpow4_le_add (A := R0 - 1) (B := 2 * R0 * Real.sin (Θ / 2) ^ 2)
    (by linarith) (by positivity)
  rw [← hre] at hsub
  have hterm1 : (R0 - 1) ^ 4 ≤ (Real.exp ((∑ k ∈ S, w k ^ 2) / 2) - 1) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hsin : 2 * R0 * Real.sin (Θ / 2) ^ 2 ≤ (R_max / 2) * Θ ^ 2 := by
    have h1 : Real.sin (Θ / 2) ^ 2 ≤ (Θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (Θ / 2)), ← sq_abs (Θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (@Real.abs_sin_le_abs (Θ / 2)) 2
    calc 2 * R0 * Real.sin (Θ / 2) ^ 2
        ≤ 2 * R_max * (Θ / 2) ^ 2 := by
          refine mul_le_mul (by linarith) h1 (sq_nonneg _) (by linarith)
      _ = (R_max / 2) * Θ ^ 2 := by ring
  have hterm2 : (2 * R0 * Real.sin (Θ / 2) ^ 2) ^ 4 ≤ (R_max ^ 4 / 16) * Θ ^ 8 := by
    calc (2 * R0 * Real.sin (Θ / 2) ^ 2) ^ 4
        ≤ ((R_max / 2) * Θ ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hsin 4
      _ = (R_max ^ 4 / 16) * Θ ^ 8 := by ring
  exact hsub.trans (add_le_add hterm1 hterm2)

lemma abs_arctan_le_abs (u : ℝ) : |Real.arctan u| ≤ |u| := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → Real.arctan t ≤ t := by
    intro t ht
    let g : ℝ → ℝ := fun y => y - Real.arctan y
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_id.sub Real.continuous_arctan).continuousOn
        (differentiable_id.sub Real.differentiable_arctan).differentiableOn ?_
      intro y hy
      have hderiv : HasDerivAt g (1 - (1 + y ^ 2)⁻¹) y :=
        (hasDerivAt_id y).sub ((Real.hasDerivAt_arctan y).congr_deriv (by simp [one_div]))
      rw [hderiv.deriv]
      have h1 : (1 + y ^ 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith [sq_nonneg y])
      linarith
    have hg := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    dsimp [g] at hg
    rw [Real.arctan_zero, sub_zero] at hg
    linarith
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hu), abs_of_nonneg hu]
    exact hnonneg u hu
  · have hnu : 0 ≤ -u := by linarith
    have hneg : Real.arctan (-u) ≤ -u := hnonneg (-u) hnu
    rw [Real.arctan_neg] at hneg
    have htan_nonpos : Real.arctan u ≤ 0 := by
      rw [show u = -(-u) by ring, Real.arctan_neg]
      linarith [Real.arctan_nonneg.mpr hnu]
    rw [abs_of_nonpos htan_nonpos, abs_of_nonpos hu]
    linarith

lemma abs_arctan_sub_arctan_le (u v : ℝ) : |Real.arctan u - Real.arctan v| ≤ |u - v| := by
  have hle : ∀ a b : ℝ, a ≤ b → Real.arctan b - Real.arctan a ≤ b - a := by
    intro a b hab
    let g : ℝ → ℝ := fun y => y - Real.arctan y
    have hmono : MonotoneOn g Set.univ := by
      refine monotoneOn_of_deriv_nonneg convex_univ
        (continuous_id.sub Real.continuous_arctan).continuousOn
        (differentiable_id.sub Real.differentiable_arctan).differentiableOn ?_
      intro y _
      have hderiv : HasDerivAt g (1 - (1 + y ^ 2)⁻¹) y :=
        (hasDerivAt_id y).sub ((Real.hasDerivAt_arctan y).congr_deriv (by simp [one_div]))
      rw [hderiv.deriv]
      have h1 : (1 + y ^ 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith [sq_nonneg y])
      linarith
    have hg := hmono (Set.mem_univ a) (Set.mem_univ b) hab
    dsimp [g] at hg; linarith
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr (Real.arctan_mono huv)),
      abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hle u v huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.arctan_mono hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hle v u hvu

lemma abs_arctan_sub_le_cube_div_three (u : ℝ) : |Real.arctan u - u| ≤ |u| ^ 3 / 3 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t - Real.arctan t ≤ t ^ 3 / 3 := by
    intro t ht
    let g : ℝ → ℝ := fun y => y ^ 3 / 3 - (y - Real.arctan y)
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact ((continuous_id.pow 3).div_const 3).sub
          (continuous_id.sub Real.continuous_arctan) |>.continuousOn
      · exact ((differentiable_id.pow 3).div_const 3).sub
          (differentiable_id.sub Real.differentiable_arctan) |>.differentiableOn
      · intro y _
        have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (y ^ 2) y := by
          have h := (hasDerivAt_pow 3 y).div_const 3
          refine h.congr_deriv ?_; ring
        have h2 : HasDerivAt (fun s : ℝ => s - Real.arctan s) (1 - (1 + y ^ 2)⁻¹) y :=
          (hasDerivAt_id y).sub ((Real.hasDerivAt_arctan y).congr_deriv (by simp [one_div]))
        rw [(h1.fun_sub h2).deriv]
        have hpos : 0 < 1 + y ^ 2 := by positivity
        rw [show y ^ 2 - (1 - (1 + y ^ 2)⁻¹) = y ^ 4 / (1 + y ^ 2) by
          field_simp [hpos.ne']; ring]
        positivity
    have hg := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    dsimp [g] at hg
    rw [Real.arctan_zero] at hg
    norm_num at hg
    linarith
  have hge0 : ∀ t : ℝ, 0 ≤ t → Real.arctan t ≤ t := by
    intro t ht
    have h := abs_arctan_le_abs t
    rw [abs_of_nonneg (Real.arctan_nonneg.mpr ht), abs_of_nonneg ht] at h
    exact h
  rcases le_total 0 u with hu | hu
  · have h1 := hnonneg u hu
    have h2 := hge0 u hu
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_of_nonneg hu]
    exact h1
  · have hnu : 0 ≤ -u := by linarith
    have h1 := hnonneg (-u) hnu
    have h2 := hge0 (-u) hnu
    rw [Real.arctan_neg] at h1 h2
    rw [abs_of_nonneg (by linarith), abs_of_nonpos hu]
    linarith

/-! ### Finset 8th-Moment Induction under General Product Measures -/

def setBit {n : ℕ} (z : Cube n) (a : Fin n) (b : Bool) : Cube n :=
  fun k => if k = a then b else z k

private lemma setBit_self {n : ℕ} (z : Cube n) (a : Fin n) :
    setBit z a (z a) = z := by
  funext k; unfold setBit; split_ifs with h <;> simp [h]

private lemma setBit_flip {n : ℕ} (z : Cube n) (a : Fin n) (b : Bool) :
    (if z a = b then z else flipCoord z a) = setBit z a b := by
  funext k
  unfold setBit flipCoord
  by_cases hka : k = a
  · subst hka
    cases hza : z k <;> cases hb : b <;> simp [hza, hb]
  · split_ifs <;> simp [Function.update_of_ne hka]

private lemma sum_cube_split_coord {n : ℕ} (a : Fin n) (h : Cube n → ℝ) :
    2 * ∑ z : Cube n, h z = ∑ z : Cube n, (h (setBit z a false) + h (setBit z a true)) := by
  have hf1 : ∀ z : Cube n, flipCoord z a a = !z a := by
    intro z; unfold flipCoord; simp
  have h1 : ∑ z : Cube n, h (setBit z a false) =
      2 * ∑ z : Cube n, if z a = false then h z else 0 := by
    have hsplit : ∑ z : Cube n, h (setBit z a false) =
        ∑ z : Cube n, (if z a = false then h z else 0) +
        ∑ z : Cube n, (if z a = true then h (flipCoord z a) else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      cases hza : z a
      · rw [if_pos rfl, if_neg (by decide), add_zero]
        have hsb := setBit_self z a
        rw [hza] at hsb
        rw [hsb]
      · rw [if_neg (by decide), if_pos rfl, zero_add]
        have hfb := (setBit_flip z a false).symm
        rw [if_neg (by rw [hza]; decide)] at hfb
        rw [hfb]
    have hflip : ∑ z : Cube n, (if z a = true then h (flipCoord z a) else 0) =
        ∑ z : Cube n, (if z a = false then h z else 0) := by
      refine Fintype.sum_equiv (flipEquiv a) _ _ fun z => ?_
      dsimp [flipEquiv]
      rw [hf1 z]
      cases z a <;> simp
    rw [hsplit, hflip]; ring
  have h2 : ∑ z : Cube n, h (setBit z a true) =
      2 * ∑ z : Cube n, if z a = true then h z else 0 := by
    have hsplit : ∑ z : Cube n, h (setBit z a true) =
        ∑ z : Cube n, (if z a = true then h z else 0) +
        ∑ z : Cube n, (if z a = false then h (flipCoord z a) else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      cases hza : z a
      · rw [if_neg (by decide), if_pos rfl, zero_add]
        have hfb := (setBit_flip z a true).symm
        rw [if_neg (by rw [hza]; decide)] at hfb
        rw [hfb]
      · rw [if_pos rfl, if_neg (by decide), add_zero]
        have hsb := setBit_self z a
        rw [hza] at hsb
        rw [hsb]
    have hflip : ∑ z : Cube n, (if z a = false then h (flipCoord z a) else 0) =
        ∑ z : Cube n, (if z a = true then h z else 0) := by
      refine Fintype.sum_equiv (flipEquiv a) _ _ fun z => ?_
      dsimp [flipEquiv]
      rw [hf1 z]
      cases z a <;> simp
    rw [hsplit, hflip]; ring
  rw [sum_add_distrib, h1, h2, ← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  cases hza : z a <;> simp

lemma prodMeasure_indep_factor {n : ℕ} (ν : Fin n → Bool → ℝ)
    (hν_sum : ∀ k, ν k false + ν k true = 1)
    (a : Fin n) (F : Cube n → ℝ) (hF : ∀ z b, F (setBit z a b) = F z) (G : Bool → ℝ) :
    (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * F z * G (z a)) =
      (ν a false * G false + ν a true * G true) *
        ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * F z := by
  have hprod : ∀ z b, (∏ k : Fin n, ν k (setBit z a b k)) =
      ν a b * ∏ k ∈ univ.erase a, ν k (z k) := by
    intro z b
    rw [← Finset.mul_prod_erase univ _ (mem_univ a)]
    congr 1
    · simp [setBit]
    · refine prod_congr rfl fun k hk => ?_
      simp [setBit, (mem_erase.mp hk).1]
  have hL := sum_cube_split_coord a (fun z => (∏ k : Fin n, ν k (z k)) * F z * G (z a))
  have hR := sum_cube_split_coord a (fun z => (∏ k : Fin n, ν k (z k)) * F z)
  have hL_set : ∀ z, setBit z a false a = false ∧ setBit z a true a = true := fun z => by
    simp [setBit]
  have hL_eq : ∑ z : Cube n, ((∏ k : Fin n, ν k (setBit z a false k)) * F (setBit z a false) *
        G (setBit z a false a) +
        (∏ k : Fin n, ν k (setBit z a true k)) * F (setBit z a true) *
          G (setBit z a true a)) =
      (ν a false * G false + ν a true * G true) *
        ∑ z : Cube n, (∏ k ∈ univ.erase a, ν k (z k)) * F z := by
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [(hL_set z).1, (hL_set z).2, hprod z false, hprod z true, hF z false, hF z true]
    ring
  have hR_eq : ∑ z : Cube n, ((∏ k : Fin n, ν k (setBit z a false k)) * F (setBit z a false) +
        (∏ k : Fin n, ν k (setBit z a true k)) * F (setBit z a true)) =
      ∑ z : Cube n, (∏ k ∈ univ.erase a, ν k (z k)) * F z := by
    refine sum_congr rfl fun z _ => ?_
    rw [hprod z false, hprod z true, hF z false, hF z true]
    have hs := hν_sum a
    calc (ν a false * ∏ k ∈ univ.erase a, ν k (z k)) * F z +
          (ν a true * ∏ k ∈ univ.erase a, ν k (z k)) * F z
        = (ν a false + ν a true) * ((∏ k ∈ univ.erase a, ν k (z k)) * F z) := by ring
      _ = (∏ k ∈ univ.erase a, ν k (z k)) * F z := by rw [hs, one_mul]
  rw [hL_eq] at hL
  rw [hR_eq] at hR
  have hmul := congrArg ((ν a false * G false + ν a true * G true) * ·) hR
  linarith

lemma symm_eighth_moment_le {n : ℕ} (S : Finset (Fin n)) (θ : Fin n → ℝ) :
    expect (fun z : Cube n => (∑ k ∈ S, θ k * bitSign (z k)) ^ 8) ≤
      105 * (∑ k ∈ S, θ k ^ 2) ^ 4 := by
  let ν : Fin n → Bool → ℝ := fun _ _ => 1 / 2
  have hν_sum : ∀ k, ν k false + ν k true = 1 := fun _ => by norm_num [ν]
  have hexp_eq : ∀ g : Cube n → ℝ, expect g = ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * g z := by
    intro g
    unfold GrossLSICut.expect
    have hprod : (∏ _k : Fin n, (1 / 2 : ℝ)) = ((2 : ℝ) ^ n)⁻¹ := by
      rw [prod_const, card_univ, Fintype.card_fin, one_div, inv_pow]
    simp_rw [ν, hprod, ← mul_sum, inv_mul_eq_div]
  simp_rw [hexp_eq]
  have hmom : ∀ T : Finset (Fin n),
      (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ T, θ k * bitSign (z k)) ^ 2 ≤
        (∑ k ∈ T, θ k ^ 2)) ∧
      (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ T, θ k * bitSign (z k)) ^ 4 ≤
        3 * (∑ k ∈ T, θ k ^ 2) ^ 2) ∧
      (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ T, θ k * bitSign (z k)) ^ 6 ≤
        15 * (∑ k ∈ T, θ k ^ 2) ^ 3) ∧
      (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ T, θ k * bitSign (z k)) ^ 8 ≤
        105 * (∑ k ∈ T, θ k ^ 2) ^ 4) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have hsum1 : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) = 1 := by
        simpa using (hexp_eq (fun _ => 1)).symm.trans (GrossLSICut.expect_const 1)
      simp [hsum1]
    | @insert a T ha ih =>
      rcases ih with ⟨ih2, ih4, ih6, ih8⟩
      let Y : Cube n → ℝ := fun z => ∑ k ∈ T, θ k * bitSign (z k)
      let X : Bool → ℝ := fun b => θ a * bitSign b
      have hY_indep : ∀ z b, Y (setBit z a b) = Y z := by
        intro z b
        refine sum_congr rfl fun k hk => ?_
        have hka : k ≠ a := fun h => ha (h ▸ hk)
        simp [setBit, hka]
      have hYp_indep : ∀ (p : ℕ) z b, (Y (setBit z a b)) ^ p = (Y z) ^ p := fun p z b => by
        rw [hY_indep]
      have hsum_ins : ∀ z : Cube n,
          ∑ k ∈ insert a T, θ k * bitSign (z k) = Y z + X (z a) := fun z => by
        rw [sum_insert ha, add_comm]
      have hX_moments : ∀ p : ℕ,
          (ν a false * (X false) ^ p + ν a true * (X true) ^ p) =
            if Even p then θ a ^ p else 0 := by
        intro p
        rcases Nat.even_or_odd p with hp | hp
        · rw [if_pos hp]
          have h1 : X false ^ p = θ a ^ p := by dsimp [X, bitSign]; rw [mul_one]
          have h2 : X true ^ p = θ a ^ p := by
            dsimp [X, bitSign]; rw [mul_neg_one, neg_eq_neg_one_mul, mul_pow, hp.neg_one_pow, one_mul]
          rw [h1, h2]; dsimp [ν]; ring
        · rw [if_neg (Nat.not_even_iff_odd.mpr hp)]
          have h1 : X false ^ p = θ a ^ p := by dsimp [X, bitSign]; rw [mul_one]
          have h2 : X true ^ p = -(θ a ^ p) := by
            dsimp [X, bitSign]; rw [mul_neg_one, neg_eq_neg_one_mul, mul_pow, hp.neg_one_pow]; ring
          rw [h1, h2]; dsimp [ν]; ring
      have hcross : ∀ p r : ℕ,
          (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * ((Y z) ^ p * (X (z a)) ^ r)) =
            (if Even r then θ a ^ r else 0) *
              ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ p := by
        intro p r
        have h := prodMeasure_indep_factor ν hν_sum a (fun z => (Y z) ^ p) (hYp_indep p)
          (fun b => (X b) ^ r)
        simp_rw [mul_assoc] at h ⊢
        rw [h, hX_moments r]
      have hV : ∑ k ∈ insert a T, θ k ^ 2 = (∑ k ∈ T, θ k ^ 2) + θ a ^ 2 := by
        rw [sum_insert ha, add_comm]
      set V := ∑ k ∈ T, θ k ^ 2
      have hV_nn : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
      have ha_nn : 0 ≤ θ a ^ 2 := sq_nonneg _
      have hsum1 : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 0 = 1 := by
        simp only [pow_zero]
        exact (hexp_eq (fun _ => 1)).symm.trans (GrossLSICut.expect_const 1)
      have hE2 : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z + X (z a)) ^ 2 =
          (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 2) + θ a ^ 2 := by
        have hbin : ∀ z : Cube n, (Y z + X (z a)) ^ 2 =
            (Y z) ^ 2 + 2 * ((Y z) ^ 1 * (X (z a)) ^ 1) + (Y z) ^ 0 * (X (z a)) ^ 2 :=
          fun z => by ring
        simp_rw [hbin, mul_add, sum_add_distrib]
        have hc : (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (2 * (Y z ^ 1 * X (z a) ^ 1))) = 0 := by
          have hs : (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (2 * (Y z ^ 1 * X (z a) ^ 1))) =
              2 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z ^ 1 * X (z a) ^ 1) := by
            rw [mul_sum]; refine sum_congr rfl fun z _ => by ring
          rw [hs, hcross 1 1]; simp [show ¬Even (1 : ℕ) by decide]
        rw [hc, hcross 0 2, hsum1]; norm_num [show Even (2 : ℕ) by decide]
      have h2' : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ insert a T, θ k * bitSign (z k)) ^ 2 ≤
          V + θ a ^ 2 := by
        simp_rw [hsum_ins]; linarith
      have hc_mul : ∀ (c : ℝ) (p r : ℕ),
          (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (c * (Y z ^ p * X (z a) ^ r))) =
            c * (if Even r then θ a ^ r else 0) *
              ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ p := by
        intro c p r
        have hs : (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (c * (Y z ^ p * X (z a) ^ r))) =
            c * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z ^ p * X (z a) ^ r) := by
          rw [mul_sum]; refine sum_congr rfl fun z _ => by ring
        rw [hs, hcross p r]; ring
      have hE4 : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z + X (z a)) ^ 4 =
          (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 4) +
          6 * θ a ^ 2 * (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 2) +
          θ a ^ 4 := by
        have hbin : ∀ z : Cube n, (Y z + X (z a)) ^ 4 =
            (Y z) ^ 4 + 4 * ((Y z) ^ 3 * (X (z a)) ^ 1) + 6 * ((Y z) ^ 2 * (X (z a)) ^ 2) +
              4 * ((Y z) ^ 1 * (X (z a)) ^ 3) + (Y z) ^ 0 * (X (z a)) ^ 4 :=
          fun z => by ring
        simp_rw [hbin, mul_add, sum_add_distrib, hc_mul 4 3 1, hc_mul 6 2 2, hc_mul 4 1 3,
          hcross 0 4, hsum1]
        norm_num [show Even (2 : ℕ) by decide, show Even (4 : ℕ) by decide,
          show ¬Even (1 : ℕ) by decide, show ¬Even (3 : ℕ) by decide]
      have h4' : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ insert a T, θ k * bitSign (z k)) ^ 4 ≤
          3 * (V + θ a ^ 2) ^ 2 := by
        simp_rw [hsum_ins, hE4]
        have h6 : 6 * θ a ^ 2 * (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 2) ≤
            6 * θ a ^ 2 * V := mul_le_mul_of_nonneg_left ih2 (by positivity)
        have ha4_nn : 0 ≤ θ a ^ 4 := by positivity
        linarith
      have hE6 : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z + X (z a)) ^ 6 =
          (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 6) +
          15 * θ a ^ 2 * (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 4) +
          15 * θ a ^ 4 * (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 2) +
          θ a ^ 6 := by
        have hbin : ∀ z : Cube n, (Y z + X (z a)) ^ 6 =
            (Y z) ^ 6 + 6 * ((Y z) ^ 5 * (X (z a)) ^ 1) + 15 * ((Y z) ^ 4 * (X (z a)) ^ 2) +
              20 * ((Y z) ^ 3 * (X (z a)) ^ 3) + 15 * ((Y z) ^ 2 * (X (z a)) ^ 4) +
              6 * ((Y z) ^ 1 * (X (z a)) ^ 5) + (Y z) ^ 0 * (X (z a)) ^ 6 :=
          fun z => by ring
        simp_rw [hbin, mul_add, sum_add_distrib, hc_mul 6 5 1, hc_mul 15 4 2, hc_mul 20 3 3,
          hc_mul 15 2 4, hc_mul 6 1 5, hcross 0 6, hsum1]
        norm_num [show Even (2 : ℕ) by decide, show Even (4 : ℕ) by decide,
          show Even (6 : ℕ) by decide, show ¬Even (1 : ℕ) by decide,
          show ¬Even (3 : ℕ) by decide, show ¬Even (5 : ℕ) by decide]
      have h6' : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ insert a T, θ k * bitSign (z k)) ^ 6 ≤
          15 * (V + θ a ^ 2) ^ 3 := by
        simp_rw [hsum_ins, hE6]
        have ha4 : 15 * θ a ^ 2 * (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 4) ≤
            15 * θ a ^ 2 * (3 * V ^ 2) := mul_le_mul_of_nonneg_left ih4 (by positivity)
        have ha2 : 15 * θ a ^ 4 * (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 2) ≤
            15 * θ a ^ 4 * V := mul_le_mul_of_nonneg_left ih2 (by positivity)
        have h_ex : 0 ≤ 30 * V * θ a ^ 4 + 14 * θ a ^ 6 := by positivity
        linarith
      have hE8 : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z + X (z a)) ^ 8 =
          (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 8) +
          28 * θ a ^ 2 * (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 6) +
          70 * θ a ^ 4 * (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 4) +
          28 * θ a ^ 6 * (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 2) +
          θ a ^ 8 := by
        have hbin : ∀ z : Cube n, (Y z + X (z a)) ^ 8 =
            (Y z) ^ 8 + 8 * ((Y z) ^ 7 * (X (z a)) ^ 1) + 28 * ((Y z) ^ 6 * (X (z a)) ^ 2) +
              56 * ((Y z) ^ 5 * (X (z a)) ^ 3) + 70 * ((Y z) ^ 4 * (X (z a)) ^ 4) +
              56 * ((Y z) ^ 3 * (X (z a)) ^ 5) + 28 * ((Y z) ^ 2 * (X (z a)) ^ 6) +
              8 * ((Y z) ^ 1 * (X (z a)) ^ 7) + (Y z) ^ 0 * (X (z a)) ^ 8 :=
          fun z => by ring
        simp_rw [hbin, mul_add, sum_add_distrib, hc_mul 8 7 1, hc_mul 28 6 2, hc_mul 56 5 3,
          hc_mul 70 4 4, hc_mul 56 3 5, hc_mul 28 2 6, hc_mul 8 1 7, hcross 0 8, hsum1]
        norm_num [show Even (2 : ℕ) by decide, show Even (4 : ℕ) by decide,
          show Even (6 : ℕ) by decide, show Even (8 : ℕ) by decide,
          show ¬Even (1 : ℕ) by decide, show ¬Even (3 : ℕ) by decide,
          show ¬Even (5 : ℕ) by decide, show ¬Even (7 : ℕ) by decide]
      have h8' : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ insert a T, θ k * bitSign (z k)) ^ 8 ≤
          105 * (V + θ a ^ 2) ^ 4 := by
        simp_rw [hsum_ins, hE8]
        have ha6 : 28 * θ a ^ 2 * (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 6) ≤
            28 * θ a ^ 2 * (15 * V ^ 3) := mul_le_mul_of_nonneg_left ih6 (by positivity)
        have ha4 : 70 * θ a ^ 4 * (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 4) ≤
            70 * θ a ^ 4 * (3 * V ^ 2) := mul_le_mul_of_nonneg_left ih4 (by positivity)
        have ha2 : 28 * θ a ^ 6 * (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 2) ≤
            28 * θ a ^ 6 * V := mul_le_mul_of_nonneg_left ih2 (by positivity)
        have hpoly : 105 * (V + θ a ^ 2) ^ 4 =
            105 * V ^ 4 + 420 * V ^ 3 * θ a ^ 2 + 630 * V ^ 2 * θ a ^ 4 +
              420 * V * θ a ^ 6 + 105 * θ a ^ 8 := by ring
        rw [hpoly]
        have h_ex : 0 ≤ 420 * V ^ 2 * θ a ^ 4 + 392 * V * θ a ^ 6 + 104 * θ a ^ 8 := by positivity
        linarith
      rw [hV]
      exact ⟨h2', h4', h6', h8'⟩
  exact (hmom S).2.2.2

private lemma biased_poly4_le {v2 v4 x2 x4 : ℝ} (hx2 : 0 ≤ x2) :
    (3 * v2 ^ 2 + v4) + 6 * x2 * v2 + x4 ≤ 3 * (v2 + x2) ^ 2 + (v4 + x4) := by
  have : 0 ≤ 3 * x2 ^ 2 := by positivity
  linarith

private lemma biased_poly5_le {v2 v3 v5 x2 x3 x5 : ℝ} (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    (10 * v3 * v2 + v5) + 10 * x2 * v3 + 10 * x3 * v2 + x5 ≤
      10 * (v3 + x3) * (v2 + x2) + (v5 + x5) := by
  have : 0 ≤ 10 * x3 * x2 := by positivity
  linarith

private lemma biased_poly6_le {v2 v3 v4 v6 x2 x3 x4 x6 : ℝ}
    (hv2 : 0 ≤ v2) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4) :
    (15 * v2 ^ 3 + 15 * v4 * v2 + 10 * v3 ^ 2 + v6) +
        15 * x2 * (3 * v2 ^ 2 + v4) + 20 * x3 * v3 + 15 * x4 * v2 + x6 ≤
      15 * (v2 + x2) ^ 3 + 15 * (v4 + x4) * (v2 + x2) + 10 * (v3 + x3) ^ 2 + (v6 + x6) := by
  have : 0 ≤ 45 * v2 * x2 ^ 2 + 15 * x2 ^ 3 + 15 * x4 * x2 + 10 * x3 ^ 2 := by positivity
  linarith

lemma biased_eighth_moment_le {n : ℕ} (S : Finset (Fin n)) (ν : Fin n → Bool → ℝ)
    (hν_nn : ∀ k b, 0 ≤ ν k b) (hν_sum : ∀ k, ν k false + ν k true = 1)
    (X : Fin n → Bool → ℝ) (hX_mean : ∀ k, ν k false * X k false + ν k true * X k true = 0) :
    let V : ℕ → ℝ := fun r => ∑ k ∈ S, (ν k false * |X k false| ^ r + ν k true * |X k true| ^ r)
    ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ S, X k (z k)) ^ 8 ≤
      105 * V 2 ^ 4 + 280 * V 3 ^ 2 * V 2 + 210 * V 4 * V 2 ^ 2 +
        35 * V 4 ^ 2 + 56 * V 5 * V 3 + 28 * V 6 * V 2 + V 8 := by
  intro V
  let Vfun : Finset (Fin n) → ℕ → ℝ := fun T r =>
    ∑ k ∈ T, (ν k false * |X k false| ^ r + ν k true * |X k true| ^ r)
  have hVfun_nn : ∀ T r, 0 ≤ Vfun T r := fun T r =>
    sum_nonneg fun k _ => add_nonneg (mul_nonneg (hν_nn k false) (by positivity))
      (mul_nonneg (hν_nn k true) (by positivity))
  have hsum_all : ∀ z : Cube n, 0 ≤ ∏ k : Fin n, ν k (z k) := fun z =>
    prod_nonneg fun k _ => hν_nn k (z k)
  have hsum_one : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) ν]
    exact prod_eq_one fun k _ => by rw [Fintype.sum_bool, add_comm, hν_sum k]
  have hmom : ∀ T : Finset (Fin n),
      (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ T, X k (z k)) ^ 2 ≤ Vfun T 2) ∧
      (|∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ T, X k (z k)) ^ 3| ≤ Vfun T 3) ∧
      (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ T, X k (z k)) ^ 4 ≤
        3 * Vfun T 2 ^ 2 + Vfun T 4) ∧
      (|∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ T, X k (z k)) ^ 5| ≤
        10 * Vfun T 3 * Vfun T 2 + Vfun T 5) ∧
      (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ T, X k (z k)) ^ 6 ≤
        15 * Vfun T 2 ^ 3 + 15 * Vfun T 4 * Vfun T 2 + 10 * Vfun T 3 ^ 2 + Vfun T 6) ∧
      (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (∑ k ∈ T, X k (z k)) ^ 8 ≤
        105 * Vfun T 2 ^ 4 + 280 * Vfun T 3 ^ 2 * Vfun T 2 + 210 * Vfun T 4 * Vfun T 2 ^ 2 +
          35 * Vfun T 4 ^ 2 + 56 * Vfun T 5 * Vfun T 3 + 28 * Vfun T 6 * Vfun T 2 + Vfun T 8) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp [Vfun, hsum_one]
    | @insert a T ha ih =>
      rcases ih with ⟨ih2, ih3, ih4, ih5, ih6, ih8⟩
      let Y : Cube n → ℝ := fun z => ∑ k ∈ T, X k (z k)
      have hYp_indep : ∀ (p : ℕ) z b, (Y (setBit z a b)) ^ p = (Y z) ^ p := fun p z b => by
        congr 1; refine sum_congr rfl fun k hk => ?_
        have hka : k ≠ a := fun h => ha (h ▸ hk)
        simp [setBit, hka]
      have hsum_ins : ∀ z : Cube n, ∑ k ∈ insert a T, X k (z k) = Y z + X a (z a) := fun z => by
        rw [sum_insert ha, add_comm]
      let mx : ℕ → ℝ := fun r => ν a false * X a false ^ r + ν a true * X a true ^ r
      let ax : ℕ → ℝ := fun r => ν a false * |X a false| ^ r + ν a true * |X a true| ^ r
      have hmx1 : mx 1 = 0 := by simpa [mx] using hX_mean a
      have hmx_abs : ∀ r : ℕ, |mx r| ≤ ax r := fun r => by
        dsimp [mx, ax]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
        · rw [abs_mul, abs_of_nonneg (hν_nn a _), abs_pow]
      have hmx_le : ∀ r : ℕ, mx r ≤ ax r := fun r => (le_abs_self _).trans (hmx_abs r)
      have hcross : ∀ p r : ℕ,
          (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * ((Y z) ^ p * (X a (z a)) ^ r)) =
            mx r * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ p := by
        intro p r
        have h := prodMeasure_indep_factor ν hν_sum a (fun z => (Y z) ^ p) (hYp_indep p)
          (fun b => (X a b) ^ r)
        simp_rw [mul_assoc] at h ⊢
        exact h
      have hc_mul : ∀ (c : ℝ) (p r : ℕ),
          (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (c * (Y z ^ p * X a (z a) ^ r))) =
            c * mx r * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ p := by
        intro c p r
        have hs : (∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (c * (Y z ^ p * X a (z a) ^ r))) =
            c * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z ^ p * X a (z a) ^ r) := by
          rw [mul_sum]; refine sum_congr rfl fun z _ => by ring
        rw [hs, hcross p r]; ring
      have hY0 : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 0 = 1 := by
        simp [hsum_one]
      have hY1 : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 1 = 0 := by
        have hs : ∀ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 1 =
            ∑ k ∈ T, (∏ j : Fin n, ν j (z j)) * X k (z k) := by
          intro z; simp only [pow_one, Y, mul_sum]
        simp_rw [hs]; rw [sum_comm]
        refine sum_eq_zero fun k _ => ?_
        have h := prodMeasure_indep_factor ν hν_sum k (fun _ => (1 : ℝ)) (fun _ _ => rfl)
          (fun b => X k b)
        simp only [mul_one] at h
        rw [h, hX_mean k, zero_mul]
      have hY_even_nn : ∀ p : ℕ, Even p →
          0 ≤ ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ p := by
        intro p ⟨k, hk⟩
        refine sum_nonneg fun z _ => mul_nonneg (hsum_all z) ?_
        rw [hk, ← two_mul, pow_mul]; positivity
      have hax_nn : ∀ r : ℕ, 0 ≤ ax r := fun r =>
        add_nonneg (mul_nonneg (hν_nn a false) (by positivity))
          (mul_nonneg (hν_nn a true) (by positivity))
      have hV_ins : ∀ r : ℕ, Vfun (insert a T) r = Vfun T r + ax r := fun r => by
        dsimp [Vfun, ax]; rw [sum_insert ha, add_comm]
      set v2 := Vfun T 2; set v3 := Vfun T 3; set v4 := Vfun T 4
      set v5 := Vfun T 5; set v6 := Vfun T 6; set v8 := Vfun T 8
      have hv2_nn := hVfun_nn T 2; have hv3_nn := hVfun_nn T 3; have hv4_nn := hVfun_nn T 4
      have hv5_nn := hVfun_nn T 5; have hv6_nn := hVfun_nn T 6; have hv8_nn := hVfun_nn T 8
      set x2 := ax 2; set x3 := ax 3; set x4 := ax 4
      set x5 := ax 5; set x6 := ax 6; set x8 := ax 8
      have hx2_nn := hax_nn 2; have hx3_nn := hax_nn 3; have hx4_nn := hax_nn 4
      have hx5_nn := hax_nn 5; have hx6_nn := hax_nn 6; have hx8_nn := hax_nn 8
      have h2' : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z + X a (z a)) ^ 2 ≤ v2 + x2 := by
        have hbin : ∀ z : Cube n, (Y z + X a (z a)) ^ 2 =
            (Y z) ^ 2 + 2 * ((Y z) ^ 1 * (X a (z a)) ^ 1) + (Y z) ^ 0 * (X a (z a)) ^ 2 :=
          fun z => by ring
        simp_rw [hbin, mul_add, sum_add_distrib, hc_mul 2 1 1, hcross 0 2, hY0, hmx1]
        have hmx2 := hmx_le 2
        linarith
      have h3' : |∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z + X a (z a)) ^ 3| ≤ v3 + x3 := by
        have hbin : ∀ z : Cube n, (Y z + X a (z a)) ^ 3 =
            (Y z) ^ 3 + 3 * ((Y z) ^ 2 * (X a (z a)) ^ 1) +
              3 * ((Y z) ^ 1 * (X a (z a)) ^ 2) + (Y z) ^ 0 * (X a (z a)) ^ 3 :=
          fun z => by ring
        simp_rw [hbin, mul_add, sum_add_distrib, hc_mul 3 2 1, hc_mul 3 1 2, hcross 0 3, hY0,
          hmx1, hY1]
        norm_num
        refine (abs_add_le _ _).trans (add_le_add ih3 (hmx_abs 3))
      have h4' : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z + X a (z a)) ^ 4 ≤
          3 * (v2 + x2) ^ 2 + (v4 + x4) := by
        have hbin : ∀ z : Cube n, (Y z + X a (z a)) ^ 4 =
            (Y z) ^ 4 + 4 * ((Y z) ^ 3 * (X a (z a)) ^ 1) +
              6 * ((Y z) ^ 2 * (X a (z a)) ^ 2) +
              4 * ((Y z) ^ 1 * (X a (z a)) ^ 3) + (Y z) ^ 0 * (X a (z a)) ^ 4 :=
          fun z => by ring
        simp_rw [hbin, mul_add, sum_add_distrib, hc_mul 4 3 1, hc_mul 6 2 2, hc_mul 4 1 3,
          hcross 0 4, hY0, hmx1, hY1]
        norm_num
        have h6 : 6 * mx 2 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 2 ≤
            6 * x2 * v2 := by
          have hmx2_nn : 0 ≤ mx 2 := by
            dsimp [mx]; exact add_nonneg (mul_nonneg (hν_nn a false) (sq_nonneg _))
              (mul_nonneg (hν_nn a true) (sq_nonneg _))
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hmx_le 2) (by norm_num)) ih2
            (hY_even_nn 2 (by decide)) (by positivity)
        have hmx4 := hmx_le 4
        have hpoly := biased_poly4_le (v2 := v2) (v4 := v4) (x4 := x4) hx2_nn
        linarith
      have h5' : |∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z + X a (z a)) ^ 5| ≤
          10 * (v3 + x3) * (v2 + x2) + (v5 + x5) := by
        have hbin : ∀ z : Cube n, (Y z + X a (z a)) ^ 5 =
            (Y z) ^ 5 + 5 * ((Y z) ^ 4 * (X a (z a)) ^ 1) +
              10 * ((Y z) ^ 3 * (X a (z a)) ^ 2) + 10 * ((Y z) ^ 2 * (X a (z a)) ^ 3) +
              5 * ((Y z) ^ 1 * (X a (z a)) ^ 4) + (Y z) ^ 0 * (X a (z a)) ^ 5 :=
          fun z => by ring
        simp_rw [hbin, mul_add, sum_add_distrib, hc_mul 5 4 1, hc_mul 10 3 2, hc_mul 10 2 3,
          hc_mul 5 1 4, hcross 0 5, hY0, hmx1, hY1]
        simp only [mul_one, mul_zero, zero_mul, add_zero]
        have ha1 : |10 * mx 2 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 3| ≤
            10 * x2 * v3 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hmx_abs 2) (by norm_num)) ih3
            (abs_nonneg _) (by positivity)
        have ha2 : |10 * mx 3 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 2| ≤
            10 * x3 * v2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
          rw [← abs_of_nonneg (hY_even_nn 2 (by decide))] at ih2
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hmx_abs 3) (by norm_num)) ih2
            (abs_nonneg _) (by positivity)
        calc |∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * Y z ^ 5 +
                10 * mx 2 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * Y z ^ 3 +
                10 * mx 3 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * Y z ^ 2 +
                mx 5|
            ≤ |∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * Y z ^ 5| +
                |10 * mx 2 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * Y z ^ 3| +
                |10 * mx 3 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * Y z ^ 2| +
                |mx 5| := by
              refine (abs_add_le _ _).trans (add_le_add ?_ (le_rfl))
              refine (abs_add_le _ _).trans (add_le_add ?_ (le_rfl))
              exact abs_add_le _ _
          _ ≤ (10 * v3 * v2 + v5) + 10 * x2 * v3 + 10 * x3 * v2 + x5 := by
              linarith [hmx_abs 5]
          _ ≤ 10 * (v3 + x3) * (v2 + x2) + (v5 + x5) :=
              biased_poly5_le hx2_nn hx3_nn
          _ = (10 * v3 + 10 * x3) * v2 + (10 * v3 + 10 * x3) * x2 + (v5 + x5) := by ring
      have h6' : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z + X a (z a)) ^ 6 ≤
          15 * (v2 + x2) ^ 3 + 15 * (v4 + x4) * (v2 + x2) + 10 * (v3 + x3) ^ 2 + (v6 + x6) := by
        have hbin : ∀ z : Cube n, (Y z + X a (z a)) ^ 6 =
            (Y z) ^ 6 + 6 * ((Y z) ^ 5 * (X a (z a)) ^ 1) +
              15 * ((Y z) ^ 4 * (X a (z a)) ^ 2) + 20 * ((Y z) ^ 3 * (X a (z a)) ^ 3) +
              15 * ((Y z) ^ 2 * (X a (z a)) ^ 4) + 6 * ((Y z) ^ 1 * (X a (z a)) ^ 5) +
              (Y z) ^ 0 * (X a (z a)) ^ 6 :=
          fun z => by ring
        simp_rw [hbin, mul_add, sum_add_distrib, hc_mul 6 5 1, hc_mul 15 4 2, hc_mul 20 3 3,
          hc_mul 15 2 4, hc_mul 6 1 5, hcross 0 6, hY0, hmx1, hY1]
        norm_num
        have h15_4 : 15 * mx 2 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 4 ≤
            15 * x2 * (3 * v2 ^ 2 + v4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hmx_le 2) (by norm_num)) ih4
            (hY_even_nn 4 (by decide)) (by positivity)
        have h20_3 : 20 * mx 3 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 3 ≤
            20 * x3 * v3 := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hmx_abs 3) (by norm_num)) ih3
            (abs_nonneg _) (by positivity)
        have h15_2 : 15 * mx 4 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 2 ≤
            15 * x4 * v2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hmx_le 4) (by norm_num)) ih2
            (hY_even_nn 2 (by decide)) (by positivity)
        have hmx6 := hmx_le 6
        have hpoly := biased_poly6_le (v3 := v3) (v4 := v4) (v6 := v6) (x6 := x6)
          hv2_nn hx2_nn hx3_nn hx4_nn
        linarith
      have h8' : ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z + X a (z a)) ^ 8 ≤
          105 * (v2 + x2) ^ 4 + 280 * (v3 + x3) ^ 2 * (v2 + x2) +
            210 * (v4 + x4) * (v2 + x2) ^ 2 + 35 * (v4 + x4) ^ 2 +
            56 * (v5 + x5) * (v3 + x3) + 28 * (v6 + x6) * (v2 + x2) + (v8 + x8) := by
        have hbin : ∀ z : Cube n, (Y z + X a (z a)) ^ 8 =
            (Y z) ^ 8 + 8 * ((Y z) ^ 7 * (X a (z a)) ^ 1) +
              28 * ((Y z) ^ 6 * (X a (z a)) ^ 2) + 56 * ((Y z) ^ 5 * (X a (z a)) ^ 3) +
              70 * ((Y z) ^ 4 * (X a (z a)) ^ 4) + 56 * ((Y z) ^ 3 * (X a (z a)) ^ 5) +
              28 * ((Y z) ^ 2 * (X a (z a)) ^ 6) + 8 * ((Y z) ^ 1 * (X a (z a)) ^ 7) +
              (Y z) ^ 0 * (X a (z a)) ^ 8 :=
          fun z => by ring
        simp_rw [hbin, mul_add, sum_add_distrib, hc_mul 8 7 1, hc_mul 28 6 2, hc_mul 56 5 3,
          hc_mul 70 4 4, hc_mul 56 3 5, hc_mul 28 2 6, hc_mul 8 1 7, hcross 0 8, hY0, hmx1, hY1]
        norm_num
        have h28_6 : 28 * mx 2 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 6 ≤
            28 * x2 * (15 * v2 ^ 3 + 15 * v4 * v2 + 10 * v3 ^ 2 + v6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hmx_le 2) (by norm_num)) ih6
            (hY_even_nn 6 (by decide)) (by positivity)
        have h56_5 : 56 * mx 3 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 5 ≤
            56 * x3 * (10 * v3 * v2 + v5) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 56)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hmx_abs 3) (by norm_num)) ih5
            (abs_nonneg _) (by positivity)
        have h70_4 : 70 * mx 4 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 4 ≤
            70 * x4 * (3 * v2 ^ 2 + v4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hmx_le 4) (by norm_num)) ih4
            (hY_even_nn 4 (by decide)) (by positivity)
        have h56_3 : 56 * mx 5 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 3 ≤
            56 * x5 * v3 := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 56)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hmx_abs 5) (by norm_num)) ih3
            (abs_nonneg _) (by positivity)
        have h28_2 : 28 * mx 6 * ∑ z : Cube n, (∏ k : Fin n, ν k (z k)) * (Y z) ^ 2 ≤
            28 * x6 * v2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hmx_le 6) (by norm_num)) ih2
            (hY_even_nn 2 (by decide)) (by positivity)
        have hmx8 := hmx_le 8
        have h_extra : 0 ≤ 630 * v2 ^ 2 * x2 ^ 2 + 420 * v2 * x2 ^ 3 + 105 * x2 ^ 4 +
            560 * v3 * x3 * x2 +
            280 * x3 ^ 2 * (v2 + x2) + 210 * v4 * x2 ^ 2 + 420 * x4 * v2 * x2 +
            210 * x4 * x2 ^ 2 + 35 * x4 ^ 2 + 56 * x5 * x3 + 28 * x6 * x2 := by positivity
        linarith
      simp_rw [hsum_ins, hV_ins]
      exact ⟨h2', h3', h4', h5', h6', h8'⟩
  exact (hmom S).2.2.2.2.2

lemma eighth_moment_shift_le {n : ℕ} (ν : Cube n → ℝ) (hν_nn : ∀ z, 0 ≤ ν z)
    (hν_sum : ∑ z : Cube n, ν z = 1) (M : ℝ) (Y : Cube n → ℝ) {M8 : ℝ} (hM8 : 0 ≤ M8)
    (hY8 : ∑ z : Cube n, ν z * Y z ^ 8 ≤ M8 ^ 8) :
    ∑ z : Cube n, ν z * (M + Y z) ^ 8 ≤ (|M| + M8) ^ 8 := by
  have hk_bound : ∀ k : ℕ, k ≤ 8 → ∑ z : Cube n, ν z * |Y z| ^ k ≤ M8 ^ k := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [hν_sum]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
      have hp : (1 : ℝ) ≤ (8 : ℝ) / (k : ℝ) := by
        rw [one_le_div hk_real_pos]; exact_mod_cast hk
      have hw := weighted_rpow_ge_rpow_weighted (univ : Finset (Cube n)) (w := ν)
        (g := fun z => |Y z| ^ k) (fun z _ => hν_nn z) hν_sum
        (fun z _ => by positivity) hp
      have hrew : ∑ z : Cube n, ν z * (|Y z| ^ k) ^ ((8 : ℝ) / (k : ℝ)) =
          ∑ z : Cube n, ν z * Y z ^ 8 := by
        refine sum_congr rfl fun z _ => ?_
        rw [← Real.rpow_natCast |Y z| k, ← Real.rpow_mul (abs_nonneg _),
          mul_div_cancel₀ _ hk_real_pos.ne', show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ Y z ^ 8)]
      rw [hrew] at hw
      have hle : (∑ z : Cube n, ν z * |Y z| ^ k) ^ ((8 : ℝ) / (k : ℝ)) ≤ M8 ^ 8 := hw.trans hY8
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (sum_nonneg fun z _ => mul_nonneg (hν_nn z) (pow_nonneg (abs_nonneg _) k)) _)
        hle (by positivity : (0 : ℝ) ≤ (k : ℝ) / 8)
      rw [← Real.rpow_mul (sum_nonneg fun z _ => mul_nonneg (hν_nn z) (pow_nonneg (abs_nonneg _) k)),
        show ((8 : ℝ) / (k : ℝ)) * ((k : ℝ) / 8) = 1 by field_simp [hk_real_pos.ne'],
        Real.rpow_one, ← Real.rpow_natCast M8 8, ← Real.rpow_mul hM8,
        show ((8 : ℕ) : ℝ) * ((k : ℝ) / 8) = (k : ℝ) by norm_num; ring, Real.rpow_natCast] at hpow
      exact hpow
  have hbin : ∀ z : Cube n, (M + Y z) ^ 8 =
      ∑ k ∈ range 9, (Nat.choose 8 k : ℝ) * M ^ (8 - k) * Y z ^ k := by
    intro z
    rw [add_comm M (Y z), add_pow]
    refine sum_congr rfl fun k _ => by ring
  calc ∑ z : Cube n, ν z * (M + Y z) ^ 8
      = ∑ k ∈ range 9, (Nat.choose 8 k : ℝ) * M ^ (8 - k) * ∑ z : Cube n, ν z * Y z ^ k := by
        simp_rw [hbin, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        refine sum_congr rfl fun z _ => by ring
    _ ≤ ∑ k ∈ range 9, (Nat.choose 8 k : ℝ) * |M| ^ (8 - k) * ∑ z : Cube n, ν z * |Y z| ^ k := by
        refine sum_le_sum fun k _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
        rw [abs_mul, abs_of_nonneg (hν_nn z), abs_pow]
    _ ≤ ∑ k ∈ range 9, (Nat.choose 8 k : ℝ) * |M| ^ (8 - k) * M8 ^ k := by
        refine sum_le_sum fun k hk => ?_
        have hk8 : k ≤ 8 := Nat.lt_succ_iff.mp (mem_range.mp hk)
        exact mul_le_mul_of_nonneg_left (hk_bound k hk8) (by positivity)
    _ = (|M| + M8) ^ 8 := by
        rw [add_comm |M| M8, add_pow]
        refine sum_congr rfl fun k _ => by ring

/-! ### Uniform (`q = 1`) and Biased (`q ∈ (0, 1]`) `E_{ij}` `L⁴` Bounds -/

lemma uniform_Eij_L4_le {n : ℕ} (x : Cube n) {τ : ℝ} (_hτ : 0 ≤ τ)
    (b_row : Fin n → ℝ) (hb : ∑ k : Fin n, b_row k ^ 2 ≤ 1)
    (S : Finset (Fin n)) (s : Cube n) :
    ∑ z : Cube n, noiseKernel (Real.sqrt (1 - 1)) x z *
      cRemPoly (thinBiased τ s b_row) (fun k => phiBit 1 (x k)) S z ^ 4 ≤
      (Real.exp (2 * τ ^ 2) - 1) ^ 4 + 1680 * Real.exp (8 * τ ^ 2) * τ ^ 8 := by
  have hker : ∀ z : Cube n, noiseKernel (Real.sqrt (1 - 1)) x z = ((2 : ℝ) ^ n)⁻¹ := by
    intro z; unfold noiseKernel
    simp [Real.sqrt_zero, prod_const, card_univ, Fintype.card_fin]
  have hphi : ∀ k b, phiBit 1 (x k) b = bitSign b := fun k b => by
    unfold phiBit; simp [Real.sqrt_zero, Real.sqrt_one]
  let a : Fin n → ℝ := fun k => thinBiased τ s b_row k
  have ha_sq : ∑ k ∈ S, a k ^ 2 ≤ 4 * τ ^ 2 := by
    calc ∑ k ∈ S, a k ^ 2
        ≤ ∑ k ∈ S, (2 * τ) ^ 2 * b_row k ^ 2 := by
          refine sum_le_sum fun k _ => ?_
          dsimp [a, thinBiased]; split_ifs
          · rw [zero_pow (by decide : 2 ≠ 0)]; positivity
          · rw [mul_pow]
      _ = (2 * τ) ^ 2 * ∑ k ∈ S, b_row k ^ 2 := by rw [← mul_sum]
      _ ≤ (2 * τ) ^ 2 * 1 := mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans hb)
          (sq_nonneg _)
      _ = 4 * τ ^ 2 := by ring
  have hS_sum : ∀ z : Cube n, ∑ k ∈ S, (a k * phiBit 1 (x k) (z k)) ^ 2 ≤ 4 * τ ^ 2 := by
    intro z
    have heq : ∑ k ∈ S, (a k * phiBit 1 (x k) (z k)) ^ 2 = ∑ k ∈ S, a k ^ 2 := by
      refine sum_congr rfl fun k _ => ?_
      rw [hphi, mul_pow, bitSign_sq, mul_one]
    rw [heq]; exact ha_sq
  have hR_max : ∀ z : Cube n,
      Real.exp ((∑ k ∈ S, (a k * phiBit 1 (x k) (z k)) ^ 2) / 2) ≤ Real.exp (2 * τ ^ 2) := by
    intro z
    exact Real.exp_le_exp.mpr (by linarith [hS_sum z])
  let θ : Fin n → ℝ := fun k => Real.arctan (a k)
  have hΘ_eq : ∀ z : Cube n,
      ∑ k ∈ S, Real.arctan (a k * phiBit 1 (x k) (z k)) = ∑ k ∈ S, θ k * bitSign (z k) := by
    intro z
    refine sum_congr rfl fun k _ => ?_
    rw [hphi]
    cases hz : z k <;> simp [bitSign, θ, Real.arctan_neg]
  have hpt : ∀ z : Cube n,
      cRemPoly a (fun k => phiBit 1 (x k)) S z ^ 4 ≤
        (Real.exp (2 * τ ^ 2) - 1) ^ 4 +
          (Real.exp (8 * τ ^ 2) / 16) * (∑ k ∈ S, θ k * bitSign (z k)) ^ 8 := by
    intro z
    have h1 := pointwise_cRemPoly_rpow4_le a (fun k => phiBit 1 (x k)) S z (hR_max z)
    have h2 : (Real.exp ((∑ k ∈ S, (a k * phiBit 1 (x k) (z k)) ^ 2) / 2) - 1) ^ 4 ≤
        (Real.exp (2 * τ ^ 2) - 1) ^ 4 := by
      have hexp1 : 1 ≤ Real.exp ((∑ k ∈ S, (a k * phiBit 1 (x k) (z k)) ^ 2) / 2) :=
        Real.one_le_exp (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
      exact pow_le_pow_left₀ (by linarith) (by linarith [hR_max z]) 4
    have hexp_pow : Real.exp (2 * τ ^ 2) ^ 4 = Real.exp (8 * τ ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hΘ_eq z, hexp_pow] at h1
    linarith
  have havg : ∑ z : Cube n, noiseKernel (Real.sqrt (1 - 1)) x z *
      cRemPoly a (fun k => phiBit 1 (x k)) S z ^ 4 ≤
      (Real.exp (2 * τ ^ 2) - 1) ^ 4 +
        (Real.exp (8 * τ ^ 2) / 16) * expect (fun z : Cube n => (∑ k ∈ S, θ k * bitSign (z k)) ^ 8) := by
    calc ∑ z : Cube n, noiseKernel (Real.sqrt (1 - 1)) x z *
            cRemPoly a (fun k => phiBit 1 (x k)) S z ^ 4
        ≤ ∑ z : Cube n, ((2 : ℝ) ^ n)⁻¹ *
            ((Real.exp (2 * τ ^ 2) - 1) ^ 4 +
              (Real.exp (8 * τ ^ 2) / 16) * (∑ k ∈ S, θ k * bitSign (z k)) ^ 8) := by
          refine sum_le_sum fun z _ => ?_
          rw [hker z]
          exact mul_le_mul_of_nonneg_left (hpt z) (by positivity)
      _ = expect (fun z => (Real.exp (2 * τ ^ 2) - 1) ^ 4 +
            (Real.exp (8 * τ ^ 2) / 16) * (∑ k ∈ S, θ k * bitSign (z k)) ^ 8) := by
          unfold GrossLSICut.expect
          rw [← mul_sum, inv_mul_eq_div]
      _ = (Real.exp (2 * τ ^ 2) - 1) ^ 4 +
            (Real.exp (8 * τ ^ 2) / 16) * expect (fun z => (∑ k ∈ S, θ k * bitSign (z k)) ^ 8) := by
          rw [expect_add, GrossLSICut.expect_const, expect_const_mul]
  have hθ_sq : ∑ k ∈ S, θ k ^ 2 ≤ 4 * τ ^ 2 := by
    calc ∑ k ∈ S, θ k ^ 2
        ≤ ∑ k ∈ S, a k ^ 2 := by
          refine sum_le_sum fun k _ => ?_
          rw [← sq_abs (θ k), ← sq_abs (a k)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_arctan_le_abs (a k)) 2
      _ ≤ 4 * τ ^ 2 := ha_sq
  have h8 : expect (fun z : Cube n => (∑ k ∈ S, θ k * bitSign (z k)) ^ 8) ≤
      105 * (4 * τ ^ 2) ^ 4 :=
    (symm_eighth_moment_le S θ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hθ_sq 4)
        (by norm_num))
  have hmul8 : (Real.exp (8 * τ ^ 2) / 16) *
      expect (fun z : Cube n => (∑ k ∈ S, θ k * bitSign (z k)) ^ 8) ≤
      1680 * Real.exp (8 * τ ^ 2) * τ ^ 8 := by
    calc (Real.exp (8 * τ ^ 2) / 16) *
            expect (fun z : Cube n => (∑ k ∈ S, θ k * bitSign (z k)) ^ 8)
        ≤ (Real.exp (8 * τ ^ 2) / 16) * (105 * (4 * τ ^ 2) ^ 4) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = 1680 * Real.exp (8 * τ ^ 2) * τ ^ 8 := by ring
  exact havg.trans (add_le_add_right hmul8 _)

private lemma biased_Eij_term1_le {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : Cube n)
    {α rho_ub rho_lb R_max_ub : ℝ}
    (hα : 0 < α) (hrho_lb : 0 ≤ rho_lb) (hrho_lb_le : rho_lb ≤ Real.sqrt (1 - q))
    (hrho_ub : Real.sqrt (1 - q) ≤ rho_ub) (hrho_ub_lt : rho_ub ≤ 1)
    (hRmax : Real.exp (2 * α ^ 2 * (1 + rho_ub) ^ 2) ≤ R_max_ub)
    (b_row : Fin n → ℝ) (hb : ∑ k : Fin n, b_row k ^ 2 ≤ 1)
    (S : Finset (Fin n)) (s : Cube n) :
    let S_max := 4 * α ^ 2 * (1 + rho_ub) ^ 2
    let slope := (R_max_ub - 1) / S_max
    let ES4 := (4 * α ^ 2 * q) ^ 4 * ((1 - rho_lb) ^ 7 + (1 + rho_ub) ^ 7) / (2 * q ^ 3)
    let a : Fin n → ℝ := fun k => thinBiased (α * Real.sqrt q) s b_row k
    let φ : Fin n → Bool → ℝ := fun k bk => phiBit q (x k) bk
    ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
      (Real.exp ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) / 2) - 1) ^ 4 ≤ slope ^ 4 * ES4 := by
  intro S_max slope ES4 a φ
  set τ : ℝ := α * Real.sqrt q
  let ν : Fin n → Bool → ℝ := fun k bk => nuBit q (x k) bk
  have hν_nn : ∀ k bk, 0 ≤ ν k bk := fun k bk => nuBit_nonneg hq0.le hq1 (x k) bk
  have hν_sum : ∀ k, ν k false + ν k true = 1 := fun k => nuBit_sum (x k)
  have hker_nn : ∀ z : Cube n, 0 ≤ noiseKernel (Real.sqrt (1 - q)) x z := fun z =>
    prod_nonneg fun k _ => hν_nn k (z k)
  have hker_sum : ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z = 1 := sum_noiseKernel _ x
  have hρ_nn : 0 ≤ Real.sqrt (1 - q) := Real.sqrt_nonneg _
  have hrho_ub_nn : 0 ≤ rho_ub := hρ_nn.trans hrho_ub
  have hρ_le1 : Real.sqrt (1 - q) ≤ 1 := hrho_ub.trans hrho_ub_lt
  have hSmax_pos : 0 < S_max := by dsimp [S_max]; positivity
  have ha_sq : ∑ k ∈ S, a k ^ 2 ≤ 4 * α ^ 2 * q := by
    calc ∑ k ∈ S, a k ^ 2
        ≤ ∑ k ∈ S, (2 * τ) ^ 2 * b_row k ^ 2 := by
          refine sum_le_sum fun k _ => ?_
          dsimp [a, thinBiased]; split_ifs
          · rw [zero_pow (by decide : 2 ≠ 0)]; positivity
          · rw [mul_pow]
      _ = 4 * α ^ 2 * (Real.sqrt q) ^ 2 * ∑ k ∈ S, b_row k ^ 2 := by
          rw [← mul_sum]; congr 1; dsimp [τ]; ring
      _ ≤ 4 * α ^ 2 * q * 1 := by
          rw [Real.sq_sqrt hq0.le]
          exact mul_le_mul_of_nonneg_left
            ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans hb)
            (by positivity)
      _ = 4 * α ^ 2 * q := by ring
  have hφ_sq : ∀ k bk, φ k bk ^ 2 ≤ (1 + rho_ub) ^ 2 / q := by
    intro k bk
    dsimp [φ, phiBit]
    rw [div_pow, Real.sq_sqrt hq0.le]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    rw [← sq_abs (bitSign bk - Real.sqrt (1 - q) * bitSign (x k))]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |bitSign bk - Real.sqrt (1 - q) * bitSign (x k)|
        ≤ |bitSign bk| + |Real.sqrt (1 - q) * bitSign (x k)| := abs_sub _ _
      _ = 1 + Real.sqrt (1 - q) := by
          rw [abs_bitSign, abs_mul, abs_bitSign, mul_one, abs_of_nonneg hρ_nn]
      _ ≤ 1 + rho_ub := by linarith
  have hS_sum_le : ∀ z : Cube n, ∑ k ∈ S, (a k * φ k (z k)) ^ 2 ≤ S_max := by
    intro z
    calc ∑ k ∈ S, (a k * φ k (z k)) ^ 2
        ≤ ∑ k ∈ S, a k ^ 2 * ((1 + rho_ub) ^ 2 / q) := by
          refine sum_le_sum fun k _ => ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (hφ_sq k (z k)) (sq_nonneg _)
      _ = ((1 + rho_ub) ^ 2 / q) * ∑ k ∈ S, a k ^ 2 := by
          rw [← sum_mul, mul_comm]
      _ ≤ ((1 + rho_ub) ^ 2 / q) * (4 * α ^ 2 * q) :=
          mul_le_mul_of_nonneg_left ha_sq (by positivity)
      _ = S_max := by dsimp [S_max]; field_simp [hq0.ne']
  have hslope : ∀ t : ℝ, 0 ≤ t → t ≤ S_max →
      Real.exp (t / 2) - 1 ≤ slope * t := by
    intro t ht0 htS
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (S_max / 2))
      (sub_nonneg.mpr ((div_le_one hSmax_pos).mpr htS))
      (div_nonneg ht0 hSmax_pos.le)
      (by ring)
    have harg : (1 - t / S_max) • (0 : ℝ) + (t / S_max) • (S_max / 2) = t / 2 := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      field_simp [hSmax_pos.ne']
    rw [harg, Real.exp_zero] at hconv
    simp only [smul_eq_mul, mul_one] at hconv
    have hexp_s : Real.exp (S_max / 2) ≤ R_max_ub := by
      calc Real.exp (S_max / 2) = Real.exp (2 * α ^ 2 * (1 + rho_ub) ^ 2) := by
            congr 1; dsimp [S_max]; ring
        _ ≤ R_max_ub := hRmax
    have h1 : Real.exp (t / 2) - 1 ≤ (t / S_max) * (R_max_ub - 1) := by
      have ht_nn : 0 ≤ t / S_max := div_nonneg ht0 hSmax_pos.le
      nlinarith [mul_le_mul_of_nonneg_left hexp_s ht_nn]
    exact h1.trans (le_of_eq (by dsimp [slope]; ring))
  have hpt1 : ∀ z : Cube n,
      (Real.exp ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) / 2) - 1) ^ 4 ≤
        slope ^ 4 * (∑ k ∈ S, (a k * φ k (z k)) ^ 2) ^ 4 := by
    intro z
    have hS_nn : 0 ≤ ∑ k ∈ S, (a k * φ k (z k)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hexp_ge1 : 1 ≤ Real.exp ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) / 2) :=
      Real.one_le_exp (div_nonneg hS_nn (by norm_num))
    have hs := hslope _ hS_nn (hS_sum_le z)
    calc (Real.exp ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) / 2) - 1) ^ 4
        ≤ (slope * ∑ k ∈ S, (a k * φ k (z k)) ^ 2) ^ 4 :=
          pow_le_pow_left₀ (by linarith) hs 4
      _ = slope ^ 4 * (∑ k ∈ S, (a k * φ k (z k)) ^ 2) ^ 4 := by ring
  set A : ℝ := ∑ k ∈ S, a k ^ 2
  have hA_nn : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have ha0 : ∀ k ∈ S, a k = 0 := by
      intro k hk
      have hk_le := single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _) hk
      change a k ^ 2 ≤ A at hk_le
      rw [hA0] at hk_le
      exact sq_eq_zero_iff.mp (le_antisymm hk_le (sq_nonneg _))
    have hzero : ∀ z : Cube n, ∑ k ∈ S, (a k * φ k (z k)) ^ 2 = 0 := fun z =>
      sum_eq_zero fun k hk => by simp [ha0 k hk]
    have hES4_nn : 0 ≤ slope ^ 4 * ES4 := by
      have h1 : 0 ≤ (1 - rho_lb) ^ 7 + (1 + rho_ub) ^ 7 := by
        have : 0 ≤ 1 - rho_lb := by linarith
        have : 0 ≤ 1 + rho_ub := by linarith
        positivity
      dsimp [ES4]; positivity
    calc ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            (Real.exp ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) / 2) - 1) ^ 4
        ≤ ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * 0 := by
          refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hker_nn z)
          rw [hzero z]; norm_num
      _ = 0 := by simp
      _ ≤ slope ^ 4 * ES4 := hES4_nn
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hconv : ∀ z : Cube n, (∑ k ∈ S, (a k * φ k (z k)) ^ 2) ^ 4 ≤
        A ^ 3 * ∑ k ∈ S, a k ^ 2 * φ k (z k) ^ 8 := by
      intro z
      have hw := weighted_rpow_ge_rpow_weighted S (w := fun k => a k ^ 2 / A)
        (g := fun k => φ k (z k) ^ 2) (fun _ _ => div_nonneg (sq_nonneg _) hA_nn)
        (by rw [← sum_div, div_self hA_pos.ne']) (fun _ _ => sq_nonneg _)
        (by norm_num : (1 : ℝ) ≤ 4)
      have hL : ∑ k ∈ S, (a k ^ 2 / A) * φ k (z k) ^ 2 =
          (∑ k ∈ S, (a k * φ k (z k)) ^ 2) / A := by
        rw [sum_div]
        refine sum_congr rfl fun k _ => by ring
      have hR : ∑ k ∈ S, (a k ^ 2 / A) * (φ k (z k) ^ 2) ^ (4 : ℝ) =
          (∑ k ∈ S, a k ^ 2 * φ k (z k) ^ 8) / A := by
        rw [sum_div]
        refine sum_congr rfl fun k _ => ?_
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [hL, hR, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        div_pow, div_le_div_iff₀ (pow_pos hA_pos 4) hA_pos] at hw
      calc (∑ k ∈ S, (a k * φ k (z k)) ^ 2) ^ 4
          ≤ ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) ^ 4 * A) / A := by
            rw [mul_div_cancel_right₀ _ hA_pos.ne']
        _ ≤ (A ^ 4 * ∑ k ∈ S, a k ^ 2 * φ k (z k) ^ 8) / A := by
            refine div_le_div_of_nonneg_right ?_ hA_nn
            linarith
        _ = A ^ 3 * ∑ k ∈ S, a k ^ 2 * φ k (z k) ^ 8 := by
            field_simp [hA_pos.ne']
    have hphi8 : ∀ k : Fin n,
        ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * φ k (z k) ^ 8 ≤
          ((1 - rho_lb) ^ 7 + (1 + rho_ub) ^ 7) / (2 * q ^ 3) := by
      intro k
      have hfac := prodMeasure_indep_factor ν hν_sum k (fun _ => (1 : ℝ)) (fun _ _ => rfl)
        (fun bk => φ k bk ^ 8)
      have hsum1 : ∑ z : Cube n, (∏ j : Fin n, ν j (z j)) = 1 := hker_sum
      simp only [mul_one] at hfac
      have hker_rw : (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * φ k (z k) ^ 8) =
          ν k false * φ k false ^ 8 + ν k true * φ k true ^ 8 := by
        calc ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * φ k (z k) ^ 8
            = ∑ z : Cube n, (∏ j : Fin n, ν j (z j)) * φ k (z k) ^ 8 := rfl
          _ = (ν k false * φ k false ^ 8 + ν k true * φ k true ^ 8) *
                ∑ z : Cube n, (∏ j : Fin n, ν j (z j)) := hfac
          _ = ν k false * φ k false ^ 8 + ν k true * φ k true ^ 8 := by rw [hsum1, mul_one]
      rw [hker_rw]
      have hexact : ν k false * φ k false ^ 8 + ν k true * φ k true ^ 8 =
          ((1 - Real.sqrt (1 - q)) ^ 7 + (1 + Real.sqrt (1 - q)) ^ 7) / (2 * q ^ 3) := by
        dsimp [ν, φ, nuBit, phiBit]
        have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
        have hρ2 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
        have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
        cases hx : x k <;> simp [bitSign] <;> field_simp [hsq_ne]
        · have hq8 : (Real.sqrt q) ^ 8 = q ^ 4 := by
            rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, hsq]
          have hfac1 : ∀ r : ℝ, (1 + r) * (1 - r) ^ 8 + (1 + -r) * (-1 - r) ^ 8 =
              (1 - r ^ 2) * ((1 - r) ^ 7 + (1 + r) ^ 7) := fun r => by ring
          rw [hq8, hfac1, hρ2]
          ring
        · have hq8 : (Real.sqrt q) ^ 8 = q ^ 4 := by
            rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, hsq]
          have hfac2 : ∀ r : ℝ, (1 + r) * ((1 + -r) * (1 + r) ^ 7 + (-1 + r) ^ 8) =
              (1 - r ^ 2) * ((1 - r) ^ 7 + (1 + r) ^ 7) := fun r => by ring
          rw [hq8, mul_assoc (q ^ 3) (1 + Real.sqrt (1 - q)), hfac2, hρ2]
          ring
      rw [hexact]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact add_le_add
        (pow_le_pow_left₀ (by linarith) (by linarith) 7)
        (pow_le_pow_left₀ (by linarith) (by linarith) 7)
    calc ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            (Real.exp ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) / 2) - 1) ^ 4
        ≤ ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            (slope ^ 4 * (∑ k ∈ S, (a k * φ k (z k)) ^ 2) ^ 4) :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt1 z) (hker_nn z)
      _ ≤ ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            (slope ^ 4 * (A ^ 3 * ∑ k ∈ S, a k ^ 2 * φ k (z k) ^ 8)) :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hconv z) (by positivity)) (hker_nn z)
      _ = slope ^ 4 * (A ^ 3 * ∑ k ∈ S, a k ^ 2 *
            ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * φ k (z k) ^ 8) := by
          calc ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                  (slope ^ 4 * (A ^ 3 * ∑ k ∈ S, a k ^ 2 * φ k (z k) ^ 8))
              = slope ^ 4 * (A ^ 3 * ∑ z : Cube n, ∑ k ∈ S,
                  noiseKernel (Real.sqrt (1 - q)) x z * (a k ^ 2 * φ k (z k) ^ 8)) := by
                simp_rw [mul_sum]
                refine sum_congr rfl fun z _ => sum_congr rfl fun k _ => by ring
            _ = slope ^ 4 * (A ^ 3 * ∑ k ∈ S, a k ^ 2 *
                  ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * φ k (z k) ^ 8) := by
                congr 2
                rw [sum_comm]
                refine sum_congr rfl fun k _ => ?_
                rw [mul_sum]
                refine sum_congr rfl fun z _ => by ring
      _ ≤ slope ^ 4 * (A ^ 3 * ∑ k ∈ S, a k ^ 2 *
            (((1 - rho_lb) ^ 7 + (1 + rho_ub) ^ 7) / (2 * q ^ 3))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hphi8 k) (sq_nonneg _))
            (by positivity)) (by positivity)
      _ = slope ^ 4 * (A ^ 4 * (((1 - rho_lb) ^ 7 + (1 + rho_ub) ^ 7) / (2 * q ^ 3))) := by
          rw [← sum_mul]; ring
      _ ≤ slope ^ 4 * ES4 := by
          have h1 : 0 ≤ ((1 - rho_lb) ^ 7 + (1 + rho_ub) ^ 7) / (2 * q ^ 3) := by
            have : 0 ≤ 1 - rho_lb := by linarith
            have : 0 ≤ 1 + rho_ub := by linarith
            positivity
          have hA4 : A ^ 4 ≤ (4 * α ^ 2 * q) ^ 4 := pow_le_pow_left₀ hA_nn ha_sq 4
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc A ^ 4 * (((1 - rho_lb) ^ 7 + (1 + rho_ub) ^ 7) / (2 * q ^ 3))
              ≤ (4 * α ^ 2 * q) ^ 4 * (((1 - rho_lb) ^ 7 + (1 + rho_ub) ^ 7) / (2 * q ^ 3)) :=
                mul_le_mul_of_nonneg_right hA4 h1
            _ = ES4 := by dsimp [ES4]; ring

private lemma biased_Eij_M_le {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : Cube n)
    {α : ℝ} (hα : 0 < α) (b_row : Fin n → ℝ) (hb : ∑ k : Fin n, b_row k ^ 2 ≤ 1)
    (S : Finset (Fin n)) (s : Cube n) :
    let a : Fin n → ℝ := fun k => thinBiased (α * Real.sqrt q) s b_row k
    let φ : Fin n → Bool → ℝ := fun k bk => phiBit q (x k) bk
    let ν : Fin n → Bool → ℝ := fun k bk => nuBit q (x k) bk
    |∑ k ∈ S, (ν k false * Real.arctan (a k * φ k false) +
        ν k true * Real.arctan (a k * φ k true))| ≤
      (8 / 3 : ℝ) * α ^ 3 * q * (2 - q) := by
  intro a φ ν
  set τ : ℝ := α * Real.sqrt q
  have hτ_pos : 0 < τ := mul_pos hα (Real.sqrt_pos.mpr hq0)
  have hν_nn : ∀ k bk, 0 ≤ ν k bk := fun k bk => nuBit_nonneg hq0.le hq1 (x k) bk
  have ha_sq : ∑ k ∈ S, a k ^ 2 ≤ 4 * α ^ 2 * q := by
    calc ∑ k ∈ S, a k ^ 2
        ≤ ∑ k ∈ S, (2 * τ) ^ 2 * b_row k ^ 2 := by
          refine sum_le_sum fun k _ => ?_
          dsimp [a, thinBiased]; split_ifs
          · rw [zero_pow (by decide : 2 ≠ 0)]; positivity
          · rw [mul_pow]
      _ = 4 * α ^ 2 * (Real.sqrt q) ^ 2 * ∑ k ∈ S, b_row k ^ 2 := by
          rw [← mul_sum]; congr 1; dsimp [τ]; ring
      _ ≤ 4 * α ^ 2 * q * 1 := by
          rw [Real.sq_sqrt hq0.le]
          exact mul_le_mul_of_nonneg_left
            ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans hb)
            (by positivity)
      _ = 4 * α ^ 2 * q := by ring
  have hbk_abs : ∀ k : Fin n, |b_row k| ≤ 1 := by
    intro k
    have hk : b_row k ^ 2 ≤ 1 :=
      (single_le_sum (f := fun j => b_row j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans hb
    rw [← sq_abs] at hk
    nlinarith [abs_nonneg (b_row k)]
  have ha_abs : ∀ k : Fin n, |a k| ≤ 2 * α * Real.sqrt q := by
    intro k
    dsimp [a, thinBiased]
    split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hτ_pos]
      calc 2 * τ * |b_row k| ≤ 2 * τ * 1 := mul_le_mul_of_nonneg_left (hbk_abs k) (by positivity)
        _ = 2 * α * Real.sqrt q := by dsimp [τ]; ring
  let m : Fin n → ℝ := fun k =>
    ν k false * Real.arctan (a k * φ k false) + ν k true * Real.arctan (a k * φ k true)
  have hm_le : ∀ k : Fin n, |m k| ≤ (1 / 3 : ℝ) * |a k| ^ 3 * ((2 - q) / Real.sqrt q) := by
    intro k
    have hm_eq : m k =
        ν k false * (Real.arctan (a k * φ k false) - a k * φ k false) +
        ν k true * (Real.arctan (a k * φ k true) - a k * φ k true) := by
      have h0 : ν k false * (a k * φ k false) + ν k true * (a k * φ k true) = 0 := by
        have hp := nuBit_phiBit_sum hq0 (x k)
        change ν k false * φ k false + ν k true * φ k true = 0 at hp
        linear_combination a k * hp
      dsimp [m]; linarith
    have hphi3 : ν k false * |φ k false| ^ 3 + ν k true * |φ k true| ^ 3 =
        (2 - q) / Real.sqrt q := by
      dsimp [ν, φ, nuBit, phiBit]
      have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
      have hρ2 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
      have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
      have hρ_le1 : Real.sqrt (1 - q) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have h1m : 0 ≤ 1 - Real.sqrt (1 - q) := by linarith
      have h1p : 0 ≤ 1 + Real.sqrt (1 - q) := by linarith [Real.sqrt_nonneg (1 - q)]
      cases hx : x k <;> simp [bitSign, abs_div, abs_of_pos hsq_pos]
      · rw [abs_of_nonneg h1m, abs_of_neg (by linarith [Real.sqrt_nonneg (1 - q)] :
            -1 - Real.sqrt (1 - q) < 0)]
        field_simp [hsq_pos.ne']
        calc (1 + Real.sqrt (1 - q)) * (1 - Real.sqrt (1 - q)) ^ 3 +
                -((1 + -Real.sqrt (1 - q)) * (-1 - Real.sqrt (1 - q)) ^ 3)
            = (1 - Real.sqrt (1 - q) ^ 2) * (2 + 2 * Real.sqrt (1 - q) ^ 2) := by ring
          _ = q * (2 + 2 * (1 - q)) := by rw [hρ2]; ring
          _ = 2 * Real.sqrt q ^ 2 * (2 - q) := by rw [hsq]; ring
      · rw [abs_of_nonneg h1p, abs_of_nonpos (by linarith : -1 + Real.sqrt (1 - q) ≤ 0)]
        field_simp [hsq_pos.ne']
        calc (1 + Real.sqrt (1 - q)) * ((1 + -Real.sqrt (1 - q)) * (1 + Real.sqrt (1 - q)) ^ 2 +
                -(-1 + Real.sqrt (1 - q)) ^ 3)
            = (1 - Real.sqrt (1 - q) ^ 2) * (2 + 2 * Real.sqrt (1 - q) ^ 2) := by ring
          _ = q * (2 + 2 * (1 - q)) := by rw [hρ2]; ring
          _ = 2 * Real.sqrt q ^ 2 * (2 - q) := by rw [hsq]; ring
    rw [hm_eq]
    calc |ν k false * (Real.arctan (a k * φ k false) - a k * φ k false) +
            ν k true * (Real.arctan (a k * φ k true) - a k * φ k true)|
        ≤ ν k false * |Real.arctan (a k * φ k false) - a k * φ k false| +
            ν k true * |Real.arctan (a k * φ k true) - a k * φ k true| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
          · rw [abs_mul, abs_of_nonneg (hν_nn k _)]
      _ ≤ ν k false * (|a k * φ k false| ^ 3 / 3) +
            ν k true * (|a k * φ k true| ^ 3 / 3) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (abs_arctan_sub_le_cube_div_three _) (hν_nn k false))
            (mul_le_mul_of_nonneg_left (abs_arctan_sub_le_cube_div_three _) (hν_nn k true))
      _ = (1 / 3 : ℝ) * |a k| ^ 3 * (ν k false * |φ k false| ^ 3 + ν k true * |φ k true| ^ 3) := by
          simp_rw [abs_mul, mul_pow]; ring
      _ = (1 / 3 : ℝ) * |a k| ^ 3 * ((2 - q) / Real.sqrt q) := by rw [hphi3]
  have ha3 : ∑ k ∈ S, |a k| ^ 3 ≤ 8 * α ^ 3 * q * Real.sqrt q := by
    calc ∑ k ∈ S, |a k| ^ 3
        ≤ ∑ k ∈ S, (2 * α * Real.sqrt q) * a k ^ 2 := by
          refine sum_le_sum fun k _ => ?_
          rw [show |a k| ^ 3 = |a k| * a k ^ 2 by rw [← sq_abs (a k)]; ring]
          exact mul_le_mul_of_nonneg_right (ha_abs k) (sq_nonneg _)
      _ = (2 * α * Real.sqrt q) * ∑ k ∈ S, a k ^ 2 := by rw [← mul_sum]
      _ ≤ (2 * α * Real.sqrt q) * (4 * α ^ 2 * q) :=
          mul_le_mul_of_nonneg_left ha_sq (by positivity)
      _ = 8 * α ^ 3 * q * Real.sqrt q := by ring
  calc |∑ k ∈ S, m k| ≤ ∑ k ∈ S, |m k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ S, (1 / 3 : ℝ) * |a k| ^ 3 * ((2 - q) / Real.sqrt q) :=
        sum_le_sum fun k _ => hm_le k
    _ = (1 / 3 : ℝ) * ((2 - q) / Real.sqrt q) * ∑ k ∈ S, |a k| ^ 3 := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => by ring
    _ ≤ (1 / 3 : ℝ) * ((2 - q) / Real.sqrt q) * (8 * α ^ 3 * q * Real.sqrt q) :=
        mul_le_mul_of_nonneg_left ha3 (by
          have : 0 ≤ 2 - q := by linarith
          positivity)
    _ = (8 / 3 : ℝ) * α ^ 3 * q * (2 - q) := by
        have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
        field_simp [hsq_ne]

private lemma biased_Eij_Vr_le {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : Cube n)
    {α rho_ub rho_lb : ℝ}
    (hα : 0 < α) (hrho_lb : 0 ≤ rho_lb) (hrho_lb_le : rho_lb ≤ Real.sqrt (1 - q))
    (hrho_ub : Real.sqrt (1 - q) ≤ rho_ub) (hrho_ub_lt : rho_ub ≤ 1)
    (b_row : Fin n → ℝ) (hb : ∑ k : Fin n, b_row k ^ 2 ≤ 1)
    (S : Finset (Fin n)) (s : Cube n) (r : ℕ) (hr : 2 ≤ r) :
    let a : Fin n → ℝ := fun k => thinBiased (α * Real.sqrt q) s b_row k
    let φ : Fin n → Bool → ℝ := fun k bk => phiBit q (x k) bk
    let ν : Fin n → Bool → ℝ := fun k bk => nuBit q (x k) bk
    let m : Fin n → ℝ := fun k =>
      ν k false * Real.arctan (a k * φ k false) + ν k true * Real.arctan (a k * φ k true)
    let X : Fin n → Bool → ℝ := fun k bk => Real.arctan (a k * φ k bk) - m k
    (∑ k ∈ S, (ν k false * |X k false| ^ r + ν k true * |X k true| ^ r)) ≤
      (q / 4) * (((1 - rho_lb) / 2) ^ (r - 1) + ((1 + rho_ub) / 2) ^ (r - 1)) * (4 * α) ^ r := by
  intro a φ ν m X
  set τ : ℝ := α * Real.sqrt q
  have hτ_pos : 0 < τ := mul_pos hα (Real.sqrt_pos.mpr hq0)
  have hν_nn : ∀ k bk, 0 ≤ ν k bk := fun k bk => nuBit_nonneg hq0.le hq1 (x k) bk
  have hν_sum : ∀ k, ν k false + ν k true = 1 := fun k => nuBit_sum (x k)
  have hρ_le1 : Real.sqrt (1 - q) ≤ 1 := hrho_ub.trans hrho_ub_lt
  have h1m_nn : 0 ≤ 1 - rho_lb := by linarith
  have h1p_nn : 0 ≤ 1 + rho_ub := by linarith
  have hbk_abs : ∀ k : Fin n, |b_row k| ≤ 1 := by
    intro k
    have hk : b_row k ^ 2 ≤ 1 :=
      (single_le_sum (f := fun j => b_row j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans hb
    rw [← sq_abs] at hk
    nlinarith [abs_nonneg (b_row k)]
  have ha_abs_b : ∀ k : Fin n, |a k| ≤ 2 * α * Real.sqrt q * |b_row k| := by
    intro k
    dsimp [a, thinBiased]
    split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hτ_pos]
      dsimp [τ]; exact le_of_eq (by ring)
  have hpt_k : ∀ k ∈ S,
      ν k false * |X k false| ^ r + ν k true * |X k true| ^ r ≤
        (q / 4) * (((1 - rho_lb) / 2) ^ (r - 1) + ((1 + rho_ub) / 2) ^ (r - 1)) *
          (4 * α) ^ r * b_row k ^ 2 := by
    intro k _
    let Δ : ℝ := Real.arctan (a k * φ k false) - Real.arctan (a k * φ k true)
    have hXf : X k false = ν k true * Δ := by
      dsimp [X, m, Δ]
      have hs := hν_sum k
      rw [show ν k true = 1 - ν k false by linarith]; ring
    have hXt : X k true = -(ν k false * Δ) := by
      dsimp [X, m, Δ]
      have hs := hν_sum k
      rw [show ν k true = 1 - ν k false by linarith]; ring
    have hΔ : |Δ| ≤ 4 * α * |b_row k| := by
      have h1 := abs_arctan_sub_arctan_le (a k * φ k false) (a k * φ k true)
      have hφ_diff : |φ k false - φ k true| = 2 / Real.sqrt q := by
        have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
        have hsub : φ k false - φ k true = 2 / Real.sqrt q := by
          dsimp [φ, phiBit]
          simp [bitSign]; ring
        rw [hsub]
        exact abs_of_pos (div_pos (by norm_num) hsq_pos)
      calc |Δ| ≤ |a k * φ k false - a k * φ k true| := h1
        _ = |a k| * |φ k false - φ k true| := by rw [← mul_sub, abs_mul]
        _ = |a k| * (2 / Real.sqrt q) := by rw [hφ_diff]
        _ ≤ (2 * α * Real.sqrt q * |b_row k|) * (2 / Real.sqrt q) :=
            mul_le_mul_of_nonneg_right (ha_abs_b k) (by positivity)
        _ = 4 * α * |b_row k| := by
            have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
            field_simp [hsq_ne]; ring
    have hν_prod : ν k false * ν k true = q / 4 := by
      dsimp [ν, nuBit]
      have hρ2 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
      cases hx : x k <;> simp [bitSign] <;> nlinarith [hρ2]
    have hν_pow : ν k true ^ (r - 1) + ν k false ^ (r - 1) ≤
        ((1 - rho_lb) / 2) ^ (r - 1) + ((1 + rho_ub) / 2) ^ (r - 1) := by
      have hcases : (ν k true ≤ (1 + rho_ub) / 2 ∧ ν k false ≤ (1 - rho_lb) / 2) ∨
          (ν k false ≤ (1 + rho_ub) / 2 ∧ ν k true ≤ (1 - rho_lb) / 2) := by
        dsimp [ν, nuBit]
        cases hx : x k <;> simp [bitSign]
        · right; constructor <;> linarith
        · left; constructor <;> linarith
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [add_comm (ν k true ^ (r - 1))]
        exact add_le_add (pow_le_pow_left₀ (hν_nn k false) h2 _)
          (pow_le_pow_left₀ (hν_nn k true) h1 _)
      · exact add_le_add (pow_le_pow_left₀ (hν_nn k true) h2 _)
          (pow_le_pow_left₀ (hν_nn k false) h1 _)
    have hΔr : |Δ| ^ r ≤ (4 * α) ^ r * b_row k ^ 2 := by
      have hb_pow : |b_row k| ^ r ≤ b_row k ^ 2 := by
        have h1 : |b_row k| ^ r ≤ |b_row k| ^ 2 :=
          pow_le_pow_of_le_one (abs_nonneg _) (hbk_abs k) hr
        rwa [sq_abs] at h1
      calc |Δ| ^ r ≤ (4 * α * |b_row k|) ^ r := pow_le_pow_left₀ (abs_nonneg _) hΔ r
        _ = (4 * α) ^ r * |b_row k| ^ r := by rw [mul_pow]
        _ ≤ (4 * α) ^ r * b_row k ^ 2 := mul_le_mul_of_nonneg_left hb_pow (by positivity)
    have hr_split : (1 : ℕ) + (r - 1) = r := by omega
    have hpow_r : ν k false * |X k false| ^ r + ν k true * |X k true| ^ r =
        (ν k false * ν k true) * (ν k true ^ (r - 1) + ν k false ^ (r - 1)) * |Δ| ^ r := by
      rw [hXf, hXt, abs_neg, abs_mul, abs_mul, abs_of_nonneg (hν_nn k true),
        abs_of_nonneg (hν_nn k false), mul_pow, mul_pow]
      have hnt : ν k true ^ r = ν k true * ν k true ^ (r - 1) := by
        conv_lhs => rw [← hr_split, pow_add, pow_one]
      have hnf : ν k false ^ r = ν k false * ν k false ^ (r - 1) := by
        conv_lhs => rw [← hr_split, pow_add, pow_one]
      rw [hnt, hnf]; ring
    rw [hpow_r, hν_prod]
    calc (q / 4) * (ν k true ^ (r - 1) + ν k false ^ (r - 1)) * |Δ| ^ r
        ≤ (q / 4) * (((1 - rho_lb) / 2) ^ (r - 1) + ((1 + rho_ub) / 2) ^ (r - 1)) *
            ((4 * α) ^ r * b_row k ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hν_pow (by positivity)) hΔr
            (by positivity) (by positivity)
      _ = (q / 4) * (((1 - rho_lb) / 2) ^ (r - 1) + ((1 + rho_ub) / 2) ^ (r - 1)) *
            (4 * α) ^ r * b_row k ^ 2 := by ring
  calc ∑ k ∈ S, (ν k false * |X k false| ^ r + ν k true * |X k true| ^ r)
      ≤ ∑ k ∈ S, (q / 4) * (((1 - rho_lb) / 2) ^ (r - 1) + ((1 + rho_ub) / 2) ^ (r - 1)) *
          (4 * α) ^ r * b_row k ^ 2 := sum_le_sum hpt_k
    _ = (q / 4) * (((1 - rho_lb) / 2) ^ (r - 1) + ((1 + rho_ub) / 2) ^ (r - 1)) *
          (4 * α) ^ r * ∑ k ∈ S, b_row k ^ 2 := by rw [← mul_sum]
    _ ≤ (q / 4) * (((1 - rho_lb) / 2) ^ (r - 1) + ((1 + rho_ub) / 2) ^ (r - 1)) *
          (4 * α) ^ r * 1 :=
        mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans hb)
          (by positivity)
    _ = (q / 4) * (((1 - rho_lb) / 2) ^ (r - 1) + ((1 + rho_ub) / 2) ^ (r - 1)) *
          (4 * α) ^ r := by ring

lemma biased_Eij_L4_le {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : Cube n)
    {α rho_ub rho_lb M8 R_max_ub : ℝ}
    (hα : 0 < α) (hrho_lb : 0 ≤ rho_lb) (hrho_lb_le : rho_lb ≤ Real.sqrt (1 - q))
    (hrho_ub : Real.sqrt (1 - q) ≤ rho_ub) (hrho_ub_lt : rho_ub ≤ 1)
    (hM8_nn : 0 ≤ M8)
    (hRmax : Real.exp (2 * α ^ 2 * (1 + rho_ub) ^ 2) ≤ R_max_ub)
    (hEX8 : let V := fun r : ℕ =>
        (q / 4) * (((1 - rho_lb) / 2) ^ (r - 1) + ((1 + rho_ub) / 2) ^ (r - 1)) * (4 * α) ^ r
      105 * V 2 ^ 4 + 280 * V 3 ^ 2 * V 2 + 210 * V 4 * V 2 ^ 2 + 35 * V 4 ^ 2 +
        56 * V 5 * V 3 + 28 * V 6 * V 2 + V 8 ≤ M8 ^ 8)
    (b_row : Fin n → ℝ) (hb : ∑ k : Fin n, b_row k ^ 2 ≤ 1)
    (S : Finset (Fin n)) (s : Cube n) :
    let S_max := 4 * α ^ 2 * (1 + rho_ub) ^ 2
    let slope := (R_max_ub - 1) / S_max
    let ES4 := (4 * α ^ 2 * q) ^ 4 * ((1 - rho_lb) ^ 7 + (1 + rho_ub) ^ 7) / (2 * q ^ 3)
    let M := (8 / 3 : ℝ) * α ^ 3 * q * (2 - q)
    ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
      cRemPoly (thinBiased (α * Real.sqrt q) s b_row) (fun k => phiBit q (x k)) S z ^ 4 ≤
      slope ^ 4 * ES4 + (R_max_ub ^ 4 / 16) * (M + M8) ^ 8 := by
  intro S_max slope ES4 M
  set τ : ℝ := α * Real.sqrt q
  let a : Fin n → ℝ := fun k => thinBiased τ s b_row k
  let ν : Fin n → Bool → ℝ := fun k bk => nuBit q (x k) bk
  let φ : Fin n → Bool → ℝ := fun k bk => phiBit q (x k) bk
  have hν_nn : ∀ k bk, 0 ≤ ν k bk := fun k bk => nuBit_nonneg hq0.le hq1 (x k) bk
  have hν_sum : ∀ k, ν k false + ν k true = 1 := fun k => nuBit_sum (x k)
  have hker_nn : ∀ z : Cube n, 0 ≤ noiseKernel (Real.sqrt (1 - q)) x z := fun z =>
    prod_nonneg fun k _ => hν_nn k (z k)
  have hker_sum : ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z = 1 := sum_noiseKernel _ x
  have hρ_nn : 0 ≤ Real.sqrt (1 - q) := Real.sqrt_nonneg _
  have hρ_le1 : Real.sqrt (1 - q) ≤ 1 := hrho_ub.trans hrho_ub_lt
  have h1m_nn : 0 ≤ 1 - rho_lb := by linarith
  have h1p_nn : 0 ≤ 1 + rho_ub := by linarith
  have hRmax_ge1 : 1 ≤ R_max_ub :=
    (Real.one_le_exp (by positivity)).trans hRmax
  have ha_sq : ∑ k ∈ S, a k ^ 2 ≤ 4 * α ^ 2 * q := by
    calc ∑ k ∈ S, a k ^ 2
        ≤ ∑ k ∈ S, (2 * τ) ^ 2 * b_row k ^ 2 := by
          refine sum_le_sum fun k _ => ?_
          dsimp [a, thinBiased]; split_ifs
          · rw [zero_pow (by decide : 2 ≠ 0)]; positivity
          · rw [mul_pow]
      _ = 4 * α ^ 2 * (Real.sqrt q) ^ 2 * ∑ k ∈ S, b_row k ^ 2 := by
          rw [← mul_sum]; congr 1; dsimp [τ]; ring
      _ ≤ 4 * α ^ 2 * q * 1 := by
          rw [Real.sq_sqrt hq0.le]
          exact mul_le_mul_of_nonneg_left
            ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans hb)
            (by positivity)
      _ = 4 * α ^ 2 * q := by ring
  have hφ_sq : ∀ k bk, φ k bk ^ 2 ≤ (1 + rho_ub) ^ 2 / q := by
    intro k bk
    dsimp [φ, phiBit]
    rw [div_pow, Real.sq_sqrt hq0.le]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    rw [← sq_abs (bitSign bk - Real.sqrt (1 - q) * bitSign (x k))]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |bitSign bk - Real.sqrt (1 - q) * bitSign (x k)|
        ≤ |bitSign bk| + |Real.sqrt (1 - q) * bitSign (x k)| := abs_sub _ _
      _ = 1 + Real.sqrt (1 - q) := by
          rw [abs_bitSign, abs_mul, abs_bitSign, mul_one, abs_of_nonneg hρ_nn]
      _ ≤ 1 + rho_ub := by linarith
  have hR_max : ∀ z : Cube n,
      Real.exp ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) / 2) ≤ R_max_ub := by
    intro z
    have hS_sum : ∑ k ∈ S, (a k * φ k (z k)) ^ 2 ≤ S_max := by
      calc ∑ k ∈ S, (a k * φ k (z k)) ^ 2
          ≤ ∑ k ∈ S, a k ^ 2 * ((1 + rho_ub) ^ 2 / q) := by
            refine sum_le_sum fun k _ => ?_
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (hφ_sq k (z k)) (sq_nonneg _)
        _ = ((1 + rho_ub) ^ 2 / q) * ∑ k ∈ S, a k ^ 2 := by rw [← sum_mul, mul_comm]
        _ ≤ ((1 + rho_ub) ^ 2 / q) * (4 * α ^ 2 * q) := mul_le_mul_of_nonneg_left ha_sq (by positivity)
        _ = S_max := by dsimp [S_max]; field_simp [hq0.ne']
    calc Real.exp ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) / 2)
        ≤ Real.exp (S_max / 2) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (2 * α ^ 2 * (1 + rho_ub) ^ 2) := by congr 1; dsimp [S_max]; ring
      _ ≤ R_max_ub := hRmax
  have hpt : ∀ z : Cube n,
      cRemPoly a φ S z ^ 4 ≤
        (Real.exp ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) / 2) - 1) ^ 4 +
          (R_max_ub ^ 4 / 16) * (∑ k ∈ S, Real.arctan (a k * φ k (z k))) ^ 8 :=
    fun z => pointwise_cRemPoly_rpow4_le a φ S z (hR_max z)
  have hterm1 := biased_Eij_term1_le hq0 hq1 x hα hrho_lb hrho_lb_le hrho_ub hrho_ub_lt
    hRmax b_row hb S s
  let m : Fin n → ℝ := fun k =>
    ν k false * Real.arctan (a k * φ k false) + ν k true * Real.arctan (a k * φ k true)
  let M_val : ℝ := ∑ k ∈ S, m k
  let X : Fin n → Bool → ℝ := fun k bk => Real.arctan (a k * φ k bk) - m k
  have hX_mean : ∀ k, ν k false * X k false + ν k true * X k true = 0 := by
    intro k
    dsimp [X, m]
    have hs := hν_sum k
    linear_combination -m k * hs
  have hΘ_split : ∀ z : Cube n,
      ∑ k ∈ S, Real.arctan (a k * φ k (z k)) = M_val + ∑ k ∈ S, X k (z k) := by
    intro z; dsimp [M_val, X]; rw [sum_sub_distrib]; ring
  have hM_le : |M_val| ≤ M := biased_Eij_M_le hq0 hq1 x hα b_row hb S s
  have hVr_le : ∀ r : ℕ, 2 ≤ r →
      (∑ k ∈ S, (ν k false * |X k false| ^ r + ν k true * |X k true| ^ r)) ≤
        (q / 4) * (((1 - rho_lb) / 2) ^ (r - 1) + ((1 + rho_ub) / 2) ^ (r - 1)) * (4 * α) ^ r :=
    fun r hr => biased_Eij_Vr_le hq0 hq1 x hα hrho_lb hrho_lb_le hrho_ub hrho_ub_lt
      b_row hb S s r hr
  have hY8 : ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * (∑ k ∈ S, X k (z k)) ^ 8 ≤
      M8 ^ 8 := by
    have h8 := biased_eighth_moment_le S ν hν_nn hν_sum X hX_mean
    dsimp only at h8
    refine h8.trans (le_trans ?_ hEX8)
    dsimp only
    have hV_nn : ∀ r, 0 ≤ (q / 4) * (((1 - rho_lb) / 2) ^ (r - 1) +
        ((1 + rho_ub) / 2) ^ (r - 1)) * (4 * α) ^ r := fun r => by positivity
    have hVX_nn : ∀ r, 0 ≤ ∑ k ∈ S, (ν k false * |X k false| ^ r + ν k true * |X k true| ^ r) :=
      fun r => sum_nonneg fun k _ => add_nonneg (mul_nonneg (hν_nn k false) (by positivity))
        (mul_nonneg (hν_nn k true) (by positivity))
    have h2 := hVr_le 2 (by decide); have h3 := hVr_le 3 (by decide)
    have h4 := hVr_le 4 (by decide); have h5 := hVr_le 5 (by decide)
    have h6 := hVr_le 6 (by decide); have h8' := hVr_le 8 (by decide)
    have ht1 : 105 * (∑ k ∈ S, (ν k false * |X k false| ^ 2 + ν k true * |X k true| ^ 2)) ^ 4 ≤
        105 * ((q / 4) * (((1 - rho_lb) / 2) ^ (2 - 1) +
          ((1 + rho_ub) / 2) ^ (2 - 1)) * (4 * α) ^ 2) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hVX_nn 2) h2 4) (by norm_num)
    have ht2 : 280 * (∑ k ∈ S, (ν k false * |X k false| ^ 3 + ν k true * |X k true| ^ 3)) ^ 2 *
          (∑ k ∈ S, (ν k false * |X k false| ^ 2 + ν k true * |X k true| ^ 2)) ≤
        280 * ((q / 4) * (((1 - rho_lb) / 2) ^ (3 - 1) +
          ((1 + rho_ub) / 2) ^ (3 - 1)) * (4 * α) ^ 3) ^ 2 *
          ((q / 4) * (((1 - rho_lb) / 2) ^ (2 - 1) +
            ((1 + rho_ub) / 2) ^ (2 - 1)) * (4 * α) ^ 2) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (hVX_nn 3) h3 2) h2
        (hVX_nn 2) (by positivity)) (by norm_num)
    have ht3 : 210 * (∑ k ∈ S, (ν k false * |X k false| ^ 4 + ν k true * |X k true| ^ 4)) *
          (∑ k ∈ S, (ν k false * |X k false| ^ 2 + ν k true * |X k true| ^ 2)) ^ 2 ≤
        210 * ((q / 4) * (((1 - rho_lb) / 2) ^ (4 - 1) +
          ((1 + rho_ub) / 2) ^ (4 - 1)) * (4 * α) ^ 4) *
          ((q / 4) * (((1 - rho_lb) / 2) ^ (2 - 1) +
            ((1 + rho_ub) / 2) ^ (2 - 1)) * (4 * α) ^ 2) ^ 2 := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h4 (pow_le_pow_left₀ (hVX_nn 2) h2 2)
        (by positivity) (hV_nn 4)) (by norm_num)
    have ht4 : 35 * (∑ k ∈ S, (ν k false * |X k false| ^ 4 + ν k true * |X k true| ^ 4)) ^ 2 ≤
        35 * ((q / 4) * (((1 - rho_lb) / 2) ^ (4 - 1) +
          ((1 + rho_ub) / 2) ^ (4 - 1)) * (4 * α) ^ 4) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hVX_nn 4) h4 2) (by norm_num)
    have ht5 : 56 * (∑ k ∈ S, (ν k false * |X k false| ^ 5 + ν k true * |X k true| ^ 5)) *
          (∑ k ∈ S, (ν k false * |X k false| ^ 3 + ν k true * |X k true| ^ 3)) ≤
        56 * ((q / 4) * (((1 - rho_lb) / 2) ^ (5 - 1) +
          ((1 + rho_ub) / 2) ^ (5 - 1)) * (4 * α) ^ 5) *
          ((q / 4) * (((1 - rho_lb) / 2) ^ (3 - 1) +
            ((1 + rho_ub) / 2) ^ (3 - 1)) * (4 * α) ^ 3) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h5 h3 (hVX_nn 3) (hV_nn 5)) (by norm_num)
    have ht6 : 28 * (∑ k ∈ S, (ν k false * |X k false| ^ 6 + ν k true * |X k true| ^ 6)) *
          (∑ k ∈ S, (ν k false * |X k false| ^ 2 + ν k true * |X k true| ^ 2)) ≤
        28 * ((q / 4) * (((1 - rho_lb) / 2) ^ (6 - 1) +
          ((1 + rho_ub) / 2) ^ (6 - 1)) * (4 * α) ^ 6) *
          ((q / 4) * (((1 - rho_lb) / 2) ^ (2 - 1) +
            ((1 + rho_ub) / 2) ^ (2 - 1)) * (4 * α) ^ 2) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h6 h2 (hVX_nn 2) (hV_nn 6)) (by norm_num)
    linarith
  have hterm2 : ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
      ((R_max_ub ^ 4 / 16) * (∑ k ∈ S, Real.arctan (a k * φ k (z k))) ^ 8) ≤
      (R_max_ub ^ 4 / 16) * (M + M8) ^ 8 := by
    calc ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            ((R_max_ub ^ 4 / 16) * (∑ k ∈ S, Real.arctan (a k * φ k (z k))) ^ 8)
        = (R_max_ub ^ 4 / 16) * ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            (M_val + ∑ k ∈ S, X k (z k)) ^ 8 := by
          rw [mul_sum]
          refine sum_congr rfl fun z _ => ?_
          rw [hΘ_split z]; ring
      _ ≤ (R_max_ub ^ 4 / 16) * (|M_val| + M8) ^ 8 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact eighth_moment_shift_le (noiseKernel (Real.sqrt (1 - q)) x) hker_nn hker_sum
            M_val (fun z => ∑ k ∈ S, X k (z k)) hM8_nn hY8
      _ ≤ (R_max_ub ^ 4 / 16) * (M + M8) ^ 8 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by linarith [hM_le]) 8
  calc ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * cRemPoly a φ S z ^ 4
      ≤ ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          ((Real.exp ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) / 2) - 1) ^ 4 +
            (R_max_ub ^ 4 / 16) * (∑ k ∈ S, Real.arctan (a k * φ k (z k))) ^ 8) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hker_nn z)
    _ = (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          (Real.exp ((∑ k ∈ S, (a k * φ k (z k)) ^ 2) / 2) - 1) ^ 4) +
        (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          ((R_max_ub ^ 4 / 16) * (∑ k ∈ S, Real.arctan (a k * φ k (z k))) ^ 8)) := by
        simp_rw [mul_add, sum_add_distrib]
    _ ≤ slope ^ 4 * ES4 + (R_max_ub ^ 4 / 16) * (M + M8) ^ 8 := add_le_add hterm1 hterm2

/-! ## Part IV: Explicit Constants & Main Unconditional Theorems (`180`, `1627`, `8841`) -/

private lemma exp_bound_rat {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 0 < n) :
    Real.exp x ≤ (∑ k ∈ range n, x ^ k / (k.factorial : ℝ)) +
      x ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := by
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) hn
  have h1 := (abs_sub_le_iff.mp hb).1
  rw [abs_of_nonneg hx0] at h1
  push_cast at h1
  linarith

/-- **Unconditional All-Real Inhomogeneous degree-2 real Bohnenblust--Hille:**
    For ALL `n : ℕ` and ALL real `f : Cube n → ℝ`, `BH_m 2 f ≤ 180 * S12 f`. -/
theorem thm_real_BH2_unconditional {n : ℕ} (f : Cube n → ℝ) :
    BH_m 2 f ≤ 180 * S12 f := by
  let τ : ℝ := 111 / 1000
  have hτ : 0 < τ := by norm_num [τ]
  let E_ub : ℝ := 8105 / 100000
  have hE : 0 ≤ E_ub := by norm_num [E_ub]
  have h4E : 4 * E_ub < 1 := by norm_num [E_ub]
  let x0 : Cube n := fun _ => false
  have he_half : Real.exp ((τ ^ 2 / 1 * (1 + Real.sqrt (1 - 1)) ^ 2) / 2) ≤ 100618 / 100000 := by
    have harg : (τ ^ 2 / 1 * (1 + Real.sqrt (1 - 1)) ^ 2) / 2 = τ ^ 2 / 2 := by
      simp [Real.sqrt_zero]
    rw [harg]
    have hb := exp_bound_rat (x := τ ^ 2 / 2) (by positivity) (by norm_num [τ]) 4 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num [τ] at hb ⊢
    linarith
  have he_2 : Real.exp (2 * τ ^ 2) ≤ 102495 / 100000 := by
    have hb := exp_bound_rat (x := 2 * τ ^ 2) (by positivity) (by norm_num [τ]) 5 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num [τ] at hb ⊢
    linarith
  have he_8 : Real.exp (8 * τ ^ 2) ≤ 11036 / 10000 := by
    have hb := exp_bound_rat (x := 8 * τ ^ 2) (by positivity) (by norm_num [τ]) 5 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num [τ] at hb ⊢
    linarith
  have hE_bound : ∀ b : Mat n, (∀ i, b i i = 0) → (∀ i, ∑ j : Fin n, b i j ^ 2 ≤ 1) →
      ∀ i j s, ∑ z : Cube n, noiseKernel (Real.sqrt (1 - 1)) x0 z *
        cRemPoly (thinBiased τ s (b i)) (fun k => phiBit 1 (x0 k)) (beforeIdx i j) z ^ 4 ≤
        E_ub ^ 4 := by
    intro b _ hb_row i j s
    refine (uniform_Eij_L4_le x0 hτ.le (b i) (hb_row i) (beforeIdx i j) s).trans ?_
    have hexp1 : 1 ≤ Real.exp (2 * τ ^ 2) := Real.one_le_exp (by positivity)
    have hp1 : (Real.exp (2 * τ ^ 2) - 1) ^ 4 ≤ ((102495 / 100000 : ℝ) - 1) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hp2 : 1680 * Real.exp (8 * τ ^ 2) * τ ^ 8 ≤ 1680 * (11036 / 10000 : ℝ) * τ ^ 8 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_8 (by norm_num)) (by positivity)
    refine (add_le_add hp1 hp2).trans ?_
    norm_num [τ, E_ub]
  have hboot := biased_bootstrap_limit (q := 1) (by norm_num) le_rfl x0 hτ
    (div_nonneg (Real.exp_pos _).le hτ.le) hE h4E rfl hE_bound f
  rw [biasedSpectrum_one_eq_BH_m f x0, S12D_one_eq_S12 x0 f] at hboot
  refine hboot.trans (mul_le_mul_of_nonneg_right ?_ (S12_nonneg f))
  have hdiv : Real.exp ((τ ^ 2 / 1 * (1 + Real.sqrt (1 - 1)) ^ 2) / 2) / τ / (1 - 4 * E_ub) ≤
      (100618 / 100000) / τ / (1 - 4 * E_ub) :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right he_half hτ.le) (by linarith)
  have hsq : (Real.exp ((τ ^ 2 / 1 * (1 + Real.sqrt (1 - 1)) ^ 2) / 2) / τ / (1 - 4 * E_ub)) ^ 2 ≤
      ((100618 / 100000) / τ / (1 - 4 * E_ub)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiv 2
  refine hsq.trans ?_
  norm_num [τ, E_ub]

/-- **Biased `F_2(2/3)` Bound:** `F_m 2 (2/3) f ≤ (2782 / 10) * S12 f` (`278.2`). -/
theorem thm_F2_biased_two_thirds {n : ℕ} (f : Cube n → ℝ) :
    F_m 2 (2 / 3) f ≤ (2782 / 10 : ℝ) * S12 f := by
  let q : ℝ := 2 / 3
  let α : ℝ := 89 / 1000
  let τ : ℝ := α * Real.sqrt q
  let rho_ub : ℝ := 5774 / 10000
  let rho_lb : ℝ := 5773 / 10000
  let M8 : ℝ := 194821 / 500000
  let E_ub : ℝ := 39957 / 500000
  let R_max_ub : ℝ := 520103 / 500000
  let U_exp_ub : ℝ := 63119 / 62500
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q ≤ 1 := by norm_num [q]
  have hα : 0 < α := by norm_num [α]
  have hτ : 0 < τ := mul_pos hα (Real.sqrt_pos.mpr hq0)
  have hrho_lb_le : rho_lb ≤ Real.sqrt (1 - q) := by
    rw [Real.le_sqrt (by norm_num [rho_lb]) (by norm_num [q])]
    norm_num [rho_lb, q]
  have hrho_ub : Real.sqrt (1 - q) ≤ rho_ub := by
    rw [Real.sqrt_le_left (by norm_num [rho_ub])]
    norm_num [rho_ub, q]
  have hRmax : Real.exp (2 * α ^ 2 * (1 + rho_ub) ^ 2) ≤ R_max_ub := by
    have hb := exp_bound_rat (x := 2 * α ^ 2 * (1 + rho_ub) ^ 2) (by positivity)
      (by norm_num [α, rho_ub]) 5 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num [α, rho_ub, R_max_ub] at hb ⊢
    linarith
  have hUexp : Real.exp ((τ ^ 2 / q * (1 + Real.sqrt (1 - q)) ^ 2) / 2) ≤ U_exp_ub := by
    have harg : (τ ^ 2 / q * (1 + Real.sqrt (1 - q)) ^ 2) / 2 ≤
        (α ^ 2 * (1 + rho_ub) ^ 2) / 2 := by
      have hsq : τ ^ 2 / q = α ^ 2 := by
        dsimp [τ]; rw [mul_pow, Real.sq_sqrt hq0.le]; field_simp [hq0.ne']
      rw [hsq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg (1 - q)]) (by linarith) 2)
          (sq_nonneg α))
        (by norm_num)
    refine (Real.exp_le_exp.mpr harg).trans ?_
    have hb := exp_bound_rat (x := (α ^ 2 * (1 + rho_ub) ^ 2) / 2) (by positivity)
      (by norm_num [α, rho_ub]) 5 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num [α, rho_ub, U_exp_ub] at hb ⊢
    linarith
  have hEX8 : let V := fun r : ℕ =>
      (q / 4) * (((1 - rho_lb) / 2) ^ (r - 1) + ((1 + rho_ub) / 2) ^ (r - 1)) * (4 * α) ^ r
      105 * V 2 ^ 4 + 280 * V 3 ^ 2 * V 2 + 210 * V 4 * V 2 ^ 2 + 35 * V 4 ^ 2 +
        56 * V 5 * V 3 + 28 * V 6 * V 2 + V 8 ≤ M8 ^ 8 := by
    norm_num [q, α, rho_lb, rho_ub, M8]
  have hpt : ∀ x : Cube n, biasedSpectrum q x f ^ ((3 : ℝ) / 2) ≤
      ((U_exp_ub / (1 - 4 * E_ub)) ^ 2 / (α ^ 2 * q)) * S12D q x f := by
    intro x
    have hE_bound : ∀ b : Mat n, (∀ i, b i i = 0) → (∀ i, ∑ j : Fin n, b i j ^ 2 ≤ 1) →
        ∀ i j s, ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          cRemPoly (thinBiased τ s (b i)) (fun k => phiBit q (x k)) (beforeIdx i j) z ^ 4 ≤
          E_ub ^ 4 := by
      intro b _ hb_row i j s
      refine (biased_Eij_L4_le hq0 hq1 x hα (by norm_num [rho_lb]) hrho_lb_le hrho_ub
        (by norm_num [rho_ub]) (by norm_num [M8]) hRmax hEX8 (b i) (hb_row i)
        (beforeIdx i j) s).trans ?_
      norm_num [q, α, rho_lb, rho_ub, M8, R_max_ub, E_ub]
    have hboot := biased_bootstrap_limit hq0 hq1 x hτ
      (div_nonneg (Real.exp_pos _).le hτ.le) (by norm_num [E_ub]) (by norm_num [E_ub])
      rfl hE_bound f
    refine hboot.trans (mul_le_mul_of_nonneg_right ?_ (S12D_nonneg hq0.le hq1 x f))
    have hdiv : Real.exp ((τ ^ 2 / q * (1 + Real.sqrt (1 - q)) ^ 2) / 2) / τ / (1 - 4 * E_ub) ≤
        U_exp_ub / τ / (1 - 4 * E_ub) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hUexp hτ.le) (by norm_num [E_ub])
    have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
    refine hsq.trans (le_of_eq ?_)
    have hτ2 : τ ^ 2 = α ^ 2 * q := by
      dsimp [τ]; rw [mul_pow, Real.sq_sqrt hq0.le]
    rw [div_pow, div_pow, hτ2]; ring
  rw [F_m_2_eq_expect_biasedSpectrum hq0.le hq1 f]
  calc expect (fun x => biasedSpectrum q x f ^ ((3 : ℝ) / 2))
      ≤ expect (fun x => ((U_exp_ub / (1 - 4 * E_ub)) ^ 2 / (α ^ 2 * q)) * S12D q x f) :=
        expect_mono hpt
    _ = ((U_exp_ub / (1 - 4 * E_ub)) ^ 2 / (α ^ 2 * q)) * (q * S12 f) := by
        rw [expect_const_mul, expect_S12D]
    _ = ((U_exp_ub / (1 - 4 * E_ub)) ^ 2 / α ^ 2) * S12 f := by
        field_simp [hq0.ne']
    _ ≤ (2782 / 10 : ℝ) * S12 f := by
        refine mul_le_mul_of_nonneg_right ?_ (S12_nonneg f)
        norm_num [U_exp_ub, E_ub, α]

/-- **Biased `F_2(1/2)` Bound:** `F_m 2 (1/2) f ≤ 257 * S12 f`. -/
theorem thm_F2_biased_one_half {n : ℕ} (f : Cube n → ℝ) :
    F_m 2 (1 / 2) f ≤ (257 : ℝ) * S12 f := by
  let q : ℝ := 1 / 2
  let α : ℝ := 92 / 1000
  let τ : ℝ := α * Real.sqrt q
  let rho_ub : ℝ := 707107 / 1000000
  let rho_lb : ℝ := 707106 / 1000000
  let M8 : ℝ := 383511 / 1000000
  let E_ub : ℝ := 7839 / 100000
  let R_max_ub : ℝ := 1050569 / 1000000
  let U_exp_ub : ℝ := 101241 / 100000
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q ≤ 1 := by norm_num [q]
  have hα : 0 < α := by norm_num [α]
  have hτ : 0 < τ := mul_pos hα (Real.sqrt_pos.mpr hq0)
  have hrho_lb_le : rho_lb ≤ Real.sqrt (1 - q) := by
    rw [Real.le_sqrt (by norm_num [rho_lb]) (by norm_num [q])]
    norm_num [rho_lb, q]
  have hrho_ub : Real.sqrt (1 - q) ≤ rho_ub := by
    rw [Real.sqrt_le_left (by norm_num [rho_ub])]
    norm_num [rho_ub, q]
  have hRmax : Real.exp (2 * α ^ 2 * (1 + rho_ub) ^ 2) ≤ R_max_ub := by
    have hb := exp_bound_rat (x := 2 * α ^ 2 * (1 + rho_ub) ^ 2) (by positivity)
      (by norm_num [α, rho_ub]) 5 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num [α, rho_ub, R_max_ub] at hb ⊢
    linarith
  have hUexp : Real.exp ((τ ^ 2 / q * (1 + Real.sqrt (1 - q)) ^ 2) / 2) ≤ U_exp_ub := by
    have harg : (τ ^ 2 / q * (1 + Real.sqrt (1 - q)) ^ 2) / 2 ≤
        (α ^ 2 * (1 + rho_ub) ^ 2) / 2 := by
      have hsq : τ ^ 2 / q = α ^ 2 := by
        dsimp [τ]; rw [mul_pow, Real.sq_sqrt hq0.le]; field_simp [hq0.ne']
      rw [hsq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg (1 - q)]) (by linarith) 2)
          (sq_nonneg α))
        (by norm_num)
    refine (Real.exp_le_exp.mpr harg).trans ?_
    have hb := exp_bound_rat (x := (α ^ 2 * (1 + rho_ub) ^ 2) / 2) (by positivity)
      (by norm_num [α, rho_ub]) 5 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num [α, rho_ub, U_exp_ub] at hb ⊢
    linarith
  have hEX8 : let V := fun r : ℕ =>
      (q / 4) * (((1 - rho_lb) / 2) ^ (r - 1) + ((1 + rho_ub) / 2) ^ (r - 1)) * (4 * α) ^ r
      105 * V 2 ^ 4 + 280 * V 3 ^ 2 * V 2 + 210 * V 4 * V 2 ^ 2 + 35 * V 4 ^ 2 +
        56 * V 5 * V 3 + 28 * V 6 * V 2 + V 8 ≤ M8 ^ 8 := by
    norm_num [q, α, rho_lb, rho_ub, M8]
  have hpt : ∀ x : Cube n, biasedSpectrum q x f ^ ((3 : ℝ) / 2) ≤
      ((U_exp_ub / (1 - 4 * E_ub)) ^ 2 / (α ^ 2 * q)) * S12D q x f := by
    intro x
    have hE_bound : ∀ b : Mat n, (∀ i, b i i = 0) → (∀ i, ∑ j : Fin n, b i j ^ 2 ≤ 1) →
        ∀ i j s, ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          cRemPoly (thinBiased τ s (b i)) (fun k => phiBit q (x k)) (beforeIdx i j) z ^ 4 ≤
          E_ub ^ 4 := by
      intro b _ hb_row i j s
      refine (biased_Eij_L4_le hq0 hq1 x hα (by norm_num [rho_lb]) hrho_lb_le hrho_ub
        (by norm_num [rho_ub]) (by norm_num [M8]) hRmax hEX8 (b i) (hb_row i)
        (beforeIdx i j) s).trans ?_
      norm_num [q, α, rho_lb, rho_ub, M8, R_max_ub, E_ub]
    have hboot := biased_bootstrap_limit hq0 hq1 x hτ
      (div_nonneg (Real.exp_pos _).le hτ.le) (by norm_num [E_ub]) (by norm_num [E_ub])
      rfl hE_bound f
    refine hboot.trans (mul_le_mul_of_nonneg_right ?_ (S12D_nonneg hq0.le hq1 x f))
    have hdiv : Real.exp ((τ ^ 2 / q * (1 + Real.sqrt (1 - q)) ^ 2) / 2) / τ / (1 - 4 * E_ub) ≤
        U_exp_ub / τ / (1 - 4 * E_ub) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hUexp hτ.le) (by norm_num [E_ub])
    have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
    refine hsq.trans (le_of_eq ?_)
    have hτ2 : τ ^ 2 = α ^ 2 * q := by
      dsimp [τ]; rw [mul_pow, Real.sq_sqrt hq0.le]
    rw [div_pow, div_pow, hτ2]; ring
  rw [F_m_2_eq_expect_biasedSpectrum hq0.le hq1 f]
  calc expect (fun x => biasedSpectrum q x f ^ ((3 : ℝ) / 2))
      ≤ expect (fun x => ((U_exp_ub / (1 - 4 * E_ub)) ^ 2 / (α ^ 2 * q)) * S12D q x f) :=
        expect_mono hpt
    _ = ((U_exp_ub / (1 - 4 * E_ub)) ^ 2 / (α ^ 2 * q)) * (q * S12 f) := by
        rw [expect_const_mul, expect_S12D]
    _ = ((U_exp_ub / (1 - 4 * E_ub)) ^ 2 / α ^ 2) * S12 f := by
        field_simp [hq0.ne']
    _ ≤ (257 : ℝ) * S12 f := by
        refine mul_le_mul_of_nonneg_right ?_ (S12_nonneg f)
        norm_num [U_exp_ub, E_ub, α]

/-- **Unconditional All-Real Inhomogeneous degree-3 real Bohnenblust--Hille:**
    For ALL `n : ℕ` and ALL real `f : Cube n → ℝ`, `BH_m 3 f ≤ 1627 * S12 f`. -/
theorem thm_real_BH3_unconditional {n : ℕ} (f : Cube n → ℝ) :
    BH_m 3 f ≤ 1627 * S12 f := by
  have hrec := thm_C_REC_endpoint_one (m := 3) (by norm_num) (q₂ := 2 / 3)
    (by norm_num) (by norm_num) f
  have hf2 := thm_F2_biased_two_thirds f
  have hsqrt3 : (3 : ℝ) ^ (1 / (((3 - 1 : ℕ) : ℝ))) ≤ 17321 / 10000 := by
    rw [show (1 : ℝ) / (((3 - 1 : ℕ) : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_le_left (by norm_num)]
    norm_num
  have hpref : ((3 : ℝ) ^ (1 / (((3 - 1 : ℕ) : ℝ))) / (((3 - 1 : ℕ) : ℝ))) *
      (1 / ((2 / 3 : ℝ) ^ (3 - 1) * (1 - 2 / 3))) ≤
      ((17321 / 10000 : ℝ) / 2) * (1 / ((2 / 3 : ℝ) ^ 2 * (1 - 2 / 3))) := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsqrt3 (by norm_num)) (by norm_num)
  have hF2_nn : 0 ≤ F_m 2 (2 / 3) f := by
    rw [F_m_2_eq_expect_biasedSpectrum (by norm_num) (by norm_num) f]
    exact expect_nonneg fun x => Real.rpow_nonneg (biasedSpectrum_nonneg _ _ _) _
  have h1 : BH_m 3 f ≤
      (((17321 / 10000 : ℝ) / 2) * (1 / ((2 / 3 : ℝ) ^ 2 * (1 - 2 / 3)))) *
        ((2782 / 10 : ℝ) * S12 f) :=
    hrec.trans (mul_le_mul hpref hf2 hF2_nn (by positivity))
  rw [← mul_assoc] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (S12_nonneg f))
  norm_num

/-- **Unconditional All-Real Inhomogeneous degree-4 real Bohnenblust--Hille:**
    For ALL `n : ℕ` and ALL real `f : Cube n → ℝ`, `BH_m 4 f ≤ 8841 * S12 f`. -/
theorem thm_real_BH4_unconditional {n : ℕ} (f : Cube n → ℝ) :
    BH_m 4 f ≤ 8841 * S12 f := by
  have hrec4 := thm_C_REC_endpoint_one (m := 4) (by norm_num) (q₂ := 3 / 4)
    (by norm_num) (by norm_num) f
  have hrec3 := thm_C_REC_all_real (m := 3) (by norm_num) (q := 3 / 4) (q₁ := 1 / 2) (q₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f
  have hf2 := thm_F2_biased_one_half f
  have hcbrt3 : (3 : ℝ) ^ (1 / (((4 - 1 : ℕ) : ℝ))) ≤ 144225 / 100000 := by
    have h1 : (3 : ℝ) ≤ (144225 / 100000 : ℝ) ^ 3 := by norm_num
    have hpow := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hpow
    simpa [show (1 : ℝ) / (((4 - 1 : ℕ) : ℝ)) = 1 / 3 by norm_num] using hpow
  have hkap : (max (3 : ℝ) ((4 - 3 * (1 / 2)) / (1 / 2))) ^ (1 / (((3 - 1 : ℕ) : ℝ))) ≤
      223607 / 100000 := by
    have hmax : max (3 : ℝ) ((4 - 3 * (1 / 2)) / (1 / 2)) = 5 := by norm_num
    rw [hmax, show (1 : ℝ) / (((3 - 1 : ℕ) : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_le_left (by norm_num)]
    norm_num
  have hF2_nn : 0 ≤ F_m 2 (1 / 2) f := by
    rw [F_m_2_eq_expect_biasedSpectrum (by norm_num) (by norm_num) f]
    exact expect_nonneg fun x => Real.rpow_nonneg (biasedSpectrum_nonneg _ _ _) _
  have hpref3 :
      ((max (3 : ℝ) ((4 - 3 * (1 / 2)) / (1 / 2))) ^ (1 / (((3 - 1 : ℕ) : ℝ))) /
        (((3 - 1 : ℕ) : ℝ))) * ((3 / 4 : ℝ) ^ 3 / ((1 / 2) * (1 / 2) ^ (3 - 1) * (1 - 1 / 2))) ≤
      ((223607 / 100000 : ℝ) / 2) *
        ((3 / 4 : ℝ) ^ 3 / ((1 / 2) * (1 / 2) ^ 2 * (1 - 1 / 2))) := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hkap (by norm_num)) (by positivity)
  have hF3_le : F_m 3 (3 / 4) f ≤
      (((223607 / 100000 : ℝ) / 2) *
        ((3 / 4 : ℝ) ^ 3 / ((1 / 2) * (1 / 2) ^ 2 * (1 - 1 / 2)))) *
        ((257 : ℝ) * S12 f) :=
    hrec3.trans (mul_le_mul hpref3 hf2 hF2_nn (by positivity))
  have hF3_nn : 0 ≤ F_m 3 (3 / 4) f := by
    rw [F_m_eq_q_mul_F_m_div_q (by norm_num) (3 / 4) f]
    exact mul_nonneg (by norm_num) (F_m_div_q_nonneg 3 (by norm_num) f)
  have hpref4 : ((3 : ℝ) ^ (1 / (((4 - 1 : ℕ) : ℝ))) / (((4 - 1 : ℕ) : ℝ))) *
      (1 / ((3 / 4 : ℝ) ^ (4 - 1) * (1 - 3 / 4))) ≤
      ((144225 / 100000 : ℝ) / 3) * (1 / ((3 / 4 : ℝ) ^ 3 * (1 - 3 / 4))) := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcbrt3 (by norm_num)) (by positivity)
  have h1 : BH_m 4 f ≤
      (((144225 / 100000 : ℝ) / 3) * (1 / ((3 / 4 : ℝ) ^ 3 * (1 - 3 / 4)))) *
        ((((223607 / 100000 : ℝ) / 2) *
          ((3 / 4 : ℝ) ^ 3 / ((1 / 2) * (1 / 2) ^ 2 * (1 - 1 / 2)))) *
          ((257 : ℝ) * S12 f)) :=
    hrec4.trans (mul_le_mul hpref4 hF3_le hF3_nn (by positivity))
  rw [← mul_assoc, ← mul_assoc] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (S12_nonneg f))
  norm_num

end
end Standalone.RealBH234Unconditional

#print axioms Standalone.RealBH234Unconditional.thm_real_BH2_unconditional
#print axioms Standalone.RealBH234Unconditional.thm_F2_biased_two_thirds
#print axioms Standalone.RealBH234Unconditional.thm_F2_biased_one_half
#print axioms Standalone.RealBH234Unconditional.thm_real_BH3_unconditional
#print axioms Standalone.RealBH234Unconditional.thm_real_BH4_unconditional
