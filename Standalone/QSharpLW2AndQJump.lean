import Standalone.RealBH234Unconditional

/-!
# Sharp All-Real Biased `F_2(q) ≤ C √q S_{1,2}`, `LW_2 ≤ 2C S_{1,2}`,
  Quasi-Polynomial degree-m real Bohnenblust--Hille, and All-Noise `ρ ∈ (0, 1)` `BH(T_ρ f) ≤ C_ρ S_{1,2}(f)`

100% self-contained, zero-external-hypothesis, standard-axiom Lean 4.33.1 formalization of
the sharp biased degree-2 Loomis--Whitney and quasi-polynomial multi-step jump bounds:

1. **Part I (the sharp biased degree-2 Loomis--Whitney bound):**
   - `orient_mat_sharp`: fractional symmetric-matrix balancing `b_{ij} + b_{ji} = 2 a_{ij}` with
     `biasedEdges b ≤ 8` and `∀ i, ∑ j, b i j ^ 2 ≤ 1` via compact simplex maximization.
   - `thm_biased_BH2_sharp_uniform`: Unimodal 1-bit Phase-Riesz complex martingale `L^4` bootstrap
     yielding `biasedSpectrum q x f ^ (3/2) ≤ 4275 * Real.sqrt q * S12D q x f` (hence `≤ 7246 * ...`)
     for ALL `q ∈ (0, 1]` with ZERO `q → 0^+` blowup.
   - `thm_F2_sharp_uniform` & `thm_LW2_sharp_all_real`: `F_m 2 q f ≤ 4275 * √q * S12 f` (`≤ 7246 * √q * S12 f`)
     and `LW_r 2 f ≤ 8550 * S12 f` (`≤ 14491 * S12 f`).

2. **Part II (the quasi-polynomial multi-step jump bound):**
   - `pbiased_bonami_24_onebit` & `pbiased_bonami_24`: 3-line `p`-biased `(2, 4)` Bonami lemma at
     `η_4(q₁) = q₁^{1/4} / √3` and tensorized `Q_n` hypercontractivity.
   - `thm_Q_JUMP_step`, `thm_Q_JUMP_m3`, `thm_Q_JUMP_m4`, `thm_real_BH_m_quasipoly`,
     and `thm_all_noise_BH_finite_S12`.
-/

open scoped BigOperators
open Finset Filter Topology

namespace Standalone.QSharpLW2AndQJump

open Standalone.GrossLSICut
open Standalone.HomogeneousDerivativeBounds
open Standalone.NoiseSmoothedConj43AndNonBooleanR11
open Standalone.BohnenblustHilleAndExactReduction
open Standalone.RealBH234Unconditional

noncomputable section

/-! ## Part I: Sharp Uniform `q^{-1/2}` Biased `BH_2` & `LW_2` via 1-Bit Unimodular Phase-Riesz -/

private def rootSign' (t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ ((1 : ℝ) / 3) else -((-t) ^ ((1 : ℝ) / 3))

private lemma rootSign'_mul (t : ℝ) : rootSign' t * t = |t| ^ ((4 : ℝ) / 3) := by
  unfold rootSign'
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

private lemma rootSign'_four (t : ℝ) : rootSign' t ^ 4 = |t| ^ ((4 : ℝ) / 3) := by
  have hh : |rootSign' t| = |t| ^ ((1 : ℝ) / 3) := by
    unfold rootSign'
    split_ifs with ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (Real.rpow_nonneg ht _)]
    · rw [abs_of_neg (by linarith : t < 0), abs_neg,
        abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ -t by linarith) _)]
  rw [← Even.pow_abs (show Even 4 by decide), hh,
    ← Real.rpow_natCast _ 4, ← Real.rpow_mul (abs_nonneg _)]
  congr 1; norm_num

private lemma rootSign'_sign_mul (t : ℝ) : 0 ≤ rootSign' t * t := by
  rw [rootSign'_mul]; exact Real.rpow_nonneg (abs_nonneg _) _

private lemma unit_interval_fourth_sum_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 4 + (1 - t) ^ 4 ≤ 1 := by
  have h1 : t ^ 4 ≤ t := by
    calc t ^ 4 = t * t ^ 3 := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht0 ht1) ht0
      _ = t := by ring
  have h2 : (1 - t) ^ 4 ≤ 1 - t := by
    have hs0 : 0 ≤ 1 - t := by linarith
    have hs1 : 1 - t ≤ 1 := by linarith
    calc (1 - t) ^ 4 = (1 - t) * (1 - t) ^ 3 := by ring
      _ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hs0 hs1) hs0
      _ = 1 - t := by ring
  linarith

private lemma two_mul_div_add_le_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    2 * (x * y) / (x + y) ≤ Real.sqrt (x * y) := by
  have hsq : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
  have h2 : 2 * Real.sqrt (x * y) ≤ x + y := by
    rw [Real.sqrt_mul hx]
    have hrx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    have hry : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
    nlinarith [hsq, hrx, hry]
  have hmul : 2 * (x * y) ≤ Real.sqrt (x * y) * (x + y) := by
    calc 2 * (x * y) = 2 * (Real.sqrt (x * y) * Real.sqrt (x * y)) := by
          rw [Real.mul_self_sqrt (mul_nonneg hx hy)]
      _ = Real.sqrt (x * y) * (2 * Real.sqrt (x * y)) := by ring
      _ ≤ Real.sqrt (x * y) * (x + y) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  exact (div_le_iff₀ hxy).mpr hmul

private lemma rational_pert_diff (x y t α β : ℝ) (hxy : x + y ≠ 0) (hxyt : x + y + (α + β) * t ≠ 0)
    (ht : t ≠ 0) :
    ((x + α * t) * (y + β * t) / (x + y + (α + β) * t) - x * y / (x + y)) / t =
      (α * y ^ 2 + β * x ^ 2 + α * β * t * (x + y)) /
        ((x + y) * (x + y + (α + β) * t)) := by
  rw [div_sub_div _ _ hxyt hxy, div_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hxyt hxy) ht) (mul_ne_zero hxy hxyt)]
  ring

private lemma balance_simplex_delta {n : ℕ} (hn : 0 < n) (a : Mat n)
    (ha_diag : ∀ i, a i i = 0) (ha_symm : ∀ i j, a i j = a j i) (ha_ed : biasedEdges a ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hnδ : (n : ℝ) * δ < 1) :
    ∃ w : Fin n → ℝ, (∀ i, δ ≤ w i) ∧ (∑ i : Fin n, w i = 1) ∧
      ∀ i : Fin n,
        ∑ j : Fin n, (if i = j then 0 else 2 * a i j * (w j / (w i + w j))) ^ 2 ≤
          1 / (1 - (n : ℝ) * δ) := by
  let S : Set (Fin n → ℝ) := {w | (∀ i, δ ≤ w i) ∧ ∑ i : Fin n, w i = 1}
  have hS_closed : IsClosed S := by
    refine IsClosed.inter ?_ ?_
    · change IsClosed {w : Fin n → ℝ | ∀ i, δ ≤ w i}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ => Set.Icc δ 1) := by
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    have hsum : w i + ∑ j ∈ univ.erase i, w j = 1 := by
      rw [add_sum_erase _ _ (mem_univ i), hw.2]
    have hrest : 0 ≤ ∑ j ∈ univ.erase i, w j :=
      sum_nonneg fun j _ => hδ0.le.trans (hw.1 j)
    linarith
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  let w0 : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw0_mem : w0 ∈ S := by
    refine ⟨fun _ => ?_, ?_⟩
    · rw [le_div_iff₀ hn_pos]; linarith
    · simp [w0, hn_pos.ne']
  have hS_ne : S.Nonempty := ⟨w0, hw0_mem⟩
  let g : (Fin n → ℝ) → ℝ := fun w =>
    2 * ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 * (w i * w j / (w i + w j))
  have hg_cont : ContinuousOn g S := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ?_)
    refine ContinuousOn.div
      ((continuous_apply i).continuousOn.mul (continuous_apply j).continuousOn)
      ((continuous_apply i).continuousOn.add (continuous_apply j).continuousOn) ?_
    intro w hw
    exact ne_of_gt (add_pos (lt_of_lt_of_le hδ0 (hw.1 i)) (lt_of_lt_of_le hδ0 (hw.1 j)))
  rcases hS_compact.exists_isMaxOn hS_ne hg_cont with ⟨w, hwS, hwMax⟩
  have hw_pos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le hδ0 (hwS.1 i)
  have hg_le1 : g w ≤ 1 := by
    have hpt : ∀ i j : Fin n, a i j ^ 2 * (2 * (w i * w j) / (w i + w j)) ≤
        a i j ^ 2 * Real.sqrt (w i * w j) := fun i j =>
      mul_le_mul_of_nonneg_left
        (two_mul_div_add_le_sqrt (hw_pos i).le (hw_pos j).le (add_pos (hw_pos i) (hw_pos j)))
        (sq_nonneg _)
    have hg_rw : g w = ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 * (2 * (w i * w j) / (w i + w j)) := by
      dsimp [g]; rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    rw [hg_rw]
    calc ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 * (2 * (w i * w j) / (w i + w j))
        ≤ ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 * Real.sqrt (w i * w j) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hpt i j
      _ = ∑ p : Fin n × Fin n, a p.1 p.2 ^ 2 * Real.sqrt (w p.1 * w p.2) :=
          (Fintype.sum_prod_type (fun p : Fin n × Fin n => a p.1 p.2 ^ 2 * Real.sqrt (w p.1 * w p.2))).symm
      _ ≤ Real.sqrt (∑ p : Fin n × Fin n, (a p.1 p.2 ^ 2) ^ 2) *
            Real.sqrt (∑ p : Fin n × Fin n, Real.sqrt (w p.1 * w p.2) ^ 2) := by
          have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n × Fin n))
            (fun p => a p.1 p.2 ^ 2) (fun p => Real.sqrt (w p.1 * w p.2))
          have hsq := Real.sqrt_le_sqrt hcs
          have hnn : 0 ≤ ∑ p : Fin n × Fin n, a p.1 p.2 ^ 2 * Real.sqrt (w p.1 * w p.2) :=
            sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
          rw [Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hnn] at hsq
          exact hsq
      _ ≤ Real.sqrt 1 * Real.sqrt 1 := by
          have hA : ∑ p : Fin n × Fin n, (a p.1 p.2 ^ 2) ^ 2 ≤ 1 := by
            rw [Fintype.sum_prod_type]
            have h4 : ∀ i j : Fin n, (a i j ^ 2) ^ 2 = a i j ^ 4 := fun i j => by ring
            simp_rw [h4]
            exact ha_ed
          have hW : ∑ p : Fin n × Fin n, Real.sqrt (w p.1 * w p.2) ^ 2 = 1 := by
            rw [Fintype.sum_prod_type]
            have hsq : ∀ i j : Fin n, Real.sqrt (w i * w j) ^ 2 = w i * w j := fun i j =>
              Real.sq_sqrt (mul_nonneg (hw_pos i).le (hw_pos j).le)
            simp_rw [hsq, ← mul_sum, ← sum_mul, hwS.2, mul_one]
          rw [hW]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hA) (Real.sqrt_nonneg _)
      _ = 1 := by simp
  let b : Mat n := fun i j => if i = j then 0 else 2 * a i j * (w j / (w i + w j))
  let row2 : Fin n → ℝ := fun i => ∑ j : Fin n, b i j ^ 2
  have heuler : ∑ i : Fin n, w i * row2 i = g w := by
    have hterm : ∀ i j : Fin n, w i * b i j ^ 2 =
        if i = j then 0 else 4 * a i j ^ 2 * (w i * w j ^ 2 / (w i + w j) ^ 2) := by
      intro i j
      dsimp [b]
      split_ifs
      · simp
      · have hne : (w i + w j) ^ 2 ≠ 0 := pow_ne_zero 2 (add_pos (hw_pos i) (hw_pos j)).ne'
        field_simp [hne]; ring
    have hsum1 : ∑ i : Fin n, w i * row2 i =
        ∑ i : Fin n, ∑ j : Fin n, 4 * a i j ^ 2 * (w i * w j ^ 2 / (w i + w j) ^ 2) := by
      simp_rw [row2, mul_sum, hterm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · subst hij; simp [ha_diag i]
      · rfl
    have hsym : ∑ i : Fin n, ∑ j : Fin n, 4 * a i j ^ 2 * (w i * w j ^ 2 / (w i + w j) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, 4 * a i j ^ 2 * (w j * w i ^ 2 / (w i + w j) ^ 2) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [ha_symm j i, add_comm (w j) (w i)]
    have havg : 2 * ∑ i : Fin n, w i * row2 i = 2 * g w := by
      calc 2 * ∑ i : Fin n, w i * row2 i
          = (∑ i : Fin n, ∑ j : Fin n, 4 * a i j ^ 2 * (w i * w j ^ 2 / (w i + w j) ^ 2)) +
            (∑ i : Fin n, ∑ j : Fin n, 4 * a i j ^ 2 * (w j * w i ^ 2 / (w i + w j) ^ 2)) := by
              rw [hsum1, ← hsym]; ring
        _ = ∑ i : Fin n, ∑ j : Fin n,
              4 * a i j ^ 2 * ((w i * w j ^ 2 + w j * w i ^ 2) / (w i + w j) ^ 2) := by
              rw [← sum_add_distrib]
              refine sum_congr rfl fun i _ => ?_
              rw [← sum_add_distrib]
              refine sum_congr rfl fun j _ => by ring
        _ = 2 * g w := by
              dsimp [g]
              rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num, mul_sum]
              refine sum_congr rfl fun i _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun j _ => ?_
              have hne : w i + w j ≠ 0 := ne_of_gt (add_pos (hw_pos i) (hw_pos j))
              field_simp [hne]; ring
    linarith
  have hcomp : ∀ i k : Fin n, δ < w k → row2 i ≤ row2 k := by
    intro i k hwk
    by_cases hik : i = k
    · subst hik; rfl
    · let d : Fin n → ℝ := fun u => (if u = i then 1 else 0) - (if u = k then 1 else 0)
      have hd_sum : ∑ u : Fin n, d u = 0 := by
        simp [d, sum_sub_distrib]
      let wt : ℝ → Fin n → ℝ := fun t u => w u + t * d u
      have hwt_mem : ∀ t : ℝ, 0 ≤ t → t ≤ w k - δ → wt t ∈ S := by
        intro t ht0 ht1
        refine ⟨fun u => ?_, ?_⟩
        · by_cases hui : u = i <;> by_cases huk : u = k
          · exact False.elim (hik (hui.symm.trans huk))
          · subst hui; simp [wt, d, hik]; linarith [hwS.1 u]
          · subst huk; simp [wt, d, Ne.symm hik]; linarith [hwS.1 u]
          · simp [wt, d, hui, huk]; linarith [hwS.1 u]
        · simp [wt, sum_add_distrib, ← mul_sum, hd_sum, hwS.2]
      let ts : ℕ → ℝ := fun m => (w k - δ) / ((m : ℝ) + 2)
      have hts_pos : ∀ m : ℕ, 0 < ts m := fun m => div_pos (by linarith) (by positivity)
      have hts_le : ∀ m : ℕ, ts m ≤ w k - δ := fun m =>
        div_le_self (by linarith) (by linarith : (1 : ℝ) ≤ (m : ℝ) + 2)
      have hts_lim : Tendsto ts atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let termDeriv : Fin n → Fin n → ℝ := fun u v =>
        2 * a u v ^ 2 *
          ((d u * w v ^ 2 + d v * w u ^ 2) / (w u + w v) ^ 2)
      have hlim_term : ∀ u v : Fin n,
          Tendsto (fun m : ℕ =>
            (2 * a u v ^ 2 * ((wt (ts m) u * wt (ts m) v) / (wt (ts m) u + wt (ts m) v)) -
              2 * a u v ^ 2 * (w u * w v / (w u + w v))) / ts m)
            atTop (𝓝 (termDeriv u v)) := by
        intro u v
        have heq : ∀ m : ℕ,
            (2 * a u v ^ 2 * ((wt (ts m) u * wt (ts m) v) / (wt (ts m) u + wt (ts m) v)) -
              2 * a u v ^ 2 * (w u * w v / (w u + w v))) / ts m =
            2 * a u v ^ 2 *
              ((d u * w v ^ 2 + d v * w u ^ 2 + d u * d v * ts m * (w u + w v)) /
                ((w u + w v) * (w u + w v + (d u + d v) * ts m))) := by
          intro m
          have hmS := hwt_mem (ts m) (hts_pos m).le (hts_le m)
          have h1 : w u + w v ≠ 0 := ne_of_gt (add_pos (hw_pos u) (hw_pos v))
          have h2 : w u + w v + (d u + d v) * ts m ≠ 0 := by
            have hadd : w u + w v + (d u + d v) * ts m = wt (ts m) u + wt (ts m) v := by
              dsimp [wt]; ring
            rw [hadd]
            exact ne_of_gt (add_pos (lt_of_lt_of_le hδ0 (hmS.1 u)) (lt_of_lt_of_le hδ0 (hmS.1 v)))
          have hr := rational_pert_diff (w u) (w v) (ts m) (d u) (d v) h1 h2 (hts_pos m).ne'
          have hwu : wt (ts m) u = w u + d u * ts m := by dsimp [wt]; ring
          have hwv : wt (ts m) v = w v + d v * ts m := by dsimp [wt]; ring
          rw [hwu, hwv]
          calc (2 * a u v ^ 2 * ((w u + d u * ts m) * (w v + d v * ts m) /
                  ((w u + d u * ts m) + (w v + d v * ts m))) -
                  2 * a u v ^ 2 * (w u * w v / (w u + w v))) / ts m
              = 2 * a u v ^ 2 * (((w u + d u * ts m) * (w v + d v * ts m) /
                  (w u + w v + (d u + d v) * ts m) - w u * w v / (w u + w v)) / ts m) := by
                ring_nf
            _ = _ := by rw [hr]
        simp_rw [heq]
        have hnum : Tendsto (fun m : ℕ =>
            d u * w v ^ 2 + d v * w u ^ 2 + d u * d v * ts m * (w u + w v))
            atTop (𝓝 (d u * w v ^ 2 + d v * w u ^ 2)) := by
          simpa using tendsto_const_nhds.add
            (((tendsto_const_nhds.mul hts_lim).mul_const (w u + w v)))
        have hden : Tendsto (fun m : ℕ =>
            (w u + w v) * (w u + w v + (d u + d v) * ts m))
            atTop (𝓝 ((w u + w v) ^ 2)) := by
          have hlin : Tendsto (fun m : ℕ => w u + w v + (d u + d v) * ts m)
              atTop (𝓝 (w u + w v)) := by
            simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hts_lim)
          simpa [sq] using tendsto_const_nhds.mul hlin
        have hden_ne : (w u + w v) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (add_pos (hw_pos u) (hw_pos v)))
        exact tendsto_const_nhds.mul (hnum.div hden hden_ne)
      have hlim_tot : Tendsto (fun m : ℕ => (g (wt (ts m)) - g w) / ts m)
          atTop (𝓝 (∑ u : Fin n, ∑ v : Fin n, termDeriv u v)) := by
        have hrew : ∀ m : ℕ, (g (wt (ts m)) - g w) / ts m =
            ∑ u : Fin n, ∑ v : Fin n,
              (2 * a u v ^ 2 * (wt (ts m) u * wt (ts m) v / (wt (ts m) u + wt (ts m) v)) -
                2 * a u v ^ 2 * (w u * w v / (w u + w v))) / ts m := by
          intro m
          dsimp [g]
          rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_div]
          refine sum_congr rfl fun u _ => ?_
          rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_div]
          refine sum_congr rfl fun v _ => by ring
        simp_rw [hrew]
        exact tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => hlim_term u v
      have hderiv_nonpos : ∑ u : Fin n, ∑ v : Fin n, termDeriv u v ≤ 0 := by
        refine le_of_tendsto hlim_tot (Eventually.of_forall fun m => ?_)
        have hmS := hwt_mem (ts m) (hts_pos m).le (hts_le m)
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hwMax hmS)) (hts_pos m).le
      have hderiv_eq : ∑ u : Fin n, ∑ v : Fin n, termDeriv u v = row2 i - row2 k := by
        have hsplit : ∑ u : Fin n, ∑ v : Fin n, termDeriv u v =
            (∑ u : Fin n, ∑ v : Fin n, 2 * a u v ^ 2 * (d u * w v ^ 2 / (w u + w v) ^ 2)) +
            (∑ u : Fin n, ∑ v : Fin n, 2 * a u v ^ 2 * (d v * w u ^ 2 / (w u + w v) ^ 2)) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_add_distrib]
          refine sum_congr rfl fun v _ => by dsimp [termDeriv]; ring
        have hsym2 : ∑ u : Fin n, ∑ v : Fin n, 2 * a u v ^ 2 * (d v * w u ^ 2 / (w u + w v) ^ 2) =
            ∑ u : Fin n, ∑ v : Fin n, 2 * a u v ^ 2 * (d u * w v ^ 2 / (w u + w v) ^ 2) := by
          rw [sum_comm]
          refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
          rw [ha_symm v u, add_comm (w v) (w u)]
        rw [hsplit, hsym2, ← two_mul]
        have hrow : ∀ u : Fin n,
            ∑ v : Fin n, 4 * a u v ^ 2 * (w v ^ 2 / (w u + w v) ^ 2) = row2 u := by
          intro u
          dsimp [row2, b]
          refine sum_congr rfl fun v _ => ?_
          split_ifs with huv
          · subst huv; simp [ha_diag u]
          · have hne : (w u + w v) ^ 2 ≠ 0 := pow_ne_zero 2 (add_pos (hw_pos u) (hw_pos v)).ne'
            field_simp [hne]; ring
        calc 2 * ∑ u : Fin n, ∑ v : Fin n, 2 * a u v ^ 2 * (d u * w v ^ 2 / (w u + w v) ^ 2)
            = ∑ u : Fin n, d u * ∑ v : Fin n, 4 * a u v ^ 2 * (w v ^ 2 / (w u + w v) ^ 2) := by
              rw [mul_sum]
              refine sum_congr rfl fun u _ => ?_
              rw [mul_sum, mul_sum]
              refine sum_congr rfl fun v _ => by ring
          _ = ∑ u : Fin n, d u * row2 u := sum_congr rfl fun u _ => by rw [hrow u]
          _ = ∑ u : Fin n, ((if u = i then row2 u else 0) - (if u = k then row2 u else 0)) := by
              refine sum_congr rfl fun u _ => ?_
              dsimp [d]; split_ifs <;> ring
          _ = row2 i - row2 k := by simp [sum_sub_distrib]
      linarith
  refine ⟨w, hwS.1, hwS.2, fun i => ?_⟩
  have h1m : 0 < 1 - (n : ℝ) * δ := by linarith
  have hsum_w : ∑ k : Fin n, (w k - δ) = 1 - (n : ℝ) * δ := by
    simp [sum_sub_distrib, hwS.2]
  have hle_sum : (1 - (n : ℝ) * δ) * row2 i ≤ ∑ k : Fin n, (w k - δ) * row2 k := by
    rw [← hsum_w, sum_mul]
    refine sum_le_sum fun k _ => ?_
    rcases eq_or_lt_of_le (hwS.1 k) with hwk | hwk
    · simp [← hwk]
    · exact mul_le_mul_of_nonneg_left (hcomp i k hwk) (by linarith)
  have hsub_le : ∑ k : Fin n, (w k - δ) * row2 k ≤ ∑ k : Fin n, w k * row2 k := by
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by linarith)
      (sum_nonneg fun _ _ => sq_nonneg _)
  have hfinal : (1 - (n : ℝ) * δ) * row2 i ≤ 1 := hle_sum.trans (hsub_le.trans (heuler ▸ hg_le1))
  exact (le_div_iff₀ h1m).mpr (by linarith)

lemma orient_mat_sharp {n : ℕ} (a : Mat n) (ha_diag : ∀ i, a i i = 0)
    (ha_symm : ∀ i j, a i j = a j i) (ha_ed : biasedEdges a ≤ 1) :
    ∃ b : Mat n, (∀ i, b i i = 0) ∧ (∀ i j, b i j + b j i = 2 * a i j) ∧
      (∀ i j, 0 ≤ b i j * a i j) ∧ biasedEdges b ≤ 8 ∧ (∀ i, ∑ j : Fin n, b i j ^ 2 ≤ 1) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_,
      fun i => Fin.elim0 i⟩
    simp [biasedEdges]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hseq : ∀ m : ℕ, ∃ b : Mat n,
      (∀ i, b i i = 0) ∧ (∀ i j, b i j + b j i = 2 * a i j) ∧
      (∀ i j, 0 ≤ b i j * a i j) ∧ (∀ i j, |b i j| ≤ 2 * |a i j|) ∧
      biasedEdges b ≤ 8 ∧
      (∀ i, ∑ j : Fin n, b i j ^ 2 ≤ 1 / (1 - (n : ℝ) * (1 / (2 * (n : ℝ) * ((m : ℝ) + 1))))) := by
    intro m
    let δ : ℝ := 1 / (2 * (n : ℝ) * ((m : ℝ) + 1))
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hδ0 : 0 < δ := by dsimp [δ]; positivity
    have hnδ : (n : ℝ) * δ < 1 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      dsimp [δ]
      rw [show (n : ℝ) * (1 / (2 * (n : ℝ) * ((m : ℝ) + 1))) = 1 / (2 * ((m : ℝ) + 1)) by
        field_simp [hnR.ne']]
      rw [div_lt_one (by positivity)]; linarith
    rcases balance_simplex_delta hn_pos a ha_diag ha_symm ha_ed hδ0 hnδ with ⟨w, hwδ, _, hrow⟩
    let b : Mat n := fun i j => if i = j then 0 else 2 * a i j * (w j / (w i + w j))
    have hw_pos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le hδ0 (hwδ i)
    have ht0 : ∀ i j, 0 ≤ w j / (w i + w j) := fun i j =>
      div_nonneg (hw_pos j).le (add_pos (hw_pos i) (hw_pos j)).le
    have ht1 : ∀ i j, w j / (w i + w j) ≤ 1 := fun i j =>
      div_le_one_of_le₀ (by linarith [(hw_pos i).le]) (add_pos (hw_pos i) (hw_pos j)).le
    refine ⟨b, fun i => by simp [b], fun i j => ?_, fun i j => ?_, fun i j => ?_, ?_, hrow⟩
    · by_cases hij : i = j
      · subst hij; simp [b, ha_diag i]
      · dsimp [b]
        rw [if_neg hij, if_neg (Ne.symm hij), ha_symm j i, add_comm (w j) (w i)]
        have hne : w i + w j ≠ 0 := ne_of_gt (add_pos (hw_pos i) (hw_pos j))
        field_simp [hne]; ring
    · dsimp [b]
      split_ifs
      · simp
      · rw [show 2 * a i j * (w j / (w i + w j)) * a i j =
            2 * (a i j * a i j) * (w j / (w i + w j)) by ring]
        exact mul_nonneg (mul_nonneg (by norm_num) (mul_self_nonneg _)) (ht0 i j)
    · dsimp [b]
      split_ifs
      · simp
      · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (ht0 i j)]
        exact (mul_le_mul_of_nonneg_left (ht1 i j) (mul_nonneg (by norm_num) (abs_nonneg _))).trans_eq
          (mul_one _)
    · have hpair : ∀ i j : Fin n, b i j ^ 4 + b j i ^ 4 ≤ 8 * (a i j ^ 4 + a j i ^ 4) := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp [b, ha_diag i]
        · dsimp [b]
          rw [if_neg hij, if_neg (Ne.symm hij), ha_symm j i, add_comm (w j) (w i)]
          have hne : w i + w j ≠ 0 := ne_of_gt (add_pos (hw_pos i) (hw_pos j))
          set t := w j / (w i + w j)
          have h1mt : w i / (w i + w j) = 1 - t := by dsimp [t]; field_simp [hne]; ring
          rw [h1mt]
          have h4 := unit_interval_fourth_sum_le_one (ht0 i j) (ht1 i j)
          calc (2 * a i j * t) ^ 4 + (2 * a i j * (1 - t)) ^ 4
              = 16 * a i j ^ 4 * (t ^ 4 + (1 - t) ^ 4) := by ring
            _ ≤ 16 * a i j ^ 4 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = 8 * (a i j ^ 4 + a i j ^ 4) := by ring
      have h2ed : 2 * biasedEdges b ≤ 16 * biasedEdges a := by
        calc 2 * biasedEdges b
            = (∑ i : Fin n, ∑ j : Fin n, b i j ^ 4) + (∑ i : Fin n, ∑ j : Fin n, b j i ^ 4) := by
              unfold biasedEdges
              conv_lhs => rw [two_mul]
              congr 1; exact sum_comm
          _ = ∑ i : Fin n, ∑ j : Fin n, (b i j ^ 4 + b j i ^ 4) := by
              rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => (sum_add_distrib).symm
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, 8 * (a i j ^ 4 + a j i ^ 4) :=
              sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
          _ = 16 * biasedEdges a := by
              unfold biasedEdges
              have hcomm : ∑ i : Fin n, ∑ j : Fin n, 8 * (a i j ^ 4 + a j i ^ 4) =
                  8 * ∑ i : Fin n, ∑ j : Fin n, (a i j ^ 4 + a j i ^ 4) := by
                rw [mul_sum]; refine sum_congr rfl fun i _ => by rw [mul_sum]
              rw [hcomm]
              have h2a : ∑ i : Fin n, ∑ j : Fin n, (a i j ^ 4 + a j i ^ 4) =
                  2 * ∑ i : Fin n, ∑ j : Fin n, a i j ^ 4 := by
                simp_rw [sum_add_distrib]; rw [sum_comm]; ring
              rw [h2a]; ring
      linarith
  choose bseq hb_diag hb_sum hb_sign hb_abs hb_ed hb_row using hseq
  let bvec : ℕ → (Fin n × Fin n → ℝ) := fun m p => bseq m p.1 p.2
  let K : Set (Fin n × Fin n → ℝ) := Set.pi Set.univ fun p => Set.Icc (-2 * |a p.1 p.2|) (2 * |a p.1 p.2|)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hbvec_mem : ∀ m, bvec m ∈ K := fun m p _ => by
    have h := abs_le.mp (hb_abs m p.1 p.2)
    exact ⟨by linarith, by linarith⟩
  rcases hK_compact.tendsto_subseq hbvec_mem with ⟨blim, _, φ, hφ_mono, hφ_lim⟩
  have hpt_lim : ∀ i j : Fin n, Tendsto (fun m => bseq (φ m) i j) atTop (𝓝 (blim (i, j))) :=
    fun i j => (continuous_apply (i, j)).continuousAt.tendsto.comp hφ_lim
  let b : Mat n := fun i j => blim (i, j)
  refine ⟨b, fun i => ?_, fun i j => ?_, fun i j => ?_, ?_, fun i => ?_⟩
  · have hzero : (fun m => bseq (φ m) i i) = fun _ => 0 := funext fun m => hb_diag (φ m) i
    exact tendsto_nhds_unique (hzero ▸ hpt_lim i i) tendsto_const_nhds
  · have hsum_seq : (fun m => bseq (φ m) i j + bseq (φ m) j i) = fun _ => 2 * a i j :=
      funext fun m => hb_sum (φ m) i j
    exact tendsto_nhds_unique
      ((hpt_lim i j).add (hpt_lim j i))
      (hsum_seq ▸ tendsto_const_nhds)
  · exact ge_of_tendsto ((hpt_lim i j).mul_const (a i j))
      (Eventually.of_forall fun m => hb_sign (φ m) i j)
  · have hed_lim : Tendsto (fun m => biasedEdges (bseq (φ m))) atTop (𝓝 (biasedEdges b)) := by
      unfold biasedEdges
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (hpt_lim i j).pow 4
    exact le_of_tendsto hed_lim (Eventually.of_forall fun m => hb_ed (φ m))
  · have hrow_lim : Tendsto (fun m => ∑ j : Fin n, bseq (φ m) i j ^ 2) atTop
        (𝓝 (∑ j : Fin n, b i j ^ 2)) :=
      tendsto_finsetSum _ fun j _ => (hpt_lim i j).pow 2
    have hinv_lim : Tendsto (fun m : ℕ =>
        1 / (1 - (n : ℝ) * (1 / (2 * (n : ℝ) * (((φ m : ℕ) : ℝ) + 1))))) atTop (𝓝 1) := by
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hsimp : ∀ m : ℕ, 1 / (1 - (n : ℝ) * (1 / (2 * (n : ℝ) * (((φ m : ℕ) : ℝ) + 1)))) =
          1 / (1 - 1 / (2 * (((φ m : ℕ) : ℝ) + 1))) := by
        intro m; congr 2; field_simp [hnR.ne']
      simp_rw [hsimp]
      have hnat_lim : Tendsto (fun m : ℕ => (((φ m : ℕ) : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have hsub : Tendsto (fun m : ℕ => 1 / (2 * (((φ m : ℕ) : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) hnat_lim)
      have hden : Tendsto (fun m : ℕ => 1 - 1 / (2 * (((φ m : ℕ) : ℝ) + 1))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hsub
      have h0 : Tendsto (fun m : ℕ => 1 / (1 - 1 / (2 * (((φ m : ℕ) : ℝ) + 1)))) atTop (𝓝 (1 / 1)) :=
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).div hden one_ne_zero
      simpa using h0
    exact le_of_tendsto_of_tendsto hrow_lim hinv_lim
      (Eventually.of_forall fun m => hb_row (φ m) i)

lemma sharp_extremal_assignment {n : ℕ} (q : ℝ) (x : Cube n) (f : Cube n → ℝ) :
    ∃ b : Mat n, (∀ i, b i i = 0) ∧ (∀ i j, 0 ≤ b i j * biasedPair q x f i j) ∧
      biasedEdges b ≤ 8 ∧ (∀ i, ∑ j : Fin n, b i j ^ 2 ≤ 1) ∧
      biasedPairForm q x f b = biasedSpectrum q x f ^ ((3 : ℝ) / 4) := by
  set M : ℝ := biasedSpectrum q x f
  have hM_nn : 0 ≤ M := biasedSpectrum_nonneg q x f
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · refine ⟨0, fun _ => rfl, fun _ _ => by simp, by simp [biasedEdges], fun _ => by simp, ?_⟩
    simp [biasedPairForm, ← hM0]
  · let a : Mat n := fun i j => rootSign' (biasedPair q x f i j) / M ^ ((1 : ℝ) / 4)
    have ha_diag : ∀ i, a i i = 0 := fun i => by simp [a, biasedPair, rootSign']
    have ha_symm : ∀ i j, a i j = a j i := fun i j => by
      dsimp [a]; rw [biasedPair_symm q x f i j]
    have ha_ed : biasedEdges a ≤ 1 := by
      unfold biasedEdges
      have hterm : ∀ i j : Fin n, a i j ^ 4 = |biasedPair q x f i j| ^ ((4 : ℝ) / 3) / M := by
        intro i j
        dsimp [a]
        rw [div_pow, rootSign'_four, ← Real.rpow_natCast (M ^ ((1 : ℝ) / 4)) 4,
          ← Real.rpow_mul hM_nn, show (1 : ℝ) / 4 * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
      simp_rw [hterm, ← sum_div]
      change biasedSpectrum q x f / M ≤ 1
      rw [div_self hMpos.ne']
    rcases orient_mat_sharp a ha_diag ha_symm ha_ed with ⟨b, hb_diag, hb_sum, hb_sign, hb_ed, hb_row⟩
    refine ⟨b, hb_diag, fun i j => ?_, hb_ed, hb_row, ?_⟩
    · have h1 := hb_sign i j
      have hM14 : 0 < M ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hMpos _
      rcases le_or_gt 0 (biasedPair q x f i j) with hS | hS
      · have ha0 : 0 ≤ a i j := div_nonneg (by simp [rootSign', hS]; exact Real.rpow_nonneg hS _) hM14.le
        rcases eq_or_lt_of_le ha0 with ha0' | ha_pos
        · have hS0 : biasedPair q x f i j = 0 := by
            have := rootSign'_mul (biasedPair q x f i j)
            have hrs : rootSign' (biasedPair q x f i j) = 0 := by
              have hdiv : rootSign' (biasedPair q x f i j) / M ^ ((1 : ℝ) / 4) = 0 := ha0'.symm
              exact (div_eq_zero_iff.mp hdiv).resolve_right hM14.ne'
            rw [hrs, zero_mul] at this
            exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) (by norm_num : (4 : ℝ) / 3 ≠ 0)).mp this.symm)
          rw [hS0, mul_zero]
        · have hb0 : 0 ≤ b i j := (mul_nonneg_iff.mp h1).elim
            (fun h => h.1) (fun h => absurd h.2 (not_le.mpr ha_pos))
          exact mul_nonneg hb0 hS
      · have ha_neg : a i j < 0 := by
          dsimp [a]
          refine div_neg_of_neg_of_pos ?_ hM14
          simp [rootSign', not_le.mpr hS]
          exact Real.rpow_pos_of_pos (by linarith) _
        have hb0 : b i j ≤ 0 := (mul_nonneg_iff.mp h1).elim
          (fun h => absurd h.2 (not_le.mpr ha_neg)) (fun h => h.1)
        exact mul_nonneg_of_nonpos_of_nonpos hb0 hS.le
    · have ha_form : biasedPairForm q x f a = M ^ ((3 : ℝ) / 4) := by
        unfold biasedPairForm
        have hterm : ∀ i j : Fin n, a i j * biasedPair q x f i j =
            |biasedPair q x f i j| ^ ((4 : ℝ) / 3) / M ^ ((1 : ℝ) / 4) := by
          intro i j
          dsimp [a]
          rw [mul_comm, mul_div_assoc', mul_comm (biasedPair q x f i j), rootSign'_mul]
        simp_rw [hterm, ← sum_div]
        change M / M ^ ((1 : ℝ) / 4) = M ^ ((3 : ℝ) / 4)
        rw [div_eq_iff (Real.rpow_pos_of_pos hMpos _).ne',
          ← Real.rpow_add hMpos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
      have h2form : 2 * biasedPairForm q x f b = 2 * biasedPairForm q x f a := by
        unfold biasedPairForm
        calc 2 * ∑ i : Fin n, ∑ j : Fin n, b i j * biasedPair q x f i j
            = (∑ i : Fin n, ∑ j : Fin n, b i j * biasedPair q x f i j) +
              (∑ i : Fin n, ∑ j : Fin n, b j i * biasedPair q x f j i) := by
              rw [two_mul]; congr 1; exact sum_comm
          _ = ∑ i : Fin n, ∑ j : Fin n, biasedPair q x f i j * (b i j + b j i) := by
              rw [← sum_add_distrib]
              refine sum_congr rfl fun i _ => ?_
              rw [← sum_add_distrib]
              refine sum_congr rfl fun j _ => by rw [biasedPair_symm q x f j i]; ring
          _ = ∑ i : Fin n, ∑ j : Fin n, biasedPair q x f i j * (2 * a i j) := by
              refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hb_sum i j]
          _ = 2 * ∑ i : Fin n, ∑ j : Fin n, a i j * biasedPair q x f i j := by
              rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
              rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
      linarith

private lemma sqrt_one_sub_abs_le_one {q : ℝ} (hq0 : 0 ≤ q) (_hq1 : q ≤ 1) :
    |Real.sqrt (1 - q)| ≤ 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (1 - q) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    _ = 1 := Real.sqrt_one

lemma biased_parseval_pair_sum {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (x : Cube n) (f : Cube n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, biasedPair q x f i j ^ 2 ≤ S12D q x f := by
  have hker_nn : ∀ y : Cube n, 0 ≤ noiseKernel (Real.sqrt (1 - q)) x y := fun y =>
    noiseKernel_nonneg (sqrt_one_sub_abs_le_one hq0.le hq1) x y
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, biasedPair q x f i j ^ 2 ≤
        q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * GrossLSICut.deriv i f y ^ 2 := by
    intro i
    let gi : Cube n → ℝ := fun y => Real.sqrt q * bitSign (y i) * GrossLSICut.deriv i f y
    have hcoeff : ∀ j : Fin n, j ≠ i →
        biasedPair q x f i j = biasedFourierCoeff q x gi {j} := by
      intro j hji
      unfold biasedPair biasedFourierCoeff
      rw [if_neg hji.symm]
      have hL : ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y * biasedWalsh q x {i, j} y =
          ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y *
            phiBit q (x i) (y i) * phiBit q (x j) (y j) := by
        refine sum_congr rfl fun y _ => ?_
        unfold biasedWalsh; rw [prod_pair hji.symm]; simp [phiBit, mul_assoc]
      rw [hL]
      let U : Cube n → ℝ := fun y => phiBit q (x j) (y j)
      have hU_flip : ∀ y : Cube n, U (flipCoord y i) = U y := by
        intro y; simp [U, flipCoord, hji]
      have hid : ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) *
            f (flipCoord y i) * phiBit q (x i) (flipCoord y i i) * U (flipCoord y i) =
          ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y * phiBit q (x i) (y i) * U y :=
        Fintype.sum_equiv (flipEquiv i)
          (fun y => noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) *
            f (flipCoord y i) * phiBit q (x i) (flipCoord y i i) * U (flipCoord y i))
          (fun y => noiseKernel (Real.sqrt (1 - q)) x y * f y * phiBit q (x i) (y i) * U y)
          (fun _ => rfl)
      have h2sum : 2 * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y *
            phiBit q (x i) (y i) * U y =
          ∑ y : Cube n, (noiseKernel (Real.sqrt (1 - q)) x y * f y * phiBit q (x i) (y i) +
            noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) * f (flipCoord y i) *
              phiBit q (x i) (flipCoord y i i)) * U y := by
        rw [two_mul]
        calc (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y * phiBit q (x i) (y i) * U y) +
              (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y * phiBit q (x i) (y i) * U y)
            = (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y * phiBit q (x i) (y i) * U y) +
              (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) *
                f (flipCoord y i) * phiBit q (x i) (flipCoord y i i) * U y) := by
                congr 1; rw [← hid]; refine sum_congr rfl fun y _ => by rw [hU_flip y]
          _ = _ := by
                rw [← sum_add_distrib]
                refine sum_congr rfl fun y _ => by ring
      have hgi_flip : ∀ y : Cube n, gi (flipCoord y i) = gi y := by
        intro y
        have hderiv_f : GrossLSICut.deriv i f (flipCoord y i) = -GrossLSICut.deriv i f y := by
          unfold GrossLSICut.deriv
          cases hyi : y i
          · have hupd : Function.update y i false = y := by rw [← hyi, Function.update_eq_self]
            simp [flipCoord, hyi, hupd]; ring
          · have hupd : Function.update y i true = y := by rw [← hyi, Function.update_eq_self]
            simp [flipCoord, hyi, hupd]; ring
        have hneg_bs : bitSign (flipCoord y i i) = -bitSign (y i) := by
          have hf : flipCoord y i i = !(y i) := by simp [flipCoord]
          rw [hf]; cases y i <;> simp [bitSign]
        dsimp [gi]; rw [hderiv_f, hneg_bs]; ring
      have hpair_eq : ∀ y : Cube n,
          noiseKernel (Real.sqrt (1 - q)) x y * f y * phiBit q (x i) (y i) +
            noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) * f (flipCoord y i) *
              phiBit q (x i) (flipCoord y i i) =
            (∏ k ∈ univ.erase i, nuBit q (x k) (y k)) * gi y := by
        intro y
        have hker := noiseKernel_eq_prod_nuBit q x y
        have hker_f := noiseKernel_eq_prod_nuBit q x (flipCoord y i)
        have hrest : ∏ k ∈ univ.erase i, nuBit q (x k) (flipCoord y i k) =
            ∏ k ∈ univ.erase i, nuBit q (x k) (y k) := by
          refine prod_congr rfl fun k hk => ?_
          simp [flipCoord, (mem_erase.mp hk).1]
        have hker_prod : noiseKernel (Real.sqrt (1 - q)) x y =
            nuBit q (x i) (y i) * ∏ k ∈ univ.erase i, nuBit q (x k) (y k) := by
          rw [hker, ← mul_prod_erase univ _ (mem_univ i)]
        have hker_f_prod : noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) =
            nuBit q (x i) (!(y i)) * ∏ k ∈ univ.erase i, nuBit q (x k) (y k) := by
          rw [hker_f, ← mul_prod_erase univ _ (mem_univ i), hrest]
          simp [flipCoord]
        have hnp1 := nuBit_phiBit_deriv_pair hq0 hq1 (x i) (y i)
        have hnp2 := nuBit_phiBit_deriv_pair hq0 hq1 (x i) (!(y i))
        have hd_eq : GrossLSICut.deriv i f y = (f y - f (flipCoord y i)) / 2 := by
          unfold GrossLSICut.deriv
          cases hyi : y i <;> simp [flipCoord, hyi]
        have hflip_i : flipCoord y i i = !(y i) := by simp [flipCoord]
        have hneg_bs : bitSign (!(y i)) = -bitSign (y i) := by cases y i <;> simp [bitSign]
        dsimp [gi]
        rw [hker_prod, hker_f_prod, hflip_i, hd_eq]
        calc (nuBit q (x i) (y i) * ∏ k ∈ univ.erase i, nuBit q (x k) (y k)) * f y *
                phiBit q (x i) (y i) +
              (nuBit q (x i) (!(y i)) * ∏ k ∈ univ.erase i, nuBit q (x k) (y k)) *
                f (flipCoord y i) * phiBit q (x i) (!(y i))
            = (∏ k ∈ univ.erase i, nuBit q (x k) (y k)) *
                ((nuBit q (x i) (y i) * phiBit q (x i) (y i)) * f y +
                  (nuBit q (x i) (!(y i)) * phiBit q (x i) (!(y i))) * f (flipCoord y i)) := by ring
          _ = (∏ k ∈ univ.erase i, nuBit q (x k) (y k)) *
                ((Real.sqrt q / 2 * bitSign (y i)) * f y +
                  (Real.sqrt q / 2 * bitSign (!(y i))) * f (flipCoord y i)) := by
              rw [hnp1, hnp2]; ring
          _ = (∏ k ∈ univ.erase i, nuBit q (x k) (y k)) *
                (Real.sqrt q * bitSign (y i) * ((f y - f (flipCoord y i)) / 2)) := by
              rw [hneg_bs]; ring
      have hidR : ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) *
            gi (flipCoord y i) * U (flipCoord y i) =
          ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * gi y * U y :=
        Fintype.sum_equiv (flipEquiv i)
          (fun y => noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) *
            gi (flipCoord y i) * U (flipCoord y i))
          (fun y => noiseKernel (Real.sqrt (1 - q)) x y * gi y * U y)
          (fun _ => rfl)
      have h2sumR : 2 * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * gi y * U y =
          ∑ y : Cube n, (∏ k ∈ univ.erase i, nuBit q (x k) (y k)) * gi y * U y := by
        rw [two_mul]
        calc (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * gi y * U y) +
              (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * gi y * U y)
            = (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * gi y * U y) +
              (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) *
                gi (flipCoord y i) * U (flipCoord y i)) := by
                congr 1; exact hidR.symm
          _ = ∑ y : Cube n, (noiseKernel (Real.sqrt (1 - q)) x y +
                noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i)) * gi y * U y := by
                rw [← sum_add_distrib]
                refine sum_congr rfl fun y _ => ?_
                rw [hgi_flip y, hU_flip y]; ring
          _ = ∑ y : Cube n, (∏ k ∈ univ.erase i, nuBit q (x k) (y k)) * gi y * U y := by
                refine sum_congr rfl fun y _ => ?_
                have hrest : ∏ k ∈ univ.erase i, nuBit q (x k) (flipCoord y i k) =
                    ∏ k ∈ univ.erase i, nuBit q (x k) (y k) := by
                  refine prod_congr rfl fun k hk => ?_
                  simp [flipCoord, (mem_erase.mp hk).1]
                have hker_sum : noiseKernel (Real.sqrt (1 - q)) x y +
                    noiseKernel (Real.sqrt (1 - q)) x (flipCoord y i) =
                    ∏ k ∈ univ.erase i, nuBit q (x k) (y k) := by
                  rw [noiseKernel_eq_prod_nuBit, noiseKernel_eq_prod_nuBit,
                    ← mul_prod_erase univ _ (mem_univ i),
                    ← mul_prod_erase univ _ (mem_univ i), hrest]
                  have hfi : flipCoord y i i = !(y i) := by simp [flipCoord]
                  have hadd_nu : nuBit q (x i) (y i) + nuBit q (x i) (!(y i)) = 1 := by
                    cases hyi : y i <;> [skip; rw [add_comm]] <;> simp [nuBit_sum]
                  rw [hfi, ← add_mul, hadd_nu, one_mul]
                rw [hker_sum]
      calc ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y *
              phiBit q (x i) (y i) * U y
          = (1 / 2 : ℝ) * (2 * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * f y *
              phiBit q (x i) (y i) * U y) := by ring
        _ = (1 / 2 : ℝ) * ∑ y : Cube n,
              (∏ k ∈ univ.erase i, nuBit q (x k) (y k)) * gi y * U y := by
              rw [h2sum]; congr 1; refine sum_congr rfl fun y _ => by rw [hpair_eq y]
        _ = (1 / 2 : ℝ) * (2 * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * gi y * U y) := by
              rw [← h2sumR]
        _ = ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * gi y * U y := by ring
        _ = ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * gi y * biasedWalsh q x {j} y := by
              refine sum_congr rfl fun y _ => by rw [biasedWalsh_singleton]
    have hbes := biased_bessel_ineq hq0 hq1 x gi
      ((univ.erase i).image (fun j : Fin n => ({j} : Finset (Fin n))))
    have hL : ∑ j : Fin n, biasedPair q x f i j ^ 2 =
        ∑ S ∈ (univ.erase i).image (fun j : Fin n => ({j} : Finset (Fin n))),
          biasedFourierCoeff q x gi S ^ 2 := by
      rw [sum_image (fun a _ b _ hab => singleton_injective hab)]
      calc ∑ j : Fin n, biasedPair q x f i j ^ 2
          = ∑ j : Fin n, if j = i then 0 else biasedPair q x f i j ^ 2 := by
            refine sum_congr rfl fun j _ => ?_
            split_ifs with hji
            · subst hji; simp [biasedPair]
            · rfl
        _ = ∑ j ∈ univ.erase i, biasedPair q x f i j ^ 2 := by
            rw [← add_sum_erase univ (fun j => if j = i then 0 else biasedPair q x f i j ^ 2)
                (mem_univ i),
              if_pos rfl, zero_add]
            refine sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
        _ = ∑ j ∈ univ.erase i, biasedFourierCoeff q x gi {j} ^ 2 := by
            refine sum_congr rfl fun j hj => by rw [hcoeff j (mem_erase.mp hj).1]
    refine hL.le.trans (hbes.trans (le_of_eq ?_))
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    dsimp [gi]; rw [mul_pow, mul_pow, Real.sq_sqrt hq0.le, bitSign_sq]; ring
  calc ∑ i : Fin n, ∑ j : Fin n, biasedPair q x f i j ^ 2
      ≤ ∑ i : Fin n, q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          GrossLSICut.deriv i f y ^ 2 := sum_le_sum fun i _ => hrow i
    _ = q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          ∑ i : Fin n, GrossLSICut.deriv i f y ^ 2 := by
        rw [← mul_sum]; congr 1; rw [sum_comm]
        refine sum_congr rfl fun y _ => by rw [← mul_sum]
    _ ≤ q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (∑ i : Fin n, |GrossLSICut.deriv i f y|) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left ?_ (hker_nn y)) hq0.le
        have hsq : ∀ i : Fin n, GrossLSICut.deriv i f y ^ 2 = |GrossLSICut.deriv i f y| ^ 2 :=
          fun i => (sq_abs _).symm
        simp_rw [hsq]
        exact sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
    _ = S12D q x f := by unfold S12D; rfl

lemma heavy_pairForm_le {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (x : Cube n) (f : Cube n → ℝ) (b : Mat n) (hb_ed : biasedEdges b ≤ 8)
    {lam : ℝ} (hlam : 0 < lam) :
    |biasedPairForm q x f (fun i j => if lam * q ^ ((1 : ℝ) / 4) < |b i j| then b i j else 0)| ≤
      (Real.sqrt 8 / lam) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x f) := by
  let bH : Mat n := fun i j => if lam * q ^ ((1 : ℝ) / 4) < |b i j| then b i j else 0
  have hbH_l2 : ∑ i : Fin n, ∑ j : Fin n, bH i j ^ 2 ≤ 8 / (lam ^ 2 * Real.sqrt q) := by
    have hκ_pos : 0 < lam * q ^ ((1 : ℝ) / 4) := mul_pos hlam (Real.rpow_pos_of_pos hq0 _)
    have hsq_eq : (lam * q ^ ((1 : ℝ) / 4)) ^ 2 = lam ^ 2 * Real.sqrt q := by
      rw [mul_pow, ← Real.rpow_natCast (q ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hq0.le,
        Real.sqrt_eq_rpow]
      congr 2; norm_num
    have hpt : ∀ i j : Fin n, bH i j ^ 2 ≤ b i j ^ 4 / (lam ^ 2 * Real.sqrt q) := by
      intro i j
      dsimp [bH]
      split_ifs with hlt
      · rw [le_div_iff₀ (by positivity), ← hsq_eq]
        have h1 : |b i j| * (lam * q ^ ((1 : ℝ) / 4)) ≤ |b i j| * |b i j| :=
          mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)
        have h2 : (|b i j| * (lam * q ^ ((1 : ℝ) / 4))) ^ 2 ≤ (|b i j| * |b i j|) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hκ_pos.le) h1 2
        calc b i j ^ 2 * (lam * q ^ ((1 : ℝ) / 4)) ^ 2
            = (|b i j| * (lam * q ^ ((1 : ℝ) / 4))) ^ 2 := by rw [← sq_abs (b i j), mul_pow]; ring
          _ ≤ (|b i j| * |b i j|) ^ 2 := h2
          _ = b i j ^ 4 := by rw [← sq, sq_abs]; ring
      · simp; positivity
    calc ∑ i : Fin n, ∑ j : Fin n, bH i j ^ 2
        ≤ ∑ i : Fin n, ∑ j : Fin n, b i j ^ 4 / (lam ^ 2 * Real.sqrt q) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hpt i j
      _ = biasedEdges b / (lam ^ 2 * Real.sqrt q) := by
          unfold biasedEdges; simp_rw [← sum_div]
      _ ≤ 8 / (lam ^ 2 * Real.sqrt q) := div_le_div_of_nonneg_right hb_ed (by positivity)
  have h1 : Real.sqrt (∑ p : Fin n × Fin n, biasedPair q x f p.1 p.2 ^ 2) ≤
      Real.sqrt (S12D q x f) := by
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_prod_type]
    exact biased_parseval_pair_sum hq0 hq1 x f
  have h2 : Real.sqrt (∑ p : Fin n × Fin n, bH p.1 p.2 ^ 2) ≤
      Real.sqrt (8 / (lam ^ 2 * Real.sqrt q)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_prod_type]; exact hbH_l2
  have hprod : Real.sqrt (S12D q x f) * Real.sqrt (8 / (lam ^ 2 * Real.sqrt q)) =
      (Real.sqrt 8 / lam) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x f) := by
    have hq_rt : 1 / Real.sqrt (Real.sqrt q) = q ^ (-(1 : ℝ) / 4) := by
      have hq_eq : Real.sqrt (Real.sqrt q) = q ^ ((1 : ℝ) / 4) := by
        refine (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.rpow_nonneg hq0.le _) (by decide : (4 : ℕ) ≠ 0)).mp ?_
        rw [show Real.sqrt (Real.sqrt q) ^ 4 = (Real.sqrt (Real.sqrt q) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hq0.le,
          ← Real.rpow_natCast (q ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hq0.le,
          show (1 : ℝ) / 4 * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
      rw [hq_eq, show (-(1 : ℝ) / 4 : ℝ) = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg hq0.le, one_div]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
    calc Real.sqrt (S12D q x f) * (Real.sqrt 8 / (lam * Real.sqrt (Real.sqrt q)))
        = (Real.sqrt 8 / lam) * (1 / Real.sqrt (Real.sqrt q)) * Real.sqrt (S12D q x f) := by ring
      _ = (Real.sqrt 8 / lam) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x f) := by rw [hq_rt]
  have habs_sum : |∑ p : Fin n × Fin n, biasedPair q x f p.1 p.2 * bH p.1 p.2| ≤
      ∑ p : Fin n × Fin n, |biasedPair q x f p.1 p.2 * bH p.1 p.2| := abs_sum_le_sum_abs _ _
  have hcs_abs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n × Fin n))
    (fun p => |biasedPair q x f p.1 p.2|) (fun p => |bH p.1 p.2|)
  have hcs_abs' : (∑ p : Fin n × Fin n, |biasedPair q x f p.1 p.2 * bH p.1 p.2|) ^ 2 ≤
      (∑ p : Fin n × Fin n, biasedPair q x f p.1 p.2 ^ 2) *
      (∑ p : Fin n × Fin n, bH p.1 p.2 ^ 2) := by
    simpa [abs_mul, sq_abs] using hcs_abs
  have hrt := Real.sqrt_le_sqrt hcs_abs'
  rw [Real.sqrt_sq (sum_nonneg fun _ _ => abs_nonneg _),
    Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)] at hrt
  have hcomb : |biasedPairForm q x f bH| ≤
      Real.sqrt (∑ p : Fin n × Fin n, biasedPair q x f p.1 p.2 ^ 2) *
      Real.sqrt (∑ p : Fin n × Fin n, bH p.1 p.2 ^ 2) := by
    calc |biasedPairForm q x f bH|
        = |∑ p : Fin n × Fin n, biasedPair q x f p.1 p.2 * bH p.1 p.2| := by
          unfold biasedPairForm; rw [Fintype.sum_prod_type]
          congr 1; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ ≤ ∑ p : Fin n × Fin n, |biasedPair q x f p.1 p.2 * bH p.1 p.2| := habs_sum
      _ ≤ _ := hrt
  exact hcomb.trans ((mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans hprod.le)

/-! ### 1-Bit Unimodular Phase-Riesz Identities & Pointwise Exponential Bound -/

private lemma cos_ge_one_sub_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 ≤ Real.cos u := by
  let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_cos.sub (continuous_const.sub ((continuous_id.pow 2).div_const 2))).continuousOn
      (Real.differentiable_cos.sub (differentiable_const _ |>.sub
        ((differentiable_id.pow 2).div_const 2))).differentiableOn ?_
    intro t ht
    have hd : HasDerivAt g (-Real.sin t + t) t :=
      ((Real.hasDerivAt_cos t).sub
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by simp)
    rw [hd.deriv]
    have hsin_le : Real.sin t ≤ t :=
      (le_abs_self _).trans (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (Set.mem_Ici.mp (interior_subset ht))))
    linarith
  have hg := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp [g] at hg
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero] at hg
  linarith

private lemma sin_ge_sub_cube_div_six {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 ≤ Real.sin u := by
  let g : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sin.sub (continuous_id.sub ((continuous_id.pow 3).div_const 6))).continuousOn
      (Real.differentiable_sin.sub (differentiable_id.sub
        ((differentiable_id.pow 3).div_const 6))).differentiableOn ?_
    intro t ht
    have hd : HasDerivAt g (Real.cos t - (1 - t ^ 2 / 2)) t := by
      have h3 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - t ^ 2 / 2) t :=
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by simp; ring)
      exact (Real.hasDerivAt_sin t).sub h3
    rw [hd.deriv]
    linarith [cos_ge_one_sub_sq_div_two (Set.mem_Ici.mp (interior_subset ht))]
  have hg := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp [g] at hg
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero] at hg
  linarith

private lemma sin_div_ge {u B : ℝ} (_hB : 0 ≤ B) (hu : |u| ≤ B) :
    1 - B ^ 2 / 6 ≤ (if u = 0 then 1 else Real.sin u / u) := by
  by_cases hu0 : u = 0
  · rw [if_pos hu0]; linarith [sq_nonneg B]
  · rw [if_neg hu0]
    rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · have hp : 0 < -u := by linarith
      have hup : -u ≤ B := by rwa [abs_of_neg hneg] at hu
      have hsin := sin_ge_sub_cube_div_six hp.le
      rw [Real.sin_neg] at hsin
      have hdiv : Real.sin u / u = (-Real.sin u) / (-u) := by ring
      rw [hdiv, le_div_iff₀ hp]
      calc (1 - B ^ 2 / 6) * (-u) ≤ (1 - (-u) ^ 2 / 6) * (-u) := by
            refine mul_le_mul_of_nonneg_right ?_ hp.le
            have hsq : (-u) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hp.le hup 2
            linarith
        _ = (-u) - (-u) ^ 3 / 6 := by ring
        _ ≤ -Real.sin u := hsin
    · have hup : u ≤ B := by rwa [abs_of_pos hpos] at hu
      have hsin := sin_ge_sub_cube_div_six hpos.le
      rw [le_div_iff₀ hpos]
      calc (1 - B ^ 2 / 6) * u ≤ (1 - u ^ 2 / 6) * u := by
            refine mul_le_mul_of_nonneg_right ?_ hpos.le
            have hsq : u ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hpos.le hup 2
            linarith
        _ = u - u ^ 3 / 6 := by ring
        _ ≤ Real.sin u := hsin

private noncomputable def phaseC (q : ℝ) (sx : Bool) (θ : ℝ) : ℂ :=
  let μ := -Real.sqrt (1 - q) * bitSign sx / Real.sqrt q
  let ρx := Real.sqrt (1 - q) * bitSign sx
  let δ := θ / Real.sqrt q
  Complex.exp (((θ * μ : ℝ) : ℂ) * Complex.I) *
    ((Real.cos δ : ℂ) + Complex.I * (ρx * Real.sin δ : ℝ))

private noncomputable def phaseZ (q : ℝ) (sx : Bool) (θ : ℝ) : ℂ :=
  let ρx := Real.sqrt (1 - q) * bitSign sx
  let δ := θ / Real.sqrt q
  (Complex.I * (Real.sqrt q * Real.sin δ : ℝ)) /
    ((Real.cos δ : ℂ) + Complex.I * (ρx * Real.sin δ : ℝ))

private lemma phaseC_normSq {q : ℝ} (_hq0 : 0 < q) (hq1 : q ≤ 1) (sx : Bool) (θ : ℝ) :
    Complex.normSq (phaseC q sx θ) = 1 - q * Real.sin (θ / Real.sqrt q) ^ 2 := by
  have h1mq : 0 ≤ 1 - q := by linarith
  have hρsq : (Real.sqrt (1 - q) * bitSign sx) ^ 2 = 1 - q := by
    rw [mul_pow, Real.sq_sqrt h1mq, bitSign_sq, mul_one]
  dsimp [phaseC]
  rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  set δ := θ / Real.sqrt q
  have hsc := Real.sin_sq_add_cos_sq δ
  calc (Real.cos δ + (0 * (Real.sqrt (1 - q) * bitSign sx * Real.sin δ) -
          1 * 0)) *
        (Real.cos δ + (0 * (Real.sqrt (1 - q) * bitSign sx * Real.sin δ) - 1 * 0)) +
      (0 + (0 * 0 + 1 * (Real.sqrt (1 - q) * bitSign sx * Real.sin δ))) *
        (0 + (0 * 0 + 1 * (Real.sqrt (1 - q) * bitSign sx * Real.sin δ)))
      = Real.cos δ ^ 2 + (Real.sqrt (1 - q) * bitSign sx) ^ 2 * Real.sin δ ^ 2 := by ring
    _ = (1 - Real.sin δ ^ 2) + (1 - q) * Real.sin δ ^ 2 := by rw [hρsq]; linarith [hsc]
    _ = 1 - q * Real.sin δ ^ 2 := by ring

private lemma phaseC_normSq_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (sx : Bool) {θ B : ℝ}
    (hδ : |θ / Real.sqrt q| ≤ B) :
    1 - B ^ 2 ≤ Complex.normSq (phaseC q sx θ) := by
  rw [phaseC_normSq hq0 hq1 sx θ]
  have hsin : Real.sin (θ / Real.sqrt q) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (Real.sin (θ / Real.sqrt q))]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans hδ) 2
  have hq : q * Real.sin (θ / Real.sqrt q) ^ 2 ≤ 1 * B ^ 2 :=
    mul_le_mul hq1 hsin (sq_nonneg _) zero_le_one
  linarith

private lemma phaseC_mul_one_add_phaseZ_eq_exp {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (sx : Bool) {θ : ℝ} (hB : |θ / Real.sqrt q| ≤ 1 / 2) (b : Bool) :
    phaseC q sx θ * (1 + phaseZ q sx θ * (phiBit q sx b : ℂ)) =
      Complex.exp (Complex.I * (θ * phiBit q sx b : ℝ)) := by
  have hnsq : 1 - (1 / 2 : ℝ) ^ 2 ≤ Complex.normSq (phaseC q sx θ) :=
    phaseC_normSq_ge hq0 hq1 sx hB
  have hc_ne : phaseC q sx θ ≠ 0 := by
    intro h0; rw [h0, Complex.normSq_zero] at hnsq; norm_num at hnsq
  set ρx : ℝ := Real.sqrt (1 - q) * bitSign sx
  set δ : ℝ := θ / Real.sqrt q
  have hden_ne : (Real.cos δ : ℂ) + Complex.I * (ρx * Real.sin δ : ℝ) ≠ 0 := by
    intro h0; apply hc_ne; dsimp [phaseC]; rw [h0, mul_zero]
  have hsq_q : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  have hφ_split : (phiBit q sx b : ℝ) =
      (-ρx / Real.sqrt q) + bitSign b / Real.sqrt q := by
    unfold phiBit; dsimp [ρx]; ring
  have hθφ : (θ * phiBit q sx b : ℝ) =
      θ * (-ρx / Real.sqrt q) + bitSign b * δ := by
    rw [hφ_split]; dsimp [δ]; ring
  have hL : phaseC q sx θ * (1 + phaseZ q sx θ * (phiBit q sx b : ℂ)) =
      Complex.exp (((θ * (-ρx / Real.sqrt q) : ℝ) : ℂ) * Complex.I) *
        (((Real.cos δ : ℂ) + Complex.I * (ρx * Real.sin δ : ℝ)) +
          Complex.I * (Real.sqrt q * Real.sin δ : ℝ) * (phiBit q sx b : ℂ)) := by
    dsimp [phaseC, phaseZ, ρx, δ]
    have hmul : (((Real.cos δ : ℂ) + Complex.I * (ρx * Real.sin δ : ℝ)) *
        (1 + (Complex.I * (Real.sqrt q * Real.sin δ : ℝ) /
          ((Real.cos δ : ℂ) + Complex.I * (ρx * Real.sin δ : ℝ))) * (phiBit q sx b : ℂ))) =
        ((Real.cos δ : ℂ) + Complex.I * (ρx * Real.sin δ : ℝ)) +
          Complex.I * (Real.sqrt q * Real.sin δ : ℝ) * (phiBit q sx b : ℂ) := by
      rw [mul_add, mul_one]
      congr 1
      calc ((Real.cos δ : ℂ) + Complex.I * (ρx * Real.sin δ : ℝ)) *
            ((Complex.I * (Real.sqrt q * Real.sin δ : ℝ) /
              ((Real.cos δ : ℂ) + Complex.I * (ρx * Real.sin δ : ℝ))) * (phiBit q sx b : ℂ))
          = (((Real.cos δ : ℂ) + Complex.I * (ρx * Real.sin δ : ℝ)) *
              (Complex.I * (Real.sqrt q * Real.sin δ : ℝ) /
                ((Real.cos δ : ℂ) + Complex.I * (ρx * Real.sin δ : ℝ)))) * (phiBit q sx b : ℂ) := by ring
        _ = Complex.I * (Real.sqrt q * Real.sin δ : ℝ) * (phiBit q sx b : ℂ) := by
              rw [mul_div_cancel₀ _ hden_ne]
    rw [mul_assoc, hmul]
    congr 2; congr 1; push_cast; ring
  have hmid : (((Real.cos δ : ℂ) + Complex.I * (ρx * Real.sin δ : ℝ)) +
        Complex.I * (Real.sqrt q * Real.sin δ : ℝ) * (phiBit q sx b : ℂ)) =
      (Real.cos (bitSign b * δ) : ℂ) + Complex.I * (Real.sin (bitSign b * δ) : ℂ) := by
    have hcoeff : (ρx * Real.sin δ : ℝ) + Real.sqrt q * Real.sin δ * phiBit q sx b =
        bitSign b * Real.sin δ := by
      unfold phiBit; dsimp [ρx]; field_simp [hsq_q]; ring
    cases hb : b
    · have hb_val : bitSign false = 1 := by simp [bitSign]
      rw [hb_val, one_mul]
      apply Complex.ext
      · simp
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, zero_add, one_mul, zero_mul]
        have := hcoeff; rw [hb, hb_val] at this; linarith
    · have hb_val : bitSign true = -1 := by simp [bitSign]
      rw [hb_val, neg_one_mul, Real.cos_neg, Real.sin_neg]
      apply Complex.ext
      · simp
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, zero_add, one_mul, zero_mul]
        have := hcoeff; rw [hb, hb_val] at this; linarith
  have hexp_b : (Real.cos (bitSign b * δ) : ℂ) + Complex.I * (Real.sin (bitSign b * δ) : ℂ) =
      Complex.exp (((bitSign b * δ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [hL, hmid, hexp_b, ← Complex.exp_add]
  congr 1; rw [hθφ]; push_cast; ring

private lemma phaseZ_norm_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (sx : Bool) {θ B Mz : ℝ}
    (hδ : |θ / Real.sqrt q| ≤ B) (hB : B < 1)
    (hMz : 1 / (1 - B ^ 2) ≤ Mz ^ 2) (hMz_nn : 0 ≤ Mz) :
    ‖phaseZ q sx θ‖ ≤ Mz * |θ| := by
  have hden_sq : 1 - B ^ 2 ≤ Complex.normSq
      ((Real.cos (θ / Real.sqrt q) : ℂ) +
        Complex.I * ((Real.sqrt (1 - q) * bitSign sx) * Real.sin (θ / Real.sqrt q) : ℝ)) := by
    have heq := phaseC_normSq_ge hq0 hq1 sx hδ
    dsimp [phaseC] at heq
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
      one_pow, one_mul] at heq
    exact heq
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) hδ
  have h1mB : 0 < 1 - B ^ 2 := by nlinarith
  have hnum : ‖Complex.I * (Real.sqrt q * Real.sin (θ / Real.sqrt q) : ℝ)‖ ≤ |θ| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt q * |Real.sin (θ / Real.sqrt q)|
        ≤ Real.sqrt q * |θ / Real.sqrt q| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.sqrt_nonneg _)
      _ = |θ| := by
          rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
            mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq0).ne']
  have hden_norm : 0 < ‖(Real.cos (θ / Real.sqrt q) : ℂ) +
        Complex.I * ((Real.sqrt (1 - q) * bitSign sx) * Real.sin (θ / Real.sqrt q) : ℝ)‖ := by
    rw [norm_pos_iff]
    intro h0
    have : Complex.normSq ((Real.cos (θ / Real.sqrt q) : ℂ) +
        Complex.I * ((Real.sqrt (1 - q) * bitSign sx) * Real.sin (θ / Real.sqrt q) : ℝ)) = 0 := by
      rw [Complex.normSq_eq_norm_sq, h0]; simp
    linarith
  have hinv : (‖(Real.cos (θ / Real.sqrt q) : ℂ) +
        Complex.I * ((Real.sqrt (1 - q) * bitSign sx) * Real.sin (θ / Real.sqrt q) : ℝ)‖)⁻¹ ≤ Mz := by
    rw [inv_le_iff_one_le_mul₀' hden_norm]
    have hsq : 1 ≤ (Mz * ‖(Real.cos (θ / Real.sqrt q) : ℂ) +
        Complex.I * ((Real.sqrt (1 - q) * bitSign sx) * Real.sin (θ / Real.sqrt q) : ℝ)‖) ^ 2 := by
      rw [mul_pow, ← Complex.normSq_eq_norm_sq]
      calc 1 = (1 / (1 - B ^ 2)) * (1 - B ^ 2) := by field_simp [h1mB.ne']
        _ ≤ Mz ^ 2 * _ := mul_le_mul hMz hden_sq h1mB.le (sq_nonneg _)
    nlinarith [mul_nonneg hMz_nn hden_norm.le, hsq]
  dsimp [phaseZ]
  rw [norm_div, div_eq_mul_inv]
  calc ‖Complex.I * (Real.sqrt q * Real.sin (θ / Real.sqrt q) : ℝ)‖ *
        (‖(Real.cos (θ / Real.sqrt q) : ℂ) +
          Complex.I * ((Real.sqrt (1 - q) * bitSign sx) * Real.sin (θ / Real.sqrt q) : ℝ)‖)⁻¹
      ≤ |θ| * Mz := mul_le_mul hnum hinv (inv_nonneg.mpr hden_norm.le) (abs_nonneg _)
    _ = Mz * |θ| := mul_comm _ _

private lemma phaseZ_im_eq_and_sign {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (sx : Bool) {θ B : ℝ}
    (hδ : |θ / Real.sqrt q| ≤ B) (hB : B < 1 / 2) :
    ∃ g : ℝ, 1 - (2 * B) ^ 2 / 6 ≤ g ∧ g ≤ 1 / (1 - B ^ 2) ∧ (phaseZ q sx θ).im = θ * g := by
  set δ := θ / Real.sqrt q
  set ρx := Real.sqrt (1 - q) * bitSign sx
  let D : ℂ := (Real.cos δ : ℂ) + Complex.I * (ρx * Real.sin δ : ℝ)
  have hDsq : Complex.normSq D = 1 - q * Real.sin δ ^ 2 := by
    have heq := phaseC_normSq hq0 hq1 sx θ
    dsimp [phaseC] at heq
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
      one_pow, one_mul] at heq
    exact heq
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) hδ
  have h1mB : 0 < 1 - B ^ 2 := by nlinarith
  have hD_pos : 0 < Complex.normSq D := by
    have := phaseC_normSq_ge hq0 hq1 sx hδ
    dsimp [phaseC] at this
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
      one_pow, one_mul] at this
    linarith
  have him : (phaseZ q sx θ).im =
      (Real.sqrt q * Real.sin δ * Real.cos δ) / Complex.normSq D := by
    dsimp [phaseZ]
    change ((Complex.I * (Real.sqrt q * Real.sin δ : ℝ)) / D).im = _
    rw [Complex.div_im]
    have hre : D.re = Real.cos δ := by
      simp only [D, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    have himD : D.im = ρx * Real.sin δ := by
      simp only [D, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_add, one_mul, zero_mul]
    simp only [hre, himD, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, mul_zero]
    ring
  have hsin2 : Real.sqrt q * Real.sin δ * Real.cos δ =
      θ * ((if 2 * δ = 0 then 1 else Real.sin (2 * δ) / (2 * δ))) := by
    by_cases hδ0 : δ = 0
    · have hθ0 : θ = 0 := by
        have := congrArg (· * Real.sqrt q) hδ0
        dsimp [δ] at this
        rwa [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hq0).ne', zero_mul] at this
      simp [hδ0, hθ0]
    · have h2δ : 2 * δ ≠ 0 := mul_ne_zero two_ne_zero hδ0
      rw [if_neg h2δ, Real.sin_two_mul]
      have hθ : θ = Real.sqrt q * δ := by
        dsimp [δ]; rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq0).ne']
      rw [hθ]; field_simp [hδ0]
  let sfac := if 2 * δ = 0 then 1 else Real.sin (2 * δ) / (2 * δ)
  have hsfac_lo : 1 - (2 * B) ^ 2 / 6 ≤ sfac := by
    apply sin_div_ge (by positivity)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hsfac_le1 : sfac ≤ 1 := by
    dsimp [sfac]
    split_ifs with h0
    · exact le_rfl
    · have hdiv_le : |Real.sin (2 * δ) / (2 * δ)| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr h0)]; exact Real.abs_sin_le_abs
      exact (le_abs_self _).trans hdiv_le
  have hD_le1 : Complex.normSq D ≤ 1 := by
    rw [hDsq]; linarith [mul_nonneg hq0.le (sq_nonneg (Real.sin δ))]
  have hD_ge : 1 - B ^ 2 ≤ Complex.normSq D := by
    rw [hDsq]
    have hsin : Real.sin δ ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (Real.sin δ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans hδ) 2
    nlinarith [mul_le_mul hq1 hsin (sq_nonneg _) zero_le_one]
  refine ⟨sfac / Complex.normSq D, ?_, ?_, ?_⟩
  · have hsfac_nn : 0 ≤ sfac := by nlinarith [hsfac_lo, hB, le_trans (abs_nonneg δ) hδ]
    calc 1 - (2 * B) ^ 2 / 6 ≤ sfac := hsfac_lo
      _ ≤ sfac / Complex.normSq D := le_div_self hsfac_nn hD_pos hD_le1
  · exact div_le_div₀ zero_le_one hsfac_le1 h1mB hD_ge
  · rw [him, hsin2, mul_div_assoc]

private lemma prod_one_sub_sq_inv_le_exp {ι : Type*} (S : Finset ι) {x : ι → ℝ} {xmax : ℝ}
    (hx0 : ∀ k ∈ S, 0 ≤ x k) (hxmax : ∀ k ∈ S, x k ≤ xmax) (hxm1 : xmax < 1) :
    (∏ k ∈ S, (1 / (1 - x k)) ^ ((1 : ℝ) / 2)) ≤
      Real.exp ((∑ k ∈ S, x k) / (2 * (1 - xmax))) := by
  have h1mx : 0 < 1 - xmax := by linarith
  have hpt : ∀ k ∈ S, (1 / (1 - x k)) ^ ((1 : ℝ) / 2) ≤
      Real.exp (x k / (2 * (1 - xmax))) := by
    intro k hk
    have hxk_pos : 0 < 1 - x k := by linarith [hxmax k hk]
    have hle : 1 / (1 - x k) ≤ Real.exp (x k / (1 - xmax)) := by
      have h1 : 1 / (1 - x k) = 1 + x k / (1 - x k) := by field_simp [hxk_pos.ne']; ring
      have h2 : x k / (1 - x k) ≤ x k / (1 - xmax) :=
        div_le_div_of_nonneg_left (hx0 k hk) h1mx (by linarith [hxmax k hk])
      calc 1 / (1 - x k) = 1 + x k / (1 - x k) := h1
        _ ≤ 1 + x k / (1 - xmax) := by linarith
        _ ≤ Real.exp (x k / (1 - xmax)) := by linarith [Real.add_one_le_exp (x k / (1 - xmax))]
    have hrp := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hexp_half : Real.exp (x k / (1 - xmax)) ^ ((1 : ℝ) / 2) =
        Real.exp (x k / (2 * (1 - xmax))) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
        sq, ← Real.exp_add]
      congr 1; field_simp [h1mx.ne']; ring
    exact hrp.trans_eq hexp_half
  calc (∏ k ∈ S, (1 / (1 - x k)) ^ ((1 : ℝ) / 2))
      ≤ ∏ k ∈ S, Real.exp (x k / (2 * (1 - xmax))) :=
        prod_le_prod (fun k hk => Real.rpow_nonneg (div_nonneg zero_le_one (by linarith [hxmax k hk])) _) hpt
    _ = Real.exp (∑ k ∈ S, x k / (2 * (1 - xmax))) := (Real.exp_sum _ _).symm
    _ = Real.exp ((∑ k ∈ S, x k) / (2 * (1 - xmax))) := by rw [← sum_div]

/-! ### Complex Product `L^4` Martingale Lemma on `Fin n → Bool × Bool` -/

private noncomputable def muPair {n : ℕ} (q : ℝ) (x : Cube n) (k : Fin n) (w : Bool × Bool) : ℝ :=
  (1 / 2 : ℝ) * nuBit q (x k) w.2

private lemma muPair_nonneg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x : Cube n) (k : Fin n) (w : Bool × Bool) : 0 ≤ muPair q x k w := by
  unfold muPair; exact mul_nonneg (by norm_num) (nuBit_nonneg hq0 hq1 (x k) w.2)

private lemma muPair_sum {n : ℕ} (q : ℝ) (x : Cube n) (k : Fin n) :
    ∑ w : Bool × Bool, muPair q x k w = 1 := by
  unfold muPair
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_bool]
  linarith [nuBit_sum (q := q) (x k)]

private lemma prod_muPair_eq_expect_noiseKernel {n : ℕ} (q : ℝ) (x : Cube n)
    (g : Cube n → Cube n → ℝ) :
    ∑ ω : Fin n → Bool × Bool, (∏ k : Fin n, muPair q x k (ω k)) *
        g (fun k => (ω k).1) (fun k => (ω k).2) =
      expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * g s z) := by
  let e : (Fin n → Bool × Bool) ≃ Cube n × Cube n :=
    ⟨fun ω => (fun k => (ω k).1, fun k => (ω k).2),
     fun p k => (p.1 k, p.2 k),
     fun ω => rfl,
     fun p => by ext k <;> rfl⟩
  have hprod : ∀ p : Cube n × Cube n,
      (∏ k : Fin n, muPair q x k (p.1 k, p.2 k)) =
        (1 / 2 : ℝ) ^ n * noiseKernel (Real.sqrt (1 - q)) x p.2 := by
    intro p
    unfold muPair
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← noiseKernel_eq_prod_nuBit]
  calc ∑ ω : Fin n → Bool × Bool, (∏ k : Fin n, muPair q x k (ω k)) *
          g (fun k => (ω k).1) (fun k => (ω k).2)
      = ∑ p : Cube n × Cube n, (∏ k : Fin n, muPair q x k (p.1 k, p.2 k)) * g p.1 p.2 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ s : Cube n, ∑ z : Cube n, (1 / 2 : ℝ) ^ n * noiseKernel (Real.sqrt (1 - q)) x z * g s z := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun s _ => sum_congr rfl fun z _ => by rw [hprod (s, z)]
    _ = expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * g s z) := by
        unfold GrossLSICut.expect
        rw [sum_div]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_div]
        refine sum_congr rfl fun z _ => ?_
        rw [one_div, inv_pow]; ring

private lemma complex_norm_add_pow_four_expand (U V : ℂ) :
    ‖U + V‖ ^ 4 =
      ‖U‖ ^ 4 + 4 * ‖U‖ ^ 2 * (U * star V).re +
        (4 * ((U * star V).re) ^ 2 + 2 * ‖U‖ ^ 2 * ‖V‖ ^ 2) +
        4 * ‖V‖ ^ 2 * (U * star V).re + ‖V‖ ^ 4 := by
  have h1 : ‖U + V‖ ^ 2 = ‖U‖ ^ 2 + 2 * (U * star V).re + ‖V‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  calc ‖U + V‖ ^ 4 = (‖U + V‖ ^ 2) ^ 2 := by ring
    _ = (‖U‖ ^ 2 + 2 * (U * star V).re + ‖V‖ ^ 2) ^ 2 := by rw [h1]
    _ = _ := by ring

private lemma complex_re_mul_star_le (U V : ℂ) :
    |(U * star V).re| ≤ ‖U‖ * ‖V‖ := by
  calc |(U * star V).re| ≤ ‖U * star V‖ := Complex.abs_re_le_norm _
    _ = ‖U‖ * ‖star V‖ := norm_mul _ _
    _ = ‖U‖ * ‖V‖ := by simp

private lemma complex_one_add_L4_le {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ_nn : ∀ w, 0 ≤ μ w) (hμ_sum : ∑ w : Ω, μ w = 1)
    (Δ : Ω → ℂ) (hmean : ∑ w : Ω, μ w • Δ w = 0) :
    ∑ w : Ω, μ w * ‖1 + Δ w‖ ^ 4 ≤
      Real.exp (6 * (∑ w : Ω, μ w * ‖Δ w‖ ^ 2) + 4 * (∑ w : Ω, μ w * ‖Δ w‖ ^ 3) +
        (∑ w : Ω, μ w * ‖Δ w‖ ^ 4)) := by
  have hpt : ∀ w : Ω, ‖1 + Δ w‖ ^ 4 ≤
      1 + 4 * (Δ w).re + 6 * ‖Δ w‖ ^ 2 + 4 * ‖Δ w‖ ^ 3 + ‖Δ w‖ ^ 4 := by
    intro w
    have hexp := complex_norm_add_pow_four_expand 1 (Δ w)
    have hre1 : ((1 : ℂ) * star (Δ w)).re = (Δ w).re := by simp
    have h1n : ‖(1 : ℂ)‖ = 1 := norm_one
    rw [hre1, h1n] at hexp
    simp only [one_pow, mul_one, one_mul] at hexp
    have hre_sq : (Δ w).re ^ 2 ≤ ‖Δ w‖ ^ 2 := by
      have := Complex.abs_re_le_norm (Δ w)
      rw [← sq_abs (Δ w).re]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hre_abs : (Δ w).re ≤ ‖Δ w‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    have hcube : 4 * ‖Δ w‖ ^ 2 * (Δ w).re ≤ 4 * ‖Δ w‖ ^ 3 := by
      calc 4 * ‖Δ w‖ ^ 2 * (Δ w).re
          ≤ 4 * ‖Δ w‖ ^ 2 * ‖Δ w‖ := mul_le_mul_of_nonneg_left hre_abs (by positivity)
        _ = 4 * ‖Δ w‖ ^ 3 := by ring
    rw [hexp]
    linarith
  have hmean_re : ∑ w : Ω, μ w * (Δ w).re = 0 := by
    have := congrArg Complex.re hmean
    simpa [Complex.re_sum, Complex.real_smul] using this
  have hsum : ∑ w : Ω, μ w * ‖1 + Δ w‖ ^ 4 ≤
      1 + 6 * (∑ w : Ω, μ w * ‖Δ w‖ ^ 2) + 4 * (∑ w : Ω, μ w * ‖Δ w‖ ^ 3) +
        (∑ w : Ω, μ w * ‖Δ w‖ ^ 4) := by
    have hpull : ∀ (c : ℝ) (g : Ω → ℝ), ∑ w : Ω, μ w * (c * g w) = c * ∑ w : Ω, μ w * g w :=
      fun c g => by rw [mul_sum]; refine sum_congr rfl fun w _ => by ring
    calc ∑ w : Ω, μ w * ‖1 + Δ w‖ ^ 4
        ≤ ∑ w : Ω, μ w * (1 + 4 * (Δ w).re + 6 * ‖Δ w‖ ^ 2 + 4 * ‖Δ w‖ ^ 3 + ‖Δ w‖ ^ 4) :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) (hμ_nn w)
      _ = (∑ w : Ω, μ w) + 4 * (∑ w : Ω, μ w * (Δ w).re) +
            6 * (∑ w : Ω, μ w * ‖Δ w‖ ^ 2) + 4 * (∑ w : Ω, μ w * ‖Δ w‖ ^ 3) +
            (∑ w : Ω, μ w * ‖Δ w‖ ^ 4) := by
          simp_rw [mul_add, sum_add_distrib, mul_one, hpull]
      _ = _ := by rw [hμ_sum, hmean_re]; ring
  set X : ℝ := 6 * (∑ w : Ω, μ w * ‖Δ w‖ ^ 2) + 4 * (∑ w : Ω, μ w * ‖Δ w‖ ^ 3) +
    (∑ w : Ω, μ w * ‖Δ w‖ ^ 4)
  have hex := Real.add_one_le_exp X
  linarith

private lemma weighted_one_three_cs {n : ℕ} (p : (Fin n → Bool × Bool) → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (A B : (Fin n → Bool × Bool) → ℝ)
    (hA : ∀ ω, 0 ≤ A ω) (hB : ∀ ω, 0 ≤ B ω) :
    ∑ ω : Fin n → Bool × Bool, p ω * (A ω * B ω ^ 3) ≤
      (∑ ω : Fin n → Bool × Bool, p ω * A ω ^ 4) ^ ((1 : ℝ) / 4) *
        (∑ ω : Fin n → Bool × Bool, p ω * B ω ^ 4) ^ ((3 : ℝ) / 4) := by
  have h1 : ∀ ω, p ω * (A ω * B ω ^ 3) =
      ((p ω) ^ ((1 : ℝ) / 4) * A ω) * ((p ω) ^ ((3 : ℝ) / 4) * B ω ^ 3) := by
    intro ω
    calc p ω * (A ω * B ω ^ 3)
        = (p ω ^ ((1 : ℝ) / 4) * p ω ^ ((3 : ℝ) / 4)) * (A ω * B ω ^ 3) := by
          rw [← Real.rpow_add' (hp ω) (by norm_num : (1 : ℝ) / 4 + 3 / 4 ≠ 0)]
          norm_num
      _ = (p ω ^ ((1 : ℝ) / 4) * A ω) * (p ω ^ ((3 : ℝ) / 4) * B ω ^ 3) := by ring
  have hhold := finset_holder_rpow (univ : Finset (Fin n → Bool × Bool))
    (a := fun ω => p ω * A ω ^ 4) (b := fun ω => p ω * B ω ^ 4)
    (fun ω _ => mul_nonneg (hp ω) (pow_nonneg (hA ω) 4))
    (fun ω _ => mul_nonneg (hp ω) (pow_nonneg (hB ω) 4))
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1)
  have hL : ∑ ω : Fin n → Bool × Bool, p ω * (A ω * B ω ^ 3) =
      ∑ ω : Fin n → Bool × Bool, (p ω * A ω ^ 4) ^ ((1 : ℝ) / 4) *
        (p ω * B ω ^ 4) ^ (1 - (1 : ℝ) / 4) := by
    refine sum_congr rfl fun ω _ => ?_
    rw [h1 ω, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      Real.mul_rpow (hp ω) (pow_nonneg (hA ω) 4),
      Real.mul_rpow (hp ω) (pow_nonneg (hB ω) 4),
      ← Real.rpow_natCast (A ω) 4, ← Real.rpow_mul (hA ω),
      ← Real.rpow_natCast (B ω) 4, ← Real.rpow_mul (hB ω)]
    norm_num
  rw [hL]
  exact hhold.trans_eq (by rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num])

private lemma weighted_two_two_cs {n : ℕ} (p : (Fin n → Bool × Bool) → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (A B : (Fin n → Bool × Bool) → ℝ)
    (hA : ∀ ω, 0 ≤ A ω) (hB : ∀ ω, 0 ≤ B ω) :
    ∑ ω : Fin n → Bool × Bool, p ω * (A ω ^ 2 * B ω ^ 2) ≤
      Real.sqrt (∑ ω : Fin n → Bool × Bool, p ω * A ω ^ 4) *
        Real.sqrt (∑ ω : Fin n → Bool × Bool, p ω * B ω ^ 4) := by
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → Bool × Bool))
    (fun ω => Real.sqrt (p ω) * A ω ^ 2) (fun ω => Real.sqrt (p ω) * B ω ^ 2)
  have hL : ∑ ω : Fin n → Bool × Bool, (Real.sqrt (p ω) * A ω ^ 2) *
      (Real.sqrt (p ω) * B ω ^ 2) =
      ∑ ω : Fin n → Bool × Bool, p ω * (A ω ^ 2 * B ω ^ 2) := by
    refine sum_congr rfl fun ω _ => ?_
    rw [show (Real.sqrt (p ω) * A ω ^ 2) * (Real.sqrt (p ω) * B ω ^ 2) =
        Real.sqrt (p ω) ^ 2 * (A ω ^ 2 * B ω ^ 2) by ring, Real.sq_sqrt (hp ω)]
  have hR1 : ∑ ω : Fin n → Bool × Bool, (Real.sqrt (p ω) * A ω ^ 2) ^ 2 =
      ∑ ω : Fin n → Bool × Bool, p ω * A ω ^ 4 := by
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hp ω)]; ring
  have hR2 : ∑ ω : Fin n → Bool × Bool, (Real.sqrt (p ω) * B ω ^ 2) ^ 2 =
      ∑ ω : Fin n → Bool × Bool, p ω * B ω ^ 4 := by
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hp ω)]; ring
  rw [hL, hR1, hR2] at hcs
  have hsq := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_mul (sum_nonneg fun _ _ => mul_nonneg (hp _) (pow_nonneg (hA _) 4)),
    Real.sqrt_sq (sum_nonneg fun _ _ => mul_nonneg (hp _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))] at hsq
  exact hsq

private lemma prod_sub_one_L4_le {n : ℕ} (μ : Fin n → (Bool × Bool) → ℝ)
    (hμ_nn : ∀ k w, 0 ≤ μ k w) (hμ_sum : ∀ k, ∑ w : Bool × Bool, μ k w = 1)
    (Δ : Fin n → (Bool × Bool) → ℂ) (hmean : ∀ k, ∑ w : Bool × Bool, μ k w • Δ k w = 0)
    (S : Finset (Fin n)) {B4_ub B4_half B4_qtr e_l4 : ℝ}
    (hB4_nn : 0 ≤ B4_ub) (hB4_half : 0 ≤ B4_half) (hB4_qtr : 0 ≤ B4_qtr) (he_nn : 0 ≤ e_l4)
    (hB4_exp : Real.exp (∑ k ∈ S, (6 * (∑ w, μ k w * ‖Δ k w‖ ^ 2) +
        4 * (∑ w, μ k w * ‖Δ k w‖ ^ 3) + (∑ w, μ k w * ‖Δ k w‖ ^ 4))) ≤ B4_ub)
    (hhalf : B4_ub ≤ B4_half ^ 2) (hqtr : B4_ub ≤ B4_qtr ^ 4)
    (he_cert : ∑ k ∈ S, (6 * (∑ w, μ k w * ‖Δ k w‖ ^ 2) * B4_half * e_l4 ^ 2 +
        4 * (∑ w, μ k w * ‖Δ k w‖ ^ 3) * (B4_half * B4_qtr) * e_l4 +
        (∑ w, μ k w * ‖Δ k w‖ ^ 4) * B4_ub) ≤ e_l4 ^ 4) :
    ∑ ω : Fin n → Bool × Bool, (∏ k : Fin n, μ k (ω k)) *
        ‖(∏ k ∈ S, (1 + Δ k (ω k))) - 1‖ ^ 4 ≤ e_l4 ^ 4 := by
  let P : Finset (Fin n) → (Fin n → Bool × Bool) → ℂ := fun T ω => ∏ k ∈ T, (1 + Δ k (ω k))
  let D : Finset (Fin n) → (Fin n → Bool × Bool) → ℂ := fun T ω => P T ω - 1
  let μprod : (Fin n → Bool × Bool) → ℝ := fun ω => ∏ k : Fin n, μ k (ω k)
  have hμprod_nn : ∀ ω, 0 ≤ μprod ω := fun ω => prod_nonneg fun k _ => hμ_nn k (ω k)
  let s2 : Fin n → ℝ := fun k => ∑ w : Bool × Bool, μ k w * ‖Δ k w‖ ^ 2
  let s3 : Fin n → ℝ := fun k => ∑ w : Bool × Bool, μ k w * ‖Δ k w‖ ^ 3
  let s4 : Fin n → ℝ := fun k => ∑ w : Bool × Bool, μ k w * ‖Δ k w‖ ^ 4
  have hs2_nn : ∀ k, 0 ≤ s2 k := fun k => sum_nonneg fun w _ => mul_nonneg (hμ_nn k w) (sq_nonneg _)
  have hs3_nn : ∀ k, 0 ≤ s3 k := fun k => sum_nonneg fun w _ => mul_nonneg (hμ_nn k w) (pow_nonneg (norm_nonneg _) 3)
  have hs4_nn : ∀ k, 0 ≤ s4 k := fun k => sum_nonneg fun w _ => mul_nonneg (hμ_nn k w) (pow_nonneg (norm_nonneg _) 4)
  let cost : Fin n → ℝ := fun k =>
    6 * s2 k * B4_half * e_l4 ^ 2 + 4 * s3 k * (B4_half * B4_qtr) * e_l4 + s4 k * B4_ub
  have hcost_nn : ∀ k, 0 ≤ cost k := fun k => by
    have h1 := hs2_nn k; have h2 := hs3_nn k; have h3 := hs4_nn k
    dsimp [cost]; positivity
  have hP_L4 : ∀ T ⊆ S, ∑ ω : Fin n → Bool × Bool, μprod ω * ‖P T ω‖ ^ 4 ≤ B4_ub := by
    intro T hTS
    have hpow : ∀ ω, ‖P T ω‖ ^ 4 = ∏ k ∈ T, ‖1 + Δ k (ω k)‖ ^ 4 := fun ω => by
      dsimp [P]; rw [norm_prod, Finset.prod_pow]
    have hprod_id : ∑ ω : Fin n → Bool × Bool, μprod ω * (∏ k ∈ T, ‖1 + Δ k (ω k)‖ ^ 4) =
        ∏ k ∈ T, ∑ w : Bool × Bool, μ k w * ‖1 + Δ k w‖ ^ 4 := by
      let g : Fin n → (Bool × Bool) → ℝ := fun k w =>
        μ k w * (if k ∈ T then ‖1 + Δ k w‖ ^ 4 else 1)
      have hfac : (∑ ω : Fin n → Bool × Bool, ∏ k : Fin n, g k (ω k)) =
          ∏ k : Fin n, ∑ w : Bool × Bool, g k w := (Fintype.prod_sum g).symm
      have hL : ∑ ω : Fin n → Bool × Bool, ∏ k : Fin n, g k (ω k) =
          ∑ ω : Fin n → Bool × Bool, μprod ω * (∏ k ∈ T, ‖1 + Δ k (ω k)‖ ^ 4) := by
        refine sum_congr rfl fun ω _ => ?_
        dsimp [g, μprod]
        rw [prod_mul_distrib]
        congr 1
        rw [← prod_filter]
        refine prod_congr ?_ (fun k _ => rfl)
        ext k; simp
      have hR : ∏ k : Fin n, ∑ w : Bool × Bool, g k w =
          ∏ k ∈ T, ∑ w : Bool × Bool, μ k w * ‖1 + Δ k w‖ ^ 4 := by
        have hif : ∀ k : Fin n, ∑ w : Bool × Bool, g k w =
            if k ∈ T then ∑ w : Bool × Bool, μ k w * ‖1 + Δ k w‖ ^ 4 else 1 := by
          intro k
          split_ifs with hk
          · refine sum_congr rfl fun w _ => by simp [g, hk]
          · have h1 : ∀ w, g k w = μ k w := fun w => by simp [g, hk]
            simp_rw [h1, hμ_sum k]
        simp_rw [hif]
        rw [prod_ite, prod_const_one, mul_one]
        refine prod_congr ?_ (fun _ _ => rfl)
        ext k; simp
      rw [← hL, ← hR, hfac]
    have hL4_exp : ∑ ω : Fin n → Bool × Bool, μprod ω * ‖P T ω‖ ^ 4 ≤
        ∏ k ∈ T, Real.exp (6 * s2 k + 4 * s3 k + s4 k) := by
      simp_rw [hpow]
      rw [hprod_id]
      exact prod_le_prod (fun k _ => sum_nonneg fun w _ => mul_nonneg (hμ_nn k w) (pow_nonneg (norm_nonneg _) 4))
        fun k _ => complex_one_add_L4_le (μ k) (hμ_nn k) (hμ_sum k) (Δ k) (hmean k)
    refine hL4_exp.trans ?_
    rw [← Real.exp_sum]
    refine (Real.exp_le_exp.mpr ?_).trans hB4_exp
    exact sum_le_sum_of_subset_of_nonneg hTS fun k _ _ => by
      have h1 := hs2_nn k; have h2 := hs3_nn k; have h3 := hs4_nn k; linarith
  have hD_ind : ∀ T : Finset (Fin n), T ⊆ S →
      ∑ ω : Fin n → Bool × Bool, μprod ω * ‖D T ω‖ ^ 4 ≤ ∑ k ∈ T, cost k := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp [D, P]
    | @insert a T haT ih =>
      intro haTS
      have hTS : T ⊆ S := (subset_insert a T).trans haTS
      have haS : a ∈ S := haTS (mem_insert_self a T)
      have ihT : ∑ ω : Fin n → Bool × Bool, μprod ω * ‖D T ω‖ ^ 4 ≤ ∑ k ∈ T, cost k := ih hTS
      have hDT_le : ∑ ω : Fin n → Bool × Bool, μprod ω * ‖D T ω‖ ^ 4 ≤ e_l4 ^ 4 :=
        ihT.trans ((sum_le_sum_of_subset_of_nonneg hTS fun k _ _ => hcost_nn k).trans he_cert)
      have hPT_le : ∑ ω : Fin n → Bool × Bool, μprod ω * ‖P T ω‖ ^ 4 ≤ B4_ub := hP_L4 T hTS
      have hsplit_eq : ∀ ω : Fin n → Bool × Bool,
          D (insert a T) ω = D T ω + Δ a (ω a) * P T ω := fun ω => by
        dsimp [D, P]; rw [prod_insert haT]; ring
      have hstep_pt : ∀ ω : Fin n → Bool × Bool,
          ‖D (insert a T) ω‖ ^ 4 ≤ ‖D T ω‖ ^ 4 +
            4 * ‖D T ω‖ ^ 2 * (D T ω * star (Δ a (ω a) * P T ω)).re +
            6 * ‖D T ω‖ ^ 2 * ‖P T ω‖ ^ 2 * ‖Δ a (ω a)‖ ^ 2 +
            4 * ‖D T ω‖ * ‖P T ω‖ ^ 3 * ‖Δ a (ω a)‖ ^ 3 +
            ‖P T ω‖ ^ 4 * ‖Δ a (ω a)‖ ^ 4 := by
        intro ω
        rw [hsplit_eq ω]
        have hexp := complex_norm_add_pow_four_expand (D T ω) (Δ a (ω a) * P T ω)
        have hV : ‖Δ a (ω a) * P T ω‖ = ‖Δ a (ω a)‖ * ‖P T ω‖ := norm_mul _ _
        have hcs_re := complex_re_mul_star_le (D T ω) (Δ a (ω a) * P T ω)
        have hre2 : (D T ω * star (Δ a (ω a) * P T ω)).re ^ 2 ≤
            ‖D T ω‖ ^ 2 * ‖Δ a (ω a) * P T ω‖ ^ 2 := by
          rw [← sq_abs]
          calc |(D T ω * star (Δ a (ω a) * P T ω)).re| ^ 2
              ≤ (‖D T ω‖ * ‖Δ a (ω a) * P T ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs_re 2
            _ = _ := by ring
        have hre1 : (D T ω * star (Δ a (ω a) * P T ω)).re ≤
            ‖D T ω‖ * ‖Δ a (ω a) * P T ω‖ := (le_abs_self _).trans hcs_re
        rw [hexp]
        have hq2 : 4 * (D T ω * star (Δ a (ω a) * P T ω)).re ^ 2 +
            2 * ‖D T ω‖ ^ 2 * ‖Δ a (ω a) * P T ω‖ ^ 2 ≤
            6 * ‖D T ω‖ ^ 2 * ‖P T ω‖ ^ 2 * ‖Δ a (ω a)‖ ^ 2 := by
          rw [hV] at hre2 ⊢; linarith [hre2]
        have hq3 : 4 * ‖Δ a (ω a) * P T ω‖ ^ 2 * (D T ω * star (Δ a (ω a) * P T ω)).re ≤
            4 * ‖D T ω‖ * ‖P T ω‖ ^ 3 * ‖Δ a (ω a)‖ ^ 3 := by
          calc 4 * ‖Δ a (ω a) * P T ω‖ ^ 2 * (D T ω * star (Δ a (ω a) * P T ω)).re
              ≤ 4 * ‖Δ a (ω a) * P T ω‖ ^ 2 * (‖D T ω‖ * ‖Δ a (ω a) * P T ω‖) :=
                mul_le_mul_of_nonneg_left hre1 (by positivity)
            _ = 4 * ‖D T ω‖ * ‖P T ω‖ ^ 3 * ‖Δ a (ω a)‖ ^ 3 := by rw [hV]; ring
        have hq4 : ‖Δ a (ω a) * P T ω‖ ^ 4 = ‖P T ω‖ ^ 4 * ‖Δ a (ω a)‖ ^ 4 := by
          rw [hV]; ring
        linarith
      have hfactor : ∀ (Φ : (Fin n → Bool × Bool) → ℝ) (Ψ : (Bool × Bool) → ℝ),
          (∀ ω (w : Bool × Bool), Φ (Function.update ω a w) = Φ ω) →
          ∑ ω : Fin n → Bool × Bool, μprod ω * (Φ ω * Ψ (ω a)) =
            (∑ ω : Fin n → Bool × Bool, μprod ω * Φ ω) * (∑ w : Bool × Bool, μ a w * Ψ w) := by
        intro Φ Ψ hΦ_ind
        let Φ' : (Fin n → Bool × Bool) → ℝ := fun ω => Φ (Function.update ω a (false, false))
        have hΦ'_eq : ∀ ω, Φ' ω = Φ ω := fun ω => by
          have h1 := hΦ_ind (Function.update ω a (false, false)) (ω a)
          have hup : Function.update (Function.update ω a (false, false)) a (ω a) = ω := by
            funext k; by_cases hk : k = a <;> simp [hk]
          rw [hup] at h1; exact h1.symm
        have hsplit_w : ∀ w : Bool × Bool,
            ∑ ω : Fin n → Bool × Bool, (if ω a = w then μprod ω * Φ ω else 0) =
              μ a w * ∑ ω : Fin n → Bool × Bool, μprod ω * Φ ω := by
          intro w
          let f0 : (Fin n → Bool × Bool) → ℝ := fun ω =>
            (∏ k ∈ univ.erase a, μ k (ω k)) * Φ' ω
          have hL : ∑ ω : Fin n → Bool × Bool, (if ω a = w then μprod ω * Φ ω else 0) =
              μ a w * ∑ ω ∈ univ.filter (fun ω => ω a = w), f0 ω := by
            rw [← sum_filter, mul_sum]
            refine sum_congr rfl fun ω hω => ?_
            have hωa : ω a = w := (mem_filter.mp hω).2
            dsimp [f0, μprod]
            rw [← mul_prod_erase univ (fun k => μ k (ω k)) (mem_univ a), hωa, hΦ'_eq ω]; ring
          have hconst : ∀ w0 : Bool × Bool,
              ∑ ω ∈ univ.filter (fun ω => ω a = w0), f0 ω =
                ∑ ω ∈ univ.filter (fun ω => ω a = w), f0 ω := by
            intro w0
            refine sum_nbij (fun ω => Function.update ω a w) ?_ ?_ ?_ ?_
            · intro ω _; exact mem_filter.mpr ⟨mem_univ _, Function.update_self a w ω⟩
            · intro ω₁ hω₁ ω₂ hω₂ heq
              funext k; by_cases hk : k = a
              · rw [hk, (mem_filter.mp hω₁).2, (mem_filter.mp hω₂).2]
              · have := congrFun heq k; simpa [hk] using this
            · intro ω hω
              refine ⟨Function.update ω a w0, mem_filter.mpr ⟨mem_univ _, Function.update_self a w0 ω⟩, ?_⟩
              funext k; by_cases hk : k = a
              · rw [hk, (mem_filter.mp hω).2]; simp
              · simp [hk]
            · intro ω _; dsimp [f0, Φ']
              congr 1
              · refine prod_congr rfl fun k hk => by simp [(mem_erase.mp hk).1]
              · congr 1; funext k; by_cases hk : k = a <;> simp [hk]
          have htot : ∑ ω : Fin n → Bool × Bool, μprod ω * Φ ω =
              (∑ w0 : Bool × Bool, μ a w0) * ∑ ω ∈ univ.filter (fun ω => ω a = w), f0 ω := by
            have hpart : ∑ ω : Fin n → Bool × Bool, μprod ω * Φ ω =
                ∑ w0 : Bool × Bool, ∑ ω ∈ univ.filter (fun ω => ω a = w0), μprod ω * Φ ω := by
              rw [← sum_fiberwise univ (fun ω => ω a)]
            rw [hpart, sum_mul]
            refine sum_congr rfl fun w0 _ => ?_
            rw [← hconst w0, mul_sum]
            refine sum_congr rfl fun ω hω => ?_
            dsimp [f0, μprod]
            rw [← mul_prod_erase univ (fun k => μ k (ω k)) (mem_univ a),
              (mem_filter.mp hω).2, hΦ'_eq ω]; ring
          rw [hL, htot, hμ_sum a, one_mul]
        calc ∑ ω : Fin n → Bool × Bool, μprod ω * (Φ ω * Ψ (ω a))
            = ∑ w : Bool × Bool, ∑ ω : Fin n → Bool × Bool,
                if ω a = w then μprod ω * (Φ ω * Ψ (ω a)) else 0 := by
              rw [sum_comm]
              refine sum_congr rfl fun ω _ => by simp
          _ = ∑ w : Bool × Bool, Ψ w * ∑ ω : Fin n → Bool × Bool,
                if ω a = w then μprod ω * Φ ω else 0 := by
              refine sum_congr rfl fun w _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun ω _ => ?_
              split_ifs with h <;> simp [h]; ring
          _ = ∑ w : Bool × Bool, Ψ w * (μ a w * ∑ ω : Fin n → Bool × Bool, μprod ω * Φ ω) := by
              refine sum_congr rfl fun w _ => by rw [hsplit_w w]
          _ = (∑ ω : Fin n → Bool × Bool, μprod ω * Φ ω) * (∑ w : Bool × Bool, μ a w * Ψ w) := by
              rw [mul_sum]; refine sum_congr rfl fun w _ => by ring
      have hP_ind : ∀ ω w, P T (Function.update ω a w) = P T ω := fun ω w => by
        dsimp [P]; refine prod_congr rfl fun k hk => ?_
        have hka : k ≠ a := fun h => haT (h ▸ hk)
        simp [hka]
      have hD_indep : ∀ ω w, D T (Function.update ω a w) = D T ω := fun ω w => by
        dsimp [D]; rw [hP_ind ω w]
      have hlin_zero : ∑ ω : Fin n → Bool × Bool,
          μprod ω * (4 * ‖D T ω‖ ^ 2 * (D T ω * star (Δ a (ω a) * P T ω)).re) = 0 := by
        have hre_split : ∀ ω, 4 * ‖D T ω‖ ^ 2 * (D T ω * star (Δ a (ω a) * P T ω)).re =
            (4 * ‖D T ω‖ ^ 2 * (D T ω * star (P T ω)).re) * (Δ a (ω a)).re +
            (4 * ‖D T ω‖ ^ 2 * (D T ω * star (P T ω)).im) * (Δ a (ω a)).im := by
          intro ω
          have hc : (D T ω * star (Δ a (ω a) * P T ω)).re =
              (D T ω * star (P T ω)).re * (Δ a (ω a)).re +
              (D T ω * star (P T ω)).im * (Δ a (ω a)).im := by
            simp only [star_mul, Complex.mul_re, Complex.mul_im, Complex.star_def,
              Complex.conj_re, Complex.conj_im]
            ring
          rw [hc]; ring
        simp_rw [hre_split, mul_add, sum_add_distrib]
        rw [hfactor _ (fun w => (Δ a w).re) (fun ω w => by rw [hD_indep, hP_ind]),
          hfactor _ (fun w => (Δ a w).im) (fun ω w => by rw [hD_indep, hP_ind])]
        have hre0 : ∑ w : Bool × Bool, μ a w * (Δ a w).re = 0 := by
          have := congrArg Complex.re (hmean a)
          simpa [Complex.re_sum, Complex.real_smul] using this
        have him0 : ∑ w : Bool × Bool, μ a w * (Δ a w).im = 0 := by
          have := congrArg Complex.im (hmean a)
          simpa [Complex.im_sum, Complex.real_smul] using this
        rw [hre0, him0]; ring
      have h2_bound : ∑ ω : Fin n → Bool × Bool,
          μprod ω * (6 * ‖D T ω‖ ^ 2 * ‖P T ω‖ ^ 2 * ‖Δ a (ω a)‖ ^ 2) ≤
          6 * s2 a * B4_half * e_l4 ^ 2 := by
        change ∑ ω : Fin n → Bool × Bool,
            μprod ω * ((6 * ‖D T ω‖ ^ 2 * ‖P T ω‖ ^ 2) * ‖Δ a (ω a)‖ ^ 2) ≤ _
        rw [hfactor _ (fun w => ‖Δ a w‖ ^ 2) (fun ω w => by rw [hD_indep, hP_ind])]
        change (∑ ω : Fin n → Bool × Bool, μprod ω * (6 * ‖D T ω‖ ^ 2 * ‖P T ω‖ ^ 2)) * s2 a ≤ _
        have hcs := weighted_two_two_cs μprod hμprod_nn (fun ω => ‖D T ω‖) (fun ω => ‖P T ω‖)
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        have hD2 : Real.sqrt (∑ ω, μprod ω * ‖D T ω‖ ^ 4) ≤ e_l4 ^ 2 := by
          rw [← Real.sqrt_sq (sq_nonneg e_l4), show (e_l4 ^ 2) ^ 2 = e_l4 ^ 4 by ring]
          exact Real.sqrt_le_sqrt hDT_le
        have hP2 : Real.sqrt (∑ ω, μprod ω * ‖P T ω‖ ^ 4) ≤ B4_half := by
          rw [← Real.sqrt_sq hB4_half]
          exact Real.sqrt_le_sqrt (hPT_le.trans hhalf)
        have hsum_le : ∑ ω : Fin n → Bool × Bool, μprod ω * (6 * ‖D T ω‖ ^ 2 * ‖P T ω‖ ^ 2) ≤
            6 * e_l4 ^ 2 * B4_half := by
          have hpull : ∑ ω : Fin n → Bool × Bool, μprod ω * (6 * ‖D T ω‖ ^ 2 * ‖P T ω‖ ^ 2) =
              6 * ∑ ω : Fin n → Bool × Bool, μprod ω * (‖D T ω‖ ^ 2 * ‖P T ω‖ ^ 2) := by
            rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
          rw [hpull]
          calc 6 * ∑ ω, μprod ω * (‖D T ω‖ ^ 2 * ‖P T ω‖ ^ 2)
              ≤ 6 * (Real.sqrt (∑ ω, μprod ω * ‖D T ω‖ ^ 4) *
                  Real.sqrt (∑ ω, μprod ω * ‖P T ω‖ ^ 4)) :=
                mul_le_mul_of_nonneg_left hcs (by norm_num)
            _ ≤ 6 * (e_l4 ^ 2 * B4_half) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hD2 hP2 (Real.sqrt_nonneg _) (sq_nonneg _)) (by norm_num)
            _ = 6 * e_l4 ^ 2 * B4_half := by ring
        calc _ ≤ (6 * e_l4 ^ 2 * B4_half) * s2 a :=
              mul_le_mul_of_nonneg_right hsum_le (sum_nonneg fun _ _ => mul_nonneg (hμ_nn _ _) (sq_nonneg _))
          _ = 6 * s2 a * B4_half * e_l4 ^ 2 := by ring
      have h3_bound : ∑ ω : Fin n → Bool × Bool,
          μprod ω * (4 * ‖D T ω‖ * ‖P T ω‖ ^ 3 * ‖Δ a (ω a)‖ ^ 3) ≤
          4 * s3 a * (B4_half * B4_qtr) * e_l4 := by
        change ∑ ω : Fin n → Bool × Bool,
            μprod ω * ((4 * ‖D T ω‖ * ‖P T ω‖ ^ 3) * ‖Δ a (ω a)‖ ^ 3) ≤ _
        rw [hfactor _ (fun w => ‖Δ a w‖ ^ 3) (fun ω w => by rw [hD_indep, hP_ind])]
        change (∑ ω : Fin n → Bool × Bool, μprod ω * (4 * ‖D T ω‖ * ‖P T ω‖ ^ 3)) * s3 a ≤ _
        have hcs := weighted_one_three_cs μprod hμprod_nn (fun ω => ‖D T ω‖) (fun ω => ‖P T ω‖)
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        have hD1 : (∑ ω, μprod ω * ‖D T ω‖ ^ 4) ^ ((1 : ℝ) / 4) ≤ e_l4 := by
          have := Real.rpow_le_rpow (sum_nonneg fun _ _ => mul_nonneg (hμprod_nn _) (pow_nonneg (norm_nonneg _) 4))
            hDT_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rwa [← Real.rpow_natCast e_l4 4, ← Real.rpow_mul he_nn,
            show (4 : ℕ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at this
        have hP3 : (∑ ω, μprod ω * ‖P T ω‖ ^ 4) ^ ((3 : ℝ) / 4) ≤ B4_half * B4_qtr := by
          have hB_34 : B4_ub ^ ((3 : ℝ) / 4) ≤ B4_half * B4_qtr := by
            have h12 : B4_ub ^ ((1 : ℝ) / 2) ≤ B4_half := by
              have hr := Real.rpow_le_rpow hB4_nn hhalf (by norm_num : (0 : ℝ) ≤ 1 / 2)
              rwa [← Real.rpow_natCast B4_half 2, ← Real.rpow_mul hB4_half,
                show (2 : ℕ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at hr
            have h14 : B4_ub ^ ((1 : ℝ) / 4) ≤ B4_qtr := by
              have hr := Real.rpow_le_rpow hB4_nn hqtr (by norm_num : (0 : ℝ) ≤ 1 / 4)
              rwa [← Real.rpow_natCast B4_qtr 4, ← Real.rpow_mul hB4_qtr,
                show (4 : ℕ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hr
            rw [show (3 : ℝ) / 4 = 1 / 2 + 1 / 4 by norm_num,
              Real.rpow_add' hB4_nn (by norm_num)]
            exact mul_le_mul h12 h14 (Real.rpow_nonneg hB4_nn _) hB4_half
          exact (Real.rpow_le_rpow (sum_nonneg fun _ _ => mul_nonneg (hμprod_nn _) (pow_nonneg (norm_nonneg _) 4))
            hPT_le (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans hB_34
        have hsum_le : ∑ ω : Fin n → Bool × Bool, μprod ω * (4 * ‖D T ω‖ * ‖P T ω‖ ^ 3) ≤
            4 * e_l4 * (B4_half * B4_qtr) := by
          have hpull : ∑ ω : Fin n → Bool × Bool, μprod ω * (4 * ‖D T ω‖ * ‖P T ω‖ ^ 3) =
              4 * ∑ ω : Fin n → Bool × Bool, μprod ω * (‖D T ω‖ * ‖P T ω‖ ^ 3) := by
            rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
          rw [hpull]
          calc 4 * ∑ ω, μprod ω * (‖D T ω‖ * ‖P T ω‖ ^ 3)
              ≤ 4 * ((∑ ω, μprod ω * ‖D T ω‖ ^ 4) ^ ((1 : ℝ) / 4) *
                  (∑ ω, μprod ω * ‖P T ω‖ ^ 4) ^ ((3 : ℝ) / 4)) :=
                mul_le_mul_of_nonneg_left hcs (by norm_num)
            _ ≤ 4 * (e_l4 * (B4_half * B4_qtr)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hD1 hP3 (Real.rpow_nonneg (sum_nonneg fun _ _ =>
                    mul_nonneg (hμprod_nn _) (pow_nonneg (norm_nonneg _) 4)) _) he_nn) (by norm_num)
            _ = 4 * e_l4 * (B4_half * B4_qtr) := by ring
        calc _ ≤ (4 * e_l4 * (B4_half * B4_qtr)) * s3 a :=
              mul_le_mul_of_nonneg_right hsum_le (sum_nonneg fun _ _ => mul_nonneg (hμ_nn _ _) (pow_nonneg (norm_nonneg _) 3))
          _ = 4 * s3 a * (B4_half * B4_qtr) * e_l4 := by ring
      have h4_bound : ∑ ω : Fin n → Bool × Bool,
          μprod ω * (‖P T ω‖ ^ 4 * ‖Δ a (ω a)‖ ^ 4) ≤ s4 a * B4_ub := by
        rw [hfactor _ (fun w => ‖Δ a w‖ ^ 4) (fun ω w => hP_ind ω w ▸ rfl)]
        change (∑ ω, μprod ω * ‖P T ω‖ ^ 4) * s4 a ≤ _
        calc _ ≤ B4_ub * s4 a :=
              mul_le_mul_of_nonneg_right hPT_le (sum_nonneg fun _ _ => mul_nonneg (hμ_nn _ _) (pow_nonneg (norm_nonneg _) 4))
          _ = s4 a * B4_ub := mul_comm _ _
      calc ∑ ω : Fin n → Bool × Bool, μprod ω * ‖D (insert a T) ω‖ ^ 4
          ≤ ∑ ω, μprod ω * (‖D T ω‖ ^ 4 +
              4 * ‖D T ω‖ ^ 2 * (D T ω * star (Δ a (ω a) * P T ω)).re +
              6 * ‖D T ω‖ ^ 2 * ‖P T ω‖ ^ 2 * ‖Δ a (ω a)‖ ^ 2 +
              4 * ‖D T ω‖ * ‖P T ω‖ ^ 3 * ‖Δ a (ω a)‖ ^ 3 +
              ‖P T ω‖ ^ 4 * ‖Δ a (ω a)‖ ^ 4) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hstep_pt ω) (hμprod_nn ω)
        _ = (∑ ω, μprod ω * ‖D T ω‖ ^ 4) +
              (∑ ω, μprod ω * (4 * ‖D T ω‖ ^ 2 * (D T ω * star (Δ a (ω a) * P T ω)).re)) +
              (∑ ω, μprod ω * (6 * ‖D T ω‖ ^ 2 * ‖P T ω‖ ^ 2 * ‖Δ a (ω a)‖ ^ 2)) +
              (∑ ω, μprod ω * (4 * ‖D T ω‖ * ‖P T ω‖ ^ 3 * ‖Δ a (ω a)‖ ^ 3)) +
              (∑ ω, μprod ω * (‖P T ω‖ ^ 4 * ‖Δ a (ω a)‖ ^ 4)) := by
            simp_rw [mul_add, sum_add_distrib]
        _ ≤ (∑ k ∈ T, cost k) + 0 + 6 * s2 a * B4_half * e_l4 ^ 2 +
              4 * s3 a * (B4_half * B4_qtr) * e_l4 + s4 a * B4_ub := by
            linarith [ihT, hlin_zero, h2_bound, h3_bound, h4_bound]
        _ = (∑ k ∈ T, cost k) + cost a := by dsimp [cost]; ring
        _ = ∑ k ∈ insert a T, cost k := by rw [add_comm _ (cost a)]; exact (sum_insert haT).symm
  exact (hD_ind S Subset.rfl).trans he_cert

private lemma phiBit_abs_cube_sum_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (sx : Bool) :
    ∑ b : Bool, nuBit q sx b * |phiBit q sx b| ^ 3 ≤ 2 / Real.sqrt q := by
  set ρ : ℝ := Real.sqrt (1 - q)
  have h1mq : 0 ≤ 1 - q := by linarith
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_le1 : ρ ≤ 1 := by
    calc ρ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hρsq : ρ ^ 2 = 1 - q := Real.sq_sqrt h1mq
  have hsqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hterm : ∀ b : Bool, nuBit q sx b * |phiBit q sx b| ^ 3 =
      ((1 - bitSign b * bitSign sx * ρ) ^ 2) / (2 * Real.sqrt q) := by
    intro b
    have hdiff : |bitSign b - ρ * bitSign sx| = 1 - bitSign b * bitSign sx * ρ := by
      have hprod : (bitSign b - ρ * bitSign sx) = bitSign b * (1 - bitSign b * bitSign sx * ρ) := by
        have hbs : bitSign b ^ 2 = 1 := bitSign_sq b
        ring_nf; rw [hbs]; ring
      have h1m_nn : 0 ≤ 1 - bitSign b * bitSign sx * ρ := by
        have hle : bitSign b * bitSign sx * ρ ≤ 1 := by
          cases b <;> cases sx <;> simp [bitSign] <;> linarith
        linarith
      rw [hprod, abs_mul, abs_bitSign, one_mul, abs_of_nonneg h1m_nn]
    have hnu : nuBit q sx b = (1 + bitSign b * bitSign sx * ρ) / 2 := by
      cases b <;> cases sx <;> simp [nuBit, bitSign, ρ] <;> ring
    have hphi : |phiBit q sx b| = (1 - bitSign b * bitSign sx * ρ) / Real.sqrt q := by
      unfold phiBit
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), hdiff]
    rw [hnu, hphi, div_pow, show Real.sqrt q ^ 3 = Real.sqrt q * q by
      rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, hsqq]]
    have h1m_sq : (1 + bitSign b * bitSign sx * ρ) * (1 - bitSign b * bitSign sx * ρ) = q := by
      have hb2 : (bitSign b * bitSign sx) ^ 2 = 1 := by
        rw [mul_pow, bitSign_sq, bitSign_sq, mul_one]
      calc (1 + bitSign b * bitSign sx * ρ) * (1 - bitSign b * bitSign sx * ρ)
          = 1 - (bitSign b * bitSign sx) ^ 2 * ρ ^ 2 := by ring
        _ = 1 - 1 * (1 - q) := by rw [hb2, hρsq]
        _ = q := by ring
    have hq_ne : q ≠ 0 := hq0.ne'
    have hrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
    calc (1 + bitSign b * bitSign sx * ρ) / 2 *
          ((1 - bitSign b * bitSign sx * ρ) ^ 3 / (Real.sqrt q * q))
        = ((1 + bitSign b * bitSign sx * ρ) * (1 - bitSign b * bitSign sx * ρ)) *
            (1 - bitSign b * bitSign sx * ρ) ^ 2 / (2 * Real.sqrt q * q) := by ring
      _ = (q * (1 - bitSign b * bitSign sx * ρ) ^ 2) / (2 * Real.sqrt q * q) := by rw [h1m_sq]
      _ = (1 - bitSign b * bitSign sx * ρ) ^ 2 / (2 * Real.sqrt q) := by
          field_simp [hq_ne, hrt_ne]
  rw [Fintype.sum_bool, hterm false, hterm true]
  have hsum_num : (1 - bitSign true * bitSign sx * ρ) ^ 2 +
      (1 - bitSign false * bitSign sx * ρ) ^ 2 = 2 * (1 + ρ ^ 2) := by
    cases sx <;> simp [bitSign] <;> ring
  rw [← add_div, hsum_num, hρsq]
  calc 2 * (1 + (1 - q)) / (2 * Real.sqrt q)
      ≤ 2 / Real.sqrt q := by
        have hnum : 2 * (1 + (1 - q)) ≤ 2 * 2 := by linarith
        calc 2 * (1 + (1 - q)) / (2 * Real.sqrt q)
            ≤ (2 * 2) / (2 * Real.sqrt q) :=
              div_le_div_of_nonneg_right hnum (mul_nonneg (by norm_num) (Real.sqrt_nonneg q))
          _ = 2 / Real.sqrt q := by ring

private lemma phiBit_fourth_sum_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (sx : Bool) :
    ∑ b : Bool, nuBit q sx b * phiBit q sx b ^ 4 ≤ 4 / q := by
  set ρ : ℝ := Real.sqrt (1 - q)
  have h1mq : 0 ≤ 1 - q := by linarith
  have hρsq : ρ ^ 2 = 1 - q := Real.sq_sqrt h1mq
  have hsqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hterm : ∀ b : Bool, nuBit q sx b * phiBit q sx b ^ 4 =
      ((1 - bitSign b * bitSign sx * ρ) ^ 3) / (2 * q) := by
    intro b
    have hnu : nuBit q sx b = (1 + bitSign b * bitSign sx * ρ) / 2 := by
      cases b <;> cases sx <;> simp [nuBit, bitSign, ρ] <;> ring
    have hphi : phiBit q sx b ^ 4 = ((1 - bitSign b * bitSign sx * ρ) ^ 4) / (q ^ 2) := by
      unfold phiBit
      have hsq_eq : (bitSign b - ρ * bitSign sx) ^ 2 = (1 - bitSign b * bitSign sx * ρ) ^ 2 := by
        have hbs : bitSign b ^ 2 = 1 := bitSign_sq b
        calc (bitSign b - ρ * bitSign sx) ^ 2
            = bitSign b ^ 2 - 2 * bitSign b * bitSign sx * ρ + ρ ^ 2 * bitSign sx ^ 2 := by ring
          _ = 1 - 2 * (bitSign b * bitSign sx * ρ) + (bitSign b * bitSign sx * ρ) ^ 2 := by
              rw [hbs, mul_pow, mul_pow, hbs, bitSign_sq]; ring
          _ = (1 - bitSign b * bitSign sx * ρ) ^ 2 := by ring
      rw [div_pow, show (bitSign b - ρ * bitSign sx) ^ 4 = ((bitSign b - ρ * bitSign sx) ^ 2) ^ 2 by ring,
        hsq_eq, show Real.sqrt q ^ 4 = (Real.sqrt q ^ 2) ^ 2 by ring, hsqq]
      ring
    have h1m_sq : (1 + bitSign b * bitSign sx * ρ) * (1 - bitSign b * bitSign sx * ρ) = q := by
      have hb2 : (bitSign b * bitSign sx) ^ 2 = 1 := by
        rw [mul_pow, bitSign_sq, bitSign_sq, mul_one]
      calc (1 + bitSign b * bitSign sx * ρ) * (1 - bitSign b * bitSign sx * ρ)
          = 1 - (bitSign b * bitSign sx) ^ 2 * ρ ^ 2 := by ring
        _ = 1 - 1 * (1 - q) := by rw [hb2, hρsq]
        _ = q := by ring
    rw [hnu, hphi]
    have hq_ne : q ≠ 0 := hq0.ne'
    calc (1 + bitSign b * bitSign sx * ρ) / 2 * ((1 - bitSign b * bitSign sx * ρ) ^ 4 / q ^ 2)
        = ((1 + bitSign b * bitSign sx * ρ) * (1 - bitSign b * bitSign sx * ρ)) *
            (1 - bitSign b * bitSign sx * ρ) ^ 3 / (2 * q ^ 2) := by ring
      _ = (q * (1 - bitSign b * bitSign sx * ρ) ^ 3) / (2 * q ^ 2) := by rw [h1m_sq]
      _ = (1 - bitSign b * bitSign sx * ρ) ^ 3 / (2 * q) := by field_simp [hq_ne]
  rw [Fintype.sum_bool, hterm false, hterm true]
  have hsum_num : (1 - bitSign true * bitSign sx * ρ) ^ 3 +
      (1 - bitSign false * bitSign sx * ρ) ^ 3 = 2 * (1 + 3 * ρ ^ 2) := by
    cases sx <;> simp [bitSign] <;> ring
  rw [← add_div, hsum_num, hρsq]
  have hnum : 2 * (1 + 3 * (1 - q)) ≤ 2 * 4 := by linarith
  calc 2 * (1 + 3 * (1 - q)) / (2 * q)
      ≤ (2 * 4) / (2 * q) :=
        div_le_div_of_nonneg_right hnum (mul_nonneg (by norm_num) hq0.le)
    _ = 4 / q := by ring

/-! ### Representation & Sharp Single-Pair `(1/50, 3/5)` Phase-Riesz Bootstrap -/

private noncomputable def phaseU {n : ℕ} (q : ℝ) (x : Cube n) (θ : Fin n → Fin n → ℝ)
    (i : Fin n) (y : Cube n) : ℝ :=
  (∏ k ∈ univ.erase i, (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))).im

private noncomputable def phaseErrMat {n : ℕ} (q : ℝ) (x : Cube n) (τ f_lo : ℝ)
    (θ : Fin n → Fin n → ℝ) (s z : Cube n) : Mat n :=
  fun i j =>
    if i = j then 0
    else flagBiased s i j *
      (phaseZ q (x j) (θ i j) *
        ((∏ k ∈ beforeIdx i j,
            (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
              (phiBit q (x k) (z k) : ℂ))) - 1)).im / (τ * q ^ ((1 : ℝ) / 4) * f_lo)

private lemma phaseU_flip {n : ℕ} (q : ℝ) (x : Cube n) (θ : Fin n → Fin n → ℝ)
    (i : Fin n) (y : Cube n) :
    phaseU q x θ i (flipCoord y i) = phaseU q x θ i y := by
  dsimp [phaseU]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  have hki : k ≠ i := (mem_erase.mp hk).1
  simp [flipCoord, hki]

private lemma prod_one_add_phaseZ_norm_le {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (x : Cube n) (θ_row : Fin n → ℝ) (S : Finset (Fin n)) {α U_ub : ℝ} (hα_nn : 0 ≤ α)
    (hα : α < 1 / 2) (hθ_pt : ∀ k ∈ S, |θ_row k| ≤ α * Real.sqrt q)
    (hU_exp : Real.exp ((∑ k ∈ S, θ_row k ^ 2) / (2 * (1 - α ^ 2))) ≤ U_ub) (y : Cube n) :
    ‖∏ k ∈ S, (1 + phaseZ q (x k) (θ_row k) * (phiBit q (x k) (y k) : ℂ))‖ ≤ U_ub := by
  have hsqq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  have hδ : ∀ k ∈ S, |θ_row k / Real.sqrt q| ≤ α := fun k hk => by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr hq0)]
    exact hθ_pt k hk
  have hterm : ∀ k ∈ S, ‖1 + phaseZ q (x k) (θ_row k) * (phiBit q (x k) (y k) : ℂ)‖ =
      (1 / Complex.normSq (phaseC q (x k) (θ_row k))) ^ ((1 : ℝ) / 2) := by
    intro k hk
    have heq := phaseC_mul_one_add_phaseZ_eq_exp hq0 hq1 (x k) ((hδ k hk).trans hα.le) (y k)
    have hnorm := congrArg norm heq
    rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I] at hnorm
    have hc_pos : 0 < ‖phaseC q (x k) (θ_row k)‖ := by
      rw [norm_pos_iff]
      intro h0
      have hnsq : Complex.normSq (phaseC q (x k) (θ_row k)) = 0 := by
        rw [Complex.normSq_eq_norm_sq, h0]; simp
      have hge := phaseC_normSq_ge hq0 hq1 (x k) (hδ k hk)
      nlinarith
    have h1 : ‖1 + phaseZ q (x k) (θ_row k) * (phiBit q (x k) (y k) : ℂ)‖ =
        1 / ‖phaseC q (x k) (θ_row k)‖ := (eq_div_iff hc_pos.ne').mpr (by rw [mul_comm]; exact hnorm)
    rw [h1, Complex.normSq_eq_norm_sq, one_div, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_sq hc_pos.le, one_div]
  have hsin_sq : ∀ k ∈ S, q * Real.sin (θ_row k / Real.sqrt q) ^ 2 ≤ θ_row k ^ 2 := by
    intro k hk
    have h1 : Real.sin (θ_row k / Real.sqrt q) ^ 2 ≤ (θ_row k / Real.sqrt q) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (θ_row k / Real.sqrt q)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    calc q * Real.sin (θ_row k / Real.sqrt q) ^ 2
        ≤ q * (θ_row k / Real.sqrt q) ^ 2 := mul_le_mul_of_nonneg_left h1 hq0.le
      _ = θ_row k ^ 2 := by rw [div_pow, Real.sq_sqrt hq0.le]; field_simp [hq0.ne']
  have hxmax : ∀ k ∈ S, q * Real.sin (θ_row k / Real.sqrt q) ^ 2 ≤ α ^ 2 := fun k hk =>
    (hsin_sq k hk).trans (by
      rw [← sq_abs (θ_row k)]
      have : |θ_row k| ≤ α := (hθ_pt k hk).trans
        (mul_le_of_le_one_right hα_nn (Real.sqrt_le_one.mpr hq1))
      exact pow_le_pow_left₀ (abs_nonneg _) this 2)
  have hα2 : α ^ 2 < 1 := by nlinarith
  have hexp_sub := prod_one_sub_sq_inv_le_exp S
    (fun k _ => mul_nonneg hq0.le (sq_nonneg _)) hxmax hα2
  have hnsq_eq : ∀ k ∈ S, Complex.normSq (phaseC q (x k) (θ_row k)) =
      1 - q * Real.sin (θ_row k / Real.sqrt q) ^ 2 := fun k _ => phaseC_normSq hq0 hq1 (x k) (θ_row k)
  rw [norm_prod]
  calc ∏ k ∈ S, ‖1 + phaseZ q (x k) (θ_row k) * (phiBit q (x k) (y k) : ℂ)‖
      = ∏ k ∈ S, (1 / (1 - q * Real.sin (θ_row k / Real.sqrt q) ^ 2)) ^ ((1 : ℝ) / 2) := by
        refine prod_congr rfl fun k hk => ?_; rw [hterm k hk, hnsq_eq k hk]
    _ ≤ Real.exp ((∑ k ∈ S, q * Real.sin (θ_row k / Real.sqrt q) ^ 2) / (2 * (1 - α ^ 2))) := hexp_sub
    _ ≤ Real.exp ((∑ k ∈ S, θ_row k ^ 2) / (2 * (1 - α ^ 2))) := by
        refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sum_le_sum hsin_sq) ?_)
        linarith
    _ ≤ U_ub := hU_exp

private lemma prod_one_add_re_im_decomp {n : ℕ} (Z : Fin n → ℂ) (φ : Fin n → ℝ)
    (S : Finset (Fin n)) :
    (∏ k ∈ S, (1 + Z k * (φ k : ℂ))).im =
      ∑ j ∈ S, φ j * (Z j * ∏ k ∈ S.filter (· < j), (1 + Z k * (φ k : ℂ))).im := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert j S hj ih =>
    have hj' : j ∉ S := fun h => lt_irrefl _ (hj j h)
    have h1 : (insert j S).filter (· < j) = S := by
      rw [filter_insert, if_neg (lt_irrefl j)]
      exact filter_true_of_mem hj
    have h2 : ∀ k ∈ S, (insert j S).filter (· < k) = S.filter (· < k) := by
      intro k hk; rw [filter_insert, if_neg (not_lt.mpr (hj k hk).le)]
    rw [prod_insert hj', sum_insert hj', h1,
      sum_congr rfl (fun k (hk : k ∈ S) =>
        congrArg (fun A => φ k * (Z k * ∏ m ∈ A, (1 + Z m * (φ m : ℂ))).im) (h2 k hk)),
      ← ih]
    set P := ∏ m ∈ S, (1 + Z m * (φ m : ℂ))
    have hmul : ((1 + Z j * (φ j : ℂ)) * P).im =
        (1 + (Z j).re * φ j) * P.im + ((Z j).im * φ j) * P.re := by
      rw [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im]
      simp
    rw [hmul, Complex.mul_im]; ring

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

private lemma expect_flag_thin_prod_eq {n : ℕ} (Z : Fin n → ℂ) (φ : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) {S : Finset (Fin n)} (hi : i ∉ S) (hj : j ∉ S) :
    (∑ s : Cube n, (flagBiased s i j : ℂ) *
        (∏ k ∈ S, (1 + (if s k then 0 else (2 : ℂ) * Z k) * (φ k : ℂ)))) / (2 : ℂ) ^ n =
      (1 / 4 : ℂ) * ∏ k ∈ S, (1 + Z k * (φ k : ℂ)) := by
  let d : Fin n → Bool → ℂ := fun k bk =>
    if k = i ∨ k = j then (if bk then 1 else 0)
    else 1 + (if bk then 0 else (2 : ℂ) * Z k) * (φ k : ℂ)
  have h1 : ∀ s : Cube n, (flagBiased s i j : ℂ) *
      (∏ k ∈ S, (1 + (if s k then 0 else (2 : ℂ) * Z k) * (φ k : ℂ))) =
      ∏ k ∈ insert i (insert j S), d k (s k) := by
    intro s
    rw [prod_insert (by simp [hi, hij] : i ∉ insert j S), prod_insert hj, ← mul_assoc]
    congr 1
    · cases hi' : s i <;> cases hj' : s j <;> simp [flagBiased, d, hi', hj']
    · refine prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := fun h => hi (h ▸ hk)
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simp [d, hki, hkj]
  simp_rw [h1]
  have hfac := cmean_subprod_complex (insert i (insert j S)) d
  rw [hfac, prod_insert (by simp [hi, hij] : i ∉ insert j S), prod_insert hj, ← mul_assoc]
  congr 1
  · simp [d]; norm_num
  · refine prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    simp [d, hki, hkj]; ring

private lemma phase_mainRow_representation {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (x : Cube n) (f : Cube n → ℝ) (τ f_lo : ℝ) (hτ : 0 < τ) (hf_lo : 0 < f_lo)
    (b : Mat n) (hb_diag : ∀ i, b i i = 0)
    (hb_sign : ∀ i j, 0 ≤ b i j * biasedPair q x f i j)
    {B : ℝ} (hB : B < 1 / 2) (hf_lo_le : f_lo ≤ 1 - (2 * B) ^ 2 / 6)
    (hb_light : ∀ i j, |b i j| ≤ B / τ * q ^ ((1 : ℝ) / 4)) :
    let θ : Fin n → Fin n → ℝ := fun i k => τ * q ^ ((1 : ℝ) / 4) * b i k
    let E := phaseErrMat q x τ f_lo θ
    ∀ i : Fin n,
      (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (phiBit q (x i) (y i) * phaseU q x θ i y / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) * f y) ≥
        (∑ j : Fin n, b i j * biasedPair q x f i j) +
        4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          ∑ j : Fin n, E s z i j * biasedPair q x (RealBH234Unconditional.restrict f s z) i j) := by
  intro θ E i
  have hden_pos : 0 < τ * q ^ ((1 : ℝ) / 4) * f_lo :=
    mul_pos (mul_pos hτ (Real.rpow_pos_of_pos hq0 _)) hf_lo
  have hθ_δ : ∀ j, |θ i j / Real.sqrt q| ≤ B := by
    intro j
    have h1 : |b i j| ≤ B / τ * q ^ ((1 : ℝ) / 4) := hb_light i j
    have hq14 : q ^ ((1 : ℝ) / 4) * q ^ ((1 : ℝ) / 4) = Real.sqrt q := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0]; congr 1; norm_num
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr hq0)]
    dsimp [θ]
    rw [abs_mul, abs_mul, abs_of_nonneg hτ.le, abs_of_nonneg (Real.rpow_nonneg hq0.le _)]
    calc τ * q ^ ((1 : ℝ) / 4) * |b i j|
        ≤ τ * q ^ ((1 : ℝ) / 4) * (B / τ * q ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = B * (q ^ ((1 : ℝ) / 4) * q ^ ((1 : ℝ) / 4)) := by field_simp [hτ.ne']
      _ = B * Real.sqrt q := by rw [hq14]
  have hU_eq : ∀ y : Cube n,
      phaseU q x θ i y =
        ∑ j ∈ univ.erase i, phiBit q (x j) (y j) *
          (phaseZ q (x j) (θ i j) *
            ∏ k ∈ beforeIdx i j, (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))).im := by
    intro y
    dsimp [phaseU]
    rw [prod_one_add_re_im_decomp]
    have hbf : ∀ j : Fin n, (univ.erase i).filter (· < j) = beforeIdx i j := fun j => by
      unfold beforeIdx
      ext k; simp only [mem_filter, mem_erase, mem_univ, true_and]; tauto
    refine sum_congr rfl fun j _ => by rw [hbf j]
  have hsplit_j : ∀ y : Cube n,
      phiBit q (x i) (y i) * phaseU q x θ i y * f y =
        ∑ j ∈ univ.erase i,
          ((phaseZ q (x j) (θ i j)).im * (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y +
            (phaseZ q (x j) (θ i j) * ((∏ k ∈ beforeIdx i j,
              (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))) - 1)).im *
                (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y) := by
    intro y
    rw [hU_eq y, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    set P := ∏ k ∈ beforeIdx i j, (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))
    have him : (phaseZ q (x j) (θ i j) * P).im =
        (phaseZ q (x j) (θ i j)).im + (phaseZ q (x j) (θ i j) * (P - 1)).im := by
      have hsub : phaseZ q (x j) (θ i j) * P =
          phaseZ q (x j) (θ i j) + phaseZ q (x j) (θ i j) * (P - 1) := by ring
      rw [hsub, Complex.add_im]
    rw [him]; ring
  have hmain_ge : ∑ j ∈ univ.erase i,
      (phaseZ q (x j) (θ i j)).im *
        (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y) ≥
      (τ * q ^ ((1 : ℝ) / 4) * f_lo) * ∑ j : Fin n, b i j * biasedPair q x f i j := by
    have hS : ∀ j ∈ univ.erase i,
        (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y) = biasedPair q x f i j := by
      intro j hj
      have hij : i ≠ j := (mem_erase.mp hj).1.symm
      unfold biasedPair
      rw [if_neg hij]
      unfold biasedFourierCoeff biasedWalsh
      refine sum_congr rfl fun y _ => ?_
      rw [prod_pair hij]; simp [phiBit]; ring
    have hterm_ge : ∀ j ∈ univ.erase i,
        (phaseZ q (x j) (θ i j)).im * biasedPair q x f i j ≥
          (τ * q ^ ((1 : ℝ) / 4) * f_lo) * (b i j * biasedPair q x f i j) := by
      intro j _
      rcases phaseZ_im_eq_and_sign hq0 hq1 (x j) (hθ_δ j) hB with ⟨g, hg_lo, _, him⟩
      rw [him]
      have hpos_prod : 0 ≤ (θ i j) * biasedPair q x f i j := by
        dsimp [θ]
        rw [mul_assoc]
        exact mul_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg hq0.le _)) (hb_sign i j)
      have hge : θ i j * g * biasedPair q x f i j ≥ θ i j * f_lo * biasedPair q x f i j := by
        have h1 : (g - f_lo) * (θ i j * biasedPair q x f i j) ≥ 0 :=
          mul_nonneg (by linarith) hpos_prod
        linarith
      dsimp [θ] at hge
      linarith [hge]
    calc ∑ j ∈ univ.erase i, (phaseZ q (x j) (θ i j)).im *
            (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
              (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y)
        = ∑ j ∈ univ.erase i, (phaseZ q (x j) (θ i j)).im * biasedPair q x f i j :=
          sum_congr rfl fun j hj => by rw [hS j hj]
      _ ≥ ∑ j ∈ univ.erase i, (τ * q ^ ((1 : ℝ) / 4) * f_lo) * (b i j * biasedPair q x f i j) :=
          sum_le_sum hterm_ge
      _ = (τ * q ^ ((1 : ℝ) / 4) * f_lo) * ∑ j ∈ univ.erase i, b i j * biasedPair q x f i j := by
          rw [← mul_sum]
      _ = (τ * q ^ ((1 : ℝ) / 4) * f_lo) * ∑ j : Fin n, b i j * biasedPair q x f i j := by
          congr 1
          rw [← add_sum_erase univ (fun j => b i j * biasedPair q x f i j) (mem_univ i),
            hb_diag i, zero_mul, zero_add]
  have herr_eq : ∀ j ∈ univ.erase i,
      (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
        (phaseZ q (x j) (θ i j) * ((∏ k ∈ beforeIdx i j,
          (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))) - 1)).im *
          (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y) =
      (τ * q ^ ((1 : ℝ) / 4) * f_lo) * (4 * expect (fun s => ∑ z : Cube n,
        noiseKernel (Real.sqrt (1 - q)) x z * E s z i j * biasedPair q x (restrict f s z) i j)) := by
    intro j hj
    have hij : i ≠ j := (mem_erase.mp hj).1.symm
    let Ej : Cube n → Cube n → ℝ := fun s z =>
      flagBiased s i j * (phaseZ q (x j) (θ i j) * ((∏ k ∈ beforeIdx i j,
        (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
          (phiBit q (x k) (z k) : ℂ))) - 1)).im
    have hE_eq : ∀ s z, (τ * q ^ ((1 : ℝ) / 4) * f_lo) * E s z i j = Ej s z := by
      intro s z; dsimp [E, phaseErrMat, Ej]; rw [if_neg hij]
      field_simp [hden_pos.ne']
    have hEj_blend : ∀ s z y : Cube n,
        Ej s z * (phiBit q (x i) (y i) * phiBit q (x j) (y j)) =
          Ej s (blend s z y) * (phiBit q (x i) (blend s z y i) * phiBit q (x j) (blend s z y j)) := by
      intro s z y
      dsimp [Ej]
      have hprod_eq : ∏ k ∈ beforeIdx i j,
            (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
              (phiBit q (x k) (blend s z y k) : ℂ)) =
          ∏ k ∈ beforeIdx i j,
            (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
              (phiBit q (x k) (z k) : ℂ)) := by
        refine prod_congr rfl fun k _ => ?_
        cases hsk : s k <;> simp [blend, hsk]
      rw [hprod_eq]
      cases hsi : s i <;> cases hsj : s j <;> simp [flagBiased, blend, hsi, hsj]
    have hinner_blend : ∀ s z : Cube n,
        Ej s z * biasedPair q x (RealBH234Unconditional.restrict f s z) i j =
          ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            (Ej s (blend s z y) * (phiBit q (x i) (blend s z y i) * phiBit q (x j) (blend s z y j)) *
              f (blend s z y)) := by
      intro s z
      unfold biasedPair biasedFourierCoeff biasedWalsh RealBH234Unconditional.restrict
      rw [if_neg hij, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [prod_pair hij]
      have h2 := hEj_blend s z y
      calc Ej s z * (noiseKernel (Real.sqrt (1 - q)) x y * f (blend s z y) *
              (phiBit q (x i) (y i) * phiBit q (x j) (y j)))
          = noiseKernel (Real.sqrt (1 - q)) x y *
              (Ej s z * (phiBit q (x i) (y i) * phiBit q (x j) (y j))) * f (blend s z y) := by ring
        _ = noiseKernel (Real.sqrt (1 - q)) x y *
              (Ej s (blend s z y) * (phiBit q (x i) (blend s z y i) * phiBit q (x j) (blend s z y j)) *
                f (blend s z y)) := by rw [h2]; ring
    have hlaw : ∀ s : Cube n,
        (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          (Ej s z * biasedPair q x (RealBH234Unconditional.restrict f s z) i j)) =
        ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (Ej s y * (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y) := by
      intro s
      simp_rw [hinner_blend s]
      exact biased_blend_law q x s (fun u => Ej s u * (phiBit q (x i) (u i) * phiBit q (x j) (u j)) * f u)
    have hex_Ej : ∀ y : Cube n, expect (fun s => Ej s y) = (1 / 4 : ℝ) *
        (phaseZ q (x j) (θ i j) * ((∏ k ∈ beforeIdx i j,
          (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))) - 1)).im := by
      intro y
      have h1 := expect_flag_thin_prod_eq (fun k => phaseZ q (x k) (θ i k))
        (fun k => phiBit q (x k) (y k)) hij (beforeIdx_out i j).1 (beforeIdx_out i j).2
      have h2 := expect_flag_thin_prod_eq (fun k => phaseZ q (x k) (θ i k))
        (fun k => phiBit q (x k) (y k)) hij (S := ∅) (notMem_empty _) (notMem_empty _)
      have hcre : ∀ g : Cube n → ℂ,
          expect (fun s => (g s).im) =
            ((∑ s : Cube n, g s) / (2 : ℂ) ^ n).im := by
        intro g
        unfold GrossLSICut.expect
        rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_pow,
          Complex.div_ofReal_im, Complex.im_sum]
      have hprod_diff : expect (fun s : Cube n => flagBiased s i j *
            (phaseZ q (x j) (θ i j) * ((∏ k ∈ beforeIdx i j,
              (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                (phiBit q (x k) (y k) : ℂ))) - 1)).im) =
          ((∑ s : Cube n, (flagBiased s i j : ℂ) * (phaseZ q (x j) (θ i j) *
              ((∏ k ∈ beforeIdx i j,
                (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                  (phiBit q (x k) (y k) : ℂ))) - 1))) / (2 : ℂ) ^ n).im := by
        have h := hcre (fun s => (flagBiased s i j : ℂ) * (phaseZ q (x j) (θ i j) *
          ((∏ k ∈ beforeIdx i j,
            (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
              (phiBit q (x k) (y k) : ℂ))) - 1)))
        simpa [Complex.mul_im] using h
      dsimp [Ej]
      rw [hprod_diff]
      have hsub_c : (∑ s : Cube n, (flagBiased s i j : ℂ) * (phaseZ q (x j) (θ i j) *
            ((∏ k ∈ beforeIdx i j,
              (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                (phiBit q (x k) (y k) : ℂ))) - 1))) / (2 : ℂ) ^ n =
          phaseZ q (x j) (θ i j) *
            ((∑ s : Cube n, (flagBiased s i j : ℂ) *
              (∏ k ∈ beforeIdx i j,
                (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                  (phiBit q (x k) (y k) : ℂ)))) / (2 : ℂ) ^ n -
            (∑ s : Cube n, (flagBiased s i j : ℂ) *
              (∏ k ∈ (∅ : Finset (Fin n)),
                (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                  (phiBit q (x k) (y k) : ℂ)))) / (2 : ℂ) ^ n) := by
        simp only [prod_empty, mul_one]
        have hlhs : (∑ s : Cube n, (flagBiased s i j : ℂ) * (phaseZ q (x j) (θ i j) *
              ((∏ k ∈ beforeIdx i j,
                (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                  (phiBit q (x k) (y k) : ℂ))) - 1))) / (2 : ℂ) ^ n =
            phaseZ q (x j) (θ i j) *
              (((∑ s : Cube n, (flagBiased s i j : ℂ) *
                ∏ k ∈ beforeIdx i j,
                  (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                    (phiBit q (x k) (y k) : ℂ))) -
                (∑ s : Cube n, (flagBiased s i j : ℂ))) / (2 : ℂ) ^ n) := by
          have hpull : ∑ s : Cube n, (flagBiased s i j : ℂ) * (phaseZ q (x j) (θ i j) *
                ((∏ k ∈ beforeIdx i j,
                  (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                    (phiBit q (x k) (y k) : ℂ))) - 1)) =
              phaseZ q (x j) (θ i j) * ∑ s : Cube n, ((flagBiased s i j : ℂ) *
                (∏ k ∈ beforeIdx i j,
                  (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                    (phiBit q (x k) (y k) : ℂ))) - (flagBiased s i j : ℂ)) := by
            rw [mul_sum]; refine sum_congr rfl fun s _ => by ring
          rw [hpull, sum_sub_distrib, mul_div_assoc']
        rw [hlhs, sub_div]
      rw [hsub_c, h1, h2]
      have hc2' : (1 / 4 : ℂ) * ∏ k ∈ (∅ : Finset (Fin n)),
            (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ)) = (1 / 4 : ℂ) := by
        simp
      rw [hc2', show phaseZ q (x j) (θ i j) *
            ((1 / 4 : ℂ) * (∏ k ∈ beforeIdx i j,
              (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))) - (1 / 4 : ℂ)) =
          ((1 / 4 : ℝ) : ℂ) * (phaseZ q (x j) (θ i j) * ((∏ k ∈ beforeIdx i j,
            (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))) - 1)) by push_cast; ring]
      simp [Complex.mul_im]
    calc ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            (phaseZ q (x j) (θ i j) * ((∏ k ∈ beforeIdx i j,
              (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))) - 1)).im *
              (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y
        = 4 * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            expect (fun s => Ej s y) * (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y := by
          rw [mul_sum]; refine sum_congr rfl fun y _ => ?_; rw [hex_Ej y]; ring
      _ = 4 * expect (fun s => ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            (Ej s y * (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y)) := by
          congr 1; simp_rw [← expect_const_mul, ← expect_mul_const, expect_sum]
          refine sum_congr rfl fun y _ => expect_congr fun s => by ring
      _ = 4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            (Ej s z * biasedPair q x (RealBH234Unconditional.restrict f s z) i j)) := by
          congr 1; exact expect_congr fun s => (hlaw s).symm
      _ = (τ * q ^ ((1 : ℝ) / 4) * f_lo) * (4 * expect (fun s => ∑ z : Cube n,
            noiseKernel (Real.sqrt (1 - q)) x z * E s z i j *
              biasedPair q x (RealBH234Unconditional.restrict f s z) i j)) := by
          rw [← mul_assoc (τ * q ^ ((1 : ℝ) / 4) * f_lo) 4, mul_comm (τ * q ^ ((1 : ℝ) / 4) * f_lo) 4,
            mul_assoc 4]
          conv_rhs => rw [← expect_const_mul]
          congr 1; refine expect_congr fun s => ?_
          rw [mul_sum]; refine sum_congr rfl fun z _ => ?_
          rw [← hE_eq s z]
          ring
  have hL_split : (τ * q ^ ((1 : ℝ) / 4) * f_lo) *
      ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
        (phiBit q (x i) (y i) * phaseU q x θ i y / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) * f y =
      (∑ j ∈ univ.erase i, (phaseZ q (x j) (θ i j)).im *
        (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y)) +
      (∑ j ∈ univ.erase i, ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
        (phaseZ q (x j) (θ i j) * ((∏ k ∈ beforeIdx i j,
          (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))) - 1)).im *
          (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y) := by
    have hL1 : (τ * q ^ ((1 : ℝ) / 4) * f_lo) *
        ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (phiBit q (x i) (y i) * phaseU q x θ i y / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) * f y =
        ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (phiBit q (x i) (y i) * phaseU q x θ i y * f y) := by
      rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
      field_simp [hden_pos.ne']
    rw [hL1]
    have hL2 : ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (phiBit q (x i) (y i) * phaseU q x θ i y * f y) =
        ∑ j ∈ univ.erase i, ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          ((phaseZ q (x j) (θ i j)).im * (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y +
          (phaseZ q (x j) (θ i j) * ((∏ k ∈ beforeIdx i j,
            (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))) - 1)).im *
              (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y) := by
      calc ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
              (phiBit q (x i) (y i) * phaseU q x θ i y * f y)
          = ∑ y : Cube n, ∑ j ∈ univ.erase i, noiseKernel (Real.sqrt (1 - q)) x y *
              ((phaseZ q (x j) (θ i j)).im * (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y +
              (phaseZ q (x j) (θ i j) * ((∏ k ∈ beforeIdx i j,
                (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))) - 1)).im *
                  (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y) := by
            refine sum_congr rfl fun y _ => ?_
            rw [hsplit_j y, mul_sum]
        _ = _ := sum_comm
    rw [hL2]
    have hadd : ∑ j ∈ univ.erase i, ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          ((phaseZ q (x j) (θ i j)).im * (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y +
          (phaseZ q (x j) (θ i j) * ((∏ k ∈ beforeIdx i j,
            (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))) - 1)).im *
              (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y) =
        (∑ j ∈ univ.erase i, (phaseZ q (x j) (θ i j)).im *
          (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y)) +
        (∑ j ∈ univ.erase i, ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (phaseZ q (x j) (θ i j) * ((∏ k ∈ beforeIdx i j,
            (1 + phaseZ q (x k) (θ i k) * (phiBit q (x k) (y k) : ℂ))) - 1)).im *
            (phiBit q (x i) (y i) * phiBit q (x j) (y j)) * f y) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => by ring
    exact hadd
  have hR_sum : (∑ j ∈ univ.erase i, (τ * q ^ ((1 : ℝ) / 4) * f_lo) * (4 * expect (fun s =>
        ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * E s z i j *
          biasedPair q x (RealBH234Unconditional.restrict f s z) i j))) =
      (τ * q ^ ((1 : ℝ) / 4) * f_lo) * (4 * expect (fun s => ∑ z : Cube n,
        noiseKernel (Real.sqrt (1 - q)) x z *
          ∑ j : Fin n, E s z i j * biasedPair q x (RealBH234Unconditional.restrict f s z) i j)) := by
    have hdiag_E : ∀ s z, E s z i i = 0 := fun s z => by simp [E, phaseErrMat]
    rw [← mul_sum, ← mul_sum, ← expect_sum]
    congr 1; congr 1; refine expect_congr fun s => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum, ← add_sum_erase univ (fun j => noiseKernel (Real.sqrt (1 - q)) x z *
        (E s z i j * biasedPair q x (RealBH234Unconditional.restrict f s z) i j)) (mem_univ i),
      hdiag_E s z, zero_mul, mul_zero, zero_add]
    refine sum_congr rfl fun j _ => by ring
  have hge_tot : (τ * q ^ ((1 : ℝ) / 4) * f_lo) *
      ((∑ j : Fin n, b i j * biasedPair q x f i j) +
        4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          ∑ j : Fin n, E s z i j * biasedPair q x (RealBH234Unconditional.restrict f s z) i j)) ≤
      (τ * q ^ ((1 : ℝ) / 4) * f_lo) *
        ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (phiBit q (x i) (y i) * phaseU q x θ i y / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) * f y := by
    rw [hL_split, sum_congr rfl herr_eq, mul_add, ← hR_sum]
    linarith [hmain_ge]
  exact le_of_mul_le_mul_left hge_tot hden_pos

private lemma exp_bound_rat {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 0 < n) :
    Real.exp x ≤ (∑ k ∈ range n, x ^ k / (k.factorial : ℝ)) +
      x ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := by
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) hn
  have h1 := (abs_sub_le_iff.mp hb).1
  rw [abs_of_nonneg hx0] at h1
  push_cast at h1
  linarith

private lemma phase_Eij_L4_le {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : Cube n)
    (b : Mat n) (hb_row : ∀ i, ∑ k : Fin n, b i k ^ 2 ≤ 1)
    (i j : Fin n) (_hij : i ≠ j) :
    let α : ℝ := 1 / 50
    let lam : ℝ := 3 / 5
    let τ : ℝ := α / lam
    let bL : Mat n := fun u v => if |b u v| ≤ lam * q ^ ((1 : ℝ) / 4) then b u v else 0
    let θ : Fin n → Fin n → ℝ := fun u v => τ * q ^ ((1 : ℝ) / 4) * bL u v
    let e_l4 : ℝ := 8699 / 62500
    expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
        ‖(∏ k ∈ beforeIdx i j,
          (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
            (phiBit q (x k) (z k) : ℂ))) - 1‖ ^ 4) ≤ e_l4 ^ 4 := by
  intro α lam τ bL θ e_l4
  let Mz : ℝ := 1000801 / 1000000
  let B4_ub : ℝ := 507091 / 500000
  let B4_half : ℝ := 1007067 / 1000000
  let B4_qtr : ℝ := 1003527 / 1000000
  have hα_nn : 0 ≤ α := by dsimp [α]; norm_num
  have hτ_pos : 0 < τ := by dsimp [τ, α, lam]; norm_num
  have hMz_nn : 0 ≤ Mz := by dsimp [Mz]; norm_num
  have hMz_sq : 1 / (1 - α ^ 2) ≤ Mz ^ 2 := by dsimp [α, Mz]; norm_num
  have hθ_pt : ∀ k : Fin n, |θ i k| ≤ α * Real.sqrt q := by
    intro k
    have hbL_le : |bL i k| ≤ lam * q ^ ((1 : ℝ) / 4) := by
      dsimp [bL]; split_ifs with h
      · exact h
      · simp; exact mul_nonneg (by dsimp [lam]; norm_num) (Real.rpow_nonneg hq0.le _)
    have hq14 : q ^ ((1 : ℝ) / 4) * q ^ ((1 : ℝ) / 4) = Real.sqrt q := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0]; congr 1; norm_num
    dsimp [θ]
    rw [abs_mul, abs_mul, abs_of_nonneg hτ_pos.le, abs_of_nonneg (Real.rpow_nonneg hq0.le _)]
    calc τ * q ^ ((1 : ℝ) / 4) * |bL i k|
        ≤ τ * q ^ ((1 : ℝ) / 4) * (lam * q ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hbL_le (by positivity)
      _ = (τ * lam) * (q ^ ((1 : ℝ) / 4) * q ^ ((1 : ℝ) / 4)) := by ring
      _ = α * Real.sqrt q := by rw [hq14]; dsimp [τ, α, lam]; ring
  have hθ_sq_sum : ∑ k : Fin n, θ i k ^ 2 ≤ τ ^ 2 * Real.sqrt q := by
    have hpt : ∀ k : Fin n, θ i k ^ 2 ≤ (τ ^ 2 * Real.sqrt q) * b i k ^ 2 := by
      intro k
      have hq14 : (q ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt q := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hq0.le]; congr 1; norm_num
      have hbL2 : bL i k ^ 2 ≤ b i k ^ 2 := by
        dsimp [bL]; split_ifs
        · exact le_rfl
        · simp; positivity
      calc θ i k ^ 2 = τ ^ 2 * (q ^ ((1 : ℝ) / 4)) ^ 2 * bL i k ^ 2 := by dsimp [θ]; ring
        _ = (τ ^ 2 * Real.sqrt q) * bL i k ^ 2 := by rw [hq14]
        _ ≤ (τ ^ 2 * Real.sqrt q) * b i k ^ 2 := mul_le_mul_of_nonneg_left hbL2 (by positivity)
    calc ∑ k : Fin n, θ i k ^ 2
        ≤ ∑ k : Fin n, (τ ^ 2 * Real.sqrt q) * b i k ^ 2 := sum_le_sum fun k _ => hpt k
      _ = (τ ^ 2 * Real.sqrt q) * ∑ k : Fin n, b i k ^ 2 := (mul_sum _ _ _).symm
      _ ≤ (τ ^ 2 * Real.sqrt q) * 1 := mul_le_mul_of_nonneg_left (hb_row i) (by positivity)
      _ = τ ^ 2 * Real.sqrt q := mul_one _
  let μ : Fin n → (Bool × Bool) → ℝ := muPair q x
  let Δ : Fin n → (Bool × Bool) → ℂ := fun k w =>
    (if w.1 then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) * (phiBit q (x k) w.2 : ℂ)
  have hmean : ∀ k : Fin n, ∑ w : Bool × Bool, μ k w • Δ k w = 0 := by
    intro k
    have hphi0 : ∑ z : Bool, (nuBit q (x k) z * phiBit q (x k) z : ℝ) = 0 := by
      rw [Fintype.sum_bool, add_comm]; exact nuBit_phiBit_sum hq0 (x k)
    have h1 : ∀ z : Bool, μ k (false, z) • Δ k (false, z) =
        phaseZ q (x k) (θ i k) * ((nuBit q (x k) z * phiBit q (x k) z : ℝ) : ℂ) := by
      intro z; dsimp [μ, muPair, Δ]; simp; push_cast; ring
    have h0 : ∀ z : Bool, μ k (true, z) • Δ k (true, z) = 0 := by
      intro z; dsimp [μ, muPair, Δ]; simp
    calc ∑ w : Bool × Bool, μ k w • Δ k w
        = ∑ w : Bool, ∑ z : Bool, μ k (w, z) • Δ k (w, z) :=
            Fintype.sum_prod_type (fun p : Bool × Bool => μ k p • Δ k p)
      _ = (∑ z : Bool, μ k (true, z) • Δ k (true, z)) +
            (∑ z : Bool, μ k (false, z) • Δ k (false, z)) := Fintype.sum_bool _
      _ = 0 + phaseZ q (x k) (θ i k) * ((∑ z : Bool, nuBit q (x k) z * phiBit q (x k) z : ℝ) : ℂ) := by
            congr 1
            · exact sum_eq_zero fun z _ => h0 z
            · rw [Complex.ofReal_sum, mul_sum]; exact sum_congr rfl fun z _ => h1 z
      _ = 0 := by rw [zero_add, hphi0, Complex.ofReal_zero, mul_zero]
  have hz_bound : ∀ k : Fin n, ‖phaseZ q (x k) (θ i k)‖ ≤ Mz * |θ i k| := by
    intro k
    have hδ : |θ i k / Real.sqrt q| ≤ α := by
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr hq0)]
      exact hθ_pt k
    exact phaseZ_norm_le hq0 hq1 (x k) hδ (by dsimp [α]; norm_num) hMz_sq hMz_nn
  have hs2 : ∀ k : Fin n, ∑ w : Bool × Bool, μ k w * ‖Δ k w‖ ^ 2 ≤
      2 * Mz ^ 2 * θ i k ^ 2 := by
    intro k
    have hphi2 : ∑ z : Bool, nuBit q (x k) z * phiBit q (x k) z ^ 2 = 1 := by
      rw [Fintype.sum_bool, add_comm]; exact nuBit_phiBit_sq_sum hq0 hq1 (x k)
    have h1 : ∀ z : Bool, ‖Δ k (false, z)‖ ^ 2 =
        4 * ‖phaseZ q (x k) (θ i k)‖ ^ 2 * phiBit q (x k) z ^ 2 := by
      intro z
      dsimp [Δ]; simp only [if_false, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
      have h2n : ‖(2 : ℂ)‖ ^ 2 = 4 := by norm_num
      rw [h2n]
    dsimp [μ, muPair]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Δ, if_true, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sum_const_zero, zero_add]
    calc ∑ z : Bool, (1 / 2 : ℝ) * nuBit q (x k) z *
            ‖(if false then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) * (phiBit q (x k) z : ℂ)‖ ^ 2
        = 2 * ‖phaseZ q (x k) (θ i k)‖ ^ 2 * ∑ z : Bool, nuBit q (x k) z * phiBit q (x k) z ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun z _ => by
            have hz : ‖(if false then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) * (phiBit q (x k) z : ℂ)‖ ^ 2 =
                ‖Δ k (false, z)‖ ^ 2 := rfl
            rw [hz, h1 z]; ring
      _ = 2 * ‖phaseZ q (x k) (θ i k)‖ ^ 2 := by rw [hphi2, mul_one]
      _ ≤ 2 * (Mz * |θ i k|) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz_bound k) 2) (by norm_num)
      _ = 2 * Mz ^ 2 * θ i k ^ 2 := by rw [mul_pow, sq_abs]; ring
  have hs3 : ∀ k : Fin n, ∑ w : Bool × Bool, μ k w * ‖Δ k w‖ ^ 3 ≤
      8 * Mz ^ 3 * α * θ i k ^ 2 := by
    intro k
    have hphi3 := phiBit_abs_cube_sum_le hq0 hq1 (x k)
    have h1 : ∀ z : Bool, ‖Δ k (false, z)‖ ^ 3 =
        8 * ‖phaseZ q (x k) (θ i k)‖ ^ 3 * |phiBit q (x k) z| ^ 3 := by
      intro z
      dsimp [Δ]; simp only [if_false, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow]
      have h2n : ‖(2 : ℂ)‖ ^ 3 = 8 := by norm_num
      rw [h2n]
    dsimp [μ, muPair]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Δ, if_true, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sum_const_zero, zero_add]
    have hz3 : ‖phaseZ q (x k) (θ i k)‖ ^ 3 ≤ Mz ^ 3 * (α * Real.sqrt q) * θ i k ^ 2 := by
      calc ‖phaseZ q (x k) (θ i k)‖ ^ 3
          ≤ (Mz * |θ i k|) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hz_bound k) 3
        _ = Mz ^ 3 * |θ i k| * θ i k ^ 2 := by rw [mul_pow, ← sq_abs (θ i k)]; ring
        _ ≤ Mz ^ 3 * (α * Real.sqrt q) * θ i k ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hθ_pt k) (by positivity)) (sq_nonneg _)
    calc ∑ z : Bool, (1 / 2 : ℝ) * nuBit q (x k) z *
            ‖(if false then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) * (phiBit q (x k) z : ℂ)‖ ^ 3
        = 4 * ‖phaseZ q (x k) (θ i k)‖ ^ 3 * ∑ z : Bool, nuBit q (x k) z * |phiBit q (x k) z| ^ 3 := by
          rw [mul_sum]; refine sum_congr rfl fun z _ => by
            have hz : ‖(if false then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) * (phiBit q (x k) z : ℂ)‖ ^ 3 =
                ‖Δ k (false, z)‖ ^ 3 := rfl
            rw [hz, h1 z]; ring
      _ ≤ 4 * (Mz ^ 3 * (α * Real.sqrt q) * θ i k ^ 2) * (2 / Real.sqrt q) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz3 (by norm_num)) hphi3
            (sum_nonneg fun _ _ => mul_nonneg (nuBit_nonneg hq0.le hq1 _ _) (pow_nonneg (abs_nonneg _) 3))
            (by positivity)
      _ = 8 * Mz ^ 3 * α * θ i k ^ 2 := by
          field_simp [(Real.sqrt_pos.mpr hq0).ne']; ring
  have hs4 : ∀ k : Fin n, ∑ w : Bool × Bool, μ k w * ‖Δ k w‖ ^ 4 ≤
      32 * Mz ^ 4 * α ^ 2 * θ i k ^ 2 := by
    intro k
    have hphi4 := phiBit_fourth_sum_le hq0 hq1 (x k)
    have h1 : ∀ z : Bool, ‖Δ k (false, z)‖ ^ 4 =
        16 * ‖phaseZ q (x k) (θ i k)‖ ^ 4 * phiBit q (x k) z ^ 4 := by
      intro z
      dsimp [Δ]; simp only [if_false, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow]
      have h2n : ‖(2 : ℂ)‖ ^ 4 = 16 := by norm_num
      have h4 : |phiBit q (x k) z| ^ 4 = phiBit q (x k) z ^ 4 :=
        Even.pow_abs (by decide : Even 4) _
      rw [h2n, h4]
    dsimp [μ, muPair]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Δ, if_true, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sum_const_zero, zero_add]
    have hz4 : ‖phaseZ q (x k) (θ i k)‖ ^ 4 ≤ Mz ^ 4 * (α ^ 2 * q) * θ i k ^ 2 := by
      calc ‖phaseZ q (x k) (θ i k)‖ ^ 4
          ≤ (Mz * |θ i k|) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hz_bound k) 4
        _ = Mz ^ 4 * |θ i k| ^ 2 * θ i k ^ 2 := by rw [mul_pow, ← sq_abs (θ i k)]; ring
        _ ≤ Mz ^ 4 * (α * Real.sqrt q) ^ 2 * θ i k ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hθ_pt k) 2) (by positivity))
              (sq_nonneg _)
        _ = Mz ^ 4 * (α ^ 2 * q) * θ i k ^ 2 := by rw [mul_pow, Real.sq_sqrt hq0.le]
    calc ∑ z : Bool, (1 / 2 : ℝ) * nuBit q (x k) z * ‖Δ k (false, z)‖ ^ 4
        = 8 * ‖phaseZ q (x k) (θ i k)‖ ^ 4 * ∑ z : Bool, nuBit q (x k) z * phiBit q (x k) z ^ 4 := by
          rw [mul_sum]; refine sum_congr rfl fun z _ => by rw [h1 z]; ring
      _ ≤ 8 * (Mz ^ 4 * (α ^ 2 * q) * θ i k ^ 2) * (4 / q) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz4 (by norm_num)) hphi4
            (sum_nonneg fun z _ => mul_nonneg (nuBit_nonneg hq0.le hq1 _ _) (Even.pow_nonneg (by decide : Even 4) _))
            (by positivity)
      _ = 32 * Mz ^ 4 * α ^ 2 * θ i k ^ 2 := by field_simp [hq0.ne']; ring
  have hS_sq : ∑ k ∈ beforeIdx i j, θ i k ^ 2 ≤ τ ^ 2 :=
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans
      hθ_sq_sum).trans (mul_le_of_le_one_right (sq_nonneg _) (Real.sqrt_le_one.mpr hq1))
  have hS2 : ∑ k ∈ beforeIdx i j, ∑ w : Bool × Bool, μ k w * ‖Δ k w‖ ^ 2 ≤ 2 * Mz ^ 2 * τ ^ 2 :=
    (sum_le_sum fun k _ => hs2 k).trans (by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hS_sq (by positivity))
  have hS3 : ∑ k ∈ beforeIdx i j, ∑ w : Bool × Bool, μ k w * ‖Δ k w‖ ^ 3 ≤
      8 * Mz ^ 3 * α * τ ^ 2 :=
    (sum_le_sum fun k _ => hs3 k).trans (by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hS_sq (by positivity))
  have hS4 : ∑ k ∈ beforeIdx i j, ∑ w : Bool × Bool, μ k w * ‖Δ k w‖ ^ 4 ≤
      32 * Mz ^ 4 * α ^ 2 * τ ^ 2 :=
    (sum_le_sum fun k _ => hs4 k).trans (by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hS_sq (by positivity))
  have hexp_arg : ∑ k ∈ beforeIdx i j, (6 * (∑ w, μ k w * ‖Δ k w‖ ^ 2) +
      4 * (∑ w, μ k w * ‖Δ k w‖ ^ 3) + (∑ w, μ k w * ‖Δ k w‖ ^ 4)) ≤
      6 * (2 * Mz ^ 2 * τ ^ 2) + 4 * (8 * Mz ^ 3 * α * τ ^ 2) + 32 * Mz ^ 4 * α ^ 2 * τ ^ 2 := by
    simp only [sum_add_distrib, ← mul_sum]; linarith [hS2, hS3, hS4]
  have hb4_exp : Real.exp (∑ k ∈ beforeIdx i j, (6 * (∑ w, μ k w * ‖Δ k w‖ ^ 2) +
      4 * (∑ w, μ k w * ‖Δ k w‖ ^ 3) + (∑ w, μ k w * ‖Δ k w‖ ^ 4))) ≤ B4_ub := by
    set X := 6 * (2 * Mz ^ 2 * τ ^ 2) + 4 * (8 * Mz ^ 3 * α * τ ^ 2) + 32 * Mz ^ 4 * α ^ 2 * τ ^ 2
    have hX0 : 0 ≤ X := by positivity
    have hX1 : X ≤ 1 := by dsimp [X, Mz, α, lam, τ]; norm_num
    have hex := exp_bound_rat hX0 hX1 5 (by decide)
    have hX_num : (∑ k ∈ range 5, X ^ k / (k.factorial : ℝ)) +
        X ^ 5 * (((5 : ℝ) + 1) / (((5 : ℕ).factorial : ℝ) * (5 : ℝ))) ≤ B4_ub := by
      dsimp [X, Mz, α, lam, τ, B4_ub]; simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    exact ((Real.exp_le_exp.mpr hexp_arg).trans hex).trans hX_num
  have hcert_sum : ∑ k ∈ beforeIdx i j,
      (6 * (∑ w, μ k w * ‖Δ k w‖ ^ 2) * B4_half * e_l4 ^ 2 +
        4 * (∑ w, μ k w * ‖Δ k w‖ ^ 3) * (B4_half * B4_qtr) * e_l4 +
        (∑ w, μ k w * ‖Δ k w‖ ^ 4) * B4_ub) ≤ e_l4 ^ 4 := by
    have hsplit : ∑ k ∈ beforeIdx i j,
        (6 * (∑ w, μ k w * ‖Δ k w‖ ^ 2) * B4_half * e_l4 ^ 2 +
          4 * (∑ w, μ k w * ‖Δ k w‖ ^ 3) * (B4_half * B4_qtr) * e_l4 +
          (∑ w, μ k w * ‖Δ k w‖ ^ 4) * B4_ub) =
        6 * B4_half * e_l4 ^ 2 * (∑ k ∈ beforeIdx i j, ∑ w, μ k w * ‖Δ k w‖ ^ 2) +
        4 * (B4_half * B4_qtr) * e_l4 * (∑ k ∈ beforeIdx i j, ∑ w, μ k w * ‖Δ k w‖ ^ 3) +
        B4_ub * (∑ k ∈ beforeIdx i j, ∑ w, μ k w * ‖Δ k w‖ ^ 4) := by
      simp_rw [sum_add_distrib, ← sum_mul, ← mul_sum]; ring
    rw [hsplit]
    have hB_half : 0 ≤ B4_half := by dsimp [B4_half]; norm_num
    have hB_qtr : 0 ≤ B4_qtr := by dsimp [B4_qtr]; norm_num
    have he : 0 ≤ e_l4 := by dsimp [e_l4]; norm_num
    have hB : 0 ≤ B4_ub := by dsimp [B4_ub]; norm_num
    have h1 := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ 6 * B4_half * e_l4 ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hS3 (by positivity : 0 ≤ 4 * (B4_half * B4_qtr) * e_l4)
    have h3 := mul_le_mul_of_nonneg_left hS4 hB
    have hnum : 6 * B4_half * e_l4 ^ 2 * (2 * Mz ^ 2 * τ ^ 2) +
        4 * (B4_half * B4_qtr) * e_l4 * (8 * Mz ^ 3 * α * τ ^ 2) +
        B4_ub * (32 * Mz ^ 4 * α ^ 2 * τ ^ 2) ≤ e_l4 ^ 4 := by
      dsimp [B4_half, B4_qtr, B4_ub, e_l4, Mz, α, lam, τ]; norm_num
    linarith
  have hmart := prod_sub_one_L4_le μ (fun k w => muPair_nonneg hq0.le hq1 x k w)
    (fun k => muPair_sum q x k) Δ hmean (beforeIdx i j) (by dsimp [B4_ub]; norm_num)
    (by dsimp [B4_half]; norm_num) (by dsimp [B4_qtr]; norm_num) (by dsimp [e_l4]; norm_num)
    hb4_exp (by dsimp [B4_ub, B4_half]; norm_num) (by dsimp [B4_ub, B4_qtr]; norm_num) hcert_sum
  rw [← prod_muPair_eq_expect_noiseKernel q x]
  refine le_of_eq_of_le (sum_congr rfl fun ω _ => ?_) hmart
  rfl

theorem thm_biased_BH2_sharp_uniform {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (x : Cube n) (f : Cube n → ℝ) :
    biasedSpectrum q x f ^ ((3 : ℝ) / 2) ≤ (4275 / Real.sqrt q) * S12D q x f := by
  let α : ℝ := 1 / 50
  let lam : ℝ := 3 / 5
  let τ : ℝ := α / lam
  let f_lo : ℝ := 3749 / 3750
  let Mz : ℝ := 1000801 / 1000000
  let U_ub : ℝ := 250139 / 250000
  let e_l4 : ℝ := 8699 / 62500
  let r2_neg14 : ℝ := 8409 / 10000
  let sqrt8_ub : ℝ := 282843 / 100000
  let err_ub : ℝ := 4 * r2_neg14 * Mz * e_l4 / f_lo
  let pref : ℝ := sqrt8_ub / lam + U_ub * lam / (α * f_lo)
  let K_lim : ℝ := pref / (1 - err_ub)
  have hK_sq : K_lim ^ 2 ≤ 4275 := by
    dsimp [K_lim, pref, err_ub, sqrt8_ub, lam, U_ub, α, f_lo, r2_neg14, Mz, e_l4]; norm_num
  have herr_lt1 : err_ub < 1 := by
    dsimp [err_ub, r2_neg14, Mz, e_l4, f_lo]; norm_num
  have hK_nn : 0 ≤ K_lim := by
    dsimp [K_lim, pref, err_ub, sqrt8_ub, lam, U_ub, α, f_lo, r2_neg14, Mz, e_l4]; norm_num
  have hstep : ∀ K : ℝ, 0 ≤ K →
      (∀ g : Cube n → ℝ, biasedSpectrum q x g ^ ((3 : ℝ) / 4) ≤
        K * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g)) →
      ∀ g : Cube n → ℝ, biasedSpectrum q x g ^ ((3 : ℝ) / 4) ≤
        (pref + err_ub * K) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) := by
    intro K hK_nonneg hIH g
    rcases sharp_extremal_assignment q x g with ⟨b, hb_diag, hb_sign, hb_ed, hb_row, hform⟩
    let bH : Mat n := fun i j => if lam * q ^ ((1 : ℝ) / 4) < |b i j| then b i j else 0
    let bL : Mat n := fun i j => if |b i j| ≤ lam * q ^ ((1 : ℝ) / 4) then b i j else 0
    have hb_split : ∀ i j, b i j = bH i j + bL i j := fun i j => by
      dsimp [bH, bL]; split_ifs <;> linarith
    have hform_split : biasedPairForm q x g b =
        biasedPairForm q x g bH + biasedPairForm q x g bL := by
      unfold biasedPairForm
      calc ∑ i : Fin n, ∑ j : Fin n, b i j * biasedPair q x g i j
          = ∑ i : Fin n, ∑ j : Fin n, (bH i j * biasedPair q x g i j + bL i j * biasedPair q x g i j) :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hb_split i j, add_mul]
        _ = ∑ i : Fin n, (∑ j : Fin n, bH i j * biasedPair q x g i j +
              ∑ j : Fin n, bL i j * biasedPair q x g i j) :=
            sum_congr rfl fun i _ => sum_add_distrib
        _ = (∑ i : Fin n, ∑ j : Fin n, bH i j * biasedPair q x g i j) +
              (∑ i : Fin n, ∑ j : Fin n, bL i j * biasedPair q x g i j) := sum_add_distrib
    have hH_bound : |biasedPairForm q x g bH| ≤
        (sqrt8_ub / lam) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) := by
      have h1 := heavy_pairForm_le hq0 hq1 x g b hb_ed (by dsimp [lam]; norm_num : (0 : ℝ) < lam)
      have h8 : Real.sqrt 8 ≤ sqrt8_ub := by
        rw [Real.sqrt_le_iff]; refine ⟨by dsimp [sqrt8_ub]; norm_num, ?_⟩
        dsimp [sqrt8_ub]; norm_num
      refine h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h8 (by dsimp [lam]; norm_num))
          (Real.rpow_nonneg hq0.le _)) (Real.sqrt_nonneg _))
    have hbL_diag : ∀ i, bL i i = 0 := fun i => by dsimp [bL]; simp [hb_diag i]
    have hbL_sign : ∀ i j, 0 ≤ bL i j * biasedPair q x g i j := fun i j => by
      dsimp [bL]; split_ifs; exact hb_sign i j; simp
    have hbL_light : ∀ i j, |bL i j| ≤ α / τ * q ^ ((1 : ℝ) / 4) := fun i j => by
      have hlam_eq : α / τ = lam := by dsimp [τ, α, lam]; norm_num
      rw [hlam_eq]
      dsimp [bL]; split_ifs with h
      · exact h
      · simp; positivity
    have hbL_ed : biasedEdges bL ≤ 8 := by
      refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) hb_ed
      dsimp [bL]; split_ifs; exact le_rfl; simp; positivity
    have hbL_row : ∀ i, ∑ k : Fin n, bL i k ^ 2 ≤ 1 := fun i =>
      (sum_le_sum fun k _ => by dsimp [bL]; split_ifs; exact le_rfl; simp [sq_nonneg]).trans (hb_row i)
    let θ : Fin n → Fin n → ℝ := fun i k => τ * q ^ ((1 : ℝ) / 4) * bL i k
    let E := phaseErrMat q x τ f_lo θ
    have hrep := phase_mainRow_representation hq0 hq1 x g τ f_lo
      (by dsimp [τ, α, lam]; norm_num) (by dsimp [f_lo]; norm_num)
      bL hbL_diag hbL_sign (by dsimp [α]; norm_num) (by dsimp [f_lo, α]; norm_num) hbL_light
    have hU_pt : ∀ i y, |phaseU q x θ i y| ≤ U_ub := by
      intro i y
      have hα_nn : 0 ≤ α := by dsimp [α]; norm_num
      have hθ_pt : ∀ k ∈ univ.erase i, |θ i k| ≤ α * Real.sqrt q := fun k _ => by
        have hq14 : q ^ ((1 : ℝ) / 4) * q ^ ((1 : ℝ) / 4) = Real.sqrt q := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0]; congr 1; norm_num
        dsimp [θ]
        rw [abs_mul, abs_mul, abs_of_nonneg (by dsimp [τ, α, lam]; norm_num),
          abs_of_nonneg (Real.rpow_nonneg hq0.le _)]
        calc τ * q ^ ((1 : ℝ) / 4) * |bL i k|
            ≤ τ * q ^ ((1 : ℝ) / 4) * (α / τ * q ^ ((1 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left (hbL_light i k) (by positivity)
          _ = α * Real.sqrt q := by
              rw [show τ * q ^ ((1 : ℝ) / 4) * (α / τ * q ^ ((1 : ℝ) / 4)) =
                  (τ * (α / τ)) * (q ^ ((1 : ℝ) / 4) * q ^ ((1 : ℝ) / 4)) by ring, hq14]
              dsimp [τ, α, lam]; ring
      have hU_exp : Real.exp ((∑ k ∈ univ.erase i, θ i k ^ 2) / (2 * (1 - α ^ 2))) ≤ U_ub := by
        have hsum_sq : ∑ k ∈ univ.erase i, θ i k ^ 2 ≤ τ ^ 2 := by
          have hq14 : (q ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt q := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hq0.le]; congr 1; norm_num
          calc ∑ k ∈ univ.erase i, θ i k ^ 2
              ≤ ∑ k : Fin n, θ i k ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
                  fun _ _ _ => sq_nonneg _
            _ = τ ^ 2 * Real.sqrt q * ∑ k : Fin n, bL i k ^ 2 := by
                rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; dsimp [θ]; rw [mul_pow, mul_pow, hq14]
            _ ≤ τ ^ 2 * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hq1) (sq_nonneg _))
                  (hbL_row i) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            _ = τ ^ 2 := by ring
        set X := τ ^ 2 / (2 * (1 - α ^ 2))
        have hX0 : 0 ≤ X := by dsimp [X, τ, α, lam]; norm_num
        have hX1 : X ≤ 1 := by dsimp [X, τ, α, lam]; norm_num
        have hex := exp_bound_rat hX0 hX1 4 (by decide)
        have hnum : (∑ k ∈ range 4, X ^ k / (k.factorial : ℝ)) +
            X ^ 4 * (((4 : ℝ) + 1) / (((4 : ℕ).factorial : ℝ) * (4 : ℝ))) ≤ U_ub := by
          dsimp [X, τ, α, lam, U_ub]; simp [Finset.sum_range_succ, Nat.factorial]; norm_num
        refine (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hsum_sq (by dsimp [α]; norm_num))).trans
          (hex.trans hnum)
      have hnorm := prod_one_add_phaseZ_norm_le hq0 hq1 x (θ i) (univ.erase i) hα_nn
        (by dsimp [α]; norm_num) hθ_pt hU_exp y
      exact (Complex.abs_im_le_norm _).trans hnorm
    have hMain_bound : ∑ i : Fin n, ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (phiBit q (x i) (y i) * phaseU q x θ i y / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) * g y ≤
        (U_ub * lam / (α * f_lo)) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) := by
      calc ∑ i : Fin n, ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
              (phiBit q (x i) (y i) * phaseU q x θ i y / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) * g y
          ≤ ∑ i : Fin n, (1 / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) *
              (Real.sqrt q * (U_ub * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
                |GrossLSICut.deriv i g y|)) := by
            refine sum_le_sum fun i _ => ?_
            have hsum_rew : ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
                  (phiBit q (x i) (y i) * phaseU q x θ i y / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) * g y =
                (1 / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
                  g y * phiBit q (x i) (y i) * phaseU q x θ i y := by
              rw [mul_sum]; refine sum_congr rfl fun y _ => by ring
            rw [hsum_rew]
            have h1 := (le_abs_self _).trans (sum_nu_mul_phi_U_le hq0 hq1 x g (phaseU q x θ i) i (phaseU_flip q x θ i))
            have h2 : ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
                  |GrossLSICut.deriv i g y| * |phaseU q x θ i y| ≤
                U_ub * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * |GrossLSICut.deriv i g y| := by
              rw [mul_sum]; refine sum_le_sum fun y _ => ?_
              rw [show U_ub * (noiseKernel (Real.sqrt (1 - q)) x y * |GrossLSICut.deriv i g y|) =
                  noiseKernel (Real.sqrt (1 - q)) x y * |GrossLSICut.deriv i g y| * U_ub by ring]
              exact mul_le_mul_of_nonneg_left (hU_pt i y)
                (mul_nonneg (noiseKernel_nonneg (sqrt_one_sub_abs_le_one hq0.le hq1) x y) (abs_nonneg _))
            exact mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))) (by positivity)
        _ = (U_ub / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) * (Real.sqrt q *
              ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * (∑ i : Fin n, |GrossLSICut.deriv i g y|)) := by
            have hpull : ∑ i : Fin n, (1 / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) *
                  (Real.sqrt q * (U_ub * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
                    |GrossLSICut.deriv i g y|)) =
                (U_ub / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) * (Real.sqrt q *
                  ∑ i : Fin n, ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
                    |GrossLSICut.deriv i g y|) := by
              rw [mul_sum, mul_sum]
              refine sum_congr rfl fun i _ => ?_
              rw [mul_left_comm (Real.sqrt q) U_ub]
              ring
            rw [hpull, sum_comm]
            congr 1; congr 1
            refine sum_congr rfl fun y _ => by rw [← mul_sum]
        _ ≤ (U_ub / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) * Real.sqrt (S12D q x g) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Cube n))
              (fun y => Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y))
              (fun y => Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) *
                ∑ i : Fin n, |GrossLSICut.deriv i g y|)
            have hL : ∑ y : Cube n, Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) *
                  (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) *
                    ∑ i : Fin n, |GrossLSICut.deriv i g y|) =
                ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
                  ∑ i : Fin n, |GrossLSICut.deriv i g y| := by
              refine sum_congr rfl fun y _ => ?_
              rw [← mul_assoc, Real.mul_self_sqrt (noiseKernel_nonneg (sqrt_one_sub_abs_le_one hq0.le hq1) x y)]
            have hR1 : ∑ y : Cube n, Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) ^ 2 = 1 := by
              simp_rw [Real.sq_sqrt (noiseKernel_nonneg (sqrt_one_sub_abs_le_one hq0.le hq1) x _), sum_noiseKernel]
            have hR2 : q * ∑ y : Cube n, (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) *
                  ∑ i : Fin n, |GrossLSICut.deriv i g y|) ^ 2 = S12D q x g := by
              unfold S12D; congr 1; refine sum_congr rfl fun y _ => ?_
              rw [mul_pow, Real.sq_sqrt (noiseKernel_nonneg (sqrt_one_sub_abs_le_one hq0.le hq1) x y)]
            rw [hL, hR1, one_mul] at hcs
            have hrt := Real.sqrt_le_sqrt hcs
            rw [Real.sqrt_sq (sum_nonneg fun y _ => mul_nonneg
              (noiseKernel_nonneg (sqrt_one_sub_abs_le_one hq0.le hq1) x y) (sum_nonneg fun _ _ => abs_nonneg _))] at hrt
            calc Real.sqrt q * ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
                    ∑ i : Fin n, |GrossLSICut.deriv i g y|
                ≤ Real.sqrt q * Real.sqrt (∑ y : Cube n, (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x y) *
                    ∑ i : Fin n, |GrossLSICut.deriv i g y|) ^ 2) :=
                  mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)
              _ = Real.sqrt (S12D q x g) := by
                  rw [← Real.sqrt_mul hq0.le, hR2]
        _ = (U_ub * lam / (α * f_lo)) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) := by
            have hq_inv : 1 / q ^ ((1 : ℝ) / 4) = q ^ (-(1 : ℝ) / 4) := by
              rw [show (-(1 : ℝ) / 4 : ℝ) = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg hq0.le, one_div]
            have hne : q ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
            have hτ_eq : τ = α / lam := rfl
            have hfne : f_lo ≠ 0 := by dsimp [f_lo]; norm_num
            have hαne : α ≠ 0 := by dsimp [α]; norm_num
            have hlne : lam ≠ 0 := by dsimp [lam]; norm_num
            rw [← hq_inv, hτ_eq]; field_simp [hne, hfne, hαne, hlne]
    have hE_bound : 4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
          |biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)|) ≤
        err_ub * K * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) := by
      have hed_pt : ∀ s z : Cube n, biasedEdges (E s z) ≤
          (Mz / f_lo) ^ 4 * ∑ i : Fin n, ∑ j : Fin n,
            b i j ^ 4 * flagBiased s i j *
              (if i = j then 0 else ((∏ k ∈ beforeIdx i j,
                (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                  (phiBit q (x k) (z k) : ℂ))) - 1 |> norm) ^ 4) := by
        intro s z
        unfold biasedEdges
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp [E, phaseErrMat]
        · dsimp [E, phaseErrMat]
          rw [if_neg hij, if_neg hij]
          set Psub := ∏ k ∈ beforeIdx i j,
            (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
              (phiBit q (x k) (z k) : ℂ)) - 1
          have hz_ij : ‖phaseZ q (x j) (θ i j)‖ ≤ Mz * τ * q ^ ((1 : ℝ) / 4) * |b i j| := by
            have hδ : |θ i j / Real.sqrt q| ≤ α := by
              rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr hq0)]
              have hq14 : q ^ ((1 : ℝ) / 4) * q ^ ((1 : ℝ) / 4) = Real.sqrt q := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0]; congr 1; norm_num
              dsimp [θ]
              rw [abs_mul, abs_mul, abs_of_nonneg (by dsimp [τ, α, lam]; norm_num),
                abs_of_nonneg (Real.rpow_nonneg hq0.le _)]
              calc τ * q ^ ((1 : ℝ) / 4) * |bL i j|
                  ≤ τ * q ^ ((1 : ℝ) / 4) * (α / τ * q ^ ((1 : ℝ) / 4)) :=
                    mul_le_mul_of_nonneg_left (hbL_light i j) (by positivity)
                _ = α * Real.sqrt q := by
                    rw [show τ * q ^ ((1 : ℝ) / 4) * (α / τ * q ^ ((1 : ℝ) / 4)) =
                        (τ * (α / τ)) * (q ^ ((1 : ℝ) / 4) * q ^ ((1 : ℝ) / 4)) by ring, hq14]
                    dsimp [τ, α, lam]; ring
            have hz1 := phaseZ_norm_le (Mz := Mz) hq0 hq1 (x j) hδ (by dsimp [α]; norm_num)
              (by dsimp [α, Mz]; norm_num) (by dsimp [Mz]; norm_num)
            refine hz1.trans ?_
            have hbL_le_b : |bL i j| ≤ |b i j| := by
              dsimp [bL]; split_ifs; exact le_rfl; simp [abs_nonneg]
            dsimp [θ]
            rw [abs_mul, abs_mul, abs_of_nonneg (by dsimp [τ, α, lam]; norm_num),
              abs_of_nonneg (Real.rpow_nonneg hq0.le _)]
            calc Mz * (τ * q ^ ((1 : ℝ) / 4) * |bL i j|)
                ≤ Mz * (τ * q ^ ((1 : ℝ) / 4) * |b i j|) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbL_le_b (by positivity))
                    (by dsimp [Mz]; norm_num)
              _ = Mz * τ * q ^ ((1 : ℝ) / 4) * |b i j| := by ring
          have him_le : |(phaseZ q (x j) (θ i j) * Psub).im| ≤
              Mz * τ * q ^ ((1 : ℝ) / 4) * |b i j| * ‖Psub‖ :=
            (Complex.abs_im_le_norm _).trans (by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right hz_ij (norm_nonneg _))
          have hfl : flagBiased s i j ^ 4 = flagBiased s i j := by
            unfold flagBiased; split_ifs <;> norm_num
          have hden_pos : 0 < τ * q ^ ((1 : ℝ) / 4) * f_lo := by
            have : 0 < τ := by dsimp [τ, α, lam]; norm_num
            have : 0 < f_lo := by dsimp [f_lo]; norm_num
            positivity
          have habs_E : |flagBiased s i j * (phaseZ q (x j) (θ i j) * Psub).im /
                (τ * q ^ ((1 : ℝ) / 4) * f_lo)| ≤
              (Mz / f_lo) * |b i j| * flagBiased s i j * ‖Psub‖ := by
            have hfl_nn : 0 ≤ flagBiased s i j := by unfold flagBiased; split_ifs <;> norm_num
            rw [abs_div, abs_mul, abs_of_nonneg hfl_nn, abs_of_pos hden_pos,
              div_le_iff₀ hden_pos]
            calc flagBiased s i j * |(phaseZ q (x j) (θ i j) * Psub).im|
                ≤ flagBiased s i j * (Mz * τ * q ^ ((1 : ℝ) / 4) * |b i j| * ‖Psub‖) :=
                  mul_le_mul_of_nonneg_left him_le hfl_nn
              _ = (Mz / f_lo) * |b i j| * flagBiased s i j * ‖Psub‖ * (τ * q ^ ((1 : ℝ) / 4) * f_lo) := by
                  have : f_lo ≠ 0 := by dsimp [f_lo]; norm_num
                  field_simp [this]
          calc (flagBiased s i j * (phaseZ q (x j) (θ i j) * Psub).im /
                  (τ * q ^ ((1 : ℝ) / 4) * f_lo)) ^ 4
              = |flagBiased s i j * (phaseZ q (x j) (θ i j) * Psub).im /
                  (τ * q ^ ((1 : ℝ) / 4) * f_lo)| ^ 4 :=
                (Even.pow_abs (by decide : Even 4) _).symm
            _ ≤ ((Mz / f_lo) * |b i j| * flagBiased s i j * ‖Psub‖) ^ 4 :=
                pow_le_pow_left₀ (abs_nonneg _) habs_E 4
            _ = (Mz / f_lo) ^ 4 * (b i j ^ 4 * flagBiased s i j * ‖Psub‖ ^ 4) := by
                rw [mul_pow, mul_pow, mul_pow, hfl, Even.pow_abs (by decide : Even 4) _]; ring
      have hflag_split : ∀ (i j : Fin n) (_hij : i ≠ j) (F : Cube n → ℝ),
          (∀ s, F (flipCoord s i) = F s) → (∀ s, F (flipCoord s j) = F s) →
          expect (fun s => flagBiased s i j * F s) = (1 / 4 : ℝ) * expect F := by
        intro i j hij F hFi hFj
        have hhalf : ∀ (k : Fin n) (G : Cube n → ℝ), (∀ s, G (flipCoord s k) = G s) →
            expect (fun s => (if s k then (1 : ℝ) else 0) * G s) = (1 / 2 : ℝ) * expect G := by
          intro k G hGk
          have hswap : expect (fun s => (if s k then (1 : ℝ) else 0) * G s) =
              expect (fun s => (if flipCoord s k k then (1 : ℝ) else 0) * G (flipCoord s k)) :=
            (GrossLSICut.expect_flipCoord k (fun s => (if s k then (1 : ℝ) else 0) * G s)).symm
          have h2 : 2 * expect (fun s => (if s k then (1 : ℝ) else 0) * G s) = expect G := by
            rw [two_mul]
            conv_lhs => rhs; rw [hswap]
            rw [← expect_add]
            refine expect_congr fun s => ?_
            rw [hGk s]
            by_cases hs : s k = true <;> simp [flipCoord, hs]
          linarith
        have h1 : expect (fun s => flagBiased s i j * F s) =
            expect (fun s => (if s i then (1 : ℝ) else 0) *
              ((if s j then (1 : ℝ) else 0) * F s)) := by
          refine expect_congr fun s => ?_
          by_cases hi : s i = true <;> by_cases hj : s j = true <;> simp [flagBiased, hi, hj]
        rw [h1, hhalf i _ (fun s => by
          have hfi : flipCoord s i j = s j := by simp [flipCoord, hij.symm]
          rw [hfi, hFi s]), hhalf j F hFj]
        ring
      have hed_exp : expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedEdges (E s z)) ≤ (Mz / f_lo) ^ 4 * (2 * e_l4 ^ 4) := by
        have hpt_sum : expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              biasedEdges (E s z)) ≤
            (Mz / f_lo) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, b i j ^ 4 *
              if i = j then 0
              else expect (fun s => flagBiased s i j * ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                ((∏ k ∈ beforeIdx i j,
                  (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                    (phiBit q (x k) (z k) : ℂ))) - 1 |> norm) ^ 4) := by
          have h1 : expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                biasedEdges (E s z)) ≤
              expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                ((Mz / f_lo) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, b i j ^ 4 * flagBiased s i j *
                  (if i = j then 0 else ((∏ k ∈ beforeIdx i j,
                    (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                      (phiBit q (x k) (z k) : ℂ))) - 1 |> norm) ^ 4))) :=
            expect_mono fun s => sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hed_pt s z)
              (noiseKernel_nonneg (sqrt_one_sub_abs_le_one hq0.le hq1) x z)
          refine h1.trans (le_of_eq ?_)
          have hpull_s : ∀ s : Cube n,
              ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                ((Mz / f_lo) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, b i j ^ 4 * flagBiased s i j *
                  (if i = j then 0 else ((∏ k ∈ beforeIdx i j,
                    (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                      (phiBit q (x k) (z k) : ℂ))) - 1 |> norm) ^ 4)) =
              (Mz / f_lo) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, b i j ^ 4 *
                (if i = j then 0 else flagBiased s i j * ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                  ((∏ k ∈ beforeIdx i j,
                    (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                      (phiBit q (x k) (z k) : ℂ))) - 1 |> norm) ^ 4) := by
            intro s
            calc ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                  ((Mz / f_lo) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, b i j ^ 4 * flagBiased s i j *
                    (if i = j then 0 else ((∏ k ∈ beforeIdx i j,
                      (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                        (phiBit q (x k) (z k) : ℂ))) - 1 |> norm) ^ 4))
                = ∑ z : Cube n, (Mz / f_lo) ^ 4 * ∑ i : Fin n, ∑ j : Fin n,
                    noiseKernel (Real.sqrt (1 - q)) x z * (b i j ^ 4 * flagBiased s i j *
                      (if i = j then 0 else ((∏ k ∈ beforeIdx i j,
                        (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                          (phiBit q (x k) (z k) : ℂ))) - 1 |> norm) ^ 4)) := by
                  refine sum_congr rfl fun z _ => ?_
                  rw [mul_left_comm (noiseKernel (Real.sqrt (1 - q)) x z) ((Mz / f_lo) ^ 4), mul_sum]
                  congr 1; refine sum_congr rfl fun i _ => ?_
                  rw [mul_sum]
              _ = (Mz / f_lo) ^ 4 * ∑ z : Cube n, ∑ i : Fin n, ∑ j : Fin n,
                    noiseKernel (Real.sqrt (1 - q)) x z * (b i j ^ 4 * flagBiased s i j *
                      (if i = j then 0 else ((∏ k ∈ beforeIdx i j,
                        (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                          (phiBit q (x k) (z k) : ℂ))) - 1 |> norm) ^ 4)) :=
                  (mul_sum _ _ _).symm
              _ = (Mz / f_lo) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, b i j ^ 4 *
                    (if i = j then 0 else flagBiased s i j * ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                      ((∏ k ∈ beforeIdx i j,
                        (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                          (phiBit q (x k) (z k) : ℂ))) - 1 |> norm) ^ 4) := by
                  congr 1; rw [sum_comm]
                  refine sum_congr rfl fun i _ => ?_
                  rw [sum_comm]
                  refine sum_congr rfl fun j _ => ?_
                  by_cases hij : i = j
                  · simp [hij]
                  · simp only [hij, ↓reduceIte]
                    rw [mul_sum, mul_sum]
                    refine sum_congr rfl fun z _ => by ring
          simp_rw [hpull_s, expect_const_mul, expect_sum]
          congr 1
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · simp [hij, GrossLSICut.expect]
          · simp only [hij, ↓reduceIte, expect_const_mul]
        refine hpt_sum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hterm : ∀ i j : Fin n,
            b i j ^ 4 * (if i = j then 0 else expect (fun s => flagBiased s i j *
              ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                ((∏ k ∈ beforeIdx i j,
                  (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                    (phiBit q (x k) (z k) : ℂ))) - 1 |> norm) ^ 4)) ≤
            b i j ^ 4 * ((1 / 4 : ℝ) * e_l4 ^ 4) := by
          intro i j
          by_cases hij : i = j
          · subst hij; rw [if_pos rfl, mul_zero]; positivity
          · rw [if_neg hij]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            let F : Cube n → ℝ := fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              ((∏ k ∈ beforeIdx i j,
                (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                  (phiBit q (x k) (z k) : ℂ))) - 1 |> norm) ^ 4
            have hFi : ∀ s, F (flipCoord s i) = F s := fun s => by
              refine sum_congr rfl fun z _ => ?_
              have hP : ∏ k ∈ beforeIdx i j,
                    (1 + (if flipCoord s i k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                      (phiBit q (x k) (z k) : ℂ)) =
                  ∏ k ∈ beforeIdx i j,
                    (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                      (phiBit q (x k) (z k) : ℂ)) := by
                refine prod_congr rfl fun k hk => ?_
                have hki : k ≠ i := fun h => (beforeIdx_out i j).1 (h ▸ hk)
                simp [flipCoord, hki]
              simp only [hP]
            have hFj : ∀ s, F (flipCoord s j) = F s := fun s => by
              refine sum_congr rfl fun z _ => ?_
              have hP : ∏ k ∈ beforeIdx i j,
                    (1 + (if flipCoord s j k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                      (phiBit q (x k) (z k) : ℂ)) =
                  ∏ k ∈ beforeIdx i j,
                    (1 + (if s k then 0 else (2 : ℂ) * phaseZ q (x k) (θ i k)) *
                      (phiBit q (x k) (z k) : ℂ)) := by
                refine prod_congr rfl fun k hk => ?_
                have hkj : k ≠ j := fun h => (beforeIdx_out i j).2 (h ▸ hk)
                simp [flipCoord, hkj]
              simp only [hP]
            rw [hflag_split i j hij F hFi hFj]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact phase_Eij_L4_le hq0 hq1 x b hb_row i j hij
        calc ∑ i : Fin n, ∑ j : Fin n, _ ≤ ∑ i : Fin n, ∑ j : Fin n, b i j ^ 4 * ((1 / 4 : ℝ) * e_l4 ^ 4) :=
              sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
          _ = biasedEdges b * ((1 / 4 : ℝ) * e_l4 ^ 4) := by unfold biasedEdges; simp_rw [← sum_mul]
          _ ≤ 8 * ((1 / 4 : ℝ) * e_l4 ^ 4) := mul_le_mul_of_nonneg_right hb_ed (by positivity)
          _ = 2 * e_l4 ^ 4 := by ring
      have herr_pt : ∀ s z : Cube n,
          |biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)| ≤
            biasedEdges (E s z) ^ ((1 : ℝ) / 4) *
              (K * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x (RealBH234Unconditional.restrict g s z))) := by
        intro s z
        exact (holder_biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)).trans
          (mul_le_mul_of_nonneg_left (hIH (RealBH234Unconditional.restrict g s z))
            (Real.rpow_nonneg (biasedEdges_nonneg _) _))
      have hρ_abs : |Real.sqrt (1 - q)| ≤ 1 := sqrt_one_sub_abs_le_one hq0.le hq1
      have herr_cs1 : ∀ s : Cube n, ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            |biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)| ≤
          K * q ^ (-(1 : ℝ) / 4) *
            (Real.sqrt (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                biasedEdges (E s z) ^ ((1 : ℝ) / 2)) *
              Real.sqrt (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                S12D q x (RealBH234Unconditional.restrict g s z))) := by
        intro s
        have hK_nn' : 0 ≤ K * q ^ (-(1 : ℝ) / 4) := mul_nonneg hK_nonneg (Real.rpow_nonneg hq0.le _)
        have h1 : ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              |biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)| ≤
            (K * q ^ (-(1 : ℝ) / 4)) * ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              (biasedEdges (E s z) ^ ((1 : ℝ) / 4) * Real.sqrt (S12D q x (RealBH234Unconditional.restrict g s z))) := by
          rw [mul_sum]; refine sum_le_sum fun z _ => ?_
          have hz := mul_le_mul_of_nonneg_left (herr_pt s z) (noiseKernel_nonneg hρ_abs x z)
          exact hz.trans_eq (by ring)
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK_nn')
        have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Cube n))
          (fun z => Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) * biasedEdges (E s z) ^ ((1 : ℝ) / 4))
          (fun z => Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) * Real.sqrt (S12D q x (RealBH234Unconditional.restrict g s z)))
        have hL : ∑ z : Cube n,
              (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) * biasedEdges (E s z) ^ ((1 : ℝ) / 4)) *
              (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) * Real.sqrt (S12D q x (RealBH234Unconditional.restrict g s z))) =
            ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              (biasedEdges (E s z) ^ ((1 : ℝ) / 4) * Real.sqrt (S12D q x (RealBH234Unconditional.restrict g s z))) := by
          refine sum_congr rfl fun z _ => ?_
          rw [show (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) * biasedEdges (E s z) ^ ((1 : ℝ) / 4)) *
              (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) * Real.sqrt (S12D q x (RealBH234Unconditional.restrict g s z))) =
              Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) ^ 2 *
                (biasedEdges (E s z) ^ ((1 : ℝ) / 4) * Real.sqrt (S12D q x (RealBH234Unconditional.restrict g s z))) by ring,
            Real.sq_sqrt (noiseKernel_nonneg hρ_abs x z)]
        have hR1 : ∑ z : Cube n,
              (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) * biasedEdges (E s z) ^ ((1 : ℝ) / 4)) ^ 2 =
            ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * biasedEdges (E s z) ^ ((1 : ℝ) / 2) := by
          refine sum_congr rfl fun z _ => ?_
          rw [mul_pow, Real.sq_sqrt (noiseKernel_nonneg hρ_abs x z), ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (biasedEdges_nonneg _)]
          congr 2; norm_num
        have hR2 : ∑ z : Cube n,
              (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x z) * Real.sqrt (S12D q x (RealBH234Unconditional.restrict g s z))) ^ 2 =
            ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * S12D q x (RealBH234Unconditional.restrict g s z) := by
          refine sum_congr rfl fun z _ => ?_
          rw [mul_pow, Real.sq_sqrt (noiseKernel_nonneg hρ_abs x z), Real.sq_sqrt (S12D_nonneg hq0.le hq1 x _)]
        rw [hL, hR1, hR2] at hcs
        have hsq := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_mul (sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ_abs x z)
            (Real.rpow_nonneg (biasedEdges_nonneg _) _)),
          Real.sqrt_sq (sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ_abs x z)
            (mul_nonneg (Real.rpow_nonneg (biasedEdges_nonneg _) _) (Real.sqrt_nonneg _)))] at hsq
        exact hsq
      have herr_cs2 : expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            |biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)|) ≤
          K * q ^ (-(1 : ℝ) / 4) *
            (Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                biasedEdges (E s z) ^ ((1 : ℝ) / 2))) *
              Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                S12D q x (RealBH234Unconditional.restrict g s z)))) := by
        refine (expect_mono herr_cs1).trans ?_
        rw [expect_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK_nonneg (Real.rpow_nonneg hq0.le _))
        have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Cube n))
          (fun s => Real.sqrt (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedEdges (E s z) ^ ((1 : ℝ) / 2)))
          (fun s => Real.sqrt (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            S12D q x (RealBH234Unconditional.restrict g s z)))
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hsq := Real.sqrt_le_sqrt hcs
        simp_rw [Real.sq_sqrt (sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ_abs x z)
            (Real.rpow_nonneg (biasedEdges_nonneg _) _)),
          Real.sq_sqrt (sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ_abs x z)
            (S12D_nonneg hq0.le hq1 x _))] at hsq
        rw [Real.sqrt_mul (sum_nonneg fun s _ => sum_nonneg fun z _ =>
            mul_nonneg (noiseKernel_nonneg hρ_abs x z) (Real.rpow_nonneg (biasedEdges_nonneg _) _)),
          Real.sqrt_sq (sum_nonneg fun s _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hsq
        unfold GrossLSICut.expect
        rw [Real.sqrt_div (sum_nonneg fun s _ => sum_nonneg fun z _ =>
            mul_nonneg (noiseKernel_nonneg hρ_abs x z) (Real.rpow_nonneg (biasedEdges_nonneg _) _)),
          Real.sqrt_div (sum_nonneg fun s _ => sum_nonneg fun z _ =>
            mul_nonneg (noiseKernel_nonneg hρ_abs x z) (S12D_nonneg hq0.le hq1 x _)),
          div_mul_div_comm, ← Real.sqrt_mul h2n.le, ← sq, Real.sqrt_sq h2n.le]
        exact div_le_div_of_nonneg_right hsq h2n.le
      have hed_jens : expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedEdges (E s z) ^ ((1 : ℝ) / 2)) ≤
          Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedEdges (E s z))) := by
        have hin : ∀ s : Cube n, (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              biasedEdges (E s z) ^ ((1 : ℝ) / 2)) ≤
            (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z * biasedEdges (E s z)) ^ ((1 : ℝ) / 2) := by
          intro s
          have hw := weighted_rpow_ge_rpow_weighted (univ : Finset (Cube n))
            (w := fun z => noiseKernel (Real.sqrt (1 - q)) x z)
            (g := fun z => biasedEdges (E s z) ^ ((1 : ℝ) / 2))
            (fun z _ => noiseKernel_nonneg hρ_abs x z) (sum_noiseKernel _ x)
            (fun _ _ => Real.rpow_nonneg (biasedEdges_nonneg _) _) (by norm_num : (1 : ℝ) ≤ 2)
          have hrw : ∀ z, (biasedEdges (E s z) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = biasedEdges (E s z) := fun z => by
            rw [← Real.rpow_mul (biasedEdges_nonneg _)]; norm_num
          simp_rw [hrw] at hw
          have hpow := Real.rpow_le_rpow
            (Real.rpow_nonneg (sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ_abs x z)
              (Real.rpow_nonneg (biasedEdges_nonneg _) _)) _) hw (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_mul (sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ_abs x z)
              (Real.rpow_nonneg (biasedEdges_nonneg _) _)),
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hpow
          exact hpow
        calc expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                biasedEdges (E s z) ^ ((1 : ℝ) / 2))
            ≤ expect (fun s => (∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                biasedEdges (E s z)) ^ ((1 : ℝ) / 2)) := expect_mono hin
          _ ≤ (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                biasedEdges (E s z))) ^ ((1 : ℝ) / 2) :=
              expect_rpow_le_rpow_expect
                (fun s => sum_nonneg fun z _ => mul_nonneg (noiseKernel_nonneg hρ_abs x z)
                  (biasedEdges_nonneg _)) (by norm_num) (by norm_num)
          _ = Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                biasedEdges (E s z))) := (Real.sqrt_eq_rpow _).symm
      have hS_res : Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            S12D q x (RealBH234Unconditional.restrict g s z))) ≤ (1 / Real.sqrt 2) * Real.sqrt (S12D q x g) := by
        have hmean := S12D_restrict_mean_le_half hq0.le hq1 x g
        have hsq := Real.sqrt_le_sqrt hmean
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_div (by norm_num) 2, Real.sqrt_one] at hsq
        exact hsq
      have hed_rt2 : Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedEdges (E s z) ^ ((1 : ℝ) / 2))) * (1 / Real.sqrt 2) ≤
          r2_neg14 * Mz * e_l4 / f_lo := by
        have hsq_rt : Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              biasedEdges (E s z))) ≤ (Mz / f_lo) ^ 2 * e_l4 ^ 2 * Real.sqrt 2 := by
          have h0 := Real.sqrt_le_sqrt hed_exp
          have hMzf : 0 ≤ Mz / f_lo := by dsimp [Mz, f_lo]; positivity
          have he : 0 ≤ e_l4 := by dsimp [e_l4]; norm_num
          refine h0.trans_eq ?_
          rw [Real.sqrt_mul (pow_nonneg hMzf 4),
            show (Mz / f_lo) ^ 4 = ((Mz / f_lo) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            show e_l4 ^ 4 = (e_l4 ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
          ring
        have h3 : Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              biasedEdges (E s z) ^ ((1 : ℝ) / 2))) ≤
            (Mz / f_lo) * e_l4 * Real.sqrt (Real.sqrt 2) := by
          have hMzf : 0 ≤ Mz / f_lo := by dsimp [Mz, f_lo]; positivity
          have he : 0 ≤ e_l4 := by dsimp [e_l4]; norm_num
          calc _ ≤ Real.sqrt (Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                  biasedEdges (E s z)))) := Real.sqrt_le_sqrt hed_jens
            _ ≤ Real.sqrt ((Mz / f_lo) ^ 2 * e_l4 ^ 2 * Real.sqrt 2) := Real.sqrt_le_sqrt hsq_rt
            _ = (Mz / f_lo) * e_l4 * Real.sqrt (Real.sqrt 2) := by
                rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
                  Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMzf, Real.sqrt_sq he]
        have hr_div : Real.sqrt (Real.sqrt 2) * (1 / Real.sqrt 2) ≤ r2_neg14 := by
          have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          rw [mul_one_div, div_le_iff₀ h2pos]
          have h4 : (Real.sqrt (Real.sqrt 2)) ^ 4 ≤ (r2_neg14 * Real.sqrt 2) ^ 4 := by
            rw [show (Real.sqrt (Real.sqrt 2)) ^ 4 = (Real.sqrt (Real.sqrt 2) ^ 2) ^ 2 by ring,
              Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
              mul_pow, show (Real.sqrt 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            dsimp [r2_neg14]; norm_num
          exact le_of_pow_le_pow_left₀ (by decide) (by dsimp [r2_neg14]; positivity) h4
        calc _ ≤ ((Mz / f_lo) * e_l4 * Real.sqrt (Real.sqrt 2)) * (1 / Real.sqrt 2) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = (Mz / f_lo) * e_l4 * (Real.sqrt (Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
          _ ≤ (Mz / f_lo) * e_l4 * r2_neg14 :=
              mul_le_mul_of_nonneg_left hr_div (by dsimp [Mz, f_lo, e_l4]; positivity)
          _ = r2_neg14 * Mz * e_l4 / f_lo := by ring
      calc 4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              |biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)|)
          ≤ 4 * (K * q ^ (-(1 : ℝ) / 4) *
              (Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                  biasedEdges (E s z) ^ ((1 : ℝ) / 2))) *
                Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                  S12D q x (RealBH234Unconditional.restrict g s z))))) :=
            mul_le_mul_of_nonneg_left herr_cs2 (by norm_num)
        _ ≤ 4 * (K * q ^ (-(1 : ℝ) / 4) *
              (Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                  biasedEdges (E s z) ^ ((1 : ℝ) / 2))) *
                ((1 / Real.sqrt 2) * Real.sqrt (S12D q x g)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_res
              (Real.sqrt_nonneg _)) (mul_nonneg hK_nonneg (Real.rpow_nonneg hq0.le _))) (by norm_num)
        _ = 4 * (Real.sqrt (expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                biasedEdges (E s z) ^ ((1 : ℝ) / 2))) * (1 / Real.sqrt 2)) *
              K * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) := by ring
        _ ≤ 4 * (r2_neg14 * Mz * e_l4 / f_lo) * K * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hed_rt2 (by norm_num)) hK_nonneg)
              (Real.rpow_nonneg hq0.le _)) (Real.sqrt_nonneg _)
        _ = err_ub * K * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) := by dsimp [err_ub]; ring
    have hL_bound : biasedPairForm q x g bL ≤
        (U_ub * lam / (α * f_lo) + err_ub * K) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) := by
      have hsum_rep : biasedPairForm q x g bL ≤
          (∑ i : Fin n, ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            (phiBit q (x i) (y i) * phaseU q x θ i y / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) * g y) -
          4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)) := by
        have htot := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => hrep i
        rw [sum_add_distrib, ← mul_sum, ← expect_sum] at htot
        have hsum_z : expect (fun s => ∑ i : Fin n, ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              ∑ j : Fin n, E s z i j * biasedPair q x (RealBH234Unconditional.restrict g s z) i j) =
            expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)) := by
          refine expect_congr fun s => ?_
          rw [sum_comm]
          refine sum_congr rfl fun z _ => ?_
          rw [← mul_sum]; congr 1
        rw [hsum_z] at htot
        have htot' : biasedPairForm q x g bL + 4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)) ≤
          ∑ i : Fin n, ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
            (phiBit q (x i) (y i) * phaseU q x θ i y / (τ * q ^ ((1 : ℝ) / 4) * f_lo)) * g y := htot
        linarith
      have hneg_err : -(4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z))) ≤
          4 * expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
            |biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)|) := by
        rw [neg_le]
        have hle := expect_mono fun s => sum_le_sum (s := (univ : Finset (Cube n))) fun z _ =>
          mul_le_mul_of_nonneg_left (neg_abs_le (biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)))
            (noiseKernel_nonneg (sqrt_one_sub_abs_le_one hq0.le hq1) x z)
        have hrew : expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              -|biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)|) =
            -expect (fun s => ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
              |biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)|) := by
          have hs : ∀ s, ∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                -|biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)| =
              -(∑ z : Cube n, noiseKernel (Real.sqrt (1 - q)) x z *
                |biasedPairForm q x (RealBH234Unconditional.restrict g s z) (E s z)|) := fun s => by
            rw [← sum_neg_distrib]; refine sum_congr rfl fun z _ => by ring
          simp_rw [hs]; unfold GrossLSICut.expect; rw [sum_neg_distrib, neg_div]
        rw [hrew] at hle; linarith
      linarith [hsum_rep, hneg_err, hMain_bound, hE_bound]
    calc biasedSpectrum q x g ^ ((3 : ℝ) / 4)
        = biasedPairForm q x g b := hform.symm
      _ = biasedPairForm q x g bH + biasedPairForm q x g bL := hform_split
      _ ≤ |biasedPairForm q x g bH| + biasedPairForm q x g bL := add_le_add (le_abs_self _) le_rfl
      _ ≤ (sqrt8_ub / lam) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) +
          (U_ub * lam / (α * f_lo) + err_ub * K) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) :=
          add_le_add hH_bound hL_bound
      _ = (pref + err_ub * K) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) := by
          dsimp [pref]; ring
  -- Bootstrap iteration `k -> ∞` using `valid_biased_initial`:
  set A : ℝ := ((n : ℝ) ^ 2) ^ ((3 : ℝ) / 4) * q ^ ((1 : ℝ) / 4)
  have hA_nn : 0 ≤ A := by positivity
  have hiter : ∀ k : ℕ, ∀ g : Cube n → ℝ,
      biasedSpectrum q x g ^ ((3 : ℝ) / 4) ≤
        (K_lim + A * err_ub ^ k) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) := by
    intro k
    induction k with
    | zero =>
      intro g
      have h0 := valid_biased_initial hq0 hq1 x g
      have hq_id : q ^ ((1 : ℝ) / 4) * q ^ (-(1 : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add hq0]; norm_num
      have hA_eq : A * q ^ (-(1 : ℝ) / 4) = ((n : ℝ) ^ 2) ^ ((3 : ℝ) / 4) := by
        dsimp [A]; rw [mul_assoc, hq_id, mul_one]
      calc biasedSpectrum q x g ^ ((3 : ℝ) / 4)
          ≤ ((n : ℝ) ^ 2) ^ ((3 : ℝ) / 4) * Real.sqrt (S12D q x g) := h0
        _ = (A * q ^ (-(1 : ℝ) / 4)) * Real.sqrt (S12D q x g) := by rw [← hA_eq]
        _ ≤ (K_lim + A * err_ub ^ 0) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x g) := by
            rw [pow_zero, mul_one]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq0.le _))
              (Real.sqrt_nonneg _)
            linarith [hK_nn]
    | succ k ih =>
      intro g
      have hK' := hstep (K_lim + A * err_ub ^ k)
        (add_nonneg hK_nn (mul_nonneg hA_nn (pow_nonneg (by dsimp [err_ub, r2_neg14, Mz, e_l4, f_lo]; norm_num) k)))
        ih g
      refine hK'.trans_eq ?_
      have hK_eq : pref + err_ub * K_lim = K_lim := by
        have h1m : 1 - err_ub ≠ 0 := by linarith
        dsimp [K_lim]; field_simp [h1m]; ring
      rw [show pref + err_ub * (K_lim + A * err_ub ^ k) =
          (pref + err_ub * K_lim) + A * (err_ub ^ k * err_ub) by ring, hK_eq, ← pow_succ]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by dsimp [err_ub, r2_neg14, Mz, e_l4, f_lo]; norm_num) herr_lt1
  have hlim : Tendsto (fun k : ℕ =>
      (K_lim + A * err_ub ^ k) * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x f))
      atTop (𝓝 (K_lim * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x f))) := by
    simpa using (((tendsto_const_nhds : Tendsto (fun _ : ℕ => K_lim) atTop (𝓝 K_lim)).add
      (ht.const_mul A)).mul_const (q ^ (-(1 : ℝ) / 4))).mul_const (Real.sqrt (S12D q x f))
  have h34 : biasedSpectrum q x f ^ ((3 : ℝ) / 4) ≤
      K_lim * q ^ (-(1 : ℝ) / 4) * Real.sqrt (S12D q x f) :=
    ge_of_tendsto hlim (Eventually.of_forall fun k => hiter k f)
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (biasedSpectrum_nonneg q x f) _) h34 2
  have hq_sq : (q ^ (-(1 : ℝ) / 4)) ^ 2 = 1 / Real.sqrt q := by
    rw [← Real.rpow_natCast (q ^ (-(1 : ℝ) / 4)) 2, ← Real.rpow_mul hq0.le,
      show (-(1 : ℝ) / 4) * (2 : ℕ) = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hq0.le,
      ← Real.sqrt_eq_rpow, one_div]
  rw [← Real.rpow_natCast (biasedSpectrum q x f ^ ((3 : ℝ) / 4)) 2,
    ← Real.rpow_mul (biasedSpectrum_nonneg q x f),
    show ((3 : ℝ) / 4) * (2 : ℕ) = 3 / 2 by norm_num,
    mul_pow, mul_pow, hq_sq, Real.sq_sqrt (S12D_nonneg hq0.le hq1 x f)] at hsq
  calc biasedSpectrum q x f ^ ((3 : ℝ) / 2)
      ≤ K_lim ^ 2 * (1 / Real.sqrt q) * S12D q x f := hsq
    _ ≤ 4275 * (1 / Real.sqrt q) * S12D q x f :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_sq (by positivity))
          (S12D_nonneg hq0.le hq1 x f)
    _ = (4275 / Real.sqrt q) * S12D q x f := by ring

/-- **Sharp Uniform Biased `F_2(q) ≤ 4275 √q S_{1,2}(f)`** (also implies `≤ 7246 √q S_{1,2}(f)`). -/
theorem thm_F2_sharp_uniform {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : Cube n → ℝ) :
    F_m 2 q f ≤ 4275 * Real.sqrt q * S12 f := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · unfold F_m; simp
  · rw [F_m_2_eq_expect_biasedSpectrum hq0 hq1]
    calc expect (fun x => biasedSpectrum q x f ^ ((3 : ℝ) / 2))
        ≤ expect (fun x => (4275 / Real.sqrt q) * S12D q x f) :=
          expect_mono fun x => thm_biased_BH2_sharp_uniform hqpos hq1 x f
      _ = (4275 / Real.sqrt q) * expect (fun x => S12D q x f) := expect_const_mul _ _
      _ = (4275 / Real.sqrt q) * (q * S12 f) := by rw [expect_S12D]
      _ = 4275 * Real.sqrt q * S12 f := by
          have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
          have hq : q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq0).symm
          calc (4275 / Real.sqrt q) * (q * S12 f)
              = (4275 / Real.sqrt q) * (Real.sqrt q * Real.sqrt q * S12 f) := by
                conv_lhs => rhs; rw [hq]
            _ = 4275 * Real.sqrt q * S12 f := by field_simp [hsq]

theorem thm_F2_sharp_7246 {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : Cube n → ℝ) :
    F_m 2 q f ≤ 7246 * Real.sqrt q * S12 f :=
  (thm_F2_sharp_uniform hq0 hq1 f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
      (S12_nonneg f))

/-- **Theorem (the sharp biased degree-2 Loomis--Whitney bound — Unconditional All-Real `LW_2(f) ≤ 8550 * S_{1,2}(f)`):**
    Integrating `F_2(q)/q ≤ 4275 / √q * S_{1,2}(f)` over `q ∈ (0, 1]` yields
    `LW_2(f) ≤ 8550 * S_{1,2}(f)` (hence `≤ 14491 * S_{1,2}(f)`). -/
theorem thm_LW2_sharp_all_real {n : ℕ} (f : Cube n → ℝ) :
    LW_r 2 f ≤ 8550 * S12 f := by
  unfold LW_r
  set g : ℝ → ℝ := fun q => F_m_div_q 2 q f
  have hg_cont : Continuous g := continuous_F_m_div_q (n := n) (m := 2) (by norm_num) f
  let Φ : ℝ → ℝ := fun ε => ∫ q in ε..1, g q
  let H : ℝ → ℝ := fun q => 8550 * Real.sqrt q * S12 f
  have hbound : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Φ ε ≤ 8550 * S12 f := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2
    have hg_sub : IntervalIntegrable g MeasureTheory.volume ε 1 := hg_cont.intervalIntegrable ε 1
    have hderiv : ∀ q ∈ Set.uIcc ε 1, HasDerivAt H (4275 / Real.sqrt q * S12 f) q := by
      intro q hq
      have hq_pos : 0 < q := by
        rw [Set.uIcc_of_le hε1.le] at hq
        exact lt_of_lt_of_le hε0 hq.1
      have hd := ((Real.hasDerivAt_sqrt hq_pos.ne').const_mul (8550 : ℝ)).mul_const (S12 f)
      refine hd.congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hq_pos).ne']; ring
    have hH_int : ∫ q in ε..1, (4275 / Real.sqrt q * S12 f) = H 1 - H ε := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ?_
      refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_const.div Real.continuous_sqrt.continuousOn fun q hq => ?_).mul
        continuousOn_const
      rw [Set.uIcc_of_le hε1.le] at hq
      exact (Real.sqrt_pos.mpr (lt_of_lt_of_le hε0 hq.1)).ne'
    have hpt : ∀ q ∈ Set.Icc ε 1, g q ≤ 4275 / Real.sqrt q * S12 f := by
      intro q hq
      have hq0 : 0 < q := lt_of_lt_of_le hε0 hq.1
      have hF2 := thm_F2_sharp_uniform hq0.le hq.2 f
      rw [F_m_eq_q_mul_F_m_div_q (by norm_num) q f] at hF2
      have hdiv : g q ≤ (4275 * Real.sqrt q * S12 f) / q := (le_div_iff₀ hq0).mpr (by linarith)
      refine hdiv.trans (le_of_eq ?_)
      have hq_eq : Real.sqrt q / q = 1 / Real.sqrt q := by
        rw [eq_div_iff (Real.sqrt_pos.mpr hq0).ne', div_mul_eq_mul_div,
          Real.mul_self_sqrt hq0.le, div_self hq0.ne']
      calc (4275 * Real.sqrt q * S12 f) / q = 4275 * (Real.sqrt q / q) * S12 f := by ring
        _ = 4275 / Real.sqrt q * S12 f := by rw [hq_eq]; ring
    have hint_le := intervalIntegral.integral_mono_on hε1.le hg_sub
      (ContinuousOn.intervalIntegrable (by
        refine (continuousOn_const.div Real.continuous_sqrt.continuousOn fun q hq => ?_).mul
          continuousOn_const
        rw [Set.uIcc_of_le hε1.le] at hq
        exact (Real.sqrt_pos.mpr (lt_of_lt_of_le hε0 hq.1)).ne')) hpt
    rw [hH_int] at hint_le
    have hH1 : H 1 = 8550 * S12 f := by simp [H]
    have hH_nn : 0 ≤ H ε := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (S12_nonneg f)
    dsimp [Φ]; linarith
  have hΦ_cont : Continuous Φ := by
    have hI : Continuous (fun ε : ℝ => ∫ q in (0 : ℝ)..ε, g q) :=
      intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0
    have heq : Φ = fun ε => (∫ q in (0 : ℝ)..1, g q) - (∫ q in (0 : ℝ)..ε, g q) := by
      ext ε
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 ε)
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) ε 1)
      dsimp [Φ]; linarith
    rw [heq]
    exact continuous_const.sub hI
  have hlim : Tendsto Φ (nhdsWithin 0 (Set.Ioo 0 1)) (𝓝 (∫ q in (0 : ℝ)..1, g q)) := by
    have h0 : Φ 0 = ∫ q in (0 : ℝ)..1, g q := rfl
    rw [← h0]
    exact hΦ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    simp
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hbound ε hε

theorem thm_LW2_sharp_14491 {n : ℕ} (f : Cube n → ℝ) :
    LW_r 2 f ≤ 14491 * S12 f :=
  (thm_LW2_sharp_all_real f).trans (mul_le_mul_of_nonneg_right (by norm_num) (S12_nonneg f))

/-! ## Part II: the quasi-polynomial multi-step jump bound — 1-Bit `p`-Biased `(2,4)` Bonami, Quasi-Polynomial degree-m real Bohnenblust--Hille, & All-Noise `ρ ∈ (0,1)` Closure -/

section QJumpPart

private lemma nuBit_phiBit_cube_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (s : Bool) :
    nuBit q s false * phiBit q s false ^ 3 + nuBit q s true * phiBit q s true ^ 3 =
      -2 * Real.sqrt (1 - q) * bitSign s / Real.sqrt q := by
  unfold nuBit phiBit
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hρ2 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hρ3 : Real.sqrt (1 - q) ^ 3 = (1 - q) * Real.sqrt (1 - q) := by
    rw [pow_succ', hρ2, mul_comm]
  have hρ4 : Real.sqrt (1 - q) ^ 4 = (1 - q) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hρ2]
  have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  cases s <;> simp [bitSign] <;> field_simp [hsq_ne] <;> ring_nf <;>
    simp only [hsq, hρ3] <;> ring

private lemma nuBit_phiBit_quartic_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (s : Bool) :
    nuBit q s false * phiBit q s false ^ 4 + nuBit q s true * phiBit q s true ^ 4 =
      (4 - 3 * q) / q := by
  unfold nuBit phiBit
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hsq4 : Real.sqrt q ^ 4 = q ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
  have hρ2 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hρ3 : Real.sqrt (1 - q) ^ 3 = (1 - q) * Real.sqrt (1 - q) := by
    rw [pow_succ', hρ2, mul_comm]
  have hρ4 : Real.sqrt (1 - q) ^ 4 = (1 - q) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hρ2]
  have hρ5 : Real.sqrt (1 - q) ^ 5 = (1 - q) ^ 2 * Real.sqrt (1 - q) := by
    rw [pow_succ', hρ4, mul_comm]
  have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  cases s <;> simp [bitSign] <;> field_simp [hsq_ne] <;> ring_nf <;>
    simp only [hsq, hsq4, hρ2, hρ3, hρ4, hρ5] <;> ring

/-- **3-Line 1-Bit `p`-Biased `(2, 4)` Bonami Lemma** (`η_4(q₁) = q₁^{1/4} / √3`). -/
lemma pbiased_bonami_24_onebit {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (s : Bool) (a₀ a₁ : ℝ) :
    ∑ b : Bool, nuBit q s b *
        (a₀ + (q ^ ((1 : ℝ) / 4) / Real.sqrt 3) * a₁ * phiBit q s b) ^ 4 ≤
      (a₀ ^ 2 + a₁ ^ 2) ^ 2 := by
  set η : ℝ := q ^ ((1 : ℝ) / 4) / Real.sqrt 3
  have hη_sq : η ^ 2 = Real.sqrt q / 3 := by
    dsimp [η]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hq4 : (q ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Real.sqrt_eq_rpow]
      norm_num
    rw [hq4]
  have hη_pow4 : η ^ 4 = q / 9 := by
    calc η ^ 4 = (η ^ 2) ^ 2 := by ring
      _ = (Real.sqrt q / 3) ^ 2 := by rw [hη_sq]
      _ = q / 9 := by rw [div_pow, Real.sq_sqrt hq0.le]; norm_num
  have hη_pow6 : η ^ 6 = q * Real.sqrt q / 27 := by
    calc η ^ 6 = (η ^ 2) ^ 3 := by ring
      _ = (Real.sqrt q / 3) ^ 3 := by rw [hη_sq]
      _ = (Real.sqrt q ^ 2 * Real.sqrt q) / 27 := by ring
      _ = q * Real.sqrt q / 27 := by rw [Real.sq_sqrt hq0.le]
  have hm0 : ∑ b : Bool, nuBit q s b = 1 := by
    rw [Fintype.sum_bool, add_comm]; exact nuBit_sum s
  have hm1 : ∑ b : Bool, nuBit q s b * phiBit q s b = 0 := by
    rw [Fintype.sum_bool, add_comm]; exact nuBit_phiBit_sum hq0 s
  have hm2 : ∑ b : Bool, nuBit q s b * phiBit q s b ^ 2 = 1 := by
    rw [Fintype.sum_bool, add_comm]; exact nuBit_phiBit_sq_sum hq0 hq1 s
  have hm3 : ∑ b : Bool, nuBit q s b * phiBit q s b ^ 3 =
      -2 * Real.sqrt (1 - q) * bitSign s / Real.sqrt q := by
    rw [Fintype.sum_bool, add_comm]; exact nuBit_phiBit_cube_sum hq0 hq1 s
  have hm4 : ∑ b : Bool, nuBit q s b * phiBit q s b ^ 4 = (4 - 3 * q) / q := by
    rw [Fintype.sum_bool, add_comm]; exact nuBit_phiBit_quartic_sum hq0 hq1 s
  set M₃ : ℝ := ∑ b : Bool, nuBit q s b * phiBit q s b ^ 3
  set M₄ : ℝ := ∑ b : Bool, nuBit q s b * phiBit q s b ^ 4
  have hexp : ∑ b : Bool, nuBit q s b * (a₀ + η * a₁ * phiBit q s b) ^ 4 =
      a₀ ^ 4 + 6 * η ^ 2 * a₀ ^ 2 * a₁ ^ 2 + 4 * η ^ 3 * M₃ * a₀ * a₁ ^ 3 + η ^ 4 * M₄ * a₁ ^ 4 := by
    have hpoly : ∀ b : Bool, nuBit q s b * (a₀ + η * a₁ * phiBit q s b) ^ 4 =
        a₀ ^ 4 * nuBit q s b +
          4 * η * a₀ ^ 3 * a₁ * (nuBit q s b * phiBit q s b) +
          6 * η ^ 2 * a₀ ^ 2 * a₁ ^ 2 * (nuBit q s b * phiBit q s b ^ 2) +
          4 * η ^ 3 * a₀ * a₁ ^ 3 * (nuBit q s b * phiBit q s b ^ 3) +
          η ^ 4 * a₁ ^ 4 * (nuBit q s b * phiBit q s b ^ 4) := fun b => by ring
    simp_rw [hpoly, sum_add_distrib, ← mul_sum]
    rw [hm0, hm1, hm2]; change _ = _; ring
  rw [hexp]
  set A : ℝ := 2 - 6 * η ^ 2
  set B : ℝ := -2 * η ^ 3 * M₃
  set C : ℝ := 1 - η ^ 4 * M₄
  have hC_eq : C = (5 + 3 * q) / 9 := by
    have hM4 : M₄ = (4 - 3 * q) / q := hm4
    dsimp [C]; rw [hM4, hη_pow4]; field_simp [hq0.ne']; ring
  have hC_pos : 0 < C := by rw [hC_eq]; linarith
  have hM3_sq : M₃ ^ 2 = 4 * (1 - q) / q := by
    have hM3 : M₃ = -2 * Real.sqrt (1 - q) * bitSign s / Real.sqrt q := hm3
    rw [hM3, div_pow]
    have h1 : (-2 * Real.sqrt (1 - q) * bitSign s) ^ 2 = 4 * Real.sqrt (1 - q) ^ 2 * bitSign s ^ 2 := by ring
    have hbit : bitSign s ^ 2 = 1 := by cases s <;> simp [bitSign]
    rw [h1, Real.sq_sqrt (by linarith), hbit, Real.sq_sqrt hq0.le]; ring
  have hdisc : 0 ≤ A * C - B ^ 2 := by
    have hA_eq : A = 2 * (1 - Real.sqrt q) := by dsimp [A]; rw [hη_sq]; ring
    have hB_sq : B ^ 2 = 16 * Real.sqrt q * (1 - q) / 27 := by
      calc B ^ 2 = 4 * η ^ 6 * M₃ ^ 2 := by dsimp [B]; ring
        _ = 4 * (q * Real.sqrt q / 27) * (4 * (1 - q) / q) := by rw [hη_pow6, hM3_sq]
        _ = 16 * Real.sqrt q * (1 - q) / 27 := by field_simp [hq0.ne']; ring
    have h1mq : 1 - q = (1 - Real.sqrt q) * (1 + Real.sqrt q) := by
      nlinarith [Real.sq_sqrt hq0.le]
    have hsq_le : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq1
    have hfac : A * C - B ^ 2 =
        (2 / 27) * (1 - Real.sqrt q) * (15 + q - 8 * Real.sqrt q) := by
      have hid1 : A * C - B ^ 2 =
          2 * (1 - Real.sqrt q) * ((5 + 3 * q) / 9) - 16 * Real.sqrt q * (1 - q) / 27 := by
        rw [hA_eq, hC_eq, hB_sq]
      have hsq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
      have hsq3 : Real.sqrt q ^ 3 = q * Real.sqrt q := by rw [pow_succ', hsq2, mul_comm]
      rw [hid1, h1mq]
      ring_nf
      rw [hsq2, hsq3]
      ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hid : C * ((a₀ ^ 2 + a₁ ^ 2) ^ 2 -
      (a₀ ^ 4 + 6 * η ^ 2 * a₀ ^ 2 * a₁ ^ 2 + 4 * η ^ 3 * M₃ * a₀ * a₁ ^ 3 + η ^ 4 * M₄ * a₁ ^ 4)) =
      (C * a₁ ^ 2 + B * (a₀ * a₁)) ^ 2 + (A * C - B ^ 2) * (a₀ * a₁) ^ 2 := by
    dsimp [A, B, C]; ring
  have hrhs_nn : 0 ≤ C * ((a₀ ^ 2 + a₁ ^ 2) ^ 2 -
      (a₀ ^ 4 + 6 * η ^ 2 * a₀ ^ 2 * a₁ ^ 2 + 4 * η ^ 3 * M₃ * a₀ * a₁ ^ 3 + η ^ 4 * M₄ * a₁ ^ 4)) := by
    rw [hid]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hdisc (sq_nonneg _))
  have hdiff_nn : 0 ≤ (a₀ ^ 2 + a₁ ^ 2) ^ 2 -
      (a₀ ^ 4 + 6 * η ^ 2 * a₀ ^ 2 * a₁ ^ 2 + 4 * η ^ 3 * M₃ * a₀ * a₁ ^ 3 + η ^ 4 * M₄ * a₁ ^ 4) := by
    by_contra hlt
    push_neg at hlt
    have := mul_neg_of_pos_of_neg hC_pos hlt
    linarith
  linarith

noncomputable def biasedNoiseOp {n : ℕ} (q : ℝ) (x : Cube n) (η : ℝ) (f : Cube n → ℝ) :
    Cube n → ℝ :=
  fun y => ∑ S : Finset (Fin n), η ^ S.card * biasedFourierCoeff q x f S * biasedWalsh q x S y

private lemma nuBit_bool_parseval {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (s : Bool) (f₀ f₁ : ℝ) :
    (nuBit q s false * f₀ + nuBit q s true * f₁) ^ 2 +
        (nuBit q s false * phiBit q s false * f₀ + nuBit q s true * phiBit q s true * f₁) ^ 2 =
      nuBit q s false * f₀ ^ 2 + nuBit q s true * f₁ ^ 2 := by
  unfold nuBit phiBit
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hρ2 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hρ3 : Real.sqrt (1 - q) ^ 3 = (1 - q) * Real.sqrt (1 - q) := by
    rw [pow_succ', hρ2, mul_comm]
  have hρ4 : Real.sqrt (1 - q) ^ 4 = (1 - q) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hρ2]
  have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  cases s <;> simp [bitSign] <;> field_simp [hsq_ne] <;> ring_nf <;>
    simp only [hsq, hρ2, hρ4] <;> ring

private def cubeSuccEquiv (n : ℕ) : Bool × Cube n ≃ Cube (n + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun y := (y 0, fun i => y i.succ)
  left_inv p := Prod.ext (by simp) (funext fun i => by simp)
  right_inv y := funext fun i => Fin.cases (by simp) (fun j => by simp) i

private def finsetSuccEquiv (n : ℕ) : Bool × Finset (Fin n) ≃ Finset (Fin (n + 1)) where
  toFun p := if p.1 then insert 0 (p.2.map (Fin.succEmb n)) else p.2.map (Fin.succEmb n)
  invFun S := (0 ∈ S, S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_inj.mp h))
  left_inv p := by
    rcases p with ⟨b, S⟩
    cases b <;> ext <;> simp
  right_inv S := by
    ext i
    refine Fin.cases ?_ ?_ i
    · by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0]
    · intro j
      by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0] <;> exact Finset.mem_preimage

private lemma biasedWalsh_cons_map {n : ℕ} (q : ℝ) (x : Cube (n + 1)) (S' : Finset (Fin n))
    (b : Bool) (y' : Cube n) :
    biasedWalsh q x (S'.map (Fin.succEmb n)) (Fin.cons b y') =
      biasedWalsh q (fun i => x i.succ) S' y' := by
  unfold biasedWalsh
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

private lemma biasedWalsh_cons_insert {n : ℕ} (q : ℝ) (x : Cube (n + 1)) (S' : Finset (Fin n))
    (b : Bool) (y' : Cube n) :
    biasedWalsh q x (insert 0 (S'.map (Fin.succEmb n))) (Fin.cons b y') =
      phiBit q (x 0) b * biasedWalsh q (fun i => x i.succ) S' y' := by
  have hnot : (0 : Fin (n + 1)) ∉ S'.map (Fin.succEmb n) := by simp [Fin.succ_ne_zero]
  unfold biasedWalsh
  rw [Finset.prod_insert hnot]
  have h0 : (bitSign (@Fin.cons n (fun _ => Bool) b y' 0) - Real.sqrt (1 - q) * bitSign (x 0)) / Real.sqrt q =
      phiBit q (x 0) b := by
    unfold phiBit; simp
  rw [h0]
  congr 1
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

private lemma noiseKernel_cons {n : ℕ} (q : ℝ) (x : Cube (n + 1)) (b : Bool) (y' : Cube n) :
    noiseKernel (Real.sqrt (1 - q)) x (Fin.cons b y') =
      nuBit q (x 0) b * noiseKernel (Real.sqrt (1 - q)) (fun i => x i.succ) y' := by
  simp only [noiseKernel_eq_prod_nuBit]
  rw [Fin.prod_univ_succ]
  simp

private lemma biasedNoiseOp_succ {n : ℕ} (q : ℝ) (x : Cube (n + 1)) (η : ℝ)
    (f : Cube (n + 1) → ℝ) (b : Bool) (y' : Cube n) :
    biasedNoiseOp q x η f (Fin.cons b y') =
      biasedNoiseOp q (fun i => x i.succ) η
          (fun z' => ∑ d : Bool, nuBit q (x 0) d * f (Fin.cons d z')) y' +
        η * phiBit q (x 0) b *
          biasedNoiseOp q (fun i => x i.succ) η
            (fun z' => ∑ d : Bool, nuBit q (x 0) d * phiBit q (x 0) d * f (Fin.cons d z')) y' := by
  let x' : Cube n := fun i => x i.succ
  let g₀ : Cube n → ℝ := fun z' => ∑ d : Bool, nuBit q (x 0) d * f (Fin.cons d z')
  let g₁ : Cube n → ℝ := fun z' => ∑ d : Bool, nuBit q (x 0) d * phiBit q (x 0) d * f (Fin.cons d z')
  have hc0 : ∀ S' : Finset (Fin n),
      biasedFourierCoeff q x f (S'.map (Fin.succEmb n)) = biasedFourierCoeff q x' g₀ S' := by
    intro S'
    unfold biasedFourierCoeff
    rw [← Fintype.sum_equiv (cubeSuccEquiv n) (fun p =>
      noiseKernel (Real.sqrt (1 - q)) x (Fin.cons p.1 p.2) *
        f (Fin.cons p.1 p.2) * biasedWalsh q x (S'.map (Fin.succEmb n)) (Fin.cons p.1 p.2))
      (fun y => noiseKernel (Real.sqrt (1 - q)) x y * f y *
        biasedWalsh q x (S'.map (Fin.succEmb n)) y) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [noiseKernel_cons, biasedWalsh_cons_map]
    rw [sum_comm]
    refine sum_congr rfl fun z' _ => ?_
    dsimp [g₀]
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun d _ => by ring
  have hc1 : ∀ S' : Finset (Fin n),
      biasedFourierCoeff q x f (insert 0 (S'.map (Fin.succEmb n))) = biasedFourierCoeff q x' g₁ S' := by
    intro S'
    unfold biasedFourierCoeff
    rw [← Fintype.sum_equiv (cubeSuccEquiv n) (fun p =>
      noiseKernel (Real.sqrt (1 - q)) x (Fin.cons p.1 p.2) *
        f (Fin.cons p.1 p.2) * biasedWalsh q x (insert 0 (S'.map (Fin.succEmb n))) (Fin.cons p.1 p.2))
      (fun y => noiseKernel (Real.sqrt (1 - q)) x y * f y *
        biasedWalsh q x (insert 0 (S'.map (Fin.succEmb n))) y) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [noiseKernel_cons, biasedWalsh_cons_insert]
    rw [sum_comm]
    refine sum_congr rfl fun z' _ => ?_
    dsimp [g₁]
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun d _ => by ring
  unfold biasedNoiseOp
  rw [← Fintype.sum_equiv (finsetSuccEquiv n) (fun p =>
    η ^ (finsetSuccEquiv n p).card * biasedFourierCoeff q x f (finsetSuccEquiv n p) *
      biasedWalsh q x (finsetSuccEquiv n p) (Fin.cons b y'))
    (fun S => η ^ S.card * biasedFourierCoeff q x f S * biasedWalsh q x S (Fin.cons b y'))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1
  · refine sum_congr rfl fun S' _ => ?_
    change η ^ (S'.map (Fin.succEmb n)).card * biasedFourierCoeff q x f (S'.map (Fin.succEmb n)) *
        biasedWalsh q x (S'.map (Fin.succEmb n)) (Fin.cons b y') =
      η ^ S'.card * biasedFourierCoeff q x' g₀ S' * biasedWalsh q x' S' y'
    rw [Finset.card_map, hc0, biasedWalsh_cons_map]
  · rw [mul_sum]
    refine sum_congr rfl fun S' _ => ?_
    have hnot : (0 : Fin (n + 1)) ∉ S'.map (Fin.succEmb n) := by simp [Fin.succ_ne_zero]
    change η ^ (insert 0 (S'.map (Fin.succEmb n))).card *
        biasedFourierCoeff q x f (insert 0 (S'.map (Fin.succEmb n))) *
        biasedWalsh q x (insert 0 (S'.map (Fin.succEmb n))) (Fin.cons b y') =
      η * phiBit q (x 0) b *
        (η ^ S'.card * biasedFourierCoeff q x' g₁ S' * biasedWalsh q x' S' y')
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, pow_succ, hc1, biasedWalsh_cons_insert]
    ring

/-- Tensorized `p`-biased `(2, 4)` Bonami inequality on `Cube n` at `η_4(q) = q^{1/4}/√3`. -/
theorem pbiased_bonami_24 {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (x : Cube n) (f : Cube n → ℝ) :
    ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
        (biasedNoiseOp q x (q ^ ((1 : ℝ) / 4) / Real.sqrt 3) f y) ^ 4 ≤
      (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y * (f y) ^ 2) ^ 2 := by
  set η : ℝ := q ^ ((1 : ℝ) / 4) / Real.sqrt 3
  induction n with
  | zero =>
    let y0 : Cube 0 := fun i => Fin.elim0 i
    have huniv : (univ : Finset (Cube 0)) = {y0} :=
      (Finset.eq_univ_iff_forall.mpr fun y => Finset.mem_singleton.mpr (funext fun i => Fin.elim0 i)).symm
    have hS0 : (univ : Finset (Finset (Fin 0))) = {∅} :=
      (Finset.eq_univ_iff_forall.mpr fun S => Finset.mem_singleton.mpr (Finset.ext fun i => Fin.elim0 i)).symm
    have hnk : noiseKernel (Real.sqrt (1 - q)) x y0 = 1 := by
      simp [noiseKernel_eq_prod_nuBit]
    have hbw : biasedWalsh q x ∅ y0 = 1 := by simp [biasedWalsh]
    have hfc : biasedFourierCoeff q x f ∅ = f y0 := by
      unfold biasedFourierCoeff
      rw [huniv, sum_singleton, hnk, hbw, one_mul, mul_one]
    have hnop : biasedNoiseOp q x η f y0 = f y0 := by
      unfold biasedNoiseOp
      rw [hS0, sum_singleton, card_empty, pow_zero, one_mul, hbw, mul_one, hfc]
    rw [huniv, sum_singleton, sum_singleton, hnk, hnop, one_mul, one_mul]
    ring_nf; rfl
  | succ m ih =>
    let x' : Cube m := fun i => x i.succ
    let g₀ : Cube m → ℝ := fun z' => ∑ d : Bool, nuBit q (x 0) d * f (Fin.cons d z')
    let g₁ : Cube m → ℝ := fun z' => ∑ d : Bool, nuBit q (x 0) d * phiBit q (x 0) d * f (Fin.cons d z')
    have hρ : |Real.sqrt (1 - q)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (by linarith)
    have hν'_nn : ∀ y', 0 ≤ noiseKernel (Real.sqrt (1 - q)) x' y' := fun y' =>
      noiseKernel_nonneg hρ x' y'
    have hL : ∑ y : Cube (m + 1), noiseKernel (Real.sqrt (1 - q)) x y * (biasedNoiseOp q x η f y) ^ 4 =
        ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' *
          ∑ b : Bool, nuBit q (x 0) b *
            (biasedNoiseOp q x' η g₀ y' + η * phiBit q (x 0) b * biasedNoiseOp q x' η g₁ y') ^ 4 := by
      rw [← Fintype.sum_equiv (cubeSuccEquiv m) (fun p =>
        noiseKernel (Real.sqrt (1 - q)) x (Fin.cons p.1 p.2) *
          (biasedNoiseOp q x η f (Fin.cons p.1 p.2)) ^ 4)
        (fun y => noiseKernel (Real.sqrt (1 - q)) x y * (biasedNoiseOp q x η f y) ^ 4)
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun y' _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [noiseKernel_cons, biasedNoiseOp_succ]
      ring
    have h1bit : ∀ y' : Cube m,
        ∑ b : Bool, nuBit q (x 0) b *
          (biasedNoiseOp q x' η g₀ y' + η * phiBit q (x 0) b * biasedNoiseOp q x' η g₁ y') ^ 4 ≤
          ((biasedNoiseOp q x' η g₀ y') ^ 2 + (biasedNoiseOp q x' η g₁ y') ^ 2) ^ 2 := by
      intro y'
      have h := pbiased_bonami_24_onebit hq0 hq1 (x 0) (biasedNoiseOp q x' η g₀ y') (biasedNoiseOp q x' η g₁ y')
      refine (le_of_eq ?_).trans h
      refine sum_congr rfl fun b _ => by dsimp [η]; ring_nf
    let A : Cube m → ℝ := fun y' => (biasedNoiseOp q x' η g₀ y') ^ 2
    let B : Cube m → ℝ := fun y' => (biasedNoiseOp q x' η g₁ y') ^ 2
    have hmink : ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * (A y' + B y') ^ 2 ≤
        (Real.sqrt (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * A y' ^ 2) +
          Real.sqrt (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * B y' ^ 2)) ^ 2 := by
      have hexp2 : ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * (A y' + B y') ^ 2 =
          (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * A y' ^ 2) +
            2 * (∑ y' : Cube m, (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x' y') * A y') *
              (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x' y') * B y')) +
            (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * B y' ^ 2) := by
        have hterm : ∀ y', noiseKernel (Real.sqrt (1 - q)) x' y' * (A y' + B y') ^ 2 =
            noiseKernel (Real.sqrt (1 - q)) x' y' * A y' ^ 2 +
              2 * ((Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x' y') * A y') *
                (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x' y') * B y')) +
              noiseKernel (Real.sqrt (1 - q)) x' y' * B y' ^ 2 := fun y' => by
          have hsq : Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x' y') ^ 2 =
              noiseKernel (Real.sqrt (1 - q)) x' y' := Real.sq_sqrt (hν'_nn y')
          nlinarith [hsq]
        simp_rw [hterm, sum_add_distrib, ← mul_sum]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Cube m))
        (fun y' => Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x' y') * A y')
        (fun y' => Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x' y') * B y')
      have hAu : ∑ y' : Cube m, (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x' y') * A y') ^ 2 =
          ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * A y' ^ 2 :=
        sum_congr rfl fun y' _ => by rw [mul_pow, Real.sq_sqrt (hν'_nn y')]
      have hBv : ∑ y' : Cube m, (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x' y') * B y') ^ 2 =
          ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * B y' ^ 2 :=
        sum_congr rfl fun y' _ => by rw [mul_pow, Real.sq_sqrt (hν'_nn y')]
      rw [hAu, hBv] at hcs
      have hsumA_nn : 0 ≤ ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * A y' ^ 2 :=
        sum_nonneg fun y' _ => mul_nonneg (hν'_nn y') (sq_nonneg _)
      have hsumB_nn : 0 ≤ ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * B y' ^ 2 :=
        sum_nonneg fun y' _ => mul_nonneg (hν'_nn y') (sq_nonneg _)
      have hcs_sqrt : ∑ y' : Cube m, (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x' y') * A y') *
            (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x' y') * B y') ≤
          Real.sqrt (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * A y' ^ 2) *
            Real.sqrt (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * B y' ^ 2) := by
        rw [← Real.sqrt_mul hsumA_nn]
        exact Real.le_sqrt_of_sq_le hcs
      rw [hexp2]
      calc ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * A y' ^ 2 +
              2 * ∑ y' : Cube m, (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x' y') * A y') *
                (Real.sqrt (noiseKernel (Real.sqrt (1 - q)) x' y') * B y') +
              ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * B y' ^ 2
          ≤ ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * A y' ^ 2 +
              2 * (Real.sqrt (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * A y' ^ 2) *
                Real.sqrt (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * B y' ^ 2)) +
              ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * B y' ^ 2 := by
            linarith [hcs_sqrt]
        _ = (Real.sqrt (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * A y' ^ 2) +
              Real.sqrt (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * B y' ^ 2)) ^ 2 := by
            rw [add_sq, Real.sq_sqrt hsumA_nn, Real.sq_sqrt hsumB_nn]; ring
    have hih0 : Real.sqrt (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * A y' ^ 2) ≤
        ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * g₀ y' ^ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨sum_nonneg fun y' _ => mul_nonneg (hν'_nn y') (sq_nonneg _), ?_⟩
      have hsq : ∀ t : ℝ, (t ^ 2) ^ 2 = t ^ 4 := fun t => by ring
      simpa [A, hsq] using ih x' g₀
    have hih1 : Real.sqrt (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * B y' ^ 2) ≤
        ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * g₁ y' ^ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨sum_nonneg fun y' _ => mul_nonneg (hν'_nn y') (sq_nonneg _), ?_⟩
      have hsq : ∀ t : ℝ, (t ^ 2) ^ 2 = t ^ 4 := fun t => by ring
      simpa [B, hsq] using ih x' g₁
    have hR : (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * g₀ y' ^ 2) +
          (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * g₁ y' ^ 2) =
        ∑ y : Cube (m + 1), noiseKernel (Real.sqrt (1 - q)) x y * f y ^ 2 := by
      rw [← sum_add_distrib]
      have hpt : ∀ y', noiseKernel (Real.sqrt (1 - q)) x' y' * g₀ y' ^ 2 +
            noiseKernel (Real.sqrt (1 - q)) x' y' * g₁ y' ^ 2 =
          ∑ b : Bool, noiseKernel (Real.sqrt (1 - q)) x (Fin.cons b y') * f (Fin.cons b y') ^ 2 := by
        intro y'
        rw [← mul_add]
        have hp : g₀ y' ^ 2 + g₁ y' ^ 2 =
            ∑ b : Bool, nuBit q (x 0) b * f (Fin.cons b y') ^ 2 := by
          have hp1 : g₀ y' = nuBit q (x 0) false * f (Fin.cons false y') +
              nuBit q (x 0) true * f (Fin.cons true y') := by
            dsimp [g₀]; simp [add_comm]
          have hp2 : g₁ y' = nuBit q (x 0) false * phiBit q (x 0) false * f (Fin.cons false y') +
              nuBit q (x 0) true * phiBit q (x 0) true * f (Fin.cons true y') := by
            dsimp [g₁]; simp [add_comm]
          rw [hp1, hp2, Fintype.sum_bool, add_comm (nuBit q (x 0) true * f (Fin.cons true y') ^ 2)]
          simpa [mul_assoc] using nuBit_bool_parseval hq0 hq1 (x 0) (f (Fin.cons false y')) (f (Fin.cons true y'))
        rw [hp, mul_sum]
        refine sum_congr rfl fun b _ => by rw [noiseKernel_cons]; ring
      simp_rw [hpt]
      rw [← Fintype.sum_equiv (cubeSuccEquiv m) (fun p =>
        noiseKernel (Real.sqrt (1 - q)) x (Fin.cons p.1 p.2) * f (Fin.cons p.1 p.2) ^ 2)
        (fun y => noiseKernel (Real.sqrt (1 - q)) x y * f y ^ 2)
        (fun _ => rfl), Fintype.sum_prod_type, sum_comm]
    calc ∑ y : Cube (m + 1), noiseKernel (Real.sqrt (1 - q)) x y * (biasedNoiseOp q x η f y) ^ 4
        = ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' *
            ∑ b : Bool, nuBit q (x 0) b *
              (biasedNoiseOp q x' η g₀ y' + η * phiBit q (x 0) b * biasedNoiseOp q x' η g₁ y') ^ 4 := hL
      _ ≤ ∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * (A y' + B y') ^ 2 :=
            sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (h1bit y') (hν'_nn y')
      _ ≤ (Real.sqrt (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * A y' ^ 2) +
            Real.sqrt (∑ y' : Cube m, noiseKernel (Real.sqrt (1 - q)) x' y' * B y' ^ 2)) ^ 2 := hmink
      _ ≤ (∑ y : Cube (m + 1), noiseKernel (Real.sqrt (1 - q)) x y * f y ^ 2) ^ 2 := by
            rw [← hR]
            refine pow_le_pow_left₀ (by positivity) (add_le_add hih0 hih1) 2

private lemma biasedNoiseOp_proj_eq {n s : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (x : Cube n) (η : ℝ) (h : Cube n → ℝ) :
    let L : Cube n → ℝ := fun y =>
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard s,
        biasedFourierCoeff q x h T * biasedWalsh q x T y
    biasedNoiseOp q x η L = fun y => η ^ s * L y := by
  intro L
  ext y
  have hfc : ∀ S : Finset (Fin n), biasedFourierCoeff q x L S =
      if S.card = s then biasedFourierCoeff q x h S else 0 := by
    intro S
    unfold biasedFourierCoeff
    dsimp [L]
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    have hterm : ∀ T ∈ (univ : Finset (Fin n)).powersetCard s,
        (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
          (biasedFourierCoeff q x h T * biasedWalsh q x T y) * biasedWalsh q x S y) =
          biasedFourierCoeff q x h T * (if T = S then 1 else 0) := by
      intro T _
      have horth := biasedWalsh_orthonormal hq0 hq1 x T S
      calc ∑ y : Cube n, noiseKernel (Real.sqrt (1 - q)) x y *
              (biasedFourierCoeff q x h T * biasedWalsh q x T y) * biasedWalsh q x S y
          = biasedFourierCoeff q x h T * ∑ y : Cube n,
              noiseKernel (Real.sqrt (1 - q)) x y * biasedWalsh q x T y * biasedWalsh q x S y := by
            rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
        _ = biasedFourierCoeff q x h T * (if T = S then 1 else 0) := by rw [horth]
    rw [sum_congr rfl hterm]
    by_cases hS : S.card = s
    · rw [if_pos hS]
      have hmem : S ∈ (univ : Finset (Fin n)).powersetCard s :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
      rw [Finset.sum_eq_single S (fun T _ hTS => by simp [hTS]) (fun h => absurd hmem h)]
      simp; rfl
    · rw [if_neg hS]
      refine sum_eq_zero fun T hT => ?_
      have hne : T ≠ S := by
        intro hTS; subst hTS; exact hS (Finset.mem_powersetCard.mp hT).2
      simp [hne]
  unfold biasedNoiseOp
  simp_rw [hfc]
  calc ∑ S : Finset (Fin n),
          η ^ S.card * (if S.card = s then biasedFourierCoeff q x h S else 0) * biasedWalsh q x S y
      = ∑ S ∈ (univ : Finset (Fin n)).powersetCard s,
          η ^ s * biasedFourierCoeff q x h S * biasedWalsh q x S y := by
        have hpull : ∀ S : Finset (Fin n),
            η ^ S.card * (if S.card = s then biasedFourierCoeff q x h S else 0) * biasedWalsh q x S y =
            if S.card = s then η ^ s * biasedFourierCoeff q x h S * biasedWalsh q x S y else 0 := by
          intro S; by_cases hSc : S.card = s <;> simp [hSc]
        simp_rw [hpull]
        rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => S.card = s)]
        have hf : (univ : Finset (Fin n)).powersetCard s =
            (univ : Finset (Finset (Fin n))).filter (fun S => S.card = s) := by
          ext S; simp [Finset.mem_powersetCard]
        rw [hf]
    _ = η ^ s * L y := by
        dsimp [L]; rw [mul_sum]; refine sum_congr rfl fun S _ => by ring

private lemma biased_levelWeight_le_Lpr {n r s : ℕ} (hr : 2 ≤ r) {q₁ : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ ≤ 1) (x : Cube n) (h : Cube n → ℝ) :
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard s, (biasedFourierCoeff q₁ x h T) ^ 2 ≤
      (9 / q₁) ^ ((s : ℝ) / (r : ℝ)) *
        (∑ y : Cube n, noiseKernel (Real.sqrt (1 - q₁)) x y *
          |h y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1))) ^ (((r : ℝ) + 1) / (r : ℝ)) := by
  let ν : Cube n → ℝ := fun y => noiseKernel (Real.sqrt (1 - q₁)) x y
  have hρ₁ : |Real.sqrt (1 - q₁)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hν_nn : ∀ y, 0 ≤ ν y := fun y => noiseKernel_nonneg hρ₁ x y
  let L : Cube n → ℝ := fun y =>
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard s,
      biasedFourierCoeff q₁ x h T * biasedWalsh q₁ x T y
  let W : ℝ := ∑ T ∈ (univ : Finset (Fin n)).powersetCard s, (biasedFourierCoeff q₁ x h T) ^ 2
  have hW_nn : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · change W ≤ _
    rw [← hW0]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (sum_nonneg fun y _ => mul_nonneg (hν_nn y) (Real.rpow_nonneg (abs_nonneg _) _)) _)
  have hL2 : ∑ y : Cube n, ν y * (L y) ^ 2 = W := by
    have hsq : ∀ y, ν y * (L y) ^ 2 =
        ∑ T ∈ (univ : Finset (Fin n)).powersetCard s,
          ∑ T' ∈ (univ : Finset (Fin n)).powersetCard s,
            (biasedFourierCoeff q₁ x h T * biasedFourierCoeff q₁ x h T') *
              (ν y * biasedWalsh q₁ x T y * biasedWalsh q₁ x T' y) := by
      intro y
      dsimp [L]
      rw [sq, sum_mul, mul_sum]
      refine sum_congr rfl fun T _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun T' _ => by ring
    simp_rw [hsq]
    rw [sum_comm]
    calc ∑ T ∈ (univ : Finset (Fin n)).powersetCard s,
          ∑ y : Cube n, ∑ T' ∈ (univ : Finset (Fin n)).powersetCard s,
            (biasedFourierCoeff q₁ x h T * biasedFourierCoeff q₁ x h T') *
              (ν y * biasedWalsh q₁ x T y * biasedWalsh q₁ x T' y)
        = ∑ T ∈ (univ : Finset (Fin n)).powersetCard s,
            ∑ T' ∈ (univ : Finset (Fin n)).powersetCard s,
              (biasedFourierCoeff q₁ x h T * biasedFourierCoeff q₁ x h T') *
                ∑ y : Cube n, ν y * biasedWalsh q₁ x T y * biasedWalsh q₁ x T' y := by
          refine sum_congr rfl fun T _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun T' _ => (mul_sum _ _ _).symm
      _ = ∑ T ∈ (univ : Finset (Fin n)).powersetCard s, (biasedFourierCoeff q₁ x h T) ^ 2 := by
          refine sum_congr rfl fun T hT => ?_
          have hinner : ∀ T' ∈ (univ : Finset (Fin n)).powersetCard s,
              (biasedFourierCoeff q₁ x h T * biasedFourierCoeff q₁ x h T') *
                ∑ y : Cube n, ν y * biasedWalsh q₁ x T y * biasedWalsh q₁ x T' y =
              if T = T' then (biasedFourierCoeff q₁ x h T) ^ 2 else 0 := by
            intro T' _
            rw [biasedWalsh_orthonormal hq₁0 hq₁1 x T T']
            split_ifs with hTT'
            · subst hTT'; ring
            · ring
          rw [sum_congr rfl hinner]
          simp [hT]
  have hWhL : W = ∑ y : Cube n, ν y * h y * L y := by
    dsimp [W, L]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    have : ∑ y : Cube n, ν y * h y * (biasedFourierCoeff q₁ x h T * biasedWalsh q₁ x T y) =
        biasedFourierCoeff q₁ x h T * ∑ y : Cube n, ν y * h y * biasedWalsh q₁ x T y := by
      rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    rw [this]
    change (biasedFourierCoeff q₁ x h T) ^ 2 = biasedFourierCoeff q₁ x h T * biasedFourierCoeff q₁ x h T
    ring
  set η : ℝ := q₁ ^ ((1 : ℝ) / 4) / Real.sqrt 3
  have hη_pos : 0 < η := by positivity
  have hη4_inv : (η ^ 4)⁻¹ = 9 / q₁ := by
    have hη4 : η ^ 4 = q₁ / 9 := by
      dsimp [η]
      have hq4 : ((q₁ ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 = q₁ := by
        rw [← Real.rpow_natCast (q₁ ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hq₁0.le, ← Real.rpow_mul hq₁0.le]
        norm_num
      calc (q₁ ^ ((1 : ℝ) / 4) / Real.sqrt 3) ^ 4
          = ((q₁ ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 / (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = q₁ / 3 ^ 2 := by rw [hq4, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        _ = q₁ / 9 := by norm_num
    rw [hη4, inv_div]
  have hL4 : ∑ y : Cube n, ν y * (L y) ^ 4 ≤ (9 / q₁) ^ s * W ^ 2 := by
    have hbon := pbiased_bonami_24 hq₁0 hq₁1 x L
    rw [biasedNoiseOp_proj_eq hq₁0 hq₁1 x η h, hL2] at hbon
    have hmul : ∑ y : Cube n, ν y * (η ^ s * L y) ^ 4 = (η ^ 4) ^ s * ∑ y : Cube n, ν y * (L y) ^ 4 := by
      rw [mul_sum]; refine sum_congr rfl fun y _ => by ring
    rw [hmul] at hbon
    have hpow_pos : 0 < (η ^ 4) ^ s := pow_pos (pow_pos hη_pos 4) s
    rw [← le_div_iff₀' hpow_pos] at hbon
    refine hbon.trans (le_of_eq ?_)
    rw [div_eq_mul_inv, ← inv_pow, hη4_inv, mul_comm]
  set pm : ℝ := (2 * (r : ℝ)) / ((r : ℝ) + 1)
  set rm : ℝ := (2 * (r : ℝ)) / ((r : ℝ) - 1)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    linarith
  have hpm_pos : 0 < pm := by positivity
  have hrm_pos : 0 < rm := by positivity
  have hconj : 1 / pm + 1 / rm = 1 := by
    dsimp [pm, rm]; field_simp [hr_pos.ne']; ring
  set κ : ℝ := (9 / q₁) ^ s
  have hκ_pos : 0 < κ := pow_pos (by positivity) s
  have hLrm : (∑ y : Cube n, ν y * |L y| ^ rm) ^ (1 / rm) ≤
      κ ^ (1 / (2 * (r : ℝ))) * W ^ ((1 : ℝ) / 2) := by
    rcases eq_or_lt_of_le hr with rfl | hr3
    · have hrm4 : rm = 4 := by dsimp [rm]; norm_num
      rw [hrm4]
      have habs4 : ∀ y, |L y| ^ (4 : ℝ) = (L y) ^ 4 := fun y => by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← abs_pow,
          abs_of_nonneg (by positivity : 0 ≤ (L y) ^ 4)]
      simp_rw [habs4]
      have hpow := Real.rpow_le_rpow (sum_nonneg fun y _ => mul_nonneg (hν_nn y) (by positivity))
        hL4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow hκ_pos.le (sq_nonneg _), ← Real.rpow_natCast W 2, ← Real.rpow_mul hW_pos.le] at hpow
      norm_num at hpow ⊢; exact hpow
    · set α : ℝ := 1 / ((r : ℝ) - 1)
      have hα0 : 0 < α := by positivity
      have hα1 : α < 1 := by
        dsimp [α]; rw [div_lt_one hr1_pos, lt_sub_iff_add_lt]
        norm_num; exact_mod_cast (by omega : 2 < r)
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
        have h2eq : (L y) ^ 2 = |L y| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
        rw [Real.mul_rpow (hν_nn y) (by positivity), Real.mul_rpow (hν_nn y) (sq_nonneg _),
          h4eq, h2eq, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
        have hνcomb : (ν y) ^ α * (ν y) ^ (1 - α) = ν y := by
          rw [← Real.rpow_add' (hν_nn y) (by norm_num : α + (1 - α) ≠ 0), add_sub_cancel, Real.rpow_one]
        have hsum_exp : 4 * α + 2 * (1 - α) = rm := by
          dsimp [α, rm]; field_simp [hr1_pos.ne']; ring
        have hLcomb : |L y| ^ (4 * α) * |L y| ^ (2 * (1 - α)) = |L y| ^ rm := by
          rw [← Real.rpow_add' (abs_nonneg _) (by rw [hsum_exp]; exact hrm_pos.ne'), hsum_exp]
        calc (ν y) ^ α * |L y| ^ (4 * α) * ((ν y) ^ (1 - α) * |L y| ^ (2 * (1 - α)))
            = ((ν y) ^ α * (ν y) ^ (1 - α)) * (|L y| ^ (4 * α) * |L y| ^ (2 * (1 - α))) := by ring
          _ = ν y * |L y| ^ rm := by rw [hνcomb, hLcomb]
      rw [hL_eq, hL2] at hhold
      have hstep : ∑ y : Cube n, ν y * |L y| ^ rm ≤ (κ * W ^ 2) ^ α * W ^ (1 - α) :=
        hhold.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (sum_nonneg fun y _ => mul_nonneg (hν_nn y) (by positivity)) hL4 hα0.le)
          (Real.rpow_nonneg hW_pos.le _))
      have hpow := Real.rpow_le_rpow
        (sum_nonneg fun y _ => mul_nonneg (hν_nn y) (Real.rpow_nonneg (abs_nonneg _) _))
        hstep (by positivity : (0 : ℝ) ≤ 1 / rm)
      refine hpow.trans (le_of_eq ?_)
      rw [Real.mul_rpow hκ_pos.le (sq_nonneg _), ← Real.rpow_natCast W 2, ← Real.rpow_mul hW_pos.le,
        mul_assoc, ← Real.rpow_add' hW_pos.le (by push_cast; linarith : ((2 : ℕ) : ℝ) * α + (1 - α) ≠ 0),
        Real.mul_rpow (Real.rpow_nonneg hκ_pos.le _) (Real.rpow_nonneg hW_pos.le _),
        ← Real.rpow_mul hκ_pos.le, ← Real.rpow_mul hW_pos.le]
      congr 1
      · congr 1; dsimp [α, rm]; field_simp [hr_pos.ne', hr1_pos.ne']
      · congr 1; dsimp [α, rm]; field_simp [hr_pos.ne', hr1_pos.ne']; ring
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
      (κ ^ (1 / (2 * (r : ℝ))) * W ^ ((1 : ℝ) / 2)) := by
    calc W = ∑ y : Cube n, ν y * h y * L y := hWhL
      _ ≤ ∑ y : Cube n, |ν y * h y * L y| := sum_le_sum fun y _ => le_abs_self _
      _ = ∑ y : Cube n, ν y * |h y| * |L y| := by
          refine sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hν_nn y)]
      _ ≤ (∑ y : Cube n, ν y * |h y| ^ pm) ^ (1 / pm) * (∑ y : Cube n, ν y * |L y| ^ rm) ^ (1 / rm) :=
          hhold2
      _ ≤ (∑ y : Cube n, ν y * |h y| ^ pm) ^ (1 / pm) * (κ ^ (1 / (2 * (r : ℝ))) * W ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hLrm (Real.rpow_nonneg
            (sum_nonneg fun y _ => mul_nonneg (hν_nn y) (Real.rpow_nonneg (abs_nonneg _) _)) _)
  have hW_sqrt : W ^ ((1 : ℝ) / 2) ≤ (∑ y : Cube n, ν y * |h y| ^ pm) ^ (1 / pm) * κ ^ (1 / (2 * (r : ℝ))) := by
    have hW_half_pos : 0 < W ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hW_pos _
    have hW_eq : W = W ^ ((1 : ℝ) / 2) * W ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hW_pos]; norm_num
    conv_lhs at hW_le => rw [hW_eq]
    nlinarith [hW_half_pos, hW_le]
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hW_pos.le _) hW_sqrt 2
  have hW_sq : (W ^ ((1 : ℝ) / 2)) ^ 2 = W := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW_pos.le]; norm_num
  rw [hW_sq, mul_pow] at hsq
  have hA : (κ ^ (1 / (2 * (r : ℝ)))) ^ 2 = (9 / q₁) ^ ((s : ℝ) / (r : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ_pos.le]
    dsimp [κ]
    rw [← Real.rpow_natCast (9 / q₁) s, ← Real.rpow_mul (by positivity)]
    congr 1; field_simp [hr_pos.ne']
  have hB : ((∑ y : Cube n, ν y * |h y| ^ pm) ^ (1 / pm)) ^ 2 =
      (∑ y : Cube n, ν y * |h y| ^ pm) ^ (((r : ℝ) + 1) / (r : ℝ)) := by
    have hsum_nn : 0 ≤ ∑ y : Cube n, ν y * |h y| ^ pm :=
      sum_nonneg fun y _ => mul_nonneg (hν_nn y) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nn]
    congr 1; dsimp [pm]; field_simp [hr_pos.ne']
  rw [hA, hB] at hsq
  refine hsq.trans (le_of_eq (mul_comm _ _))

private lemma biasedFourierCoeff_uR_disjoint {n : ℕ} {q q₁ q₂ : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ ≤ 1) (_hq₂1 : q₂ ≤ 1)
    (hcomp : (1 - q₁) * (1 - q₂) = 1 - q)
    {R T : Finset (Fin n)} (hRT : Disjoint R T) (f : Cube n → ℝ) (x : Cube n) :
    biasedFourierCoeff q₁ x (uR q₂ R f) T =
      Real.sqrt q₁ ^ T.card * Real.sqrt (1 - q₂) ^ T.card * uR q (R ∪ T) f x := by
  rw [biasedFourierCoeff_eq_uR hq₁0 hq₁1 x (uR q₂ R f) T, mul_assoc]
  congr 1
  rw [← walsh_inversion (uR q₁ T (uR q₂ R f)) x, ← walsh_inversion (uR q (R ∪ T) f) x, mul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [fourierCoeff_uR, fourierCoeff_uR, fourierCoeff_uR]
  by_cases hTU : Disjoint T U
  · rw [if_pos hTU]
    have hunion_card : (T ∪ U).card = T.card + U.card := Finset.card_union_of_disjoint hTU
    have hdisj_iff : Disjoint R (T ∪ U) ↔ Disjoint (R ∪ T) U := by
      simp only [Finset.disjoint_union_right, Finset.disjoint_union_left]
      exact ⟨fun ⟨_, hRU⟩ => ⟨hRU, hTU⟩, fun ⟨hRU, _⟩ => ⟨hRT, hRU⟩⟩
    have hunion_eq : R ∪ (T ∪ U) = (R ∪ T) ∪ U := (Finset.union_assoc R T U).symm
    simp only [hunion_card, hdisj_iff, hunion_eq]
    have hsqrt_prod : Real.sqrt (1 - q₁) * Real.sqrt (1 - q₂) = Real.sqrt (1 - q) := by
      rw [← Real.sqrt_mul (by linarith), hcomp]
    split_ifs
    · have hpow : Real.sqrt (1 - q₁) ^ U.card * Real.sqrt (1 - q₂) ^ U.card = Real.sqrt (1 - q) ^ U.card := by
        rw [← mul_pow, hsqrt_prod]
      rw [pow_add, ← hpow]; ring
    · ring
  · have hnd : ¬Disjoint (R ∪ T) U := fun hd => hTU (Finset.disjoint_union_left.mp hd).2
    rw [if_neg hTU, if_neg hnd]; ring

/-- Multi-step hypercube jump inequality: for all `2 ≤ r < m`, `q ∈ (0, 1]`,
    `q₂ = (r / m) * q`, `q₁ = (q - q₂) / (1 - q₂) ∈ (0, 1]`. -/
theorem thm_Q_JUMP_step {n r m : ℕ} (hr : 2 ≤ r) (hrm : r < m) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : Cube n → ℝ) :
    let q₂ : ℝ := ((r : ℝ) / (m : ℝ)) * q
    let q₁ : ℝ := (q - q₂) / (1 - q₂)
    F_m m q f ≤
      ((m : ℝ) / (r : ℝ)) *
        ((m : ℝ) ^ m /
          (((m - r : ℕ) : ℝ) ^ (m - r) * (r : ℝ) ^ r * (Nat.choose m r : ℝ))) *
        (9 / q₁) ^ (((m - r : ℕ) : ℝ) / (r : ℝ)) *
        F_m r q₂ f := by
  intro q₂ q₁
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hrm_lt : (r : ℝ) < (m : ℝ) := by exact_mod_cast hrm
  have hq₂0 : 0 < q₂ := by dsimp [q₂]; positivity
  have hq₂_lt_q : q₂ < q := by
    dsimp [q₂]
    have hrm_lt1 : (r : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr hrm_lt
    nlinarith
  have hq₂1 : q₂ < 1 := hq₂_lt_q.trans_le hq1
  have h1mq₂ : 0 < 1 - q₂ := by linarith
  have hq₁0 : 0 < q₁ := by dsimp [q₁]; positivity
  have hq₁1 : q₁ ≤ 1 := by
    dsimp [q₁]; rw [div_le_one h1mq₂]; linarith
  have hcomp : (1 - q₁) * (1 - q₂) = 1 - q := by
    dsimp [q₁]; field_simp [h1mq₂.ne']; ring
  set ρ₁ := Real.sqrt (1 - q₁)
  have hρ₁_abs : |ρ₁| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hchoose_pos : (0 : ℝ) < (Nat.choose m r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hrm.le)
  have hpt : ∀ x : Cube n,
      (m : ℝ) * (m.factorial : ℝ) ^ (1 / (m : ℝ)) *
        (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
          |uR q S f x| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^ (((m : ℝ) + 1) / (m : ℝ)) ≤
      (((m : ℝ) * (r.factorial : ℝ) ^ (1 / (r : ℝ)) / (Nat.choose m r : ℝ)) *
        (1 / (q₁ * (1 - q₂)) ^ (m - r) * (9 / q₁) ^ (((m - r : ℕ) : ℝ) / (r : ℝ)))) *
        ∑ y : Cube n, noiseKernel ρ₁ x y *
          (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
            |uR q₂ R f y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1))) ^ (((r : ℝ) + 1) / (r : ℝ)) := by
    intro x
    have hshearer := thm_A_LW_tensor (by omega : 1 ≤ r) hrm.le (fun S => uR q S f x)
    have hinner : ∀ R ∈ (univ : Finset (Fin n)).powersetCard r,
        (∑ S ∈ ((univ : Finset (Fin n)).powersetCard m).filter (fun S => R ⊆ S),
          (uR q S f x) ^ 2) ^ ((r : ℝ) / ((r : ℝ) + 1)) ≤
        (1 / (q₁ * (1 - q₂)) ^ (m - r) * (9 / q₁) ^ (((m - r : ℕ) : ℝ) / (r : ℝ))) ^
          ((r : ℝ) / ((r : ℝ) + 1)) *
          ∑ y : Cube n, noiseKernel ρ₁ x y * |uR q₂ R f y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1)) := by
      intro R hR
      have hRcard : R.card = r := (Finset.mem_powersetCard.mp hR).2
      have hsub_eq : ∑ S ∈ ((univ : Finset (Fin n)).powersetCard m).filter (fun S => R ⊆ S),
            (q₁ * (1 - q₂)) ^ (m - r) * (uR q S f x) ^ 2 =
          ∑ T ∈ ((univ : Finset (Fin n)).powersetCard (m - r)).filter (fun T => Disjoint R T),
            (biasedFourierCoeff q₁ x (uR q₂ R f) T) ^ 2 := by
        refine Finset.sum_bij (fun S _ => S \ R) ?_ ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSm, hRS⟩
          have hScard : S.card = m := (Finset.mem_powersetCard.mp hSm).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_sdiff_of_subset hRS, hScard, hRcard]
          · exact Finset.disjoint_left.mpr fun a ha hba => (Finset.mem_sdiff.mp hba).2 ha
        · intro S₁ hS₁ S₂ hS₂ hEq
          have h1 : R ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
          have h2 : R ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
          rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
        · intro T hT
          rcases Finset.mem_filter.mp hT with ⟨hTm, hdisj⟩
          have hTcard : T.card = m - r := (Finset.mem_powersetCard.mp hTm).2
          refine ⟨R ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            Finset.subset_union_left⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj, hRcard, hTcard]; omega
          · exact Finset.union_sdiff_cancel_left hdisj
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSm, hRS⟩
          have hScard : S.card = m := (Finset.mem_powersetCard.mp hSm).2
          have hcard_sdiff : (S \ R).card = m - r := by
            rw [Finset.card_sdiff_of_subset hRS, hScard, hRcard]
          have hunion : R ∪ (S \ R) = S := Finset.union_sdiff_of_subset hRS
          have hfc := biasedFourierCoeff_uR_disjoint (R := R) (T := S \ R) hq₁0 hq₁1 hq₂1.le hcomp
            (Finset.disjoint_left.mpr fun a ha hba => (Finset.mem_sdiff.mp hba).2 ha) f x
          rw [hcard_sdiff, hunion] at hfc
          have hsq1 : (Real.sqrt q₁ ^ (m - r)) ^ 2 = q₁ ^ (m - r) := by
            rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hq₁0.le]
          have hsq2 : (Real.sqrt (1 - q₂) ^ (m - r)) ^ 2 = (1 - q₂) ^ (m - r) := by
            rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt h1mq₂.le]
          rw [hfc, mul_pow, mul_pow, mul_pow, hsq1, hsq2]
      have hsum_le : (q₁ * (1 - q₂)) ^ (m - r) *
          ∑ S ∈ ((univ : Finset (Fin n)).powersetCard m).filter (fun S => R ⊆ S),
            (uR q S f x) ^ 2 ≤
          ∑ T ∈ (univ : Finset (Fin n)).powersetCard (m - r),
            (biasedFourierCoeff q₁ x (uR q₂ R f) T) ^ 2 := by
        rw [mul_sum, hsub_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have hlev := hsum_le.trans (biased_levelWeight_le_Lpr hr hq₁0 hq₁1 x (uR q₂ R f))
      have hfac_pos : 0 < (q₁ * (1 - q₂)) ^ (m - r) := pow_pos (mul_pos hq₁0 h1mq₂) _
      have hdiv : ∑ S ∈ ((univ : Finset (Fin n)).powersetCard m).filter (fun S => R ⊆ S),
            (uR q S f x) ^ 2 ≤
          (1 / (q₁ * (1 - q₂)) ^ (m - r) * (9 / q₁) ^ (((m - r : ℕ) : ℝ) / (r : ℝ))) *
            (∑ y : Cube n, noiseKernel ρ₁ x y *
              |uR q₂ R f y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1))) ^ (((r : ℝ) + 1) / (r : ℝ)) := by
        rw [one_div, mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hfac_pos]
        exact hlev
      have hpow := Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) hdiv
        (by positivity : (0 : ℝ) ≤ (r : ℝ) / ((r : ℝ) + 1))
      refine hpow.trans (le_of_eq ?_)
      have hsum_nn : 0 ≤ ∑ y : Cube n, noiseKernel ρ₁ x y *
          |uR q₂ R f y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1)) :=
        sum_nonneg fun y _ => mul_nonneg (noiseKernel_nonneg hρ₁_abs x y) (Real.rpow_nonneg (abs_nonneg _) _)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hsum_nn _), ← Real.rpow_mul hsum_nn,
        show (((r : ℝ) + 1) / (r : ℝ)) * ((r : ℝ) / ((r : ℝ) + 1)) = 1 by field_simp [hr_pos.ne'],
        Real.rpow_one]
    have hsum_R : ∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
        (∑ S ∈ ((univ : Finset (Fin n)).powersetCard m).filter (fun S => R ⊆ S),
          (uR q S f x) ^ 2) ^ ((r : ℝ) / ((r : ℝ) + 1)) ≤
        (1 / (q₁ * (1 - q₂)) ^ (m - r) * (9 / q₁) ^ (((m - r : ℕ) : ℝ) / (r : ℝ))) ^
          ((r : ℝ) / ((r : ℝ) + 1)) *
          ∑ y : Cube n, noiseKernel ρ₁ x y *
            ∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
              |uR q₂ R f y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1)) := by
      calc ∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
              (∑ S ∈ ((univ : Finset (Fin n)).powersetCard m).filter (fun S => R ⊆ S),
                (uR q S f x) ^ 2) ^ ((r : ℝ) / ((r : ℝ) + 1))
          ≤ ∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
              (1 / (q₁ * (1 - q₂)) ^ (m - r) * (9 / q₁) ^ (((m - r : ℕ) : ℝ) / (r : ℝ))) ^
                ((r : ℝ) / ((r : ℝ) + 1)) *
                ∑ y : Cube n, noiseKernel ρ₁ x y *
                  |uR q₂ R f y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1)) := sum_le_sum hinner
        _ = (1 / (q₁ * (1 - q₂)) ^ (m - r) * (9 / q₁) ^ (((m - r : ℕ) : ℝ) / (r : ℝ))) ^
              ((r : ℝ) / ((r : ℝ) + 1)) *
              ∑ y : Cube n, noiseKernel ρ₁ x y *
                ∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
                  |uR q₂ R f y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1)) := by
            rw [← mul_sum]; congr 1
            rw [sum_comm]
            refine sum_congr rfl fun y _ => (mul_sum _ _ _).symm
    have hpow := Real.rpow_le_rpow
      (sum_nonneg fun _ _ => Real.rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _)
      hsum_R (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) / (r : ℝ))
    have hsum_y_nn : 0 ≤ ∑ y : Cube n, noiseKernel ρ₁ x y *
        ∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
          |uR q₂ R f y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1)) :=
      sum_nonneg fun y _ => mul_nonneg (noiseKernel_nonneg hρ₁_abs x y)
        (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.mul_rpow (by positivity) hsum_y_nn,
      ← Real.rpow_mul (by positivity :
        0 ≤ 1 / (q₁ * (1 - q₂)) ^ (m - r) * (9 / q₁) ^ (((m - r : ℕ) : ℝ) / (r : ℝ))),
      show ((r : ℝ) / ((r : ℝ) + 1)) * (((r : ℝ) + 1) / (r : ℝ)) = 1 by field_simp [hr_pos.ne'],
      Real.rpow_one] at hpow
    have hjens := weighted_rpow_ge_rpow_weighted (univ : Finset (Cube n))
      (w := fun y => noiseKernel ρ₁ x y)
      (g := fun y => ∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
        |uR q₂ R f y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1)))
      (p := ((r : ℝ) + 1) / (r : ℝ))
      (fun y _ => noiseKernel_nonneg hρ₁_abs x y) (sum_noiseKernel ρ₁ x)
      (fun _ _ => sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (by rw [one_le_div hr_pos]; linarith)
    have hcomb := hshearer.trans (mul_le_mul_of_nonneg_left
      (hpow.trans (mul_le_mul_of_nonneg_left hjens (by positivity))) (by positivity))
    refine hcomb.trans (le_of_eq ?_)
    ring
  have hexp := expect_mono hpt
  conv_rhs at hexp => rw [expect_const_mul, expect_noiseKernel_sum]
  have hmul := mul_le_mul_of_nonneg_left hexp (pow_nonneg hq0.le m)
  rw [expect_const_mul] at hmul
  have hcancel : q ^ m * (1 / (q₁ * (1 - q₂)) ^ (m - r)) =
      ((m : ℝ) ^ m / (((m - r : ℕ) : ℝ) ^ (m - r) * (r : ℝ) ^ r)) * q₂ ^ r := by
    have hq₁_prod : q₁ * (1 - q₂) = ((m - r : ℕ) : ℝ) / (m : ℝ) * q := by
      dsimp [q₁, q₂]
      rw [div_mul_cancel₀ _ h1mq₂.ne']
      have hcast : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := by
        rw [Nat.cast_sub hrm.le]
      rw [hcast]; field_simp [hm_pos.ne']
    have hq₂_eq : q₂ = ((r : ℝ) / (m : ℝ)) * q := rfl
    have hm_sub_pos : (0 : ℝ) < ((m - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - r)
    have hm_split : q ^ m = q ^ (m - r) * q ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hrm.le]
    have hm_nat : (m : ℝ) ^ m = (m : ℝ) ^ (m - r) * (m : ℝ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hrm.le]
    rw [hq₁_prod, hq₂_eq, hm_split, hm_nat]
    rw [mul_pow, div_pow, mul_pow, div_pow]
    field_simp [hq0.ne', hm_pos.ne', hr_pos.ne', hm_sub_pos.ne']
  have hr_fac_pos : (0 : ℝ) < (r.factorial : ℝ) ^ (1 / (r : ℝ)) := by positivity
  unfold F_m
  calc (m : ℝ) * (m.factorial : ℝ) ^ (1 / (m : ℝ)) * q ^ m *
          expect (fun x =>
            (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
              |uR q S f x| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^ (((m : ℝ) + 1) / (m : ℝ)))
      = q ^ m * ((m : ℝ) * (m.factorial : ℝ) ^ (1 / (m : ℝ)) *
          expect (fun x =>
            (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
              |uR q S f x| ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^ (((m : ℝ) + 1) / (m : ℝ)))) := by
        ring
    _ ≤ q ^ m *
          ((((m : ℝ) * (r.factorial : ℝ) ^ (1 / (r : ℝ)) / (Nat.choose m r : ℝ)) *
              (1 / (q₁ * (1 - q₂)) ^ (m - r) * (9 / q₁) ^ (((m - r : ℕ) : ℝ) / (r : ℝ)))) *
            expect (fun y =>
              (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
                |uR q₂ R f y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1))) ^ (((r : ℝ) + 1) / (r : ℝ)))) := hmul
    _ = ((m : ℝ) / (r : ℝ)) / (Nat.choose m r : ℝ) *
          (q ^ m * (1 / (q₁ * (1 - q₂)) ^ (m - r))) *
          (9 / q₁) ^ (((m - r : ℕ) : ℝ) / (r : ℝ)) *
          ((r : ℝ) * (r.factorial : ℝ) ^ (1 / (r : ℝ)) *
            expect (fun y =>
              (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
                |uR q₂ R f y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1))) ^ (((r : ℝ) + 1) / (r : ℝ)))) := by
        field_simp [hr_pos.ne', hchoose_pos.ne']
    _ = ((m : ℝ) / (r : ℝ)) / (Nat.choose m r : ℝ) *
          (((m : ℝ) ^ m / (((m - r : ℕ) : ℝ) ^ (m - r) * (r : ℝ) ^ r)) * q₂ ^ r) *
          (9 / q₁) ^ (((m - r : ℕ) : ℝ) / (r : ℝ)) *
          ((r : ℝ) * (r.factorial : ℝ) ^ (1 / (r : ℝ)) *
            expect (fun y =>
              (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
                |uR q₂ R f y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1))) ^ (((r : ℝ) + 1) / (r : ℝ)))) := by
        rw [hcancel]
    _ = ((m : ℝ) / (r : ℝ)) *
          ((m : ℝ) ^ m /
            (((m - r : ℕ) : ℝ) ^ (m - r) * (r : ℝ) ^ r * (Nat.choose m r : ℝ))) *
          (9 / q₁) ^ (((m - r : ℕ) : ℝ) / (r : ℝ)) *
          ((r : ℝ) * (r.factorial : ℝ) ^ (1 / (r : ℝ)) * q₂ ^ r *
            expect (fun y =>
              (∑ R ∈ (univ : Finset (Fin n)).powersetCard r,
                |uR q₂ R f y| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1))) ^ (((r : ℝ) + 1) / (r : ℝ)))) := by
        ring

private lemma binom_max_term_bound (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (r + s : ℝ) ^ (r + s) ≤
      ((r + s + 1 : ℕ) : ℝ) * ((s : ℝ) ^ s * (r : ℝ) ^ r * (Nat.choose (r + s) r : ℝ)) := by
  let T : ℕ → ℝ := fun k => (Nat.choose (r + s) k : ℝ) * (r : ℝ) ^ k * (s : ℝ) ^ (r + s - k)
  have hbinom : (r + s : ℝ) ^ (r + s) = ∑ k ∈ Finset.range (r + s + 1), T k := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [T]; ring
  have hT_nn : ∀ k, 0 ≤ T k := fun k => by dsimp [T]; positivity
  have hincr : ∀ k, k < r → T k ≤ T (k + 1) := by
    intro k hk
    have hrec : (Nat.choose (r + s) (k + 1) : ℝ) * (k + 1 : ℝ) =
        (Nat.choose (r + s) k : ℝ) * ((r + s - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (r + s) k
    have hpow : (r + s - k : ℕ) = (r + s - (k + 1)) + 1 := by omega
    have hT_mul : T (k + 1) * ((k + 1 : ℝ) * (s : ℝ)) =
        T k * ((r : ℝ) * ((r + s - k : ℕ) : ℝ)) := by
      dsimp [T]
      calc (Nat.choose (r + s) (k + 1) : ℝ) * (r : ℝ) ^ (k + 1) * (s : ℝ) ^ (r + s - (k + 1)) *
            ((k + 1 : ℝ) * (s : ℝ))
          = ((Nat.choose (r + s) (k + 1) : ℝ) * (k + 1 : ℝ)) *
              ((r : ℝ) ^ k * (r : ℝ)) * ((s : ℝ) ^ (r + s - (k + 1)) * (s : ℝ)) := by
            rw [pow_succ]; ring
        _ = ((Nat.choose (r + s) k : ℝ) * ((r + s - k : ℕ) : ℝ)) *
              ((r : ℝ) ^ k * (r : ℝ)) * (s : ℝ) ^ (r + s - k) := by
            rw [hrec, ← pow_succ, ← pow_succ, ← hpow]
        _ = T k * ((r : ℝ) * ((r + s - k : ℕ) : ℝ)) := by ring
    have hcmp : (k + 1 : ℝ) * (s : ℝ) ≤ (r : ℝ) * ((r + s - k : ℕ) : ℝ) := by
      exact_mod_cast (by
        have h1 : (k + 1) * s ≤ r * s + r * (r - k) := by
          have : k + 1 ≤ r := hk
          nlinarith
        have : r * s + r * (r - k) ≤ r * (r + s - k) := by
          have : s + (r - k) = r + s - k := by omega
          nlinarith
        linarith)
    have hks_pos : 0 < (k + 1 : ℝ) * (s : ℝ) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
      positivity
    nlinarith [hT_nn k, hT_mul, hcmp, hks_pos]
  have hdecr : ∀ k, r ≤ k → k < r + s → T (k + 1) ≤ T k := by
    intro k hkr hkrs
    have hrec : (Nat.choose (r + s) (k + 1) : ℝ) * (k + 1 : ℝ) =
        (Nat.choose (r + s) k : ℝ) * ((r + s - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (r + s) k
    have hpow : (r + s - k : ℕ) = (r + s - (k + 1)) + 1 := by omega
    have hT_mul : T (k + 1) * ((k + 1 : ℝ) * (s : ℝ)) =
        T k * ((r : ℝ) * ((r + s - k : ℕ) : ℝ)) := by
      dsimp [T]
      calc (Nat.choose (r + s) (k + 1) : ℝ) * (r : ℝ) ^ (k + 1) * (s : ℝ) ^ (r + s - (k + 1)) *
            ((k + 1 : ℝ) * (s : ℝ))
          = ((Nat.choose (r + s) (k + 1) : ℝ) * (k + 1 : ℝ)) *
              ((r : ℝ) ^ k * (r : ℝ)) * ((s : ℝ) ^ (r + s - (k + 1)) * (s : ℝ)) := by
            rw [pow_succ]; ring
        _ = ((Nat.choose (r + s) k : ℝ) * ((r + s - k : ℕ) : ℝ)) *
              ((r : ℝ) ^ k * (r : ℝ)) * (s : ℝ) ^ (r + s - k) := by
            rw [hrec, ← pow_succ, ← pow_succ, ← hpow]
        _ = T k * ((r : ℝ) * ((r + s - k : ℕ) : ℝ)) := by ring
    have hcmp : (r : ℝ) * ((r + s - k : ℕ) : ℝ) ≤ (k + 1 : ℝ) * (s : ℝ) := by
      exact_mod_cast (by
        have : r + s - k ≤ s := by omega
        nlinarith)
    have hks_pos : 0 < (k + 1 : ℝ) * (s : ℝ) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
      positivity
    nlinarith [hT_nn k, hT_mul, hcmp, hks_pos]
  have hmax : ∀ k ∈ Finset.range (r + s + 1), T k ≤ T r := by
    intro k hk
    have hk_le : k ≤ r + s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases le_total k r with hkr | hrk
    · have hchain : ∀ d, k + d ≤ r → T k ≤ T (k + d) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih => exact (ih (by omega)).trans (hincr (k + d) (by omega))
      have := hchain (r - k) (by omega)
      rwa [Nat.add_sub_cancel' hkr] at this
    · have hchain : ∀ d, r + d ≤ r + s → T (r + d) ≤ T r := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih => exact (hdecr (r + d) (by omega) (by omega)).trans (ih (by omega))
      have := hchain (k - r) (by omega)
      rwa [Nat.add_sub_cancel' hrk] at this
  rw [hbinom]
  calc ∑ k ∈ Finset.range (r + s + 1), T k
      ≤ ∑ _k ∈ Finset.range (r + s + 1), T r := Finset.sum_le_sum hmax
    _ = ((r + s + 1 : ℕ) : ℝ) * T r := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((r + s + 1 : ℕ) : ℝ) * ((s : ℝ) ^ s * (r : ℝ) ^ r * (Nat.choose (r + s) r : ℝ)) := by
        dsimp [T]; rw [Nat.add_sub_cancel_left]; ring

/-- Explicit multi-step hypercube jump degree-3 all-real bound (`m = 3`). -/
theorem thm_Q_JUMP_m3 {n : ℕ} (f : Cube n → ℝ) :
    BH_m 3 f ≤ 35342 * S12 f := by
  rw [← F_m_one_eq_BH_m]
  have hstep := thm_Q_JUMP_step (by norm_num : 2 ≤ 2) (by norm_num : 2 < 3)
    (q := 1) zero_lt_one le_rfl f
  dsimp only at hstep
  norm_num [Nat.choose] at hstep
  have hf2 := thm_F2_sharp_uniform (q := 2 / 3) (by norm_num) (by norm_num) f
  have hsqrt : Real.sqrt (2 / 3) ≤ 8165 / 10000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  calc F_m 3 1 f ≤ (81 / 8 : ℝ) * F_m 2 (2 / 3) f := hstep
    _ ≤ (81 / 8 : ℝ) * (4275 * Real.sqrt (2 / 3) * S12 f) :=
        mul_le_mul_of_nonneg_left hf2 (by norm_num)
    _ ≤ (81 / 8 : ℝ) * (4275 * (8165 / 10000) * S12 f) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) (S12_nonneg f)
    _ = ((81 / 8 : ℝ) * 4275 * (8165 / 10000)) * S12 f := by ring
    _ ≤ 35342 * S12 f := mul_le_mul_of_nonneg_right (by norm_num) (S12_nonneg f)

/-- Explicit multi-step hypercube jump degree-4 all-real bound (`m = 4`). -/
theorem thm_Q_JUMP_m4 {n : ℕ} (f : Cube n → ℝ) :
    BH_m 4 f ≤ 145118 * S12 f := by
  rw [← F_m_one_eq_BH_m]
  have hstep := thm_Q_JUMP_step (by norm_num : 2 ≤ 2) (by norm_num : 2 < 4)
    (q := 1) zero_lt_one le_rfl f
  dsimp only at hstep
  norm_num [Nat.choose] at hstep
  have hf2 := thm_F2_sharp_uniform (q := 1 / 2) (by norm_num) (by norm_num) f
  have hsqrt : Real.sqrt (1 / 2) ≤ 7072 / 10000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  calc F_m 4 1 f ≤ 48 * F_m 2 (1 / 2) f := hstep
    _ ≤ 48 * (4275 * Real.sqrt (1 / 2) * S12 f) :=
        mul_le_mul_of_nonneg_left hf2 (by norm_num)
    _ ≤ 48 * (4275 * (7072 / 10000) * S12 f) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) (S12_nonneg f)
    _ = ((48 : ℝ) * 4275 * (7072 / 10000)) * S12 f := by ring
    _ ≤ 145118 * S12 f := mul_le_mul_of_nonneg_right (by norm_num) (S12_nonneg f)

private lemma clog2_step_lt {k : ℕ} (hk : 4 ≤ k) : Nat.clog 2 (k / 2) + 1 ≤ Nat.clog 2 k := by
  have hr2 : 2 ≤ k / 2 := by omega
  have hc_pos : 1 ≤ Nat.clog 2 (k / 2) := by
    by_contra h0
    have hz : Nat.clog 2 (k / 2) = 0 := by omega
    have hle := Nat.clog_le_iff_le_pow (by norm_num : 1 < 2) |>.mp (le_of_eq hz)
    omega
  have hlt : 2 ^ (Nat.clog 2 (k / 2) - 1) < k / 2 := by
    by_contra hle
    push_neg at hle
    have := Nat.clog_le_iff_le_pow (by norm_num : 1 < 2) |>.mpr hle
    omega
  have hpow : 2 ^ (Nat.clog 2 (k / 2)) < k := by
    have : 2 ^ (Nat.clog 2 (k / 2)) = 2 * 2 ^ (Nat.clog 2 (k / 2) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hc_pos]
    omega
  by_contra hbad
  push_neg at hbad
  have hle : k ≤ 2 ^ (Nat.clog 2 (k / 2)) :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (by omega)
  omega

private lemma F_m_ratio_quasipoly :
    ∀ k : ℕ, 2 ≤ k → ∀ M : ℝ, (k : ℝ) ≤ M → ∀ {n : ℕ} (f : Cube n → ℝ),
      F_m k ((k : ℝ) / M) f ≤ 4275 * (8 * M) ^ (3 * Nat.clog 2 k) * S12 f := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk2 M hkM n f
    have hM_pos : 0 < M := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < k)) hkM
    rcases eq_or_lt_of_le hk2 with rfl | hk3
    · have hq0 : (0 : ℝ) < (2 : ℝ) / M := by positivity
      have hq1 : (2 : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr hkM
      have hf2 := thm_F2_sharp_uniform hq0.le hq1 f
      have hsqrt1 : Real.sqrt ((2 : ℝ) / M) ≤ 1 := Real.sqrt_le_one.mpr hq1
      have hclog2 : Nat.clog 2 2 = 1 := by decide
      have h8M1 : (1 : ℝ) ≤ 8 * M := by
        have h2M : (2 : ℝ) ≤ M := by exact_mod_cast hkM
        linarith
      have hpow1 : (1 : ℝ) ≤ (8 * M) ^ (3 * Nat.clog 2 2) := by
        rw [hclog2]; exact one_le_pow₀ h8M1
      calc F_m 2 ((2 : ℝ) / M) f
          ≤ 4275 * Real.sqrt ((2 : ℝ) / M) * S12 f := hf2
        _ ≤ 4275 * 1 * S12 f :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt1 (by norm_num)) (S12_nonneg f)
        _ ≤ (4275 * (8 * M) ^ (3 * Nat.clog 2 2)) * S12 f := by
            have h4275 : (4275 : ℝ) * 1 ≤ 4275 * (8 * M) ^ (3 * Nat.clog 2 2) :=
              mul_le_mul_of_nonneg_left hpow1 (by norm_num)
            exact mul_le_mul_of_nonneg_right h4275 (S12_nonneg f)
    · let r : ℕ := if k = 3 then 2 else k / 2
      have hr2 : 2 ≤ r := by dsimp [r]; split_ifs <;> omega
      have hrm : r < k := by dsimp [r]; split_ifs <;> omega
      have hrM : (r : ℝ) ≤ M := (by exact_mod_cast hrm.le : (r : ℝ) ≤ (k : ℝ)).trans hkM
      have hrM_lt : (r : ℝ) < M := lt_of_lt_of_le (by exact_mod_cast hrm) hkM
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have h3M : (3 : ℝ) ≤ M := (by exact_mod_cast (by omega : 3 ≤ k) : (3 : ℝ) ≤ (k : ℝ)).trans hkM
      have hq0 : (0 : ℝ) < (k : ℝ) / M := by positivity
      have hq1 : (k : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr hkM
      have hstep := thm_Q_JUMP_step hr2 hrm hq0 hq1 f
      dsimp only at hstep
      have hq₂_eq : ((r : ℝ) / (k : ℝ)) * ((k : ℝ) / M) = (r : ℝ) / M := by
        field_simp [hk_pos.ne']
      set s : ℕ := k - r
      have hs1 : 1 ≤ s := by omega
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
      have hq₁_lb : (s : ℝ) / M ≤ ((k : ℝ) / M - (r : ℝ) / M) / (1 - (r : ℝ) / M) := by
        have h1mr : 0 < 1 - (r : ℝ) / M := by rw [sub_pos, div_lt_one hM_pos]; exact hrM_lt
        have h1le : 1 - (r : ℝ) / M ≤ 1 := by
          have : 0 ≤ (r : ℝ) / M := by positivity
          linarith
        have hnum : (s : ℝ) / M = (k : ℝ) / M - (r : ℝ) / M := by
          have hs_eq : (s : ℝ) = (k : ℝ) - (r : ℝ) := by rw [Nat.cast_sub hrm.le]
          rw [hs_eq, sub_div]
        rw [← hnum]
        exact le_div_self (by positivity) h1mr h1le
      have hq₁_pos : 0 < ((k : ℝ) / M - (r : ℝ) / M) / (1 - (r : ℝ) / M) :=
        lt_of_lt_of_le (by positivity) hq₁_lb
      have h9q₁_le : 9 / (((k : ℝ) / M - (r : ℝ) / M) / (1 - (r : ℝ) / M)) ≤ 9 * M := by
        have h1 : 9 / (((k : ℝ) / M - (r : ℝ) / M) / (1 - (r : ℝ) / M)) ≤ 9 / ((s : ℝ) / M) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hq₁_lb
        refine h1.trans ?_
        rw [div_div_eq_mul_div, div_le_iff₀ hs_pos]
        have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        nlinarith [hM_pos]
      have hsr_le2 : (s : ℝ) / (r : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hr_pos]
        exact_mod_cast (by dsimp [r, s]; split_ifs <;> omega : s ≤ 2 * r)
      have h9pow : (9 / (((k : ℝ) / M - (r : ℝ) / M) / (1 - (r : ℝ) / M))) ^ ((s : ℝ) / (r : ℝ)) ≤
          (9 * M) ^ 2 := by
        have h1_le : (1 : ℝ) ≤ 9 * M := by linarith [h3M]
        calc (9 / (((k : ℝ) / M - (r : ℝ) / M) / (1 - (r : ℝ) / M))) ^ ((s : ℝ) / (r : ℝ))
            ≤ (9 * M) ^ ((s : ℝ) / (r : ℝ)) :=
              Real.rpow_le_rpow (div_nonneg (by norm_num) hq₁_pos.le) h9q₁_le (by positivity)
          _ ≤ (9 * M) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1_le hsr_le2
          _ = (9 * M) ^ 2 := by norm_num
      have hchoose_pos : (0 : ℝ) < (Nat.choose k r : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hrm.le)
      have hbinom : (k : ℝ) ^ k / ((s : ℝ) ^ s * (r : ℝ) ^ r * (Nat.choose k r : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) := by
        have hch := binom_max_term_bound r s (by omega) hs1
        have hrs : r + s = k := by omega
        have hrsR : (r : ℝ) + (s : ℝ) = (k : ℝ) := by exact_mod_cast hrs
        rw [hrs, hrsR] at hch
        exact (div_le_iff₀ (by positivity)).mpr hch
      have hkr_prod : ((k : ℝ) / (r : ℝ)) * ((k + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) := by
        have h1 : (k : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) * (r : ℝ) := by
          exact_mod_cast (by
            dsimp [r]
            split_ifs with hk3eq
            · subst hk3eq; norm_num
            · have : 4 ≤ k := by omega
              have hk1 : k + 1 ≤ 3 * (k / 2) := by omega
              nlinarith : k * (k + 1) ≤ 3 * k * r)
        calc ((k : ℝ) / (r : ℝ)) * ((k + 1 : ℕ) : ℝ)
            = ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) / (r : ℝ) := by ring
          _ ≤ (3 * (k : ℝ) * (r : ℝ)) / (r : ℝ) := div_le_div_of_nonneg_right h1 hr_pos.le
          _ = 3 * (k : ℝ) := by field_simp [hr_pos.ne']
      have hpref : ((k : ℝ) / (r : ℝ)) *
            ((k : ℝ) ^ k / ((s : ℝ) ^ s * (r : ℝ) ^ r * (Nat.choose k r : ℝ))) *
            (9 / (((k : ℝ) / M - (r : ℝ) / M) / (1 - (r : ℝ) / M))) ^ ((s : ℝ) / (r : ℝ)) ≤
          (8 * M) ^ 3 := by
        have hpow_nn : 0 ≤ (9 / (((k : ℝ) / M - (r : ℝ) / M) / (1 - (r : ℝ) / M))) ^ ((s : ℝ) / (r : ℝ)) :=
          Real.rpow_nonneg (div_nonneg (by norm_num) hq₁_pos.le) _
        calc ((k : ℝ) / (r : ℝ)) *
              ((k : ℝ) ^ k / ((s : ℝ) ^ s * (r : ℝ) ^ r * (Nat.choose k r : ℝ))) *
              (9 / (((k : ℝ) / M - (r : ℝ) / M) / (1 - (r : ℝ) / M))) ^ ((s : ℝ) / (r : ℝ))
            ≤ (((k : ℝ) / (r : ℝ)) * ((k + 1 : ℕ) : ℝ)) * (9 * M) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hbinom (by positivity)) h9pow hpow_nn (by positivity)
          _ ≤ (3 * (k : ℝ)) * (9 * M) ^ 2 := mul_le_mul_of_nonneg_right hkr_prod (by positivity)
          _ ≤ (3 * M) * (9 * M) ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkM (by norm_num)) (by positivity)
          _ ≤ (8 * M) ^ 3 := by nlinarith [pow_nonneg hM_pos.le 3]
      have hih := ih r hrm hr2 M hrM f
      have hclog_step : Nat.clog 2 r + 1 ≤ Nat.clog 2 k := by
        dsimp [r]
        split_ifs with hk3eq
        · subst hk3eq; decide
        · exact clog2_step_lt (by omega)
      have hpow_le : (8 * M) ^ 3 * (8 * M) ^ (3 * Nat.clog 2 r) ≤ (8 * M) ^ (3 * Nat.clog 2 k) := by
        rw [← pow_add]
        refine pow_le_pow_right₀ (by linarith [h3M]) (by omega)
      have hF_nn : 0 ≤ F_m r ((r : ℝ) / M) f := by
        unfold F_m
        have hpre_nn : 0 ≤ (r : ℝ) * (r.factorial : ℝ) ^ (1 / (r : ℝ)) * ((r : ℝ) / M) ^ r :=
          mul_nonneg (mul_nonneg hr_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (pow_nonneg (div_nonneg hr_pos.le hM_pos.le) _)
        have hexp_nn : GrossLSICut.expect (fun x =>
            (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
              |uR ((r : ℝ) / M) S f x| ^ ((2 * (r : ℝ)) / ((r : ℝ) + 1))) ^ (((r : ℝ) + 1) / (r : ℝ))) ≥ 0 :=
          div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _) (by positivity)
        exact mul_nonneg hpre_nn hexp_nn
      rw [hq₂_eq] at hstep
      calc F_m k ((k : ℝ) / M) f
          ≤ ((k : ℝ) / (r : ℝ)) *
              ((k : ℝ) ^ k / ((s : ℝ) ^ s * (r : ℝ) ^ r * (Nat.choose k r : ℝ))) *
              (9 / (((k : ℝ) / M - (r : ℝ) / M) / (1 - (r : ℝ) / M))) ^ ((s : ℝ) / (r : ℝ)) *
              F_m r ((r : ℝ) / M) f := hstep
        _ ≤ (8 * M) ^ 3 * (4275 * (8 * M) ^ (3 * Nat.clog 2 r) * S12 f) :=
            mul_le_mul hpref hih hF_nn (by positivity)
        _ = 4275 * ((8 * M) ^ 3 * (8 * M) ^ (3 * Nat.clog 2 r)) * S12 f := by ring
        _ ≤ 4275 * (8 * M) ^ (3 * Nat.clog 2 k) * S12 f :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (S12_nonneg f)

/-- **Quasi-polynomial all-real degree-m real Bohnenblust--Hille** (the quasi-polynomial multi-step jump bound): for every `n, m : ℕ` and every
    real `f : Cube n → ℝ`, `BH_m m f ≤ 4275 * (8 * m) ^ (3 * Nat.clog 2 m) * S12 f` (`m ≥ 1`). -/
theorem thm_real_BH_m_quasipoly {n m : ℕ} (hm : 1 ≤ m) (f : Cube n → ℝ) :
    BH_m m f ≤ 4275 * (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m) * S12 f := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hBH1 : BH_m 1 f ≤ S12 f := by
      have hfc : ∀ i : Fin n,
          GrossLSICut.fourierCoeff f {i} = GrossLSICut.expect (fun x => bitSign (x i) * GrossLSICut.deriv i f x) := by
        intro i
        have hflip : ∑ x : Cube n, f (flipCoord x i) * bitSign (x i) =
            - ∑ x : Cube n, f x * bitSign (x i) := by
          rw [Fintype.sum_equiv (flipEquiv i)
            (fun y => f (flipCoord y i) * bitSign (y i))
            (fun x => f x * bitSign (flipCoord x i i))
            (fun y => by
              change f (flipCoord y i) * bitSign (y i) =
                f (flipCoord y i) * bitSign (flipCoord (flipCoord y i) i i)
              rw [flipCoord_involutive])]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hfi : flipCoord x i i = !x i := by unfold flipCoord; simp
          rw [hfi, bitSign_not]; ring
        have hsum : ∑ x : Cube n, bitSign (x i) * GrossLSICut.deriv i f x =
            ∑ x : Cube n, f x * walsh ({i} : Finset (Fin n)) x := by
          have hderiv : ∀ x : Cube n, bitSign (x i) * GrossLSICut.deriv i f x =
              ((f x * bitSign (x i)) - (f (flipCoord x i) * bitSign (x i))) / 2 := fun x => by
            unfold GrossLSICut.deriv; ring
          calc ∑ x : Cube n, bitSign (x i) * GrossLSICut.deriv i f x
              = (∑ x : Cube n, f x * bitSign (x i) - ∑ x : Cube n, f (flipCoord x i) * bitSign (x i)) / 2 := by
                simp_rw [hderiv, ← Finset.sum_div, Finset.sum_sub_distrib]
            _ = ∑ x : Cube n, f x * bitSign (x i) := by rw [hflip]; ring
            _ = ∑ x : Cube n, f x * walsh ({i} : Finset (Fin n)) x :=
                Finset.sum_congr rfl fun x _ => by simp [walsh]
        unfold GrossLSICut.fourierCoeff GrossLSICut.expect
        rw [hsum]
      have hsum_abs : ∑ i : Fin n, |GrossLSICut.fourierCoeff f {i}| ≤
          GrossLSICut.expect (fun x => ∑ i : Fin n, |GrossLSICut.deriv i f x|) := by
        have hi : ∀ i : Fin n, |GrossLSICut.fourierCoeff f {i}| ≤
            GrossLSICut.expect (fun x => |GrossLSICut.deriv i f x|) := by
          intro i
          rw [hfc i]
          calc |GrossLSICut.expect (fun x => bitSign (x i) * GrossLSICut.deriv i f x)|
              ≤ GrossLSICut.expect (fun x => |bitSign (x i) * GrossLSICut.deriv i f x|) := by
                unfold GrossLSICut.expect
                rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
                exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ = GrossLSICut.expect (fun x => |GrossLSICut.deriv i f x|) := by
                congr 1; ext x; rw [abs_mul, abs_bitSign, one_mul]
        calc ∑ i : Fin n, |GrossLSICut.fourierCoeff f {i}|
            ≤ ∑ i : Fin n, GrossLSICut.expect (fun x => |GrossLSICut.deriv i f x|) :=
              Finset.sum_le_sum fun i _ => hi i
          _ = GrossLSICut.expect (fun x => ∑ i : Fin n, |GrossLSICut.deriv i f x|) := by
              rw [expect_sum]
      have hpow1 : ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1,
            |GrossLSICut.fourierCoeff f S| ^ ((2 * ((1 : ℕ) : ℝ)) / (((1 : ℕ) : ℝ) + 1)) =
          ∑ i : Fin n, |GrossLSICut.fourierCoeff f {i}| := by
        have hexp1 : (2 * ((1 : ℕ) : ℝ)) / (((1 : ℕ) : ℝ) + 1) = 1 := by norm_num
        simp_rw [hexp1, Real.rpow_one]
        refine Finset.sum_bij (fun S _ => Classical.choose (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp ‹_›).2))
          ?_ ?_ ?_ ?_
        · intro S _; exact Finset.mem_univ _
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1 := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS₁).2)
          have h2 := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS₂).2)
          rw [h1, h2, heq]
        · intro i _
          refine ⟨{i}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩, ?_⟩
          have h1 := Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton i))
          exact Finset.singleton_injective h1.symm
        · intro S hS
          have h1 := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2)
          rw [← h1]
      have hBH1_eq : BH_m 1 f = (∑ i : Fin n, |GrossLSICut.fourierCoeff f {i}|) ^ 2 := by
        unfold BH_m
        rw [hpow1]
        norm_num
      rw [hBH1_eq]
      have hjens := expect_rpow_ge_rpow_expect
        (g := fun x => ∑ i : Fin n, |GrossLSICut.deriv i f x|)
        (fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (by norm_num : (1 : ℝ) ≤ 2)
      simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hjens
      calc (∑ i : Fin n, |GrossLSICut.fourierCoeff f {i}|) ^ 2
          ≤ (GrossLSICut.expect (fun x => ∑ i : Fin n, |GrossLSICut.deriv i f x|)) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_abs 2
        _ ≤ GrossLSICut.expect (fun x => (∑ i : Fin n, |GrossLSICut.deriv i f x|) ^ 2) := hjens
        _ = S12 f := rfl
    have hclog1 : Nat.clog 2 1 = 0 := by decide
    rw [hclog1, mul_zero, pow_zero, mul_one]
    calc BH_m 1 f ≤ S12 f := hBH1
      _ ≤ 4275 * S12 f := by linarith [S12_nonneg f]
  · have hF := F_m_ratio_quasipoly m hm2 (m : ℝ) le_rfl f
    have hmm : (m : ℝ) / (m : ℝ) = 1 := div_self (by exact_mod_cast (by omega : m ≠ 0))
    rwa [hmm, F_m_one_eq_BH_m] at hF

private lemma nat_cube_le_six_pow2 (k : ℕ) : k ^ 3 ≤ 6 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases le_or_gt k 3 with hk3 | hk4
    · interval_cases k <;> norm_num
    · have hsq : 4 * k ≤ k ^ 2 := by nlinarith
      have hcube : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by nlinarith
      have h2 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
        linarith [show (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 by ring]
      calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := h2
        _ ≤ 2 * (6 * 2 ^ k) := by omega
        _ = 6 * 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- **All-Noise `ρ ∈ (0, 1)` `BH(T_ρ f) ≤ C_ρ S_{1,2}(f)`** (the quasi-polynomial multi-step jump bound):
    exponential noise decay `(ρ^2)^m` beats quasi-polynomial `m^{O(log m)}` uniformly in `n`. -/
theorem thm_all_noise_BH_finite_S12 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C_ρ : ℝ, 0 < C_ρ ∧ ∀ {n : ℕ} (f : Cube n → ℝ), BH (noiseOp ρ f) ≤ C_ρ * S12 f := by
  set δ : ℝ := ρ ^ 2
  have hδ0 : 0 < δ := sq_pos_of_pos hρ0
  have hδ1 : δ < 1 := by dsimp [δ]; nlinarith
  set r : ℝ := (1 + δ) / 2
  have hδr : δ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 < r := hδ0.trans hδr
  set α : ℝ := r / δ
  have hα1 : 1 < α := (one_lt_div hδ0).mpr hδr
  have hlogα_pos : 0 < Real.log α := Real.log_pos hα1
  set M₀ : ℕ := Nat.ceil ((54 / Real.log α) ^ 3) + 1
  have htail : ∀ m : ℕ, M₀ ≤ m →
      δ ^ m * (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m) ≤ r ^ m := by
    intro m hmM
    have hM0_gt : (54 / Real.log α) ^ 3 ≤ (m : ℝ) := by
      have hc : (54 / Real.log α) ^ 3 ≤ (Nat.ceil ((54 / Real.log α) ^ 3) : ℝ) := Nat.le_ceil _
      have hm_ge : (Nat.ceil ((54 / Real.log α) ^ 3) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((54 / Real.log α) ^ 3) ≤ m)
      exact hc.trans hm_ge
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hclog_pow : 2 ^ Nat.clog 2 m ≤ 2 * m := by
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · decide
      · have hc_pos : 1 ≤ Nat.clog 2 m := by
          by_contra h0
          have hz : Nat.clog 2 m = 0 := by omega
          have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (le_of_eq hz)
          omega
        have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
          by_contra hle
          push_neg at hle
          have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
          omega
        have : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hc_pos]
        omega
    have hclog_cube : (Nat.clog 2 m : ℝ) ^ 3 ≤ 27 * (m : ℝ) := by
      have h1 : (Nat.clog 2 m) ^ 3 ≤ 6 * 2 ^ Nat.clog 2 m := nat_cube_le_six_pow2 _
      have h2 : (Nat.clog 2 m) ^ 3 ≤ 12 * m := h1.trans (by omega)
      have h3 : ((Nat.clog 2 m : ℕ) : ℝ) ^ 3 ≤ 12 * (m : ℝ) := by exact_mod_cast h2
      linarith
    have hclog_le : (Nat.clog 2 m : ℝ) ≤ 3 * (m : ℝ) ^ ((1 : ℝ) / 3) := by
      have h3pow : (3 * (m : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 27 * (m : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hm_pos.le]
        norm_num
      have hc3 : (Nat.clog 2 m : ℝ) ^ 3 ≤ (3 * (m : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := h3pow ▸ hclog_cube
      by_contra hlt
      push_neg at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
      linarith
    have hlog_le : Real.log (8 * (m : ℝ)) ≤ 6 * (m : ℝ) ^ ((1 : ℝ) / 3) := by
      have h8m_pos : 0 < 8 * (m : ℝ) := by positivity
      have hlog_eq : Real.log (8 * (m : ℝ)) = 3 * Real.log ((8 * (m : ℝ)) ^ ((1 : ℝ) / 3)) := by
        rw [Real.log_rpow h8m_pos]; ring
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h8m_pos ((1 : ℝ) / 3))
      have h8m_13 : (8 * (m : ℝ)) ^ ((1 : ℝ) / 3) = 2 * (m : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [Real.mul_rpow (by norm_num) hm_pos.le]
        have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h8]
      rw [h8m_13] at hsub
      rw [hlog_eq, h8m_13]
      linarith
    have hexp_arg : 3 * (Nat.clog 2 m : ℝ) * Real.log (8 * (m : ℝ)) ≤ Real.log α * (m : ℝ) := by
      have hm13 : 54 / Real.log α ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := by
        have h1 : ((54 / Real.log α) ^ 3) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hM0_gt (by norm_num)
        have h2 : ((54 / Real.log α) ^ 3) ^ ((1 : ℝ) / 3) = 54 / Real.log α := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rwa [h2] at h1
      have h54 : 54 ≤ Real.log α * (m : ℝ) ^ ((1 : ℝ) / 3) := by
        rwa [div_le_iff₀' hlogα_pos] at hm13
      have hm23_nn : 0 ≤ (m : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hm_pos.le _
      have hm23_mul : (m : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) = (m : ℝ) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have h54m : 54 * (m : ℝ) ^ ((2 : ℝ) / 3) ≤ Real.log α * (m : ℝ) := by
        calc 54 * (m : ℝ) ^ ((2 : ℝ) / 3)
            ≤ (Real.log α * (m : ℝ) ^ ((1 : ℝ) / 3)) * (m : ℝ) ^ ((2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right h54 hm23_nn
          _ = Real.log α * (m : ℝ) := by rw [mul_assoc, hm23_mul]
      have hprod : 3 * (Nat.clog 2 m : ℝ) * Real.log (8 * (m : ℝ)) ≤
          54 * (m : ℝ) ^ ((2 : ℝ) / 3) := by
        have hclog_nn : 0 ≤ (Nat.clog 2 m : ℝ) := Nat.cast_nonneg _
        have hlog8_nn : 0 ≤ Real.log (8 * (m : ℝ)) := by
          have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          exact Real.log_nonneg (by linarith)
        calc 3 * (Nat.clog 2 m : ℝ) * Real.log (8 * (m : ℝ))
            ≤ 3 * (3 * (m : ℝ) ^ ((1 : ℝ) / 3)) * (6 * (m : ℝ) ^ ((1 : ℝ) / 3)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hclog_le (by norm_num)) hlog_le hlog8_nn
                (by positivity)
          _ = 54 * ((m : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((1 : ℝ) / 3)) := by ring
          _ = 54 * (m : ℝ) ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hm_pos]; norm_num
      exact hprod.trans h54m
    have hpow_le_α : (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m) ≤ α ^ m := by
      have h8m_pos : 0 < 8 * (m : ℝ) := by positivity
      have hLHS : (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m) =
          Real.exp (3 * (Nat.clog 2 m : ℝ) * Real.log (8 * (m : ℝ))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos h8m_pos]
        congr 1; push_cast; ring
      have hRHS : α ^ m = Real.exp (Real.log α * (m : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : 0 < α)]
      rw [hLHS, hRHS]
      exact Real.exp_le_exp.mpr hexp_arg
    calc δ ^ m * (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m)
        ≤ δ ^ m * α ^ m := mul_le_mul_of_nonneg_left hpow_le_α (pow_nonneg hδ0.le _)
      _ = (δ * α) ^ m := (mul_pow δ α m).symm
      _ = r ^ m := by dsimp [α]; rw [mul_div_cancel₀ _ hδ0.ne']
  set C_head : ℝ := ∑ m ∈ Finset.Ico 1 M₀, δ ^ m * (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m)
  have hC_head_nn : 0 ≤ C_head := Finset.sum_nonneg fun m _ => by positivity
  set C_ρ : ℝ := 4275 * (C_head + 1 / (1 - r))
  have hC_ρ_pos : 0 < C_ρ := by
    have h1mr : 0 < 1 - r := by linarith
    dsimp [C_ρ]; positivity
  refine ⟨C_ρ, hC_ρ_pos, fun {n} f => ?_⟩
  unfold BH
  have hterm : ∀ m ∈ Finset.Icc 1 n,
      BH_m m (noiseOp ρ f) ≤
        (δ ^ m * (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m)) * (4275 * S12 f) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [BH_m_noiseOp hm1 ρ f]
    change δ ^ m * BH_m m f ≤ _
    have hqp := thm_real_BH_m_quasipoly hm1 f
    calc δ ^ m * BH_m m f
        ≤ δ ^ m * (4275 * (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m) * S12 f) :=
          mul_le_mul_of_nonneg_left hqp (pow_nonneg hδ0.le _)
      _ = (δ ^ m * (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m)) * (4275 * S12 f) := by ring
  have hsum_split : ∑ m ∈ Finset.Icc 1 n, δ ^ m * (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m) ≤
      C_head + 1 / (1 - r) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun m => m < M₀)
      (fun m => δ ^ m * (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m))).symm
    rw [hpart]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by positivity)
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmIcc, hmLt⟩
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hmIcc).1, hmLt⟩
    · have h1 : ∑ m ∈ (Finset.Icc 1 n).filter (fun m => ¬m < M₀),
            δ ^ m * (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m) ≤
          ∑ m ∈ (Finset.Icc 1 n).filter (fun m => ¬m < M₀), r ^ m := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hge : M₀ ≤ m := by have := (Finset.mem_filter.mp hm).2; omega
        exact htail m hge
      have h2 : ∑ m ∈ (Finset.Icc 1 n).filter (fun m => ¬m < M₀), r ^ m ≤
          ∑ m ∈ Finset.range (n + 1), r ^ m := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => pow_nonneg hr0.le _)
        intro m hm
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2)
      have hgeom : ∑ m ∈ Finset.range (n + 1), r ^ m ≤ 1 / (1 - r) := by
        rw [geom_sum_eq hr1.ne]
        have h1mr : 0 < 1 - r := by linarith
        have hpow : 0 ≤ r ^ (n + 1) := pow_nonneg hr0.le _
        have hrew : (r ^ (n + 1) - 1) / (r - 1) = (1 - r ^ (n + 1)) / (1 - r) := by
          rw [← neg_div_neg_eq]; ring_nf
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) h1mr.le
      exact h1.trans (h2.trans hgeom)
  calc ∑ m ∈ Finset.Icc 1 n, BH_m m (noiseOp ρ f)
      ≤ ∑ m ∈ Finset.Icc 1 n, (δ ^ m * (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m)) * (4275 * S12 f) :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.Icc 1 n, δ ^ m * (8 * (m : ℝ)) ^ (3 * Nat.clog 2 m)) * (4275 * S12 f) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (C_head + 1 / (1 - r)) * (4275 * S12 f) :=
        mul_le_mul_of_nonneg_right hsum_split (mul_nonneg (by norm_num) (S12_nonneg f))
    _ = C_ρ * S12 f := by dsimp [C_ρ]; ring

end QJumpPart

end

end Standalone.QSharpLW2AndQJump

#print axioms Standalone.QSharpLW2AndQJump.thm_biased_BH2_sharp_uniform
#print axioms Standalone.QSharpLW2AndQJump.thm_F2_sharp_uniform
#print axioms Standalone.QSharpLW2AndQJump.thm_F2_sharp_7246
#print axioms Standalone.QSharpLW2AndQJump.thm_LW2_sharp_all_real
#print axioms Standalone.QSharpLW2AndQJump.thm_LW2_sharp_14491
#print axioms Standalone.QSharpLW2AndQJump.pbiased_bonami_24_onebit
#print axioms Standalone.QSharpLW2AndQJump.pbiased_bonami_24
#print axioms Standalone.QSharpLW2AndQJump.thm_Q_JUMP_step
#print axioms Standalone.QSharpLW2AndQJump.thm_Q_JUMP_m3
#print axioms Standalone.QSharpLW2AndQJump.thm_Q_JUMP_m4
#print axioms Standalone.QSharpLW2AndQJump.thm_real_BH_m_quasipoly
#print axioms Standalone.QSharpLW2AndQJump.thm_all_noise_BH_finite_S12


