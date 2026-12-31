import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
set_option maxHeartbeats 82000000
set_option maxRecDepth 33000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualFiniteLinearCoordinatesPreserveUniformLimitsAndHolderBoundsForTheFirstDerivative

section
variable {E F G ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι]

private theorem assembly_norm
    (A : ι → G →L[ℝ] F) (w : ι → G) (r : ℝ)
    (hw : ∀ i, ‖w i‖ ≤ r) :
    ‖∑ i, A i (w i)‖ ≤ (∑ i, ‖A i‖) * r := by
  calc
    _ ≤ ∑ i, ‖A i (w i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖A i‖ * r := by
      apply Finset.sum_le_sum
      intro i _
      exact ((A i).le_opNorm (w i)).trans
        (mul_le_mul_of_nonneg_left (hw i) (norm_nonneg _))
    _ = _ := (Finset.sum_mul _ _ _).symm

private theorem assembly_derivative_norm
    (A : ι → G →L[ℝ] F) (D : ι → E →L[ℝ] G) (r : ℝ)
    (hD : ∀ i, ‖D i‖ ≤ r) :
    ‖∑ i, (A i).comp (D i)‖ ≤ (∑ i, ‖A i‖) * r := by
  calc
    _ ≤ ∑ i, ‖(A i).comp (D i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖A i‖ * r := by
      apply Finset.sum_le_sum
      intro i _
      exact ((A i).opNorm_comp_le (D i)).trans
        (mul_le_mul_of_nonneg_left (hD i) (norm_nonneg _))
    _ = _ := (Finset.sum_mul _ _ _).symm

private theorem project_derivative
    (T : F →L[ℝ] G) (v : E → F) (K : Set E) (p L M : ℝ)
    (hM : ‖T‖ * L ≤ M)
    (hv : ∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ L)
    (hinc : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ L * dist x y ^ p) :
    (∀ x ∈ K, HasFDerivAt (T ∘ v) (fderiv ℝ (T ∘ v) x) x ∧
      ‖fderiv ℝ (T ∘ v) x‖ ≤ M) ∧
    ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (T ∘ v) x - fderiv ℝ (T ∘ v) y‖ ≤ M * dist x y ^ p := by
  have hchain (x : E) (hx : x ∈ K) :
      HasFDerivAt (T ∘ v) (T.comp (fderiv ℝ v x)) x :=
    T.hasFDerivAt.comp x (hv x hx).1
  constructor
  · intro x hx
    rw [(hchain x hx).fderiv]
    refine ⟨hchain x hx, ?_⟩
    calc
      _ ≤ ‖T‖ * ‖fderiv ℝ v x‖ := T.opNorm_comp_le _
      _ ≤ ‖T‖ * L := mul_le_mul_of_nonneg_left (hv x hx).2 (norm_nonneg _)
      _ ≤ M := hM
  · intro x hx y hy
    rw [(hchain x hx).fderiv, (hchain y hy).fderiv,
      ← ContinuousLinearMap.comp_sub]
    calc
      _ ≤ ‖T‖ * ‖fderiv ℝ v x - fderiv ℝ v y‖ := T.opNorm_comp_le _
      _ ≤ ‖T‖ * (L * dist x y ^ p) :=
        mul_le_mul_of_nonneg_left (hinc x hx y hy) (norm_nonneg _)
      _ = ‖T‖ * L * dist x y ^ p := (mul_assoc _ _ _).symm
      _ ≤ M * dist x y ^ p :=
        mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg dist_nonneg _)

private theorem recover_derivative
    (P : ι → F →L[ℝ] G) (A : ι → G →L[ℝ] F)
    (hid : ∀ y, ∑ i, A i (P i y) = y)
    (v : E → F) (K : Set E) (p L M : ℝ)
    (hM : (∑ i, ‖A i‖) * L ≤ M)
    (hv : ∀ i, ∀ x ∈ K, HasFDerivAt (P i ∘ v) (fderiv ℝ (P i ∘ v) x) x ∧
      ‖fderiv ℝ (P i ∘ v) x‖ ≤ L)
    (hinc : ∀ i, ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (P i ∘ v) x - fderiv ℝ (P i ∘ v) y‖ ≤ L * dist x y ^ p) :
    (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ M) ∧
    ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ M * dist x y ^ p := by
  let D := fun (x : E) (i : ι) => fderiv ℝ (P i ∘ v) x
  let w := fun (i : ι) => A i ∘ (P i ∘ v)
  have hsum : (fun t => ∑ i, w i t) = v := by
    funext t
    exact hid (v t)
  have hder (x : E) (hx : x ∈ K) :
      HasFDerivAt v (∑ i, (A i).comp (D x i)) x := by
    have hterm (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) :
        HasFDerivAt (w i) ((A i).comp (D x i)) x :=
      (A i).hasFDerivAt.comp x (hv i x hx).1
    have h := HasFDerivAt.fun_sum (A := w)
      (A' := fun i => (A i).comp (D x i)) hterm
    rw [hsum] at h
    exact h
  constructor
  · intro x hx
    rw [(hder x hx).fderiv]
    refine ⟨hder x hx, ?_⟩
    exact (assembly_derivative_norm A (D x) L (fun i => (hv i x hx).2)).trans hM
  · intro x hx y hy
    rw [(hder x hx).fderiv, (hder y hy).fderiv, ← Finset.sum_sub_distrib]
    simp only [← ContinuousLinearMap.comp_sub]
    calc
      _ ≤ (∑ i, ‖A i‖) * (L * dist x y ^ p) :=
        assembly_derivative_norm A (fun i => D x i - D y i) _
          (fun i => hinc i x hx y hy)
      _ = (∑ i, ‖A i‖) * L * dist x y ^ p := (mul_assoc _ _ _).symm
      _ ≤ M * dist x y ^ p :=
        mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg dist_nonneg _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem uniform_components
    (P : ι → F →L[ℝ] G) (A : ι → G →L[ℝ] F)
    (hid : ∀ y, ∑ i, A i (P i y) = y)
    (K : Set E) (v : ℕ → E → F) (z : E → F) :
    TendstoUniformlyOn v z atTop K ↔
      ∀ i, TendstoUniformlyOn (fun n => P i ∘ v n) (P i ∘ z) atTop K := by
  have shrink (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ C * δ < ε := by
    have hpos : 0 < C + 1 := by positivity
    refine ⟨ε / (C + 1), div_pos hε hpos, ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    linarith
  constructor
  · intro h i
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := shrink ‖P i‖ ε (norm_nonneg _) hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with n hn
    intro x hx
    change dist (P i (z x)) (P i (v n x)) < ε
    rw [dist_eq_norm, ← map_sub]
    have hxδ := hn x hx
    rw [dist_eq_norm] at hxδ
    calc
      _ ≤ ‖P i‖ * ‖z x - v n x‖ := (P i).le_opNorm _
      _ ≤ ‖P i‖ * δ := mul_le_mul_of_nonneg_left hxδ.le (norm_nonneg _)
      _ < ε := hsmall
  · intro h
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hA : 0 ≤ ∑ i, ‖A i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨δ, hδ, hsmall⟩ := shrink _ ε hA hε
    have hall : ∀ᶠ n in atTop, ∀ i, ∀ x ∈ K,
        dist (P i (z x)) (P i (v n x)) < δ := by
      apply Filter.eventually_all.mpr
      intro i
      exact Metric.tendstoUniformlyOn_iff.mp (h i) δ hδ
    filter_upwards [hall] with n hn
    intro x hx
    have hbound (i : ι) : ‖P i (z x - v n x)‖ ≤ δ := by
      rw [map_sub, ← dist_eq_norm]
      exact (hn i x hx).le
    rw [dist_eq_norm]
    calc
      _ = ‖∑ i, A i (P i (z x - v n x))‖ := congrArg (fun u : F => ‖u‖) (hid _).symm
      _ ≤ (∑ i, ‖A i‖) * δ := assembly_norm A _ δ hbound
      _ < ε := hsmall

end

theorem a_finite_linear_resolution_of_identity_transfers_uniform_and_first_derivative_estimates_in_both_directions :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G ι : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι],
    ∀ (P : ι → F →L[ℝ] G) (A : ι → G →L[ℝ] F),
      (∀ y, ∑ i, A i (P i y) = y) →
    ∀ (L : ℝ), 0 ≤ L → ∃ M : ℝ, 0 < M ∧
    ∀ (K : Set E) (p : ℝ),
      let b := fun (v : E → F) (d : ℝ) =>
        (∀ x ∈ K, ‖v x‖ ≤ d) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖v x - v y‖ ≤ d * dist x y ^ p
      let c := fun (v : E → G) (d : ℝ) =>
        (∀ x ∈ K, ‖v x‖ ≤ d) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖v x - v y‖ ≤ d * dist x y ^ p
      let d := fun (v : E → F) (r : ℝ) =>
        (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ r) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ r * dist x y ^ p
      let e := fun (v : E → G) (r : ℝ) =>
        (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ r) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ r * dist x y ^ p
      (∀ v : E → F,
        (b v L → ∀ i, c (P i ∘ v) M) ∧
        ((∀ i, c (P i ∘ v) L) → b v M) ∧
        (d v L → ∀ i, e (P i ∘ v) M) ∧
        ((∀ i, e (P i ∘ v) L) → d v M)) ∧
      (∀ (v : ℕ → E → F) (z : E → F),
        TendstoUniformlyOn v z atTop K ↔
          ∀ i, TendstoUniformlyOn (fun n => P i ∘ v n) (P i ∘ z) atTop K) := by
  intro E F _ _ _ _ G ι _ _ _ P A hid L hL
  let S : ℝ := ∑ i, ‖P i‖
  let T : ℝ := ∑ i, ‖A i‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let M := 1 + (S + T) * L
  have hM : 0 < M := by
    unfold M
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (add_nonneg hS hT) hL)
  have hbase : (S + T) * L ≤ M := le_add_of_nonneg_left zero_le_one
  have hproject (i : ι) : ‖P i‖ * L ≤ M := by
    have hi : ‖P i‖ ≤ S :=
      Finset.single_le_sum (f := fun j => ‖P j‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_right (hi.trans (le_add_of_nonneg_right hT)) hL).trans hbase
  have hassemble : T * L ≤ M :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hS) hL).trans hbase
  refine ⟨M, hM, ?_⟩
  intro K p
  dsimp only
  constructor
  · intro v
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hv i
      constructor
      · intro x hx
        calc
          ‖P i (v x)‖ ≤ ‖P i‖ * ‖v x‖ := (P i).le_opNorm _
          _ ≤ ‖P i‖ * L := mul_le_mul_of_nonneg_left (hv.1 x hx) (norm_nonneg _)
          _ ≤ M := hproject i
      · intro x hx y hy
        change ‖P i (v x) - P i (v y)‖ ≤ M * dist x y ^ p
        rw [← map_sub]
        calc
          _ ≤ ‖P i‖ * ‖v x - v y‖ := (P i).le_opNorm _
          _ ≤ ‖P i‖ * (L * dist x y ^ p) :=
            mul_le_mul_of_nonneg_left (hv.2 x hx y hy) (norm_nonneg _)
          _ = ‖P i‖ * L * dist x y ^ p := (mul_assoc _ _ _).symm
          _ ≤ M * dist x y ^ p :=
            mul_le_mul_of_nonneg_right (hproject i) (Real.rpow_nonneg dist_nonneg _)
    · intro hv
      constructor
      · intro x hx
        calc
          ‖v x‖ = ‖∑ i, A i (P i (v x))‖ := congrArg (fun u : F => ‖u‖) (hid _).symm
          _ ≤ T * L := assembly_norm A (fun i => P i (v x)) L (fun i => (hv i).1 x hx)
          _ ≤ M := hassemble
      · intro x hx y hy
        have hdiff (i : ι) : ‖P i (v x - v y)‖ ≤ L * dist x y ^ p := by
          rw [map_sub]
          exact (hv i).2 x hx y hy
        calc
          ‖v x - v y‖ = ‖∑ i, A i (P i (v x - v y))‖ := congrArg (fun u : F => ‖u‖) (hid _).symm
          _ ≤ T * (L * dist x y ^ p) := assembly_norm A _ _ hdiff
          _ = T * L * dist x y ^ p := (mul_assoc _ _ _).symm
          _ ≤ M * dist x y ^ p :=
            mul_le_mul_of_nonneg_right hassemble (Real.rpow_nonneg dist_nonneg _)
    · intro hv i
      exact project_derivative (P i) v K p L M (hproject i) hv.1 hv.2
    · intro hv
      exact recover_derivative P A hid v K p L M hassemble
        (fun i => (hv i).1) (fun i => (hv i).2)
  · exact uniform_components P A hid K

end KnotHolonomy.ProofExecution20261113.OriginalTheActualFiniteLinearCoordinatesPreserveUniformLimitsAndHolderBoundsForTheFirstDerivative
