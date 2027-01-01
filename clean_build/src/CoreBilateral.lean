import HSPair
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Antilipschitz

namespace Knot036.Excision

open Set
open scoped NNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1400000

private theorem max_le_scaled {C x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ C*x) :
    max x y ≤ max 1 C * x := by
  refine max_le ?_ (hy.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) hx))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 C) hx

private theorem projection_bijective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : E →L[ℝ] F) {C : ℝ≥0}
    (hBound : ∀ x, ‖x‖ ≤ C * ‖p x‖) (hDense : DenseRange p) :
    Function.Bijective p := by
  have hAnti := p.antilipschitz_of_bound hBound
  have hClosed := hAnti.isClosed_range p.uniformContinuous
  refine ⟨hAnti.injective, fun y => ?_⟩
  have hy := hDense y
  rw [hClosed.closure_eq] at hy
  exact hy

/-- The common dense linear core determines a continuous linear equivalence. -/
theorem core_bilateral {X Y ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (a : ι → X) (b : ι → Y) (ha : DenseRange a) (hb : DenseRange b)
    (hlin : ∀ i j : ι, ∀ r : ℝ, ∃ k, a k = a i + r • a j ∧ b k = b i + r • b j)
    (C C' : ℝ) (h : ∀ i, ‖b i‖ ≤ C * ‖a i‖) (h' : ∀ i, ‖a i‖ ≤ C' * ‖b i‖) :
    ∃ U : X ≃L[ℝ] Y, ∀ i, U (a i) = b i := by
  obtain ⟨i₀, _⟩ := Metric.denseRange_iff.mp ha (0 : X) 1 zero_lt_one
  obtain ⟨iz, hzX, hzY⟩ := hlin i₀ i₀ (-1)
  have hzX' : a iz = 0 := by simpa only [neg_one_smul, add_neg_cancel] using hzX
  have hzY' : b iz = 0 := by simpa only [neg_one_smul, add_neg_cancel] using hzY
  let joint : ι → X × Y := fun i => (a i, b i)
  let G : Submodule ℝ (X × Y) := {
    carrier := Set.range joint
    zero_mem' := ⟨iz, Prod.ext hzX' hzY'⟩
    add_mem' := by
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      obtain ⟨k, hkX, hkY⟩ := hlin i j 1
      exact ⟨k, Prod.ext (by rw [one_smul] at hkX; exact hkX)
        (by rw [one_smul] at hkY; exact hkY)⟩
    smul_mem' := by
      rintro r _ ⟨i, rfl⟩
      obtain ⟨k, hkX, hkY⟩ := hlin iz i r
      exact ⟨k, Prod.ext (by rw [hzX', zero_add] at hkX; exact hkX)
        (by rw [hzY', zero_add] at hkY; exact hkY)⟩
  }
  let P := G.topologicalClosure
  letI : CompleteSpace P := G.isClosed_topologicalClosure.isComplete.completeSpace_coe
  let pX : P →L[ℝ] X := (ContinuousLinearMap.fst ℝ X Y).comp P.subtypeL
  let pY : P →L[ℝ] Y := (ContinuousLinearMap.snd ℝ X Y).comp P.subtypeL
  let point (i : ι) : P := ⟨joint i, G.le_topologicalClosure (show joint i ∈ G from ⟨i, rfl⟩)⟩
  have hNormX : Continuous (fun p : X × Y => ‖p.1‖) := continuous_fst.norm
  have hNormY : Continuous (fun p : X × Y => ‖p.2‖) := continuous_snd.norm
  have hControlX : closure (Set.range joint) ⊆ {p : X × Y | ‖p.2‖ ≤ C * ‖p.1‖} :=
    closure_minimal (by rintro _ ⟨i, rfl⟩; exact h i)
      (isClosed_le hNormY (continuous_const.mul hNormX))
  have hControlY : closure (Set.range joint) ⊆ {p : X × Y | ‖p.1‖ ≤ C' * ‖p.2‖} :=
    closure_minimal (by rintro _ ⟨i, rfl⟩; exact h' i)
      (isClosed_le hNormX (continuous_const.mul hNormY))
  let KX : ℝ≥0 := ⟨max 1 C, zero_le_one.trans (le_max_left 1 C)⟩
  let KY : ℝ≥0 := ⟨max 1 C', zero_le_one.trans (le_max_left 1 C')⟩
  have hBoundX (p : P) : ‖p‖ ≤ (KX : ℝ) * ‖pX p‖ := by
    change max ‖(p : X × Y).1‖ ‖(p : X × Y).2‖ ≤ max 1 C * ‖(p : X × Y).1‖
    exact max_le_scaled (norm_nonneg _) (hControlX p.property)
  have hBoundY (p : P) : ‖p‖ ≤ (KY : ℝ) * ‖pY p‖ := by
    change max ‖(p : X × Y).1‖ ‖(p : X × Y).2‖ ≤ max 1 C' * ‖(p : X × Y).2‖
    rw [max_comm ‖(p : X × Y).1‖ ‖(p : X × Y).2‖]
    exact max_le_scaled (norm_nonneg _) (hControlY p.property)
  have hRangeX : Set.range a ⊆ Set.range pX := by
    rintro _ ⟨i, rfl⟩
    exact ⟨point i, rfl⟩
  have hRangeY : Set.range b ⊆ Set.range pY := by
    rintro _ ⟨i, rfl⟩
    exact ⟨point i, rfl⟩
  have hBijX : Function.Bijective pX :=
    projection_bijective pX hBoundX (fun x => closure_mono hRangeX (ha x))
  have hBijY : Function.Bijective pY :=
    projection_bijective pY hBoundY (fun y => closure_mono hRangeY (hb y))
  let eX : P ≃L[ℝ] X := ContinuousLinearEquiv.ofBijective pX
    (LinearMap.ker_eq_bot.mpr hBijX.1) (LinearMap.range_eq_top.mpr hBijX.2)
  let eY : P ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective pY
    (LinearMap.ker_eq_bot.mpr hBijY.1) (LinearMap.range_eq_top.mpr hBijY.2)
  refine ⟨eX.symm.trans eY, fun i => ?_⟩
  have hX : eX (point i) = a i := rfl
  have hY : eY (point i) = b i := rfl
  change eY (eX.symm (a i)) = b i
  calc
    _ = eY (eX.symm (eX (point i))) := congrArg (fun x => eY (eX.symm x)) hX.symm
    _ = eY (point i) := congrArg eY (eX.symm_apply_apply (point i))
    _ = b i := hY

#print axioms core_bilateral

end Knot036.Excision
