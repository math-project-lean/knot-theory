import Mathlib.Analysis.CStarAlgebra.Matrix
import P046CompositionRegularity
import P046CompositionPhysical
import P046CutoffApplication

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open MeasureTheory Set Function Filter FourierTransform
open scoped Topology ContDiff BigOperators InnerProductSpace SchwartzMap Matrix.Norms.Elementwise

namespace P046.Composition

theorem continuous_kernelDerivative_spatial {d r : ℕ}
    (q : Point d → Point d → Mat r) (f : Point d → Fibre r)
    (hq : Continuous (Function.uncurry q))
    (hdq : Continuous (fun p : Point d × Point d => fderiv ℝ (fun y => q y p.2) p.1))
    (ξ : Point d) : Continuous (fun x => kernelDerivative q f x ξ) := by
  apply (continuous_clm_apply (𝕜 := ℝ) (E := Point d) (F := Fibre r)).mpr
  intro v
  simp_rw [kernelDerivative_apply]
  have hp : Continuous (fun x : Point d => phase x ξ) :=
    (continuous_phase d).comp (f := fun x : Point d => (x,ξ)) (continuous_id.prodMk continuous_const)
  have hqc : Continuous (fun x : Point d => q x ξ) :=
    hq.comp (f := fun x : Point d => (x,ξ)) (continuous_id.prodMk continuous_const)
  have hdc : Continuous (fun x : Point d => fderiv ℝ (fun y => q y ξ) x) :=
    hdq.comp (f := fun x : Point d => (x,ξ)) (continuous_id.prodMk continuous_const)
  have ha : Continuous (fun x : Point d => action r (q x ξ) (f ξ)) :=
    ((action r).continuous.comp hqc).clm_apply (g := fun _ : Point d => f ξ) continuous_const
  have hda : Continuous (fun x : Point d => action r (fderiv ℝ (fun y => q y ξ) x v) (f ξ)) :=
    ((action r).continuous.comp
      (hdc.clm_apply (g := fun _ : Point d => v) continuous_const)).clm_apply
        (g := fun _ : Point d => f ξ) continuous_const
  exact hp.smul (((continuous_const : Continuous (fun _ : Point d => frequencyFunctional ξ v)).smul ha).add hda)

/-- The same finite q/dq majorant proves continuity of the actual derivative
integral. This supplies the C1 field needed by real distributional IBP. -/
theorem original_Op_fderiv_continuous {d r : ℕ}
    (q : Point d → Point d → Mat r) (u : SchwartzMap (Point d) (Fibre r))
    (hq : Continuous (Function.uncurry q))
    (hdq : Continuous (fun p : Point d × Point d => fderiv ℝ (fun y => q y p.2) p.1))
    (B₀ B₁ : ℝ) (hqbound : ∀ x ξ, ‖q x ξ‖ ≤ B₀)
    (hdqbound : ∀ x ξ, ‖fderiv ℝ (fun y => q y ξ) x‖ ≤ B₁)
    (hqdiff : ∀ ξ x, DifferentiableAt ℝ (fun y => q y ξ) x) :
    Continuous (fderiv ℝ (I07FourierCore.Op q u)) := by
  have he (x : Point d) : fderiv ℝ (I07FourierCore.Op q u) x =
      ∫ ξ, kernelDerivative q (I07FourierCore.fourierInput u) x ξ :=
    (original_Op_hasFDerivAt_of_symbol_bounds q u x Set.univ (by simp)
      (fun y => hq.comp (continuous_const.prodMk continuous_id))
      (hdq.comp (continuous_const.prodMk continuous_id)) B₀ B₁
      (fun y _ ξ => hqbound y ξ) (fun y _ ξ => hdqbound y ξ)
      (fun ξ y _ => hqdiff ξ y)).fderiv
  change Continuous (fun x => fderiv ℝ (I07FourierCore.Op q u) x)
  simp_rw [he, original_fourierInput_eq]
  apply continuous_of_dominated
    (bound := derivativeMajorant B₀ B₁ (𝓕 u : SchwartzMap (Point d) (Fibre r)))
  · intro x
    exact (continuous_kernelDerivative q (𝓕 u : SchwartzMap (Point d) (Fibre r)) x
      (hq.comp (continuous_const.prodMk continuous_id))
      (hdq.comp (continuous_const.prodMk continuous_id)) (𝓕 u : SchwartzMap (Point d) (Fibre r)).continuous).aestronglyMeasurable
  · intro x
    exact Eventually.of_forall fun ξ => kernelDerivative_le_majorant q (𝓕 u : SchwartzMap (Point d) (Fibre r)) x ξ B₀ B₁
      (hqbound x ξ) (hdqbound x ξ)
  · exact derivativeMajorant_integrable B₀ B₁ (𝓕 u : SchwartzMap (Point d) (Fibre r))
  · exact Eventually.of_forall (continuous_kernelDerivative_spatial q (𝓕 u : SchwartzMap (Point d) (Fibre r)) hq hdq)


/-- Joint continuity and the proved global zeroth jet bound imply continuity
of the original integral itself. -/
theorem original_Op_continuous {d r : ℕ}
    (q : Point d → Point d → Mat r) (u : SchwartzMap (Point d) (Fibre r))
    (hq : Continuous (Function.uncurry q)) (B : ℝ) (hbound : ∀ x ξ, ‖q x ξ‖ ≤ B) :
    Continuous (I07FourierCore.Op q u) := by
  have he : I07FourierCore.Op q u = Op q (𝓕 u : SchwartzMap (Point d) (Fibre r)) := by
    funext x
    rw [← Op_original,original_fourierInput_eq]
  rw [he]
  change Continuous (fun x => ∫ ξ, kernel q (𝓕 u : SchwartzMap (Point d) (Fibre r)) x ξ)
  apply continuous_of_dominated
    (bound := fun ξ => (‖action r‖ * B) * ‖(𝓕 u : SchwartzMap (Point d) (Fibre r)) ξ‖)
  · intro x
    exact (continuous_kernel q (𝓕 u : SchwartzMap (Point d) (Fibre r)) x
      (hq.comp (f := fun ξ : Point d => (x,ξ)) (continuous_const.prodMk continuous_id))
      (𝓕 u : SchwartzMap (Point d) (Fibre r)).continuous).aestronglyMeasurable
  · intro x
    exact Eventually.of_forall fun ξ =>
      (kernel_norm_le q (𝓕 u : SchwartzMap (Point d) (Fibre r)) x ξ).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbound x ξ) (action r).opNorm_nonneg) (norm_nonneg _))
  · exact (𝓕 u : SchwartzMap (Point d) (Fibre r)).integrable.norm.const_mul (‖action r‖ * B)
  · apply Eventually.of_forall
    intro ξ
    have hp : Continuous (fun x : Point d => phase x ξ) :=
      (continuous_phase d).comp (f := fun x : Point d => (x,ξ)) (continuous_id.prodMk continuous_const)
    have ha : Continuous (fun x : Point d => action r (q x ξ)
        ((𝓕 u : SchwartzMap (Point d) (Fibre r)) ξ)) :=
      ((action r).continuous.comp
        (hq.comp (f := fun x : Point d => (x,ξ)) (continuous_id.prodMk continuous_const))).clm_apply
        (g := fun _ : Point d => (𝓕 u : SchwartzMap (Point d) (Fibre r)) ξ) continuous_const
    exact hp.smul ha

end P046.Composition
