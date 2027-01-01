import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.PhysicalPositiveCore
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
open NativeCompactCore
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
variable {F : A.Chart → Type v} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable (R : NativeLinearTransport A F) (w : BaseWeight A)
theorem coreDerivative (s : Core A F R) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (v : A.Model) :
    (w.val (A.projection i x))⁻¹ • fderiv ℝ ((coreEquiv R w s).val i) x v =
      fderiv ℝ (s.val i) x v +
      ((w.val (A.projection i x))⁻¹ * fderiv ℝ (fun y => w.val (A.projection i y)) x v) • s.val i x := by
  let W := fun y => w.val (A.projection i y)
  have hw := ((w.smooth i).contDiffAt ((A.domain_open i).mem_nhds hx)).differentiableAt (by simp)
  have hs := ((s.property.1 i).contDiffAt ((A.domain_open i).mem_nhds hx)).differentiableAt (by simp)
  change (W x)⁻¹ • fderiv ℝ (W • s.val i) x v = _
  change DifferentiableAt ℝ W x at hw
  rw [fderiv_smul hw hs]
  change (W x)⁻¹ • (W x • fderiv ℝ (s.val i) x v + (fderiv ℝ W x v) • s.val i x) = _
  rw [smul_add,smul_smul,inv_mul_cancel₀ (ne_of_gt (w.pos _)),one_smul,smul_smul]

variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {T : NativeAlternatingTensorData A V B 2}
theorem starCore_weight (H : NativeHodgeTwoData A V) (HL : NativeHodgeTwoLaws A V B T H)
    (s : ActualNativeCores.TwoForm A V B T) :
    ActualNativeCores.starCore H HL (coreEquiv T.toNativeLinearTransport w s) =
    coreEquiv T.toNativeLinearTransport w (ActualNativeCores.starCore H HL s) := by
  apply NativeCompactCore.ext; intro i x
  exact map_smul (H.star i x) _ _
#print axioms coreDerivative
#print axioms starCore_weight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
