import P037MetricSelfDualTransport
import P037CalibratedHodge

/-! Genuine original SOURCE Hodge transport into a calibrated native metric.
The geometric applications must provide the actual metric and orientation
readbacks of their actual tangent map; no Hodge equality is a premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
open Set Function Bundle Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Matching
open P037Hodge P030GG42Retained
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u v w
variable {E : Type u} {V : Type v} {W : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)

def originalOneFormTransportEquiv (q : Complement G)
    (T : E ≃L[ℝ] TangentSpace (𝓡 4) q) (J : V ≃ₗᵢ[ℝ] W) :
    (TangentSpace (𝓡 4) q →L[ℝ] V) ≃ (E →L[ℝ] W) where
  toFun a := J.toContinuousLinearEquiv.toContinuousLinearMap.comp (a.comp T.toContinuousLinearMap)
  invFun a := J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (a.comp T.symm.toContinuousLinearMap)
  left_inv a := by
    ext v
    change J.symm (J (a (T (T.symm v)))) = a v
    rw [ContinuousLinearEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply]
  right_inv a := by
    ext v
    change J (J.symm (a (T.symm (T v)))) = a v
    rw [ContinuousLinearEquiv.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply]

def originalCalibratedSD (q : Complement G)
    (b : Module.Basis (Fin 4) ℝ E)
    (T : E ≃L[ℝ] TangentSpace (𝓡 4) q) (J : V ≃ₗᵢ[ℝ] W)
    (targetMetric : E →L[ℝ] E →L[ℝ] ℝ) (σ : ℝ)
    (hg : ∀ v w, targetMetric v w = actualMetricBilinear g q (T v) (T w))
    (hσ : σ = nativeScalarOrientationSign (orientationForm G q (fun j => T (b j)))) :
    {A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] V // hodgeAt G g q A=A} ≃
      {A : E [⋀^Fin 2]→L[ℝ] W // calibratedHodge b targetMetric σ A=A} := by
  let P := originalTwoFormTransportEquiv G q T J
  have hstar : ∀ A, calibratedHodge b targetMetric σ (P A) = P (hodgeAt G g q A) := by
    intro A
    let o := (orientationForm G q).compContinuousLinearMap T.toContinuousLinearMap
    rw [calibratedHodge_is_orientedHodge b targetMetric o σ hσ]
    rw [original_hodgeAt_eq_orientedHodge G g q (b.map T.toLinearEquiv) A]
    exact orientedHodge_pullback b T J.toContinuousLinearEquiv.toContinuousLinearMap
      targetMetric.toBilinForm (actualMetricBilinear g q) o (orientationForm G q) hg Iff.rfl A
  exact {
    toFun A := ⟨P A.val,by rw [hstar,A.property]⟩
    invFun A := ⟨P.symm A.val,by
      apply P.injective
      rw [← hstar]
      simp only [Equiv.apply_symm_apply,A.property]⟩
    left_inv A := Subtype.ext (P.symm_apply_apply A.val)
    right_inv A := Subtype.ext (P.apply_symm_apply A.val) }

/-- The actual SOURCE operator `hodgeAt` is transported through the literal
base derivative and physical fibre isometry into the actual calibrated
inverse-Gram Hodge. The two geometric identities discharge the comparison. -/
def originalCalibratedScalarOneSD (q : Complement G)
    (b : Module.Basis (Fin 4) ℝ E)
    (T : E ≃L[ℝ] TangentSpace (𝓡 4) q) (J : V ≃ₗᵢ[ℝ] W)
    (targetMetric : E →L[ℝ] E →L[ℝ] ℝ) (σ : ℝ)
    (hg : ∀ v w, targetMetric v w = actualMetricBilinear g q (T v) (T w))
    (hσ : σ = nativeScalarOrientationSign (orientationForm G q (fun j => T (b j)))) :
    (V × (TangentSpace (𝓡 4) q →L[ℝ] V) ×
      {A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] V // hodgeAt G g q A=A}) ≃
    (W × (E →L[ℝ] W) × {A : E [⋀^Fin 2]→L[ℝ] W //
      calibratedHodge b targetMetric σ A=A}) :=
  J.toEquiv.prodCongr ((originalOneFormTransportEquiv G q T J).prodCongr
    (originalCalibratedSD G g q b T J targetMetric σ hg hσ))

theorem originalCalibratedScalarOneSD_scalar (q : Complement G)
    (b : Module.Basis (Fin 4) ℝ E)
    (T : E ≃L[ℝ] TangentSpace (𝓡 4) q) (J : V ≃ₗᵢ[ℝ] W)
    (targetMetric : E →L[ℝ] E →L[ℝ] ℝ) (σ : ℝ)
    (hg : ∀ v w, targetMetric v w = actualMetricBilinear g q (T v) (T w))
    (hσ : σ = nativeScalarOrientationSign (orientationForm G q (fun j => T (b j))))
    (s : V × (TangentSpace (𝓡 4) q →L[ℝ] V) ×
      {A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] V // hodgeAt G g q A=A}) :
    (originalCalibratedScalarOneSD G g q b T J targetMetric σ hg hσ s).1=J s.1 := rfl

theorem originalCalibratedScalarOneSD_one_slot (q : Complement G)
    (b : Module.Basis (Fin 4) ℝ E)
    (T : E ≃L[ℝ] TangentSpace (𝓡 4) q) (J : V ≃ₗᵢ[ℝ] W)
    (targetMetric : E →L[ℝ] E →L[ℝ] ℝ) (σ : ℝ)
    (hg : ∀ v w, targetMetric v w = actualMetricBilinear g q (T v) (T w))
    (hσ : σ = nativeScalarOrientationSign (orientationForm G q (fun j => T (b j))))
    (s : V × (TangentSpace (𝓡 4) q →L[ℝ] V) ×
      {A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] V // hodgeAt G g q A=A}) (v : E) :
    (originalCalibratedScalarOneSD G g q b T J targetMetric σ hg hσ s).2.1 v =
      J (s.2.1 (T v)) := rfl

theorem originalCalibratedScalarOneSD_two_slots (q : Complement G)
    (b : Module.Basis (Fin 4) ℝ E)
    (T : E ≃L[ℝ] TangentSpace (𝓡 4) q) (J : V ≃ₗᵢ[ℝ] W)
    (targetMetric : E →L[ℝ] E →L[ℝ] ℝ) (σ : ℝ)
    (hg : ∀ v w, targetMetric v w = actualMetricBilinear g q (T v) (T w))
    (hσ : σ = nativeScalarOrientationSign (orientationForm G q (fun j => T (b j))))
    (s : V × (TangentSpace (𝓡 4) q →L[ℝ] V) ×
      {A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] V // hodgeAt G g q A=A}) (v : Fin 2 → E) :
    (originalCalibratedScalarOneSD G g q b T J targetMetric σ hg hσ s).2.2.val v =
      J (s.2.2.val (fun j => T (v j))) := rfl

#print axioms originalCalibratedScalarOneSD
#print axioms originalCalibratedScalarOneSD_two_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Matching
