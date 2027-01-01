import P037OriginalCalibratedCopy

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

/-- The genuine SOURCE/cylinder equivalence together with its literal
three-degree readouts. Metric and orientation proofs are used by the factory,
so they do not appear in the public record type. -/
structure OriginalCalibratedCopyData (q : Complement G)
    (b : Module.Basis (Fin 4) ℝ E)
    (T : E ≃L[ℝ] TangentSpace (𝓡 4) q) (J : V ≃ₗᵢ[ℝ] W)
    (targetMetric : E →L[ℝ] E →L[ℝ] ℝ) (σ : ℝ) where
  toEquiv :
    (V × (TangentSpace (𝓡 4) q →L[ℝ] V) ×
      {A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] V // hodgeAt G g q A=A}) ≃
    (W × (E →L[ℝ] W) × {A : E [⋀^Fin 2]→L[ℝ] W // calibratedHodge b targetMetric σ A=A})
  scalar : ∀ s, (toEquiv s).1 = J s.1
  one_slot : ∀ s v, (toEquiv s).2.1 v = J (s.2.1 (T v))
  two_slots : ∀ s (v : Fin 2 → E), (toEquiv s).2.2.val v =
    J (s.2.2.val (fun k => T (v k)))

/-- Construct all fields from the same actual geometric matching. -/
def originalCalibratedCopyData (q : Complement G)
    (b : Module.Basis (Fin 4) ℝ E)
    (T : E ≃L[ℝ] TangentSpace (𝓡 4) q) (J : V ≃ₗᵢ[ℝ] W)
    (targetMetric : E →L[ℝ] E →L[ℝ] ℝ) (σ : ℝ)
    (hg : ∀ v w, targetMetric v w = actualMetricBilinear g q (T v) (T w))
    (hσ : σ = nativeScalarOrientationSign (orientationForm G q (fun j => T (b j)))) :
    OriginalCalibratedCopyData G g q b T J targetMetric σ where
  toEquiv := originalCalibratedScalarOneSD G g q b T J targetMetric σ hg hσ
  scalar := originalCalibratedScalarOneSD_scalar G g q b T J targetMetric σ hg hσ
  one_slot := originalCalibratedScalarOneSD_one_slot G g q b T J targetMetric σ hg hσ
  two_slots := originalCalibratedScalarOneSD_two_slots G g q b T J targetMetric σ hg hσ

#print axioms originalCalibratedCopyData

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Matching
