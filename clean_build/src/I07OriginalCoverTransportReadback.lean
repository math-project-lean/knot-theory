import I07OriginalCoverJetBridge
import I07SameAtlasConnectionDependence

/-! Original tensor transport on the literal normal cover. No native atlas,
connection or frame is replaced here. This file combines the existing
geometric lift theorem with the CP5 raw-jet formula and proves its local
restriction invariance. The still absent I06 geometric producer is separate. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalCoverTransportReadback
open I07OriginalCoverJetBridge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeNormalCoverCovariantTensor NativeNormalCoverLeviCivita
open NativeCoverCoefficientCurvature NativeCovariantCalculus

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

/-- Actual fibre and tangent transports are supplied by the original chart.
Every covariant slot uses its original covering tangent map. -/
def coverTensorReadout {p : ℕ} (s : Completion.Surface disk)
    (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    NativeOrdered 4 p AdjointModel := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let q := coverPoint nu (S.atlas.charts s).chart z
  let I := (S.atlas.charts s).fiberIsometry z
  exact I.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((T q).compContinuousLinearMap (fun _ => coverTangent nu (S.atlas.charts s).chart z))

theorem coverTensorReadout_apply {p : ℕ} (s : Completion.Surface disk)
    (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (v : Fin p → Model 4) :
    coverTensorReadout S s T z v =
      (S.atlas.charts s).fiberIsometry z
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) := rfl

theorem original_rawJet_physical_readback {p : ℕ} (s : Completion.Surface disk)
    (q₀ : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle p)
    (f : Model 4 → NativeOrdered 4 p AdjointModel)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hlift : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      f z.val = coverTensorReadout S s T z) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin (p+1) → Model 4),
      rawJet (referenceCoverCoefficients S hS s)
        (originalModelGamma (actualAtlasCoverSmoothMetric S hS s)) f z.val v =
      (S.atlas.charts s).fiberIsometry z
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
          (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro hT z v
  rw [← actualReferenceCoverCovariantTensor_eq_rawJet S hS s]
  apply actualReferenceCoverCovariantTensor_eq S hS s q₀ T f hf
  intro y w
  exact congrArg (fun F : NativeOrdered 4 p AdjointModel => F w) (hlift y)

/-- A representative restricted to a common open neighbourhood retains the
original full-cover covariant derivative there. -/
theorem original_covariant_restriction {p : ℕ} (s : Completion.Surface disk)
    {f g : Model 4 → NativeOrdered 4 p AdjointModel} {U : Set (Model 4)}
    (hU : IsOpen U) {x : Model 4} (hx : x ∈ U) (heq : Set.EqOn f g U) :
    actualReferenceCoverCovariantTensor S hS s f x =
      actualReferenceCoverCovariantTensor S hS s g x := by
  have h : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨U, hU.mem_nhds hx, heq⟩
  ext v
  rw [actualReferenceCoverCovariantTensor_eq_rawJet S hS s,
    actualReferenceCoverCovariantTensor_eq_rawJet S hS s,
    rawJet_apply, rawJet_apply, h.fderiv_eq, h.self_of_nhds]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalCoverTransportReadback

open KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalCoverTransportReadback
#print axioms coverTensorReadout
#print axioms original_rawJet_physical_readback
#print axioms original_covariant_restriction
