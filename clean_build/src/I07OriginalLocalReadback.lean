import I07OriginalLocalAtlas
import I07OriginalCoverTransportReadback

/-! Readback for the literal original one-chart native producer.  Its
coordinate, colour, connection and Christoffel data are the original ones;
physical tensors use the original fibreIsometry and covering tangent in
all slots. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature NativeCovariantCalculus
open I07OriginalCoverJetBridge I07OriginalCoverTransportReadback I07OriginalLocalAtlas
open NativeFiniteJets

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk)

theorem atlas_deck (i : (atlas S s).Chart) (a : ZMod nu) (z : Model 4) :
    (atlas S s).deck i a z = deckCoordinates nu (a.val : ℤ) z := rfl

theorem atlas_deckDerivative (i : (atlas S s).Chart) (a : ZMod nu) (z v : Model 4) :
    (atlas S s).deckDerivative i a z v = deckCoordinates nu (a.val : ℤ) v := rfl

theorem atlas_arrow (a : (atlas S s).Arrow) (z : Model 4) :
    (atlas S s).arrow a z = deckCoordinates nu (a.val : ℤ) z := rfl

theorem atlas_arrowDerivative (a : (atlas S s).Arrow) (z v : Model 4) :
    (atlas S s).derivative a z v = deckCoordinates nu (a.val : ℤ) v := rfl

theorem referenceConnection_coefficient (i : (atlas S s).Chart) :
    (referenceConnection S s hS).coefficient i = referenceCoverCoefficients S hS s := rfl

theorem referenceConnection_christoffel (i : (atlas S s).Chart) :
    (referenceConnection S s hS).christoffel i =
      originalModelGamma (actualAtlasCoverSmoothMetric S hS s) := rfl

theorem localCovariant_physical_readback {p : ℕ}
    (q₀ : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle p)
    (f : Model 4 → NativeOrdered 4 p AdjointModel)
    (hf : ContDiffOn ℝ ∞ f ((atlas S s).domain ()))
    (hlift : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      f z.val = coverTensorReadout S s T z) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T)
      (i : (atlas S s).Chart)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin (p+1) → Model 4),
      orderedCovariantTensor (referenceConnection S s hS) i f z.val v =
      (S.atlas.charts s).fiberIsometry z
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
          (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro hT i z v
  rw [nativeCovariantTensor_eq_rawJet]
  exact original_rawJet_physical_readback S hS s q₀ T f hf hlift hT z v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalReadback

open KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalReadback
#print axioms localCovariant_physical_readback
