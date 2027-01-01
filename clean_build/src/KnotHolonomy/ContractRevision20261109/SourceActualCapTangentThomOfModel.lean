import KnotHolonomy.ContractRevision20261109.SourceRationalCompactOrientedThom
import KnotHolonomy.ContractRevision20261109.SourceCapFilledPositiveOrientation
import KnotHolonomy.ContractRevision20261109.SourceCapFilledCompact

/-! The actual tangent-bundle relative class on the SAME filled cap.
The original cap topology, H4 atlas, positive orientation and compactness
supply every geometric premise.  A model relative class remains explicit;
this file does not assert its value on the original cube or diagonal/PD. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Bundle CategoryTheory Set Module TauCeti Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapTangentThomOfModel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapFilledPositiveOrientation SourceCapFilledCompact
open SourceRationalCompactOrientedThom SourceOrientedFiberModel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  {R M : ModuleCat.{0} ℚ}

def capModelOrientation : _root_.Orientation ℝ E4 (Fin 4) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation

theorem capModelDegree_eq_four : finrank ℝ E4 = 4 := by
  simp [E4]

def capTangentClassOfModel
    (g : (TopPair.ofSubset (X := TopCat.of E4) ({0}ᶜ : Set E4)).singularCohomology
      R ℚ M (finrank ℝ E4)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (thomPair E4 (TangentSpace (𝓡∂ 4) : CapFilledCarrier x d n → Type)).singularCohomology
      R ℚ M (finrank ℝ E4) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capFilled_compactSpace x d n hn
  exact compactOrientedClass (by simp [E4])
    (capFilledPositiveOrientation x d n hn).toVectorBundleOrientation capModelOrientation g

theorem capTangentClassOfModel_fiber
    (g : (TopPair.ofSubset (X := TopCat.of E4) ({0}ᶜ : Set E4)).singularCohomology
      R ℚ M (finrank ℝ E4)) (b : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    TopPair.singularCohomologyMap
      (fiberThomPairMap E4 (TangentSpace (𝓡∂ 4) : CapFilledCarrier x d n → Type) b)
      (finrank ℝ E4) (capTangentClassOfModel x d n hn g) =
      orientedFiberClass (by simp [E4])
        (capFilledPositiveOrientation x d n hn).toVectorBundleOrientation capModelOrientation g b := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capFilled_compactSpace x d n hn
  exact compactOrientedClass_fiber (by simp [E4])
    (capFilledPositiveOrientation x d n hn).toVectorBundleOrientation capModelOrientation g b

theorem capTangentClassOfModel_positive_coordinates
    (g : (TopPair.ofSubset (X := TopCat.of E4) ({0}ᶜ : Set E4)).singularCohomology
      R ℚ M (finrank ℝ E4)) (b : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ a : TangentSpace (𝓡∂ 4) b ≃L[ℝ] E4,
      _root_.Orientation.map (Fin 4) a.toLinearEquiv
        ((capFilledPositiveOrientation x d n hn).toVectorBundleOrientation b) =
          capModelOrientation →
      TopPair.singularCohomologyMap
        (fiberThomPairMap E4 (TangentSpace (𝓡∂ 4) : CapFilledCarrier x d n → Type) b)
        (finrank ℝ E4) (capTangentClassOfModel x d n hn g) =
        TopPair.singularCohomologyMap a.complZeroPairIso.hom (finrank ℝ E4) g := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capFilled_compactSpace x d n hn
  intro a ha
  exact compactOrientedClass_positive_coordinates (by simp [E4])
    (capFilledPositiveOrientation x d n hn).toVectorBundleOrientation capModelOrientation g b a ha

end KnotHolonomy.ContractRevision20261109.SourceActualCapTangentThomOfModel
