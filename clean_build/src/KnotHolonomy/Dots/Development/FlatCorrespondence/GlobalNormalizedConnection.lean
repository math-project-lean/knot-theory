import KnotHolonomy.Dots.Development.FlatCorrespondence.GlobalCollarGauge
import KnotHolonomy.Dots.Development.FlatCorrespondence.GaugePullbackNaturality
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementGaugeClassification
import KnotHolonomy.Dots.Development.GaugeGeometry.GlobalCurvatureCovariance

/-! An actual globally smooth flat abelian representative with a normalized
smaller collar, obtained by the constructed global based full SU2 gauge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))

/-- The constructed actual global form uses the existing native gauge action. -/
def globalCollarConnection (q : ℝ) : TangentMatrixForm (𝓡 3) (M := Complement K) :=
  manifoldGaugeTransform (𝓡 3) (su2FormToMatrix (𝓡 3) B.val) (globalCollarGauge K b B q)

include p in
/-- The constructed global form remains literally diagonal, including across
the cutoff region; this is the actual coefficient formula, not only holonomy. -/
theorem globalCollarConnection_diagonal
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0) (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0)
    (x : Complement K) (u : TangentSpace (𝓡 3) x) :
    globalCollarConnection K b B q x u =
      (SU2Coordinates.diagonalProjection (B.val x u) -
        mvfderiv (𝓡 3) (globalBasedCollarPhase K b B q) x u) • H := by
  have he : su2FormToMatrix (𝓡 3) B.val =
      (fun y => (SU2Coordinates.diagonalProjection.comp (B.val y)).smulRight H) := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    exact su2FormToMatrix_diagonal K B.val hB y v
  rw [globalCollarConnection, he]
  exact manifoldGaugeTransform_diagonal_exponential (𝓡 3) _ _
    ((globalBasedCollarPhase_contMDiff K b p B q hperiod x).mdifferentiableAt (by simp)) u

include p in
theorem globalCollarConnection_su2 (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0)
    (x : Complement K) (u : TangentSpace (𝓡 3) x) : globalCollarConnection K b B q x u ∈ su2 :=
  manifoldGaugeTransform_mem_su2 (𝓡 3) _ _ x u (B.val x u).property
    ((globalCollarGauge_contMDiff K b p B q hperiod x).mdifferentiableAt (by simp))

include p in
theorem globalCollarConnection_contMDiff (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => globalCollarConnection K b B q z.proj z.2) :=
  manifoldGaugeTransform_contMDiff (𝓡 3) _ _
    (nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) B.val)
    (globalCollarGauge_contMDiff K b p B q hperiod)

include p in
/-- Actual global zero curvature is preserved by the proved native gauge
covariance of the existing complement curvature tensor. -/
theorem globalCollarConnection_flat
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0) (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0) (x : Complement K) :
    complementCurvature K (globalCollarConnection K b B q) x = 0 :=
  (complementCurvature_manifoldGaugeTransform_eq_zero_iff K _ (fun y v => (B.val y v).property)
    (nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) B.val) _
    (globalCollarGauge_contMDiff K b p B q hperiod) x).mpr (diagonalClosedForm_flat K B hB x)

/-- The true global based gauge preserves the full recovered representation,
including central holonomy, without a hidden base-frame conjugation. -/
theorem globalCollarConnection_holonomy
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0) (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0) :
    complementFlatHolonomy K (globalCollarConnection K b B q)
      (globalCollarConnection_su2 K b p B q hperiod)
      (globalCollarConnection_contMDiff K b p B q hperiod)
      (globalCollarConnection_flat K b p B hB q hperiod) b =
    complementFlatHolonomy K (su2FormToMatrix (𝓡 3) B.val) (fun x v => (B.val x v).property)
      (nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) B.val) (diagonalClosedForm_flat K B hB) b := by
  exact (complementFlatHolonomy_basedGauge K _ (fun x v => (B.val x v).property)
    (nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) B.val) (diagonalClosedForm_flat K B hB)
    _ (globalCollarConnection_su2 K b p B q hperiod)
    (globalCollarConnection_contMDiff K b p B q hperiod)
    (globalCollarConnection_flat K b p B hB q hperiod) (globalCollarGauge K b B q)
    ((globalCollarGauge_contMDiff K b p B q hperiod).mdifferentiable (by simp)) rfl b
    (globalCollarGauge_base K b B q)).symm

include p in
/-- The actual global normalized form itself has the literal reference plus
base-circle remainder on the smaller source collar. The based constant has
zero derivative and does not alter this diagonal normal form. -/
theorem globalCollarConnection_reference_plus_longitude
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0) (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0)
    (x : collarSourceOpen (innerRadius K)) (hx : ‖x.val.2‖ < collarExtensionInnerRadius K)
    (u : TangentSpace sourceModel x) :
    manifoldPullback sourceModel (𝓡 3) (globalCollarConnection K b B q) (collarTubeMap K) x u =
      manifoldPullback sourceModel sourceModel (sourceReferenceForm K q)
        (fun y : collarSourceOpen (innerRadius K) => y.val) x u +
      collarLongitudinalForm K B.val (collarClock (innerRadius K) x)
        (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x u) • H := by
  rw [globalCollarConnection, manifoldGaugeTransform_pullback sourceModel (𝓡 3) _ _ _
    ((globalCollarGauge_contMDiff K b p B q hperiod _).mdifferentiableAt (by simp))
    ((collarTubeMap_contMDiff K x).mdifferentiableAt (by simp)),
    collarNativeMatrixForm_eq_diagonal K B.val hB]
  change manifoldGaugeTransform sourceModel (fun y => (collarNativeScalarForm K B.val y).smulRight H)
    (fun y => Family.SU2Characters.meridian ((globalBasedCollarPhase K b B q ∘ collarTubeMap K) y)) x u = _
  have hd : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ)
      (globalBasedCollarPhase K b B q ∘ collarTubeMap K) x :=
    ((globalBasedCollarPhase_contMDiff K b p B q hperiod _).mdifferentiableAt (by simp)).comp x
      ((collarTubeMap_contMDiff K x).mdifferentiableAt (by simp))
  rw [manifoldGaugeTransform_diagonal_exponential sourceModel _ _ hd,
    globalBasedCollarPhase_tube_mvfderiv K b p B q hperiod hx,
    collarNativeScalarForm_normalized K b p B q hperiod, collarReferencePullback_eq, add_smul]

end KnotHolonomy.Dots.Development.FlatCorrespondence
