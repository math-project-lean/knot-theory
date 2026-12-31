import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarNormalization
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarAngularPullback
import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalGaugeCalculus

/-! The actual native scalar pullback and its genuine longitudinal covector on
the original base circle. Smoothness uses actual tangent maps throughout. -/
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

variable (K : Representative) (B : ComplementOriginalSmoothOneForms K)

/-- The literal original real diagonal covector on the actual open collar. -/
def collarNativeScalarForm (x : collarSourceOpen (innerRadius K)) :
    TangentSpace sourceModel x →L[ℝ] ℝ :=
  SU2Coordinates.diagonalProjection.comp ((B (collarTubeMap K x)).comp
    (mfderiv sourceModel (𝓡 3) (collarTubeMap K) x))

/-- Native smoothness of actual tangent evaluation, derived from the existing
original smooth Hom-section and the true smooth tangent map. -/
theorem collarNativeScalarForm_contMDiff :
    ContMDiff sourceModel.tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle sourceModel (collarSourceOpen (innerRadius K)) =>
        collarNativeScalarForm K B z.proj z.2) :=
  (SU2Coordinates.diagonalProjection.contDiff.comp_contMDiff
    (nativeSmoothSU2OneForm_evaluation_contMDiff (𝓡 3) B)).comp
      ((collarTubeMap_contMDiff K).contMDiff_tangentMap (by simp))

/-- A genuine base-circle covector, obtained by restricting the original
coefficient to the fixed normal point. Its period is unrestricted. -/
def collarLongitudinalForm (s : Circle) : TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
  (collarNativeScalarForm K B (collarBaseSection (innerRadius K) (innerRadius_pos K) s)).comp
    (mfderiv (𝓡 1) sourceModel (collarBaseSection (innerRadius K) (innerRadius_pos K)) s)

set_option maxHeartbeats 800000 in
/-- The retained longitudinal covector is smooth on the actual compact base
circle, without choosing arclength or a longitudinal primitive. -/
theorem collarLongitudinalForm_contMDiff :
    ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => collarLongitudinalForm K B z.proj z.2) := by
  have hT : ContMDiff (𝓡 1).tangent sourceModel.tangent ∞
      (tangentMap (𝓡 1) sourceModel (collarBaseSection (innerRadius K) (innerRadius_pos K))) :=
    (collarBaseSection_contMDiff (innerRadius K) (innerRadius_pos K)).contMDiff_tangentMap (m := ∞) (by simp)
  have he : (fun z : TangentBundle (𝓡 1) Circle => collarLongitudinalForm K B z.proj z.2) =
      (fun z : TangentBundle sourceModel (collarSourceOpen (innerRadius K)) =>
        collarNativeScalarForm K B z.proj z.2) ∘
        tangentMap (𝓡 1) sourceModel (collarBaseSection (innerRadius K) (innerRadius_pos K)) := rfl
  rw [he]
  exact (collarNativeScalarForm_contMDiff K B).comp hT

/-- The literal canonical matrix pullback has this diagonal scalar expression
when the original native form has its proved pointwise diagonal range. -/
theorem collarNativeMatrixForm_eq_diagonal
    (hB : ∀ x v, SU2Coordinates.rootProjection (B x v) = 0) :
    manifoldPullback sourceModel (𝓡 3) (su2FormToMatrix (𝓡 3) B) (collarTubeMap K) =
      (fun x => (collarNativeScalarForm K B x).smulRight H) := by
  funext x
  apply ContinuousLinearMap.ext
  intro u
  exact su2FormToMatrix_diagonal K B hB _ _

/-- The actual native composite is the already fixed global real cover map. -/
theorem collarTubeMap_openCover :
    collarTubeMap K ∘ collarOpenCover (innerRadius K) (innerRadius_pos K) = collarComplementCover K := rfl

variable (B₀ : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))

/-- The true native scalar pullback recovers the previous explicit ordinary
coefficient after the actual cover differential and tangent conversion. -/
theorem collarNativeScalarForm_cover (w u : CollarLogCoordinates) :
    collarNativeScalarForm K B₀.val (collarOpenCover (innerRadius K) (innerRadius_pos K) w)
      (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel
        (collarOpenCover (innerRadius K) (innerRadius_pos K)) w
        ((NormedSpace.fromTangentSpace w).symm u)) =
      zeroClosedScalarPullback K B₀ (collarComplementCover K) w u := by
  have hd := mfderiv_comp w
    ((collarTubeMap_contMDiff K _).mdifferentiableAt (by simp))
    ((collarOpenCover_contMDiff (innerRadius K) (innerRadius_pos K) w).mdifferentiableAt (by simp))
  rw [collarTubeMap_openCover] at hd
  simp only [collarNativeScalarForm, zeroClosedScalarPullback, ContinuousLinearMap.comp_apply]
  rw [hd]
  rfl

end KnotHolonomy.Dots.Development.FlatCorrespondence
