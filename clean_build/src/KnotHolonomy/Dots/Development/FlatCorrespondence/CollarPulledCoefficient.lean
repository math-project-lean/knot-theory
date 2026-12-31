import KnotHolonomy.Dots.Development.FlatCorrespondence.ZeroClosedPullback
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarComplementCover
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveTranslation

/-! The actual closed scalar coefficient of the constructed diagonal form on
the genuine inner-tube cover, with its angular residue removed. Smoothness,
closedness and deck periodicity are proved from the original native carrier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))

/-- The covector of the existing positive unwrapped normal angle. -/
def collarNormalCovector : CollarLogCoordinates →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] theorem collarNormalCovector_apply (u : CollarLogCoordinates) :
    collarNormalCovector u = u.2.2 := rfl

/-- Subtracting residue -q H dtheta means adding q dtheta to the literal
scalar coefficient. The longitudinal coefficient is unrestricted. -/
def collarPulledCoefficient (q : ℝ) (w : CollarLogCoordinates) :
    CollarLogCoordinates →L[ℝ] ℝ :=
  zeroClosedScalarPullback K B (collarComplementCover K) w + q • collarNormalCovector

include b p in
theorem collarPulledCoefficient_contDiff (q : ℝ) :
    ContDiff ℝ ∞ (collarPulledCoefficient K B q) :=
  (zeroClosedScalarPullback_contDiff K b p B _ (collarComplementCover_contMDiff K)).add contDiff_const

include b p in
theorem collarPulledCoefficient_symmetric (q : ℝ) (w u v : CollarLogCoordinates) :
    fderiv ℝ (collarPulledCoefficient K B q) w u v =
      fderiv ℝ (collarPulledCoefficient K B q) w v u := by
  have hd : fderiv ℝ (collarPulledCoefficient K B q) w =
      fderiv ℝ (zeroClosedScalarPullback K B (collarComplementCover K)) w := by
    exact fderiv_add_const (q • collarNormalCovector)
  rw [hd]
  exact zeroClosedScalarPullback_symmetric K b p B _ (collarComplementCover_contMDiff K) w u v

include b p in
theorem collarPulledCoefficient_longitude_period (q : ℝ) (w : CollarLogCoordinates) :
    collarPulledCoefficient K B q (w + (2 * Real.pi, (0, 0))) = collarPulledCoefficient K B q w := by
  rw [collarPulledCoefficient, collarPulledCoefficient,
    zeroClosedScalarPullback_period K b p B _ (collarComplementCover_contMDiff K)
      _ (collarComplementCover_longitude_period K)]

include b p in
theorem collarPulledCoefficient_meridian_period (q : ℝ) (w : CollarLogCoordinates) :
    collarPulledCoefficient K B q (w + (0, (0, 2 * Real.pi))) = collarPulledCoefficient K B q w := by
  rw [collarPulledCoefficient, collarPulledCoefficient,
    zeroClosedScalarPullback_period K b p B _ (collarComplementCover_contMDiff K)
      _ (collarComplementCover_meridian_period K)]

/-- The actual Bochner segment primitive on the entire real cover. -/
def collarCoverPrimitive (q : ℝ) : CollarLogCoordinates → ℝ :=
  segmentPrimitive (collarPulledCoefficient K B q) 0

include b p in
theorem collarCoverPrimitive_hasFDerivAt (q : ℝ) (w : CollarLogCoordinates) :
    HasFDerivAt (collarCoverPrimitive K B q) (collarPulledCoefficient K B q w) w :=
  segmentPrimitive_hasFDerivAt convex_univ isOpen_univ _
    ((collarPulledCoefficient_contDiff K b p B q).differentiable (by simp)).differentiableOn
    (fun x _ => collarPulledCoefficient_symmetric K b p B q x) (mem_univ _) (mem_univ _)

include b p in
theorem collarCoverPrimitive_contDiff (q : ℝ) :
    ContDiff ℝ ∞ (collarCoverPrimitive K B q) := by
  apply contDiffOn_univ.mp
  exact segmentPrimitive_contDiffOn convex_univ isOpen_univ _
    (collarPulledCoefficient_contDiff K b p B q).contDiffOn
    (fun x _ => collarPulledCoefficient_symmetric K b p B q x) (mem_univ _)

/-- Removing the added residue from the constructed primitive gives a genuine
global cover primitive of the original diagonal scalar coefficient. -/
def collarOriginalScalarPrimitive (q : ℝ) (w : CollarLogCoordinates) : ℝ :=
  collarCoverPrimitive K B q w - q * w.2.2

include b p in
theorem collarOriginalScalarPrimitive_hasFDerivAt (q : ℝ) (w : CollarLogCoordinates) :
    HasFDerivAt (collarOriginalScalarPrimitive K B q)
      (zeroClosedScalarPullback K B (collarComplementCover K) w) w := by
  have hn := (collarNormalCovector.hasFDerivAt (x := w)).const_smul q
  have hd := (collarCoverPrimitive_hasFDerivAt K b p B q w).sub hn
  simpa only [collarOriginalScalarPrimitive, collarPulledCoefficient, add_sub_cancel_right,
    Pi.sub_apply, smul_eq_mul, collarNormalCovector_apply] using! hd

include b p in
theorem collarOriginalScalarPrimitive_contDiff (q : ℝ) :
    ContDiff ℝ ∞ (collarOriginalScalarPrimitive K B q) :=
  (collarCoverPrimitive_contDiff K b p B q).sub (contDiff_const.mul
    (contDiff_snd.comp contDiff_snd))

end KnotHolonomy.Dots.Development.FlatCorrespondence
