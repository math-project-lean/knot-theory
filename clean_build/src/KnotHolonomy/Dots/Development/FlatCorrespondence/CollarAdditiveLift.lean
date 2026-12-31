import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarPulledCoefficient
import KnotHolonomy.Dots.Development.FlatCorrespondence.TrivialPrimitiveCoverPullback

/-! The constructed actual collar primitive lifts the existing native
correction covering. Its continuity is derived from the true local derivative
identity, retaining the full real su2 fiber and exact additive increments. -/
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
local instance collarLiftComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

local notation "R₀" => complementFlatHolonomy K (zeroComplementForm K) (zeroComplementForm_su2 K)
  (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b
local notation "E₀" => complementClosedReconstruction K (zeroComplementForm K) (zeroComplementForm_su2 K)
  (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b p

/-- The same already proved local shifts, on exactly the existing primitives. -/
theorem zeroClosedPrimitive_shift (i j : Complement K) :
    IsLocallyConstant (fun x : ↥((complementAdjointBundleCore K b p R₀).baseSet i ∩
        (complementAdjointBundleCore K b p R₀).baseSet j) =>
      primitiveShift (complementAdjointBundleCore K b p R₀) (zeroClosedPrimitive K b p B) i j x.val) :=
  complementClosedOneForm_shift K b p R₀ ((E₀).symm B) i j

/-- Only a name for the already constructed native correction cover. -/
abbrev zeroClosedPrimitiveCover :=
  adjointPrimitiveCore (complementSimplyConnectedOpenCover K) p R₀
    (zeroClosedPrimitive K b p B) (zeroClosedPrimitive_shift K b p B)

/-- A constructed full su2 primitive of the actual diagonal original form on
the real cover, before passing to an exponential. -/
def collarOriginalLiePrimitive (q : ℝ) (w : CollarLogCoordinates) : su2 :=
  SU2Coordinates.diagonalInjection (collarOriginalScalarPrimitive K B q w)

include b p in
theorem collarOriginalLiePrimitive_contDiff (q : ℝ) :
    ContDiff ℝ ∞ (collarOriginalLiePrimitive K B q) :=
  SU2Coordinates.diagonalInjection.contDiff.comp (collarOriginalScalarPrimitive_contDiff K b p B q)

/-- The actual original primitive and each existing native local primitive
have exactly the same derivative after genuine tangent pullback. -/
theorem collarOriginalLiePrimitive_derivative
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0)
    (q : ℝ) (i : Complement K) {w : CollarLogCoordinates}
    (hw : collarComplementCover K w ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    fderiv ℝ (collarOriginalLiePrimitive K B q) w =
      fderiv ℝ (fun y => zeroClosedPrimitive K b p B i (collarComplementCover K y)) w := by
  have hs := SU2Coordinates.diagonalInjection.hasFDerivAt.comp w
    (collarOriginalScalarPrimitive_hasFDerivAt K b p B q w)
  have hlocal := (zeroClosedPrimitive_contMDiffAt K b p B i hw).mdifferentiableAt (by simp)
  have hf := (collarComplementCover_contMDiff K w).mdifferentiableAt (by simp)
  have hd := mvfderiv_comp w hlocal hf
  rw [zeroClosedPrimitive_derivative K b p B i hw, mvfderiv_eq_fderiv] at hd
  apply ContinuousLinearMap.ext
  intro u
  have he := DFunLike.congr_fun hd ((NormedSpace.fromTangentSpace w).symm u)
  have hi := SU2Coordinates.reconstruct
    (B.val (collarComplementCover K w)
      (mfderiv 𝓘(ℝ, CollarLogCoordinates) (𝓡 3) (collarComplementCover K) w
        ((NormedSpace.fromTangentSpace w).symm u)))
  rw [hB, map_zero, add_zero] at hi
  rw [show fderiv ℝ (collarOriginalLiePrimitive K B q) w =
      SU2Coordinates.diagonalInjection.comp
        (zeroClosedScalarPullback K B (collarComplementCover K) w) from hs.fderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, Function.comp_def] using!
    hi.trans he.symm

/-- The actual correction-cover lift produced by the constructed primitive. -/
def collarAdditiveLift (q : ℝ) (w : CollarLogCoordinates) :
    (zeroClosedPrimitiveCover K b p B).TotalSpace :=
  trivialPrimitiveCoverPullback (complementSimplyConnectedOpenCover K) p R₀
    (zeroClosedPrimitive K b p B) (zeroClosedPrimitive_shift K b p B)
    (collarComplementCover K) (collarOriginalLiePrimitive K B q) w

theorem collarAdditiveLift_continuous
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0) (q : ℝ) :
    Continuous (collarAdditiveLift K b p B q) := by
  apply trivialPrimitiveCoverPullback_continuous (complementSimplyConnectedOpenCover K) p R₀
    (zeroClosedPrimitive K b p B) (zeroClosedPrimitive_shift K b p B)
    (collarComplementCover K) (collarOriginalLiePrimitive K B q)
    (complementFlatHolonomy_zero K b) (collarComplementCover_contMDiff K).continuous
    ((collarOriginalLiePrimitive_contDiff K b p B q).differentiable (by simp))
  · intro i w hw
    exact ((zeroClosedPrimitive_contMDiffAt K b p B i hw).comp w
      (collarComplementCover_contMDiff K w)).contDiffAt.differentiableAt (by simp)
  · intro i w hw
    exact collarOriginalLiePrimitive_derivative K b p B hB q i hw

end KnotHolonomy.Dots.Development.FlatCorrespondence
