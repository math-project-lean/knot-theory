import KnotHolonomy.Dots.Development.FlatCorrespondence.TrivialClosedPrimitives
import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalOriginalForm
import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalExponentialHolonomy

/-! Genuine smooth local full-SU2 parallel frames for the actual diagonal flat
connection constructed from an original native closed form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
local instance diagonalFrameComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
variable (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))

/-- The already constructed native local segment primitive of the reconstructed
original form; no new primitive choice or period map is introduced. -/
def zeroClosedPrimitive (i : Complement K) : Complement K → su2 :=
  complementPrimitiveFunction K b p
    (complementFlatHolonomy K (zeroComplementForm K) (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b) i
    (((complementClosedReconstruction K (zeroComplementForm K) (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b p).symm B).val)

theorem zeroClosedPrimitive_contMDiffAt (i : Complement K) {x : Complement K}
    (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) ∞ (zeroClosedPrimitive K b p B i) x :=
  closedPrimitive_contMDiffAt K b p _ _ i hx

/-- The true native differential recovers the original literal coefficients,
using the proved identity zero-connection reconstruction. -/
theorem zeroClosedPrimitive_derivative (i : Complement K) {x : Complement K}
    (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    mvfderiv (𝓡 3) (zeroClosedPrimitive K b p B i) x = B.val x := by
  let E := complementClosedReconstruction K (zeroComplementForm K) (zeroComplementForm_su2 K)
    (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b p
  have he := trivialClosedPrimitive_derivative K b p _ (E.symm B)
    (complementFlatHolonomy_zero K b) i hx
  apply ContinuousLinearMap.ext
  intro v
  have hr := complementClosedReconstruction_zero_apply K b p (E.symm B) x v
  change (E (E.symm B)).val x v = (E.symm B).val x v at hr
  rw [E.apply_symm_apply] at hr
  exact (DFunLike.congr_fun he v).trans hr.symm

/-- The actual full SU2 exponential frame is genuinely smooth on its patch. -/
theorem diagonalClosedFrame_contMDiffAt (i : Complement K) {x : Complement K}
    (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (fun y => (diagonalPrimitiveFrame (zeroClosedPrimitive K b p B) i y : Matrix2)) x := by
  have hq := zeroClosedPrimitive_contMDiffAt K b p B i hx
  have hf := SU2Coordinates.diagonalProjection.contDiff.contDiffAt.contMDiffAt.comp x hq
  exact meridianMatrix_contDiff.contDiffAt.contMDiffAt.comp x hf.neg

/-- The genuine parallel-column PDE follows by differentiating the actual
negative-phase exponential and the true local primitive. -/
theorem diagonalClosedFrame_mvfderiv
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0)
    (i : Complement K) {x : Complement K}
    (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => (diagonalPrimitiveFrame (zeroClosedPrimitive K b p B) i y : Matrix2)) x v =
      -(su2FormToMatrix (𝓡 3) B.val x v *
        (diagonalPrimitiveFrame (zeroClosedPrimitive K b p B) i x : Matrix2)) := by
  have hq := (zeroClosedPrimitive_contMDiffAt K b p B i hx).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun y => SU2Coordinates.diagonalProjection (zeroClosedPrimitive K b p B i y)) x :=
    SU2Coordinates.diagonalProjection.differentiableAt.mdifferentiableAt.comp x hq
  change mvfderiv (𝓡 3) (fun y => (Family.SU2Characters.meridian
      (-SU2Coordinates.diagonalProjection (zeroClosedPrimitive K b p B i y)) : Matrix2)) x v = _
  have hd := meridianMatrix_mvfderiv (𝓡 3) hf.neg v
  simp only [Pi.neg_apply] at hd
  rw [hd, mvfderiv_neg,
    clm_mvfderiv_comp (𝓡 3) SU2Coordinates.diagonalProjection hq,
    zeroClosedPrimitive_derivative K b p B i hx]
  rw [su2FormToMatrix_diagonal K B.val hB, Algebra.smul_mul_assoc]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, neg_smul, diagonalPrimitiveFrame]

end KnotHolonomy.Dots.Development.FlatCorrespondence
