import KnotHolonomy.Dots.Development.FlatCorrespondence.ZeroConnectionPeriods

/-! The actual zero-connection reconstruction has identity fiber maps, proved
from its full SU2 transport on every continuous path class. -/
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
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- Actual full SU2 zero-connection transport is identity for every continuous
path class, not merely every based loop. -/
theorem complementFlatTransport_zero (K : Representative) {a b : Complement K}
    (γ : Path.Homotopic.Quotient a b) :
    complementFlatTransport K (zeroComplementForm K) (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) γ = 1 := by
  let A := zeroComplementForm K
  let C := complementParallelCover K A (zeroComplementForm_su2 K)
    (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K)
  have hI : ∀ x (v : TangentSpace (𝓡 3) x),
      mvfderiv (𝓡 3) (fun _ : Complement K => ((1 : SU2) : Matrix2)) x v =
        -(A x v * ((1 : SU2) : Matrix2)) := by
    intro x v
    change mvfderiv (𝓡 3) (fun _ : Complement K => (1 : Matrix2)) x v = -(0 * 1)
    simp [mvfderiv_const]
  have ht := parallelFrameTransport_of_globalFrame C A (fun _ => 1) mdifferentiable_const hI
    (complementParallelFrame K A (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K))
    (complementParallelFrame_mdifferentiableAt K A (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K))
    (complementParallelFrame_mvfderiv K A (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K)) γ
  simpa only [inv_one, mul_one] using! ht

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
local instance zeroReconstructionComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- The actual adjoint reconstruction of the zero connection is identity on
literal fiber values, because its full transported local frame equals one. -/
theorem complementAdjointReconstruction_zero_apply (x : Complement K) (v : su2) :
    complementAdjointReconstruction K (zeroComplementForm K) (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b p x v = v := by
  change adjointLinear (complementFlatTransport K (zeroComplementForm K) (zeroComplementForm_su2 K)
    (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K)
    (localFrameAt p ((complementSimplyConnectedOpenCover K).simplyConnected
      ((complementSimplyConnectedOpenCover K).indexAt x)) x)) v = v
  rw [complementFlatTransport_zero, adjointLinear_one]
  rfl

/-- The native closed-form reconstruction retains the actual coefficient values
at zero. This is an explicit map theorem, not an identification of bundle carriers. -/
theorem complementClosedReconstruction_zero_apply
    (B : complementClosedOneForms K b p
      (complementFlatHolonomy K (zeroComplementForm K) (zeroComplementForm_su2 K)
        (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b))
    (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    (complementClosedReconstruction K (zeroComplementForm K) (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b p B).val x v = B.val x v := by
  change complementAdjointReconstruction K (zeroComplementForm K) (zeroComplementForm_su2 K)
    (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b p x (B.val x v) = _
  exact complementAdjointReconstruction_zero_apply K b p x (B.val x v)

end KnotHolonomy.Dots.Development.FlatCorrespondence
