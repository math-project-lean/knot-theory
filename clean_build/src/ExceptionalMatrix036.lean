import ClosedCapSquare
import OrdinarySlots
import IncomingReadPair
import BallSign036
import PointSplit036
import TwoLinear036
import Period036
import TwoOrientation036
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Pairing
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold
open P040DG11 P040OriginalX DG01.RationalCap
local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261027
open NativeActualArbitraryPairingConsequences NativeActualOriginalIntersectionForm
open NativeActualCompactAmbientH0
open FloerObjects ASDGeometry EndpointIndexContracts
open CT06OriginalCapNaturality CT07Construction CT03RationalCoefficient
open Knot036.Chart
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "M₀" => ActualTwoCapAttachment x d S.completion
local instance : TopologicalSpace (M₀) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "S₀" => (ordinarySSet (M:=(M₀)))
local notation "D₀" => actual_CT02Data_fromRaw x d n S
local notation "D₆" => actual_CT06Data_fromRaw x d n S
local notation "Eℤ" => integralBasis (D₀) (D₆)
local notation "G₀" => Geometry.GP03.OriginalEulerRanks.HC

theorem cap_paths : PathConnectedSpace (M₀) := by
  letI := actualGlobalBlowup_pathConnectedSpace d.disk
  let f := CT09SignedActualResidualPrism.actualCT09WInX x d S.completion
  have hconn : ∀ p q : (M₀), Joined p q := by
    intro p q
    obtain ⟨a,ha⟩ := CT04OriginalXComponentAnchor.actual_CT04_every_original_X_point_joins_W_core
      x d S.completion p
    obtain ⟨b,hb⟩ := CT04OriginalXComponentAnchor.actual_CT04_every_original_X_point_joins_W_core
      x d S.completion q
    exact (ha.trans ((PathConnectedSpace.joined a b).map f.continuous)).trans hb.symm
  exact ⟨⟨GP031045V2.incomingInclusion x d S.completion incoming_center⟩,hconn⟩

theorem first_zero : Subsingleton (HC (S₀) 1) := by
  letI := cap_paths x d n S
  have h := (actual_CT03Data_fromRaw x d n S).lowExactEulerBlock
  have h0 := Geometry.GP03.OriginalEulerRanks.h0_finrank_connected (M₀)
  have hz : Module.finrank ℚ ((G₀) (M₀) 1) = 0 := by omega
  letI : Module.Finite ℚ ((G₀) (M₀) 1) := (actual_CT03Data_fromRaw x d n S).closedRationalFinite 1
  have hz₀ : Subsingleton ↥((G₀) (M₀) 1) := by
    have hh := (Module.finrank_eq_zero_iff (R:=ℚ) (M:=↥((G₀) (M₀) 1))).mp hz
    have hv (x : ↥((G₀) (M₀) 1)) : x = 0 := by
      obtain ⟨a,ha,hax⟩ := hh x
      calc
        x = a⁻¹ • (a • x) := (inv_smul_smul₀ ha x).symm
        _ = 0 := by rw [hax, smul_zero]
    exact ⟨fun x y => (hv x).trans (hv y).symm⟩
  exact hz₀

theorem original_diagonal (T : TopologyData d.disk) (hT : T.Conditions)
    (y z : ActualDoublePoint d.disk) :
    (D₆).form T hT ((Eℤ) y) ((Eℤ) z) = if y = z then (-1:ℤ) else 0 := by
  have hh := (D₆).inclusionIso_isometry T hT
    (ExceptionalPairing.exceptionalClass d.disk y) (ExceptionalPairing.exceptionalClass d.disk z)
  rw [(D₆).inclusionIso_hom] at hh
  rw [integralBasis_literal,integralBasis_literal,hh,
    actualArbitraryIntersectionForm_eq_original d.disk T.ambientCycle hT.1 T.pairing hT.2.2.1]
  exact actualOriginalIntersectionForm_exceptional d.disk y z

#print axioms cap_paths
#print axioms first_zero
#print axioms original_diagonal
end Knot036.Pairing
end
