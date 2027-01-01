import K036ExplicitApplication
import FreezeChart
import ModelRow
import K036IncomingRetainedTensor
import CoordinateSymbol
import K036HomComponents
import OutgoingEndpointSymbol
import IncomingEndpointSymbol
import K036CylinderIncoming
import OutgoingReadPair
import K036GapIncoming
import K036GapOutgoing
import AddedFlat
import TargetBackBound
import CapClosedOutside
import SourceDeckObservation
import OutgoingCapGap
import IncomingCapGap
import PhysicalMixed
import DualColumn
import TargetDeckObservation
import RetainedClosedGap
import ActualModelRow

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500
set_option synthInstance.maxHeartbeats 310000

open Set Filter Topology MeasureTheory
open scoped ContDiff Topology BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "A" => w.Q.D7.native
local notation "row" => actual_row x d n S hS hAb pos anchor hn w hR hphi mu


private theorem freeze_from_frame (U : Set Plane) (R : Plane → Plane ≃L[ℝ] Plane)
    (frame : Plane → Fin 4 → Plane) (a : FirstMatrix)
    (hForward : ContDiffOn ℝ ∞ (fun z => (R z).toContinuousLinearMap) U)
    (hBackward : ContDiffOn ℝ ∞ (fun z => (R z).symm.toContinuousLinearMap) U)
    (hBasis : ∀ y ∈ U, ∀ l : Fin 4, R y (EuclideanSpace.basisFun (Fin 4) ℝ l) = frame y l)
    (hSymbol : ∀ y ∈ U, ∀ (ξ : Plane →L[ℝ] ℝ) (v : Fibre),
      (∑ l : Fin 4, ξ (EuclideanSpace.single l (1 : ℝ)) • a l y v) =
        P046.SymbolMatrix.asdEuclidean (fun l => ξ (frame y l)) v) :
    ContDiffOn ℝ ∞ (fun z => (R z).toContinuousLinearMap) U ∧
      ContDiffOn ℝ ∞ (fun z => (R z).symm.toContinuousLinearMap) U ∧
      ∀ y ∈ U, ∀ (k : Fin 4) (v : Fibre),
        changeA a (R y) y k 0 v =
          P046.SymbolMatrix.asdEuclidean (Pi.single k (1 : ℝ)) v := by
  refine ⟨hForward, hBackward, ?_⟩
  intro y hy k v
  let ξ : Plane →L[ℝ] ℝ := (EuclideanSpace.proj k).comp (R y).symm.toContinuousLinearMap
  have hComponents : (fun l => ξ (frame y l)) = Pi.single k (1 : ℝ) := by
    funext l
    change ((R y).symm (frame y l)) k = (Pi.single k (1 : ℝ) : Fin 4 → ℝ) l
    rw [← hBasis y hy l, ContinuousLinearEquiv.symm_apply_apply, EuclideanSpace.basisFun_apply]
    by_cases h : l = k
    · subst l
      simp [EuclideanSpace.single_apply]
    · simp [EuclideanSpace.single_apply, Pi.single_apply, h, Ne.symm h]
  have hAtZero : changeA a (R y) y k 0 v =
      ∑ l : Fin 4, ξ (EuclideanSpace.single l (1 : ℝ)) • a l y v := by
    simp only [changeA, ξ, map_zero, add_zero, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj] <;> rfl
  exact hAtZero.trans
    ((hSymbol y hy ξ v).trans (congrArg (fun ζ : Fin 4 → ℝ => P046.SymbolMatrix.asdEuclidean ζ v) hComponents))

-- Keep both the coframe and the operator comparison on the fixed plane.
private theorem freeze_metric_symbol (U : Set Plane)
    (g : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hs : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
    (hp : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
    (hg : ContDiffOn ℝ ∞ g U)
    (L : (Plane → Fibre) → Plane → Fibre)
    (symbol : ∀ (a : FirstMatrix) (b : ZeroMatrix),
      (∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f U → ∀ z ∈ U, L f z = operate a b f z) →
      ∀ y ∈ U, ∀ (ξ : Plane →L[ℝ] ℝ) (v : Fibre),
        (∑ l : Fin 4, ξ (EuclideanSpace.single l (1 : ℝ)) • a l y v) =
          P046.SymbolMatrix.asdEuclidean (fun l => ξ (P038Geometry.unitFrameField
            U g hs hp (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis l y)) v)
    (a : FirstMatrix) (b : ZeroMatrix)
    (op : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f U → ∀ z ∈ U, L f z = operate a b f z) :
    let R := fun z => (P038Geometry.coframeField U g hs hp
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis z).symm
    ContDiffOn ℝ ∞ (fun z => (R z).toContinuousLinearMap) U ∧
      ContDiffOn ℝ ∞ (fun z => (R z).symm.toContinuousLinearMap) U ∧
      ∀ y ∈ U, ∀ (k : Fin 4) (v : Fibre),
        changeA a (R y) y k 0 v =
          P046.SymbolMatrix.asdEuclidean (Pi.single k (1 : ℝ)) v := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  k036_bind (freeze_from_frame) from_slots
    [U, fun z => (P038Geometry.coframeField U g hs hp e z).symm,
     fun z l => P038Geometry.unitFrameField U g hs hp e l z, a,
     P038Geometry.coframeField_inverse_smooth U g hs hp e hg,
     P038Geometry.coframeField_smooth U g hs hp e hg,
     P038Geometry.coframeField_inverse_basis U g hs hp e,
     symbol a b op]

private abbrev frozenOnPatch (U : Set Plane) (R : Plane → Plane ≃L[ℝ] Plane)
    (a : FirstMatrix) : Prop :=
    ContDiffOn ℝ ∞ (fun z => (R z).toContinuousLinearMap) U ∧
      ContDiffOn ℝ ∞ (fun z => (R z).symm.toContinuousLinearMap) U ∧
      ∀ y ∈ U, ∀ (k : Fin 4) (v : Fibre),
        changeA a (R y) y k 0 v =
          P046.SymbolMatrix.asdEuclidean (Pi.single k (1 : ℝ)) v

theorem actual_freeze (j : Label (A) × Fin 12) :
    let i := patch (A) j.1
    frozenOnPatch ((A).domain i) (P038Geometry.actualTangentFrameCLE w.Q.D8.metric i)
      ((row) j).A := by
  let i := patch (A) j.1
  let g := w.Q.D8.metric
  -- These are exactly the two choices and operator law used by actual_row.
  let model := local_model x d n S hS hAb pos anchor hn w hR hphi mu i
  let second := model.choose_spec
  k036_bind (freeze_metric_symbol) from_slots
    [(A).domain i, g.tensor i, g.symmetric i, g.positive i, g.smooth i,
     chartOp x d n S hS hAb pos anchor hn w hR i,
     coordinate_symbol x d n S hS hAb pos anchor hn w hR i,
     model.choose, second.choose, second.choose_spec.1]

#print axioms actual_freeze

end Knot036.Chart
end
