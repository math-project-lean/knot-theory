import K036ExplicitApplication
import BlockJet
import CoordinateSymbol

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 11000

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
open P037SameWitness NativeFiniteJets

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "Q" => w.Q
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "g" => w.Q.D8.metric
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "PT" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR

open Gaussian
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR

variable (i : w.Q.D7.native.Chart) (a : FirstMatrix) (b : ZeroMatrix)
    (hL : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f (w.Q.D7.native.domain i) →
      ∀ z ∈ w.Q.D7.native.domain i, chartOp x d n S hS hAb pos anchor hn w hR i f z = operate a b f z)
    (z : Plane) (hz : z ∈ w.Q.D7.native.domain i)

private theorem pure_output_chain (E : Type*) (f : E → Fibre) (t s : E)
    (p q : Fibre) (c : FirstMatrix) (y : Plane) (v : Fibre) (j : Fin 4)
    (hs : s = t) (hf : f s = p) (hp : p = q)
    (hc : (∑ k : Fin 4, (EuclideanSpace.proj j : Plane →L[ℝ] ℝ)
      (EuclideanSpace.single k (1 : ℝ)) • c k y v) = q) :
    f t = c j y v := by
  refine (congrArg f hs.symm).trans (hf.trans (hp.trans (hc.symm.trans ?_)))
  rw [Fintype.sum_eq_single j]
  · change (EuclideanSpace.single j (1 : ℝ) : Plane) j • c j y v = c j y v
    rw [EuclideanSpace.single_apply, if_pos rfl, one_smul]
  · intro k hk
    change (EuclideanSpace.single k (1 : ℝ) : Plane) j • c k y v = 0
    rw [EuclideanSpace.single_apply]
    first | rw [if_neg (Ne.symm hk), zero_smul] | rw [if_neg hk, zero_smul]

include hL hz


theorem pure_output (j : Fin 4) (T : NativeOrdered 4 1 ((F) i)) :
    (PT) i z (Knot036.Cutoff.project (g) (H) i z
      (P038Commutator.pureTensor x d n S hS hAb anchor hn w.Q i (EuclideanSpace.proj j) T)) =
      a j z ((PS) i z T) := by
  let ξ : Plane →L[ℝ] ℝ := EuclideanSpace.proj j
  let v := (PS) i z T
  let s := (SI) i z v
  let tensor := fun t : NativeOrdered 4 1 ((F) i) =>
    P038Commutator.pureTensor x d n S hS hAb anchor hn w.Q i ξ t
  let f := fun t : NativeOrdered 4 1 ((F) i) =>
    (PT) i z (Knot036.Cutoff.project (g) (H) i z (tensor t))
  let p := P038Commutator.originalPhysicalPrimalSymbol x d n S hS hAb pos anchor hn w.Q hR i z hz ξ v
  let q := P046.SymbolMatrix.asdEuclidean
    (P046Physical.covectorComponents x d n S anchor hn w.Q i z ξ) v
  p053_kernel_application (pure_output_chain (NativeOrdered 4 1 ((F) i)))
    [f, T, s, p, q, a, z, v, j,
     k036_call (P038Geometry.originalPhysicalSource_inverse_source x d n S hS hAb pos anchor hn w.Q hR)
       [i, z, hz, T],
     k036_call (frame_output x d n S hS hAb pos anchor hn w.Q hR) [i, z, hz, tensor s],
     k036_call (P046Physical.actual_physical_primal x d n S hS hAb pos anchor hn w.Q hR)
       [i, z, hz, ξ, v],
     k036_call (coordinate_symbol x d n S hS hAb pos anchor hn w hR)
       [i, a, b, hL, z, hz, ξ, v]]
#print axioms pure_output
end Knot036.Chart
end
