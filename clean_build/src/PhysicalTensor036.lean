import P053KernelApplication
import ActualJacobian
import FixedColour
import RawResidual036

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

private theorem frame_basis_read (j : Fin 4) :
    (EuclideanSpace.basisFun (Fin 4) ℝ) j = unit j := by
  rw [EuclideanSpace.basisFun_apply] <;> rfl

private theorem read_density_col {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (U : Set Plane) (g : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hsym : ∀ y ∈ U, ∀ v w : Plane, g y v w = g y w v)
    (hpos : ∀ y ∈ U, ∀ v : Plane, v ≠ 0 → 0 < g y v v)
    (b : Module.Basis (Fin 4) ℝ Plane) (colour : Y ≃ₗᵢ[ℝ] RGB)
    (z : Plane) (hz : z ∈ U) (T : NativeOrdered 4 1 Y) (j : Fin 4)
    (a : ℝ) (R : Frame4) (hr : R (unit j) = P038Geometry.unitFrameField U g hsym hpos b j z) :
    let fr : NativeOrdered 4 1 Y →L[ℝ] Fibre :=
      (P038Geometry.sourceFrameField U g hsym hpos b colour z).toContinuousLinearMap
    readCol j ((a • fr) T) = a • tensorRead colour T (R (unit j)) := by
  change readCol j (a • P038Geometry.sourceFrameField U g hsym hpos b colour z T) = _
  rw [map_smul,hr,tensorRead_apply]
  apply congrArg (fun v : RGB => a • v)
  apply (WithLp.ext_iff 2).mpr
  funext l
  exact P038Geometry.sourceFrameField_apply U g hsym hpos b colour z hz T j l

private theorem read_density_slot {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (e : Y ≃ₗᵢ[ℝ] RGB) (T : NativeOrdered 4 1 Y)
    (W : NativeOrdered 4 2 Y) (k : Fin 4) (u v : Plane)
    (h : W ![unit k,u] = T (fun _ => v)) :
    tensorRead e (takeSlot W k) u = tensorRead e T v := by
  have he : (Fin.cons (unit k) (fun _ : Fin 1 => u) : Fin 2 → Plane) = ![unit k,u] := by
    funext j
    fin_cases j <;> rfl
  rw [tensorRead_apply,takeSlot_apply,he,tensorRead_apply,h]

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
local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "g" => w.Q.D8.metric
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "PT" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "TF" => P038Geometry.originalTargetFrame x d n S hS hAb pos anchor hn w.Q hR
local notation "Pr" => P038Commutator.originalPrimal x d n S hS hAb pos anchor hn w.Q hR
local notation "Sym" => P038Commutator.originalSymbol x d n S hS hAb pos anchor hn w.Q hR
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR

open Gaussian
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (N).D28.native


local notation "RFr" => P038Geometry.actualTangentFrameCLE (g)
local notation "ΓFr" => P026LC.nativeLC (A) (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q
local notation "KK" => chartConnection x d n S hS hAb pos anchor hn w hR

def physical_tensor_read (i : w.Q.D7.native.Chart) (z : Plane) (hz : z ∈ (A).domain i)
    (T : NativeOrdered 4 1 ((F) i)) (j : Fin 4) :=
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let U : Set Plane := (A).domain i
  let R : Frame4 := (RFr) i z
  let hr := (congrArg R (frame_basis_read j)).symm.trans
    ((actual_jacobian x d n S anchor hn w.Q i z hz).2.1 j)
  read_density_col U ((g).tensor i) ((g).symmetric i) ((g).positive i) e ((clr) i) z hz T j
    ((HH) i z) R hr

def physical_const_read (i : w.Q.D7.native.Chart) (z : Plane) (hz : z ∈ (A).domain i)
    (v : Fibre) (j : Fin 4) :=
  let h := physical_tensor_read x d n S hS hAb pos anchor hn w hR i z hz ((SI) i z v) j
  let hi := P038Geometry.originalPhysicalSource_source_inverse x d n S hS hAb pos anchor hn w.Q hR i z hz v
  h.symm.trans (congrArg (readCol j) hi)

def physical_tangent_read (i : w.Q.D7.native.Chart) (z : Plane)
    (T : NativeOrdered 4 1 ((F) i)) (u : Plane) (k : Fin 4) :=
  read_density_slot ((clr) i) T (tangentConnectionTensor (Conn) i z T) k u ((ΓFr) i z (unit k) u)
    (tangentConnectionTensor_one (Conn) i z T (unit k) u)

#print axioms physical_tensor_read
#print axioms physical_const_read
#print axioms physical_tangent_read
end Knot036.Chart
end
