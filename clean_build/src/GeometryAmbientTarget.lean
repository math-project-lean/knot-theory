import GeometryTargetInverse

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native

private def ambientBlocks {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : (V × (Fin 6 → V)) ≃L[ℝ] (Fin 7 → V) :=
  ({ toFun := fun p => Fin.cons p.1 p.2
     invFun := fun v => (v 0,Fin.tail v)
     left_inv := by intro p; rfl
     right_inv := by intro v; exact Fin.cons_self_tail v
     map_add' := by intro p q; funext j; refine Fin.cases ?_ (fun k => ?_) j <;> rfl
     map_smul' := by intro c p; funext j; refine Fin.cases ?_ (fun k => ?_) j <;> rfl } :
    (V × (Fin 6 → V)) ≃ₗ[ℝ] (Fin 7 → V)).toContinuousLinearEquiv

/-- Fixed rank-21 coordinates on the ambient scalar/two-form fibre. These
are independent of z; the true SD subspace is imposed by the actual Hodge map. -/
def originalAmbientCoordinates (i : (A).Chart) :
    (F i × NativeAlternating 4 2 (F i)) ≃L[ℝ] EuclideanSpace ℝ (Fin 21) := by
  letI : FiniteDimensional ℝ (F i) := (B).finiteDimensional i
  exact (((ContinuousLinearEquiv.refl ℝ (F i)).prodCongr
    (originalTwoFormFrame x d n S hS hAb pos anchor hn Q hReduction i 0)).trans
      ambientBlocks).trans
    ((ContinuousLinearEquiv.piCongrRight fun _ : Fin 7 =>
      (Geometry.GG37.nativeColour A F B i).toContinuousLinearEquiv).trans
      (flattenEuclidean 7 3))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
