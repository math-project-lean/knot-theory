import OriginalSymbolMetric
import PrincipalCoordinateAlgebra

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge NativeFiniteJets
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

open P038Geometry


/-- Finite original coordinate decomposition of the whole covariant tensor. -/
theorem originalTensor_coordinate_decomposition (i : (A).Chart)
    (T : NativeOrdered 4 2 (F i)) :
    (∑ j : Fin 4, pureTensor x d n S hS hAb anchor hn Q i
      (coordinateFunctional j) (T.curryLeft (EuclideanSpace.basisFun (Fin 4) ℝ j))) = T := by
  ext v
  simp only [ContinuousMultilinearMap.sum_apply,pureTensor_apply]
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h := congrArg (fun w => T.curryLeft w (Fin.tail v)) (b.sum_repr (v 0))
  simp only [map_sum,map_smul,ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smul_apply,ContinuousMultilinearMap.curryLeft_apply] at h
  change (∑ j : Fin 4, b.repr (v 0) j • T (Fin.cons (b j) (Fin.tail v))) = T v
  simpa only [Fin.cons_self_tail] using h

/-- Full original tensor trace, in the same smooth actual metric frame. -/
theorem originalTrace_frame_pairing (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (T : NativeOrdered 4 2 (F i)) (f : F i) :
    inner ℝ (originalTrace x d n S hS hAb anchor hn Q i z T) f =
      ∑ j : Fin 4, inner ℝ (T ![actualTangentFrame Q.D8.metric i z j,
        actualTangentFrame Q.D8.metric i z j]) f := by
  let a := fun j : Fin 4 => T.curryLeft (EuclideanSpace.basisFun (Fin 4) ℝ j)
  have hT := originalTensor_coordinate_decomposition x d n S hS hAb anchor hn Q i T
  calc
    _ = ∑ j : Fin 4, inner ℝ
        (originalTrace x d n S hS hAb anchor hn Q i z
          (pureTensor x d n S hS hAb anchor hn Q i (coordinateFunctional j) (a j))) f := by
      conv_lhs => rw [← hT]
      simp only [map_sum,sum_inner]
      rfl
    _ = ∑ j : Fin 4, ∑ k : Fin 4,
        coordinateFunctional j (actualTangentFrame Q.D8.metric i z k) *
          inner ℝ (a j (fun _ => actualTangentFrame Q.D8.metric i z k)) f := by
      apply Finset.sum_congr rfl
      intro j hj
      exact originalSymbol_trace_pairing x d n S hS hAb anchor hn Q i z hz _ _ f
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      have h := congrArg (fun W : NativeOrdered 4 2 (F i) =>
        inner ℝ (W ![actualTangentFrame Q.D8.metric i z k,
          actualTangentFrame Q.D8.metric i z k]) f) hT
      have h1 (v : E4) : (Fin.cons v ![] : Fin 1 → E4) = (fun _ => v) := by
        funext j
        fin_cases j
        rfl
      simpa only [ContinuousMultilinearMap.sum_apply,sum_inner,pureTensor_apply,
        Matrix.vecCons,Fin.cons_zero,Fin.tail_cons,Matrix.cons_fin_one,real_inner_smul_left,a,h1] using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
