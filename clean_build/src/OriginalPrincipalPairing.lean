import OriginalSymbolMetric
import PrincipalAdjointPairing

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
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

/-- Exact pointwise integration-by-parts sign for the SAME original
D31/GG35/GG37 principal symbol. The genuine half metric, scalar minus,
and sqrt(2) normalization are all present literally. -/
theorem originalSymbol_adjoint_pairing (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (ξ : E4 →L[ℝ] ℝ)
    (a : NativeOrdered 4 1 (F i))
    (p : P030PointwiseTarget.Exterior A F H Q.D8.metric B i z hz) :
    inner ℝ (originalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz ξ a) p =
      -inner ℝ (actualSourceFrame Q.D8.metric B i z a)
        (actualSourceFrame Q.D8.metric B i z
          (nativeAdjointFirstJet Q.D8.metric i z (ξ.smulRight (p.1,p.2.val)))) := by
  let e : Fin 4 → E4 := actualTangentFrame Q.D8.metric i z
  let T := originalAlternation x d n S hS hAb pos anchor hn Q hReduction i
    (pureTensor x d n S hS hAb anchor hn Q i ξ a)
  have he : (actualTangentBasis Q.D8.metric i z : Fin 4 → E4) = e := by
    funext j
    change actualTangentBasis Q.D8.metric i z j = actualTangentFrame Q.D8.metric i z j
    erw [actualTangentBasis_on Q.D8.metric i z hz, metricUnitBasis_apply,
      actualTangentFrame_on Q.D8.metric i z hz]
  have halt (k : Fin 6) : actualTwoFormFrameCoefficient T e k =
      ξ (e (pairFirst k)) • a (fun _ => e (pairSecond k)) -
        ξ (e (pairSecond k)) • a (fun _ => e (pairFirst k)) := by
    change ContinuousMultilinearMap.alternatization
      (pureTensor x d n S hS hAb anchor hn Q i ξ a)
      ![e (pairFirst k),e (pairSecond k)] = _
    rw [alternatization_two_apply]
    have ht (u v : E4) : Fin.tail ![u,v] = (fun _ : Fin 1 => v) := by
      funext j
      fin_cases j
      rfl
    simp only [pureTensor_apply, Matrix.cons_val_zero, ht]
  have hscalar :
      (originalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz ξ a).1 =
        -originalTrace x d n S hS hAb anchor hn Q i z
          (pureTensor x d n S hS hAb anchor hn Q i ξ a) := rfl
  have hcoeff (k : Fin 6) : actualTwoFormFrameCoefficient
      (originalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz ξ a).2.val
        (actualTangentBasis Q.D8.metric i z) k =
      Real.sqrt 2 • actualTwoFormFrameCoefficient (I06956.positiveProjection H i z T)
        (actualTangentBasis Q.D8.metric i z) k := rfl
  have hleft :
      inner ℝ (originalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz ξ a) p =
        -(∑ k : Fin 4, ξ (e k) * inner ℝ (a (fun _ => e k)) p.1) +
        Real.sqrt 2 * ∑ j : Fin 4, ∑ k : Fin 4,
          ξ (e j) * inner ℝ (a (fun _ => e k)) (p.2.val ![e j,e k]) := by
    rw [originalExterior_pairing_six_smoothFrame x d n S hS hAb pos anchor hn Q hReduction
      i ⟨z,hz⟩, hscalar, inner_neg_left,
      originalSymbol_trace_pairing x d n S hS hAb anchor hn Q i z hz ξ a p.1]
    simp_rw [hcoeff,real_inner_smul_left]
    rw [← Finset.mul_sum, originalProjection_pairing x d n S hS hAb pos anchor hn Q hReduction i z hz T p.2]
    simp only [he]
    simp_rw [halt]
    rw [wedge_six_pairing]
    rfl
  have hright :
      inner ℝ (actualSourceFrame Q.D8.metric B i z a)
        (actualSourceFrame Q.D8.metric B i z
          (nativeAdjointFirstJet Q.D8.metric i z (ξ.smulRight (p.1,p.2.val)))) =
        (∑ k : Fin 4, ξ (e k) * inner ℝ (a (fun _ => e k)) p.1) -
        Real.sqrt 2 * ∑ j : Fin 4, ∑ k : Fin 4,
          ξ (e j) * inner ℝ (a (fun _ => e k)) (p.2.val ![e j,e k]) := by
    exact nativeAdjointFirstJet_pairing Q.D8.metric B i z hz ξ a (p.1,p.2.val)
  rw [hleft,hright]
  ring

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
