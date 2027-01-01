import OriginalD31Symbol
import PrincipalPairingAlgebra
import PrincipalTraceFrame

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

/-- The canonical original trace and the smooth metric frame have the
same rank-one contraction, with no change of the original metric. -/
theorem originalSymbol_trace_pairing (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (ξ : E4 →L[ℝ] ℝ)
    (a : NativeOrdered 4 1 (F i)) (f : F i) :
    inner ℝ
      (originalTrace x d n S hS hAb anchor hn Q i z
        (pureTensor x d n S hS hAb anchor hn Q i ξ a)) f =
      ∑ j : Fin 4, ξ (actualTangentFrame Q.D8.metric i z j) *
        inner ℝ (a (fun _ => actualTangentFrame Q.D8.metric i z j)) f := by
  change inner ℝ (∑ j : Fin 4,
    pureTensor x d n S hS hAb anchor hn Q i ξ a
      ![Geometry.GG37.nativeMetricFrame A Q.D8.metric i z j,
        Geometry.GG37.nativeMetricFrame A Q.D8.metric i z j]) f = _
  simp only [sum_inner, pureTensor_apply, Fin.cons_zero, Fin.tail_cons,
    Matrix.cons_fin_one, real_inner_smul_left]
  exact rankOne_frame_pairing Q.D8.metric i z hz ξ a f

/-- The actual projected alternation pairs with a genuine self-dual form
as the full alternation, in the constructed oriented metric frame. -/
theorem originalProjection_pairing (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (T : NativeAlternating 4 2 (F i))
    (p : P030PointwiseTarget.SD A F H Q.D8.metric B i z hz) :
    (∑ k : Fin 6,
      inner ℝ (actualTwoFormFrameCoefficient (I06956.positiveProjection H i z T)
        (actualTangentBasis Q.D8.metric i z) k)
        (actualTwoFormFrameCoefficient p.val (actualTangentBasis Q.D8.metric i z) k)) =
      ∑ k : Fin 6,
        inner ℝ (actualTwoFormFrameCoefficient T (actualTangentBasis Q.D8.metric i z) k)
          (actualTwoFormFrameCoefficient p.val (actualTangentBasis Q.D8.metric i z) k) := by
  let c := actualTwoFormFrameCoefficient T (actualTangentBasis Q.D8.metric i z)
  let b := actualTwoFormFrameCoefficient p.val (actualTangentBasis Q.D8.metric i z)
  have hb : actualTwoFormCoefficientHodge b = b := by
    erw [← originalHodge_smoothFrame x d n S hS hAb anchor hn Q i z hz]
    have hp := p.property
    change (H).star i z p.val = p.val at hp
    erw [hp]
  have hc (k : Fin 6) :
      actualTwoFormFrameCoefficient (I06956.positiveProjection H i z T)
        (actualTangentBasis Q.D8.metric i z) k =
          (1/2:ℝ) • (c k + actualTwoFormCoefficientHodge c k) := by
    change (1/2:ℝ) • (T _ + (H).star i z T _) = _
    congr 1
    congr 1
    exact congrFun (originalHodge_smoothFrame x d n S hS hAb anchor hn Q i z hz T) k
  simp_rw [hc]
  exact projection_six_pairing c b hb


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
