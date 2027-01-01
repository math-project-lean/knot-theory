import GeometryAdjointCoefficientsBase
import GeometryAdjointRegularity

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 40000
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

local notation "C" => Analytic.W04.originalConnection x d n S hS hAb anchor hn Q

theorem originalAdjointCoefficient_smooth (i : (A).Chart) (j : Fin 4) :
    ContDiffOn ℝ ∞ (originalAdjointCoefficient x d n S hS hAb pos anchor hn Q hReduction i j)
      ((A).domain i) := by
  let T := originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i
  let K : (F i × NativeAlternating 4 2 (F i)) →L[ℝ]
      (E4 →L[ℝ] (F i × NativeAlternating 4 2 (F i))) :=
    ContinuousLinearMap.smulRightL ℝ E4 (F i × NativeAlternating 4 2 (F i))
      (coordinateFunctional j)
  apply contDiffOn_clm_apply.mpr
  intro v
  have ht : ContDiffOn ℝ ∞ (fun z => T z v) ((A).domain i) :=
    (originalPhysicalTargetInverse_smooth x d n S hS hAb pos anchor hn Q hReduction i).clm_apply contDiffOn_const
  have hk : ContDiffOn ℝ ∞ (fun z => K (T z v)) ((A).domain i) := by
    apply contDiffOn_clm_apply.mpr
    intro w
    change ContDiffOn ℝ ∞ (fun z => coordinateFunctional j w • T z v) ((A).domain i)
    exact ht.const_smul (coordinateFunctional j w)
  have hj := nativeAdjointFirstJet_apply_smooth B Q.D8.metric i _ hk
  exact (originalPhysicalSource_smooth x d n S hS hAb pos anchor hn Q hReduction i).clm_apply hj

theorem originalAdjointZeroCoefficient_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalAdjointZeroCoefficient x d n S hS hAb pos anchor hn Q hReduction i)
      ((A).domain i) := by
  let T := originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i
  have ht : ContDiffOn ℝ ∞ T ((A).domain i) :=
    originalPhysicalTargetInverse_smooth x d n S hS hAb pos anchor hn Q hReduction i
  have hdt := ht.fderiv_of_isOpen (m:=∞) ((A).domain_open i) (by simp)
  apply contDiffOn_clm_apply.mpr
  intro v
  have hflipv : ContDiffOn ℝ ∞
      (fun z => (fderiv ℝ T z).flip v) ((A).domain i) := by
    apply contDiffOn_clm_apply.mpr
    intro w
    change ContDiffOn ℝ ∞ (fun z => (fderiv ℝ T z) w v) ((A).domain i)
    exact (hdt.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hj := nativeAdjointFirstJet_apply_smooth B Q.D8.metric i _ hflipv
  have hz := nativeAdjointZeroJet_smooth B Q.D8.metric C i
    (Analytic.W04.originalConnection_smooth x d n S hS hAb anchor hn Q i)
    (Analytic.W04.originalLC_smooth x d n S hS hAb anchor hn Q i)
  have htv : ContDiffOn ℝ ∞ (fun z => T z v) ((A).domain i) :=
    ht.clm_apply contDiffOn_const
  have hzv := hz.clm_apply htv
  exact (originalPhysicalSource_smooth x d n S hS hAb pos anchor hn Q hReduction i).clm_apply
    (hj.add hzv)

theorem originalAdjointCoefficient_finiteJetBound (i : (A).Chart) (j : Fin 4)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k
        (originalAdjointCoefficient x d n S hS hAb pos anchor hn Q hReduction i j) z‖ ≤ M :=
  smooth_compact_finiteJetBound ((A).domain_open i) hK hKU
    (originalAdjointCoefficient_smooth x d n S hS hAb pos anchor hn Q hReduction i j) m

theorem originalAdjointZeroCoefficient_finiteJetBound (i : (A).Chart)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k
        (originalAdjointZeroCoefficient x d n S hS hAb pos anchor hn Q hReduction i) z‖ ≤ M :=
  smooth_compact_finiteJetBound ((A).domain_open i) hK hKU
    (originalAdjointZeroCoefficient_smooth x d n S hS hAb pos anchor hn Q hReduction i) m

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
