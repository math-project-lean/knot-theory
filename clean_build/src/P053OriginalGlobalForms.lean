import I13OriginalGlobalTransport
import P030ActualW04GG37

set_option linter.unusedSectionVars false

/-! The original ONE closed theta: actual C0 physical measure, actual
late-reduction P026 bundle/connection, and genuine exterior Sobolev forms.
No finite-chart norm is identified with the whole physical measure here. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option maxErrors 100
open Set Function MeasureTheory Filter
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativeExteriorCompletion

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalGlobal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext GG28Construction P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
scoped instance originalTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
scoped instance originalT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
scoped instance originalMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
scoped instance originalBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "B" => (P).D28.native
local notation "R1" => (P).D29.tensor.ordered 1
local notation "R0" => (P).D29.tensor.ordered 0
local notation "Ra" => (P).D29.tensor.alternating 2
local notation "R2" => (P).D29.tensor.ordered 2
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "C" => Analytic.W04.originalConnection x d n S hS hAb anchor hn Q
local notation "hC" => Analytic.W04.originalConnection_smooth x d n S hS hAb anchor hn Q
local notation "hΓ" => Analytic.W04.originalLC_smooth x d n S hS hAb anchor hn Q

/- The finite original physical measure is already a field of the fixed
C0 selection, before the late hReduction and independent of any solution. -/
theorem measure_finite : IsFiniteMeasure Q.mu := by
  obtain ⟨σ,W,V,gX,hphys,hβ,hwidth,hincoming,hcap,hcap',hmetric,hmu,hfinite,hnull,hopen⟩ := Q.physical
  exact hfinite
instance originalMeasureFinite : IsFiniteMeasure Q.mu := measure_finite x d n S anchor hn Q



local instance orderedCoreAdd (q : ℕ) : AddCommGroup
    (NativeCompactCore.Core A (fun i => NativeOrdered (A).dimension q (F i))
      ((P).D29.tensor.ordered q).toNativeLinearTransport) := by
  letI (i : (A).Chart) : AddCommGroup (NativeOrdered (A).dimension q (F i)) :=
    (inferInstance : NormedAddCommGroup (NativeOrdered (A).dimension q (F i))).toAddCommGroup
  exact Submodule.addCommGroup _
local instance alternatingCoreAdd : AddCommGroup
    (NativeCompactCore.Core A (fun i => NativeAlternating (A).dimension 2 (F i))
      (Ra).toNativeLinearTransport) := by
  letI (i : (A).Chart) : AddCommGroup (NativeAlternating (A).dimension 2 (F i)) :=
    (inferInstance : NormedAddCommGroup (NativeAlternating (A).dimension 2 (F i))).toAddCommGroup
  exact Submodule.addCommGroup _
local instance selfDualAdd : AddCommGroup (ActualNativeCores.SelfDual A F B Ra H) :=
  Submodule.addCommGroup _

abbrev SourceCore := ActualNativeCores.Source A F B R1
abbrev TargetCore := Analytic.W04.OriginalCore x d n S hS hAb pos anchor hn Q hReduction

/- The literal original GG31 output supplies the primitive covariance;
no additional geometry or first-order law is assumed. -/
theorem originalFirstArrow : ActualFirstCovariantArrowLaw B C := by
  intro r f hs hf a z hz v
  let Rr := GG29Construction.orderedData A F B r
  let Rr1 := GG29Construction.orderedData A F B (r+1)
  have hread : ∀ y ∈ (A).arrowDomain a,
      f ((A).targetChart a) ((A).arrow a y) = Rr.overlap a y (f ((A).sourceChart a) y) := by
    intro y hy
    ext w
    rw [Rr.overlap_apply a y hy]
    have hh := hf a y hy (fun j => ((A).derivative a y).symm (w j))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hh
  have hd := (P).D31.ordered_arrow a z hz (f ((A).sourceChart a))
    (f ((A).targetChart a)) (hs _) (hs _) hread
  rw [← Analytic.W04.original_covariant_is_D31 x d n S hS hAb pos anchor hn Q hReduction,
    ← Analytic.W04.original_covariant_is_D31 x d n S hS hAb pos anchor hn Q hReduction] at hd
  have hv := congrArg (fun t => t (fun j => (A).derivative a z (v j))) hd
  rw [← (P).D28.native_eq] at hv
  rw [Rr1.overlap_apply a z hz] at hv
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hv

local notation "hCov" => originalFirstArrow x d n S hS hAb pos anchor hn Q hReduction

@[instance_reducible] def sourceForm (m : ℕ) : PreInnerProductSpace.Core ℝ
    (SourceCore x d n S hS hAb pos anchor hn Q hReduction) :=
  globalFiniteJetPreInner (R := R1) Q.D7.laws C Q.D8.metric hC hΓ hCov m Q.mu

@[instance_reducible] def targetForm (m : ℕ) : PreInnerProductSpace.Core ℝ
    (TargetCore x d n S hS hAb pos anchor hn Q hReduction) :=
  globalExteriorFiniteJetPreInner Q.D7.laws C Q.D8.metric hC hΓ hCov m Q.mu R0 Ra R2 H


local notation "FS" => sourceForm x d n S hS hAb pos anchor hn Q hReduction
local notation "FT" => targetForm x d n S hS hAb pos anchor hn Q hReduction

def sourceOrderMap (m k : ℕ) (hmk : m ≤ k) : completedCore (FS k) →L[ℝ] completedCore (FS m) :=
  I13OriginalGlobalPairing.globalOrderMap Q.D7.laws C Q.D8.metric hC hΓ hCov Q.mu R1 m k hmk

def targetOrderMap (m k : ℕ) (hmk : m ≤ k) : completedCore (FT k) →L[ℝ] completedCore (FT m) :=
  I13OriginalGlobalPairing.globalTargetOrderMap Q.D7.laws C Q.D8.metric hC hΓ hCov Q.mu R0 Ra R2 H m k hmk

def sourceOrderZero (m : ℕ) : completedCore (FS m) →L[ℝ] completedCore (FS 0) :=
  sourceOrderMap x d n S hS hAb pos anchor hn Q hReduction 0 m (Nat.zero_le m)

def targetOrderZero (m : ℕ) : completedCore (FT m) →L[ℝ] completedCore (FT 0) :=
  targetOrderMap x d n S hS hAb pos anchor hn Q hReduction 0 m (Nat.zero_le m)

theorem sourceOrderMap_core (m k : ℕ) (hmk : m ≤ k)
    (a : SourceCore x d n S hS hAb pos anchor hn Q hReduction) :
    sourceOrderMap x d n S hS hAb pos anchor hn Q hReduction m k hmk
      (coreInsertion (FS k) a) = coreInsertion (FS m) a :=
  I13OriginalGlobalPairing.globalOrderMap_core Q.D7.laws C Q.D8.metric hC hΓ hCov Q.mu R1 m k hmk a

theorem targetOrderMap_core (m k : ℕ) (hmk : m ≤ k)
    (a : TargetCore x d n S hS hAb pos anchor hn Q hReduction) :
    targetOrderMap x d n S hS hAb pos anchor hn Q hReduction m k hmk
      (coreInsertion (FT k) a) = coreInsertion (FT m) a :=
  I13OriginalGlobalPairing.globalTargetOrderMap_core Q.D7.laws C Q.D8.metric hC hΓ hCov Q.mu R0 Ra R2 H m k hmk a

theorem sourceOrderZero_core (m : ℕ)
    (a : SourceCore x d n S hS hAb pos anchor hn Q hReduction) :
    sourceOrderZero x d n S hS hAb pos anchor hn Q hReduction m
      (coreInsertion (FS m) a) = coreInsertion (FS 0) a :=
  sourceOrderMap_core x d n S hS hAb pos anchor hn Q hReduction 0 m (Nat.zero_le m) a

theorem targetOrderZero_core (m : ℕ)
    (a : TargetCore x d n S hS hAb pos anchor hn Q hReduction) :
    targetOrderZero x d n S hS hAb pos anchor hn Q hReduction m
      (coreInsertion (FT m) a) = coreInsertion (FT 0) a :=
  targetOrderMap_core x d n S hS hAb pos anchor hn Q hReduction 0 m (Nat.zero_le m) a

#print axioms originalFirstArrow
#print axioms measure_finite
#print axioms sourceOrderZero_core
#print axioms targetOrderZero_core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalGlobal
