import ScalarDescent036
import LineField036
import ScalarGradient036
import Helmholtz036
import FlatBothSlices036

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 18000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff

namespace Knot036.Coh
open Knot036.Chart Knot036.Trivial Knot036.Clear

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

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

local notation "A" => w.Q.D7.native
local notation "CC" => clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "inv" => P038Geometry.originalPhysicalTargetInverse x d n S hS hAb pos anchor hn w.Q hR


open NativeFiniteJets NativeInvariantSmoothing
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "g" => w.Q.D8.metric

local notation "rs" => flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "rt" => flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "L" => flat_chartOp x d n S hS hAb pos anchor hn w hR
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion


open Knot036.Coh Knot036.Clear Knot036.Gaussian Knot036.Cutoff
open NativeTargetJets NativeExteriorJets I13OriginalNormalizedConjugation
open KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P053E28 P043ChannelMeasureTransport
open scoped RealInnerProductSpace
local notation "Bₐ" => (N).D28.native
local notation "R₁" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 1
local notation "InS" => (CC).sourceInsertion 0
local notation "InT" => (CC).targetInsertion 0
local notation "μ₀" i:arg => volume.restrict ((A).domain i)
local notation "Tgt" => (CC).TargetCore

local notation "One" => (ActualNativeCores.Source (A) (F) (neutral (Bₐ)) (R₁))

private theorem scalar_pair_equal {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (t s : NativeOrdered 4 0 Y × NativeAlternating 4 2 Y)
    (he : (t.1 Fin.elim0,t.2) = (s.1 Fin.elim0,s.2)) : t = s := by
  have h2 := congrArg Prod.snd he
  have h1 := congrArg Prod.fst he
  refine Prod.ext (ContinuousMultilinearMap.ext fun p => ?_) h2
  have hp : p = Fin.elim0 := Subsingleton.elim _ _
  exact (congrArg (fun q => t.1 q) hp).trans (h1.trans (congrArg (fun q => s.1 q) hp.symm))

private theorem same_field {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (U : Set E4) (hu : IsOpen U) (a b : Lp (EuclideanSpace ℝ (Fin 12)) 2 (volume.restrict U))
    (f g₁ : E4 → EuclideanSpace ℝ (Fin 12)) (S : E4 → EuclideanSpace ℝ (Fin 12) →L[ℝ] W)
    (s t : E4 → W) (ha : (a : E4 → _) =ᵐ[volume.restrict U] f)
    (hb : (b : E4 → _) =ᵐ[volume.restrict U] g₁)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g₁ U)
    (hs : ∀ z ∈ U, S z (f z) = s z) (ht : ∀ z ∈ U, S z (g₁ z) = t z)
    (h : a = b) : ∀ z ∈ U, s z = t z := by
  have hab : (a : E4 → _) =ᵐ[volume.restrict U] (b : E4 → _) :=
    Filter.Eventually.of_forall fun z =>
      congrArg (fun u : Lp (EuclideanSpace ℝ (Fin 12)) 2 (volume.restrict U) => u z) h
  have he : EqOn f g₁ U := Measure.eqOn_of_ae_eq (ha.symm.trans (hab.trans hb))
    hf.continuousOn hg.continuousOn (Set.Subset.trans hu.interior_eq.ge subset_closure)
  intro z hz
  exact (hs z hz).symm.trans ((congrArg (S z) (he hz)).trans (ht z hz))

theorem source_same (s t : One) (h : (InS) s = (InS) t) : s = t := by
  apply NativeCompactCore.ext_on
  intro i
  have slice := flat_source_slice x d n S hS hAb pos anchor hn w hR hphi mu i
  let R := slice.choose
  have hr := slice.choose_spec.2.1
  have hh := P038Geometry.originalPhysicalSource_inverse_source x d n S hS hAb pos anchor hn w.Q hR i
  have hd := flat_src_smooth x d n S hS hAb pos anchor hn w hR hphi mu i
  k036_bind (same_field ((A).domain i) ((A).domain_open i) (R ((InS) s)) (R ((InS) t))
    ((rs) i s) ((rs) i t) ((SI) i) (s.val i) (t.val i)) from_slots
      [hr s,hr t,hd s,hd t,(fun z hz => hh z hz (s.val i z)),(fun z hz => hh z hz (t.val i z)),congrArg R h]

private theorem target_inverse (i : (A).Chart) (s : Tgt) (z : E4) (hz : z ∈ (A).domain i) :
    (inv) i z ((rt) i s z) = (s.1.val i z Fin.elim0,s.2.val.val i z) := by
  let y : ↑((A).domain i) := ⟨z,hz⟩
  let a : NativeChartLocalization.genuineTargetFibre (H) (g) (Bₐ) i y :=
    ⟨s.1.val i z Fin.elim0, ⟨s.2.val.val i z, by k036_done s.2.property i z hz⟩⟩
  k036_done P038Geometry.originalPhysicalTarget_inverse_target x d n S hS hAb pos anchor hn w.Q hR i y a

theorem target_same (s t : Tgt) (h : (InT) s = (InT) t) : s = t := by
  have he (i : (A).Chart) : ∀ z ∈ (A).domain i,
      (s.1.val i z Fin.elim0,s.2.val.val i z) = (t.1.val i z Fin.elim0,t.2.val.val i z) := by
    have slice := flat_target_slice x d n S hS hAb pos anchor hn w hR hphi mu i
    let R := slice.choose
    have hr := slice.choose_spec.2.1
    have hd := flat_tgt_smooth x d n S hS hAb pos anchor hn w hR hphi mu i
    have hh := target_inverse x d n S hS hAb pos anchor hn w hR hphi mu i
    k036_bind (same_field ((A).domain i) ((A).domain_open i) (R ((InT) s)) (R ((InT) t))
      ((rt) i s) ((rt) i t) ((inv) i)
      (fun z => (s.1.val i z Fin.elim0,s.2.val.val i z))
      (fun z => (t.1.val i z Fin.elim0,t.2.val.val i z))) from_slots
        [hr s,hr t,hd s,hd t,hh s,hh t,congrArg R h]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · apply NativeCompactCore.ext_on
    intro i z hz
    k036_done congrArg Prod.fst (scalar_pair_equal (s.1.val i z,s.2.val.val i z)
      (t.1.val i z,t.2.val.val i z) (he i z hz))
  · apply NativeCompactCore.ext_on
    intro i z hz
    k036_done congrArg Prod.snd (he i z hz)

#print axioms source_same
#print axioms target_same
end Knot036.Coh
end
