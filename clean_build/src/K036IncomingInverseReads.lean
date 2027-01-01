import P053KernelApplication
import P043N04OriginalTargetAssembly
import P043GlobalTargetReadbacksPrefix
import P043GlobalTargetReadbacksTail
import P043SourceLocalInversePrefixAssembly02
import K036SourceCapFamily
import K036LocalNoncapSquare
import P043SourceLocalInversePhysical029_032
import K036OutgoingInverseZero
import K036OutgoingInverseField
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalIncomingInverseBound. -/
section P043GlobalCompactCapEnergyAssemblyPart11


/-! The actual unchanged compact source to incoming physical cap map is
bounded in the original physical norm. Its genuine compact support in the
unit radial ball removes all outward-tail energy. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8192
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseBound
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001 SourceActualIncomingPhysicalMeasure001
open SourceActualTwoCapMeasurePartition
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P037IncomingAuxiliary P037IncomingGeometry P037OriginalFlat P039FlatSignedSource
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets P043GlobalOrderedChannelEnergy
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
local instance incomingInverseRead1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance incomingInverseRead2 : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance incomingInverseRead3 : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance incomingInverseRead4 : T2Space (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_t2Space x d S.completion
local instance incomingInverseRead5 : CompactSpace (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_compactSpace x d S.completion
local instance incomingInverseRead6 : MeasurableSpace incomingCapBall := borel _
local instance incomingInverseRead7 : BorelSpace incomingCapBall := ⟨rfl⟩
local instance incomingInverseRead8 : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance incomingInverseRead9 : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
local notation "J" => Normalized809Index x d n S
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "Q" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26
  (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) false) (mu false)
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B

local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "Krad" => P043RotationIncomingInverseSupport.supportSet x d n S hn anchor w.B
local notation "Aq" => P043IncomingPhysicalAtlas.atlas x d n
local notation "Kphys" => (Aq).projection () '' Krad
local notation "out" s:arg a:arg => P043RotationCompactToIncoming.core x d n S hS hAb anchor hn w pos hR D26 s a
local notation "F" s => P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR s

theorem support_cap (a : incomingCapBall) : Kphys⊆range (capPoint x d) := by
  rintro p ⟨z,hz,rfl⟩
  have hd := P043RotationIncomingInverseSupport.supportSet_domain x d n S hn anchor w.B a hz
  have hm : z ∈ (incomingCapBall : Set E4) :=
    Eq.mp (congrArg (fun U : Set E4 => z ∈ U) (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809.incoming949_chart_exact a).1) hd
  let q : incomingCapBall := ⟨z,hm⟩
  refine ⟨incomingNativeBallMap n q,?_⟩
  let H := P043IncomingPhysicalAtlas.projection_original x d n (capPoint x d q)
  rw [radialHomeomorph_cap,physicalProjection_cap] at H
  exact H.symm

theorem energy_zero (m : ℕ) (s : (CC).SourceCore) (a : incomingCapBall)
    (p : (Q).Base) (hp : p∉range (capPoint x d)) :
    energy Q 1 m (out s a) p=0 := by
  have hK : IsCompact Kphys :=
    (P043RotationIncomingInverseSupport.supportSet_compact x d n S hn anchor w.B).image
      (P043IncomingPhysicalAtlas.cover x d n).projection_continuous
  apply P043GlobalOrderedChannelEnergy.energy_zero Q 1 m (out s a) Kphys hK
  · intro i z hz hnot
    have hnotrad : z∉Krad := by
      intro h
      apply hnot
      cases i
      exact ⟨z,h,rfl⟩
    exact P043RotationCompactToIncoming.core_zero x d n S hS hAb anchor hn w pos hR D26 s a i z hnotrad
  · exact fun h=>hp (support_cap x d n S hn anchor w a h)

theorem field_read (s : (CC).SourceCore) (a b : incomingCapBall) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).domain)
    (v : Fin 1→E4) :
    (out s a).val () z v=
      g ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection z) •
        (initialFrame S hS hAb anchor) ((F s).value (.inr (.inl b)) z v) := by
  have hCore := P043RotationCompactToIncoming.core_read x d n S hS hAb anchor hn w pos hR D26 a s () z
  have hRead := DFunLike.congr_fun hCore v
  exact hRead.trans
    (P043RotationCompactToIncoming.value_change_center x d n S hS hAb anchor hn w pos hR s a b z hz v)

#print axioms support_cap
#print axioms energy_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseBound

end
end P043GlobalCompactCapEnergyAssemblyPart11
