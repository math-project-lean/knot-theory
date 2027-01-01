import K036ExplicitApplication
import K036SelectedIncomingFields
import K036SelectedOutgoingFields

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 370000
set_option maxRecDepth 12288

open Set Function Filter Topology MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Neck
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
  SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.P043OriginalWeight
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809
  Geometry.GG02.Incoming809 Geometry.GG26CanonicalFibre Geometry.GG41Original GG28Construction
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P036OriginalTargetDensity P043NativeChannelCores P037SameWitness
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingOriginalCap P037Postings
open P037OriginalFlat P043RotationNativeCoordinates P043RotationNativeLocalField NativeFiniteJets
open P043RotationPhysicalCutoff P053N12OriginalChannelDifferential Knot036.Atlas
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809 (incoming949Chart)

universe u
section
open P026FullBundle P026FullFamilyGroupoid P037OriginalSourceSections
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local instance liftTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "J₁" => Normalized809Index x d n S
local notation "capIdx" => P043RotationCapSources.index x d n S

private theorem pull_fields_zero (D7 : GG07Data x d n S hn)
    (D : Family x d n S hn D7.charts.beta)
    (F : P043RotationFullOrderedSection.Data D 1)
    (O : J₁ → E4 → (Fin 2 → E4) → AdjointModel × AdjointModel)
    (hCov : ∀ {i j : J₁} (B : Arrow x d n S hn D7.charts.beta i j)
      (z : E4), z ∈ B.base.source → ∀ v : Fin 2 → E4,
      O j (B.base z) (fun k => fderiv ℝ B.base z (v k)) =
        Prod.map (D.E B z) (D.E B z) (O i z v))
    (U W : Set (ActualTwoCapAttachment x d S.completion)) (P R : Prop)
    (hcap : ∀ (j : P043RotationCapSources.Index x d n) (y : E4),
      y ∈ (normalized809Family x d n S hn D7.charts.beta (capIdx j)).domain →
      ((normalized809Family x d n S hn D7.charts.beta (capIdx j)).projection y ∈ U → P) →
      ((normalized809Family x d n S hn D7.charts.beta (capIdx j)).projection y ∈ W → R) →
      F.value (capIdx j) y = 0 ∧ ∀ v, O (capIdx j) y v = 0)
    (i : J₁) (z : E4)
    (hLift : ∃ (j : P043RotationCapSources.Index x d n)
      (B : Arrow x d n S hn D7.charts.beta i (capIdx j)), z ∈ B.base.source)
    (hI : (normalized809Family x d n S hn D7.charts.beta i).projection z ∈ U → P)
    (hO : (normalized809Family x d n S hn D7.charts.beta i).projection z ∈ W → R) :
    F.value i z = 0 ∧ ∀ v, O i z v = 0 := by
  let j := hLift.choose
  let B := hLift.choose_spec.choose
  have hB : z ∈ B.base.source := hLift.choose_spec.choose_spec
  have hp := B.projection z hB
  have hLocal := hcap j (B.base z) (B.target (B.base.map_source hB))
    (fun h => hI (Eq.mp (congrArg (fun p => p ∈ U) hp) h))
    (fun h => hO (Eq.mp (congrArg (fun p => p ∈ W) hp) h))
  constructor
  · apply ContinuousMultilinearMap.ext
    intro v
    have hv := F.covariant B z hB v
    have hAt := congrArg (fun t : NativeOrdered 4 1 AdjointModel =>
      t (fun k => fderiv ℝ B.base z (v k))) hLocal.1
    apply (D.E B z).injective
    exact hv.symm.trans (hAt.trans ((ContinuousMultilinearMap.zero_apply _).trans
      (map_zero (D.E B z)).symm))
  · intro v
    have hv := (hCov B z hB v).symm.trans (hLocal.2 (fun k => fderiv ℝ B.base z (v k)))
    apply Prod.ext
    · apply (D.E B z).injective
      exact (congrArg (fun q : AdjointModel × AdjointModel => q.1) hv).trans
        (map_zero (D.E B z)).symm
    · apply (D.E B z).injective
      exact (congrArg (fun q : AdjointModel × AdjointModel => q.2) hv).trans
        (map_zero (D.E B z)).symm

private theorem selected_values_zero {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : W ≃ₗᵢ[ℝ] AdjointModel) (s : NativeOrdered 4 1 W)
    (a : W) (b : NativeAlternating 4 2 W)
    (L : E4 →L[ℝ] AdjointModel) (O : (Fin 2 → E4) → AdjointModel × AdjointModel)
    (hs : (continuousMultilinearCurryFin1 ℝ E4 AdjointModel).symm L = 0 ∧ ∀ v, O v = 0)
    (hRead : ∀ v : Fin 1 → E4, e (s v) = L (v 0))
    (hObserve : ∀ v : Fin 2 → E4, O v = (e a, e (b v))) :
    s = 0 ∧ (a,b) = (0,0) := by
  constructor
  · apply ContinuousMultilinearMap.ext
    intro v
    have hf := (congrArg (fun f : NativeOrdered 4 1 AdjointModel => f v) hs.1).trans
      (ContinuousMultilinearMap.zero_apply v)
    apply e.injective
    exact (hRead v).trans ((continuousMultilinearCurryFin1_symm_apply L v).symm.trans
      (hf.trans (map_zero e).symm))
  · have hPair (v : Fin 2 → E4) := (hObserve v).symm.trans (hs.2 v)
    apply Prod.ext
    · apply e.injective
      exact (congrArg (fun t : AdjointModel × AdjointModel => t.1) (hPair (fun _ => 0))).trans
        (map_zero e).symm
    · apply ContinuousAlternatingMap.ext
      intro v
      apply e.injective
      exact (congrArg (fun t : AdjointModel × AdjointModel => t.2) (hPair v)).trans
        (map_zero e).symm

end

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "CC" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi μ₀
local notation "G" => P043RotationCompactCaps.linear x d n S hS hAb anchor hn w pos hR D26
local notation "G₀" => P043RotationCompactCapsTarget.linear x d n S hS hAb anchor hn w pos hR
  D26 (rate false) (-rate false) (rate true) (-rate true)
local notation "Gcore" => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26
local notation "Gtarget" => P043RotationCompactCapsTarget.core x d n S hS hAb anchor hn w pos hR
  D26 (rate false) (-rate false) (rate true) (-rate true)
local notation "Inc" => P043GlobalCompactIncomingEnergy.inclusion x d n S
local notation "Out" => P043GlobalCompactOutgoingEnergy.inclusion x d n S
local notation "A" => w.Q.D7.native
local notation "idx" => w.Q.D7.charts.finite.index
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "enc" i => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i
local notation "g" => gC x d n S hn anchor w.B
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "frame" => initialFrame S hS hAb anchor
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "old" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "family" => P043GlobalCompactCapsSourceBound.family x d n S hn anchor w hS hAb pos hR D26 hphi μ₀
local notation "Obs" => Knot036.SelectedOutput.observation x d n S hS hAb anchor hn w pos hR


local notation "CapIn" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26
  (rate false) (-rate false)
local notation "CapOut" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26
  (rate true) (-rate true)

private theorem fields_zero_at_cap (si : (CapIn).SourceCore) (so : (CapOut).SourceCore)
    (ti : (CapIn).TargetCore) (tO : (CapOut).TargetCore)
    (j : P043RotationCapSources.Index x d n) (y : E4)
    (hy : y ∈ (ch (P043RotationCapSources.index x d n S j)).domain)
    (hI : (ch (P043RotationCapSources.index x d n S j)).projection y ∈ range Inc → si = 0 ∧ ti = 0)
    (hO : (ch (P043RotationCapSources.index x d n S j)).projection y ∈ range Out → so = 0 ∧ tO = 0) :
    (k036_call (family) [si, so]).value (P043RotationCapSources.index x d n S j) y = 0 ∧
      ∀ v, Obs (k036_call (Gtarget) [ti, tO]) (P043RotationCapSources.index x d n S j) y v = 0 := by
  letI := CS
  cases j with
  | inl q =>
    p053_kernel_application (selected_outgoing_fields x d n hn S hS hAb pos anchor w hR D26 hphi)
      [si,so,ti,tO,q,y,hy,hI,hO]
  | inr q =>
    p053_kernel_application (selected_incoming_fields x d n hn S hS hAb pos anchor w hR D26 hphi)
      [si,so,ti,tO,q,y,hy,hI,hO]

private theorem fields_zero (si : (CapIn).SourceCore) (so : (CapOut).SourceCore)
    (ti : (CapIn).TargetCore) (tO : (CapOut).TargetCore)
    (i : Normalized809Index x d n S) (z : E4) (hz : z ∈ (ch i).domain)
    (hI : (ch i).projection z ∈ tsupport g →
      (ch i).projection z ∈ range Inc → si = 0 ∧ ti = 0)
    (hO : (ch i).projection z ∈ tsupport g →
      (ch i).projection z ∈ range Out → so = 0 ∧ tO = 0) :
    (k036_call (family) [si, so]).value i z = 0 ∧ ∀ v, Obs (k036_call (Gtarget) [ti, tO]) i z v = 0 := by
  by_cases hg : g ((ch i).projection z) = 0
  · exact ⟨k036_call (P043GlobalCompactCapsSourceBound.family_zero
      x d n S hn anchor w hS hAb pos hR D26 hphi μ₀) [si, so, i, z, hg],
      k036_call (Knot036.SelectedOutput.caps_off x d n S hS hAb anchor hn w pos hR D26
        (rate false) (-rate false) (rate true) (-rate true)) [ti, tO, i, z, hz, hg]⟩
  have hsupp := subset_tsupport g hg
  have hLift := P043RotationCompactCaps.support_source x d n S anchor hn w i z hz hsupp
  let t := k036_call (Gtarget) [ti, tO]
  let hcap := k036_call (fields_zero_at_cap x d n hn S hS hAb pos anchor w hR D26 hphi)
    [si, so, ti, tO]
  p053_kernel_application (pull_fields_zero x d n hn S)
    [w.Q.D7, QF, k036_call (family) [si, so], Obs t,
     k036_call (Knot036.SelectedOutput.along_arrow x d n S hS hAb anchor hn w pos hR) [t],
     range Inc, range Out, (si = 0 ∧ ti = 0), (so = 0 ∧ tO = 0),
     hcap, i, z, hLift, hI hsupp, hO hsupp]


theorem cap_selected_zero (si : (Cap false).SourceCore) (so : (Cap true).SourceCore)
    (ti : (Cap false).TargetCore) (tO : (Cap true).TargetCore)
    (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (hI : (A).projection i z ∈ tsupport g → (A).projection i z ∈ range Inc → si = 0 ∧ ti = 0)
    (hO : (A).projection i z ∈ tsupport g → (A).projection i z ∈ range Out → so = 0 ∧ tO = 0) :
    (k036_call (runLinear G) [(si, so)]).val i z = 0 ∧
      Knot036.Cutoff.observe CC i z (show (CC).TargetCore from k036_call (runLinear G₀) [(ti, tO)]) = 0 := by
  let hs := k036_call (fields_zero x d n hn S hS hAb pos anchor w hR D26 hphi)
    [si, so, ti, tO, idx i, z, hz, hI, hO]
  let t := k036_call (Gtarget) [ti, tO]
  let s := k036_call (Gcore) [si, so]
  let L := k036_call (P043RotationCompactCaps.one x d n S hS hAb anchor hn w pos hR D26)
    [si, so, idx i, z]
  let hRead := k036_call (P043RotationCompactCaps.core_read x d n S hS hAb anchor hn w pos hR D26)
    [(si, so), i, z, hz]
  let hObserve := k036_call (Knot036.SelectedOutput.on_selected x d n S hS hAb anchor hn w pos hR)
    [t, i, z, hz]
  p053_kernel_application (selected_values_zero (enc i))
    [s.val i z, t.1.val i z Fin.elim0, t.2.val.val i z, L, Obs t (idx i) z, hs, hRead, hObserve]


#print axioms cap_selected_zero
end Knot036.Neck
end
