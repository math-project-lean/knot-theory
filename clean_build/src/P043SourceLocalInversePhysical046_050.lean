import P043CapOutgoingFieldRead
import P043SourceLocalInversePhysicalEndsAssembly
set_option linter.unusedSectionVars false

/-! Exact preserved original physical-end section; every remaining section is mandatory in the final aggregator. -/

section P043SourceLocalInverseAssemblyPart4
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

section SourceAssemblyPart7

/-! The literal incoming overlap reading for the two mixed source
columns. Both weights are read at the same actual physical point. The
coefficient is the preserved original connection frame, and the tangent
map is the derivative of the actual cap/cylinder coordinate. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixedSeam
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG02 Geometry.GG02.Incoming809 Incoming809 Geometry.GG02.NormalizedFamily809
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative P037OriginalSourceSections
open P026FullOriginalRead P043OriginalIncomingCylinderTensor P043RotationPhysicalCutoff
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : Paired x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "L" => P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B

p043_incoming_canonical_observe "physical_ends_046"
theorem cylinder_overlap (p : UnitS3×ℝ)
    (hf : fIncoming x d n S hn anchor w.B p≠0)
    (hg : gIncoming x d n S hn anchor w.B p≠0) : p∈(L).source := by
  rw [P043OriginalIncomingBandParameter.coordinate_source]
  constructor
  · exact lt_of_not_ge (fun h=>hg (incoming_lower x d n S hn anchor w.B p h).2)
  · exact lt_of_not_ge (fun h=>hf (incoming_upper x d n S hn anchor w.B p h).1)

p043_incoming_canonical_observe "physical_ends_047"
theorem cylinder_product_zero_outside (p : UnitS3×ℝ) (hp : p∉(L).source) :
    fIncoming x d n S hn anchor w.B p * gIncoming x d n S hn anchor w.B p=0 := by
  by_cases hf : fIncoming x d n S hn anchor w.B p=0
  · exact mul_eq_zero_of_left hf _
  by_cases hg : gIncoming x d n S hn anchor w.B p=0
  · exact mul_eq_zero_of_right _ hg
  exact False.elim (hp (cylinder_overlap x d n S hn anchor w p hf hg))

variable (b : incomingCapBall) (z0 : E4) (hp0 : (P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B).symm z0∈active)
local notation "G" => P043OriginalIncomingCylinderRegular.chart L z0 hp0
local notation "P" => P043OriginalIncomingCylinderRegular.physicalPoint x d n S L z0 hp0
local notation "π" => (normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection

p043_incoming_canonical_observe "physical_ends_048_049_abstract_lift_scalar"
private theorem p043OriginalLiftScalarRead
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) (n0 : ℕ)
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega)
    (readOriginal : Completion.Ambient d0.disk → ℝ)
    (readCompact : ActualTwoCapAttachment x0 d0 S0.completion → ℝ)
    (agreement : ∀ q : capAttachmentOriginalPiece x0 d0 S0.completion,
      readOriginal q.val = readCompact
        (KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalNative.copy x0 d0 n0 S0 q))
    (y : ActualTwoCapAttachment x0 d0 S0.completion)
    (p0 : Complement S0.completion)
    (h : OriginalLift x0 d0 n0 S0 y p0) :
    readCompact y = readOriginal p0.val := by
  change ∃ q : capAttachmentOriginalPiece x0 d0 S0.completion,
    q.val = p0.val ∧ rightInclusion (actualTwoCapOverlap x0 d0 S0.completion) q = y at h
  rcases h with ⟨q,hq,hproj⟩
  have hRead := agreement q
  change readOriginal q.val = readCompact
    (rightInclusion (actualTwoCapOverlap x0 d0 S0.completion) q) at hRead
  exact (congrArg readCompact hproj).symm.trans
    (hRead.symm.trans (congrArg readOriginal hq))

p043_incoming_canonical_observe "physical_ends_048"
theorem cutoff_f (z : E4) (hz : z∈(G).source) :
    fC x d n S hn anchor w.B ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection z)=fIncoming x d n S hn anchor w.B ((L).symm z) := by
  have hf := p043OriginalLiftScalarRead x d n S
    (fA x d n S hn anchor w.B) (fC x d n S hn anchor w.B)
    (original_f_read x d n S hn anchor w.B)
    ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection z)
    (P z) (P043OriginalIncomingCanonicalRead.physical_lift
      x d n S hn anchor w b z0 hp0 z hz)
  have hZ := incoming_f_read x d n S hn anchor w.B
    ((G z).val.1,⟨(G z).val.2,(G z).property.2⟩)
  change fIncoming x d n S hn anchor w.B (G z).val=
    fA x d n S hn anchor w.B (P z).val at hZ
  have hChart := P043OriginalIncomingCylinderRegular.chart_read L z0 hp0 z hz
  exact hf.trans (hZ.symm.trans
    (congrArg (fIncoming x d n S hn anchor w.B) hChart))

p043_incoming_canonical_observe "physical_ends_049"
theorem cutoff_g (z : E4) (hz : z∈(G).source) :
    gC x d n S hn anchor w.B ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection z)=gIncoming x d n S hn anchor w.B ((L).symm z) := by
  have hg := p043OriginalLiftScalarRead x d n S
    (gA x d n S hn anchor w.B) (gC x d n S hn anchor w.B)
    (original_g_read x d n S hn anchor w.B)
    ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection z)
    (P z) (P043OriginalIncomingCanonicalRead.physical_lift
      x d n S hn anchor w b z0 hp0 z hz)
  have hZ := incoming_g_read x d n S hn anchor w.B
    ((G z).val.1,⟨(G z).val.2,(G z).property.2⟩)
  change gIncoming x d n S hn anchor w.B (G z).val=
    gA x d n S hn anchor w.B (P z).val at hZ
  have hChart := P043OriginalIncomingCylinderRegular.chart_read L z0 hp0 z hz
  exact hg.trans (hZ.symm.trans
    (congrArg (gIncoming x d n S hn anchor w.B) hChart))

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (s : OriginalCore S 1 R1)
  (tau : capAttachmentTimeOpen x d)
local notation "V0" => KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat.InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "src" => P043RotationOriginalSource.sourceSection x d n S hn anchor w hS hAb pos hR R1 s

p043_incoming_canonical_observe "physical_ends_050"
theorem weighted_canonical (z : E4) (hz : z∈(G).source) (v : E4) :
    gC x d n S hn anchor w.B ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection z) •
      initialFrame S hS hAb anchor
        (P043RotationCanonicalSection.multipliedOne w.Q.D7.charts src
          (fC x d n S hn anchor w.B) (.inr (.inl b)) z v)=
      fIncoming x d n S hn anchor w.B ((L).symm z) •
        tensor x d n S hS hAb anchor hR tau R1 s hn w.B ((L).symm z)
          (fun _=>mfderiv (𝓡 4) SphereTimeModel (L).symm z v) := by
  change gC x d n S hn anchor w.B ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection z) •
    initialFrame S hS hAb anchor
      (fC x d n S hn anchor w.B ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection z) • canonicalOne src (.inr (.inl b)) z v)=_
  have hFrame := LinearIsometryEquiv.map_smul (e := initialFrame S hS hAb anchor)
    (fC x d n S hn anchor w.B ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl b))).projection z)) (canonicalOne src (.inr (.inl b)) z v)
  have hf := cutoff_f x d n S hn anchor w b z0 hp0 z hz
  have hg := cutoff_g x d n S hn anchor w b z0 hp0 z hz
  have hCanonical := P043OriginalIncomingCanonicalRead.canonical_native
    x d n S hn anchor w b z0 hp0 hS hAb pos hR R1 s tau z hz v
  have hInner := hFrame.trans
    (congrArg₂ (fun (a : ℝ) (v0 : V0) => a • v0) hf hCanonical)
  have hWeighted := congrArg₂ (fun (a : ℝ) (v0 : V0) => a • v0) hg hInner
  have hTensor := tensor_active x d n S hS hAb anchor hR tau R1 s hn w.B (G z)
  have hEval :
      tensor x d n S hS hAb anchor hR tau R1 s hn w.B (G z).val
        (fun _ : Fin 1 => mfderiv (𝓡 4) SphereTimeModel (L).symm z v) =
      gIncoming x d n S hn anchor w.B (G z).val •
        regularTensor x d n S hS hAb anchor hR tau R1 s (G z)
          (fun _ : Fin 1 => mfderiv (𝓡 4) SphereTimeModel (L).symm z v) :=
    congrArg (fun T => T (fun _ : Fin 1 => mfderiv (𝓡 4) SphereTimeModel (L).symm z v)) hTensor
  have hChart := P043OriginalIncomingCylinderRegular.chart_read L z0 hp0 z hz
  have hTensorPoint := congrArg
    (fun p0 : UnitS3 × ℝ => tensor x d n S hS hAb anchor hR tau R1 s hn w.B p0
      (fun _ => mfderiv (𝓡 4) SphereTimeModel (L).symm z v)) hChart
  have hScalarPoint := congrArg (gIncoming x d n S hn anchor w.B) hChart
  have hScalarValue := congrArg
    (fun a : ℝ => a • regularTensor x d n S hS hAb anchor hR tau R1 s (G z)
      (fun _ => mfderiv (𝓡 4) SphereTimeModel (L).symm z v)) hScalarPoint
  have hActive := hTensorPoint.symm.trans (hEval.trans hScalarValue)
  have hComm := smul_comm (gIncoming x d n S hn anchor w.B ((L).symm z))
    (fIncoming x d n S hn anchor w.B ((L).symm z))
    (regularTensor x d n S hS hAb anchor hR tau R1 s (G z)
      (fun _ => mfderiv (𝓡 4) SphereTimeModel (L).symm z v))
  exact hWeighted.trans (hComm.trans (congrArg
    (fun v0 : V0 => fIncoming x d n S hn anchor w.B ((L).symm z) • v0) hActive.symm))

#print axioms cutoff_f
#print axioms cutoff_g
#print axioms weighted_canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixedSeam

end
end SourceAssemblyPart7

end P043SourceLocalInverseAssemblyPart4
