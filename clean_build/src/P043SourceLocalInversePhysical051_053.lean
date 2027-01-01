import P043CapOutgoingFieldRead
import P043SourceLocalInversePhysicalEndsAssembly
set_option linter.unusedSectionVars false

/-! Exact preserved original physical-end section; every remaining section is mandatory in the final aggregator. -/

section P043SourceLocalInverseAssemblyPart4
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

section SourceAssemblyPart8

/-! The two outgoing mixed columns use the same original canonical
tensor, actual physical point, and GG24 parallel frame on the true band. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixedSeam
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative P037OriginalSourceSections
open P026FullOriginalRead P043OriginalOutgoingCylinderTensor P043RotationPhysicalCutoff
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0<n) (anchor : Circle) (w : Paired x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
variable (c : actual962FullPiece x d n)
local notation "L" => P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B c
variable (z0 : E4) (hp0 : (P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B c).symm z0∈active x d n)
local notation "G" => P043OriginalOutgoingCylinderRegular.chart x d n L z0 hp0
local notation "P" => P043OriginalOutgoingCylinderRegular.physicalPoint x d n S L z0 hp0
local notation "π" => (normalized809Family x d n S hn w.Q.D7.charts.beta (.inl c)).projection

p043_incoming_canonical_observe "physical_ends_051_052_abstract_lift_scalar"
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

p043_incoming_canonical_observe "physical_ends_051"
theorem cutoff_f (z : E4) (hz : z∈(G).source) :
    fC x d n S hn anchor w.B ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inl c)).projection z)=fOutgoing x d n S hn anchor w.B ((L).symm z) := by
  have hf := p043OriginalLiftScalarRead x d n S
    (fA x d n S hn anchor w.B) (fC x d n S hn anchor w.B)
    (original_f_read x d n S hn anchor w.B)
    ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inl c)).projection z)
    (P z) (P043OriginalOutgoingCanonicalRead.physical_lift
      x d n S hS hn anchor w c z0 hp0 z hz)
  have hPoint := congrArg
    (fun p0 : Complement S.completion => fA x d n S hn anchor w.B p0.val)
    (P043OriginalOutgoingCylinderTensor.point_eq_source x d n S (G z))
  have hZ := outgoing_f_read x d n S hn anchor w.B
    ((G z).val.1,⟨(G z).val.2,(G z).property.2⟩)
  have hChart := P043OriginalOutgoingCylinderRegular.chart_read x d n L z0 hp0 z hz
  exact hf.trans (hPoint.trans (hZ.symm.trans
    (congrArg (fOutgoing x d n S hn anchor w.B) hChart)))

p043_incoming_canonical_observe "physical_ends_052"
theorem cutoff_g (z : E4) (hz : z∈(G).source) :
    gC x d n S hn anchor w.B ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inl c)).projection z)=gOutgoing x d n S hn anchor w.B ((L).symm z) := by
  have hg := p043OriginalLiftScalarRead x d n S
    (gA x d n S hn anchor w.B) (gC x d n S hn anchor w.B)
    (original_g_read x d n S hn anchor w.B)
    ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inl c)).projection z)
    (P z) (P043OriginalOutgoingCanonicalRead.physical_lift
      x d n S hS hn anchor w c z0 hp0 z hz)
  have hPoint := congrArg
    (fun p0 : Complement S.completion => gA x d n S hn anchor w.B p0.val)
    (P043OriginalOutgoingCylinderTensor.point_eq_source x d n S (G z))
  have hZ := outgoing_g_read x d n S hn anchor w.B
    ((G z).val.1,⟨(G z).val.2,(G z).property.2⟩)
  have hChart := P043OriginalOutgoingCylinderRegular.chart_read x d n L z0 hp0 z hz
  exact hg.trans (hPoint.trans (hZ.symm.trans
    (congrArg (gOutgoing x d n S hn anchor w.B) hChart)))

variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (s : OriginalCore S 1 R1)
local notation "V0" => KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat.InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "src" => P043RotationOriginalSource.sourceSection x d n S hn anchor w hS hAb pos hR R1 s

p043_incoming_canonical_observe "physical_ends_053"
theorem weighted_canonical (z : E4) (hz : z∈(G).source) (v : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    gC x d n S hn anchor w.B ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inl c)).projection z) •
      initialFrame S hS hAb anchor
        (P043RotationCanonicalSection.multipliedOne w.Q.D7.charts src
          (fC x d n S hn anchor w.B) (.inl c) z v)=
      fOutgoing x d n S hn anchor w.B ((L).symm z) •
        tensor x d n S hS hAb anchor R1 s hn w.B ((L).symm z)
          (fun _=>mfderiv (𝓡 4) J (L).symm z v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  change gC x d n S hn anchor w.B ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inl c)).projection z) •
    initialFrame S hS hAb anchor
      (fC x d n S hn anchor w.B ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inl c)).projection z) • canonicalOne src (.inl c) z v)=_
  have hFrame := LinearIsometryEquiv.map_smul (e := initialFrame S hS hAb anchor)
    (fC x d n S hn anchor w.B ((KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn w.Q.D7.charts.beta (.inl c)).projection z))
    (canonicalOne src (.inl c) z v)
  have hf := cutoff_f x d n S hS hn anchor w c z0 hp0 z hz
  have hg := cutoff_g x d n S hS hn anchor w c z0 hp0 z hz
  have hCanonicalRaw := P043OriginalOutgoingCanonicalRead.canonical_native
    x d n S hS hn anchor w c z0 hp0 hAb hR pos R1 s z hz v
  have hDerivative := P043OriginalOutgoingCylinderRegular.chart_derivative x d n L z0 hp0 z hz
  have hRegularDerivative := congrArg
    (fun A : E4 →L[ℝ] (BoundaryCoord × ℝ) =>
      regularTensor x d n S hS hAb anchor R1 s (G z) (fun _ : Fin 1 => A v)) hDerivative
  have hCanonical := hCanonicalRaw.trans hRegularDerivative
  have hInner := hFrame.trans
    (congrArg₂ (fun (a : ℝ) (v0 : V0) => a • v0) hf hCanonical)
  have hWeighted := congrArg₂ (fun (a : ℝ) (v0 : V0) => a • v0) hg hInner
  have hTensor := tensor_active x d n S hS hAb anchor R1 s hn w.B (G z)
  have hEval :
      tensor x d n S hS hAb anchor R1 s hn w.B (G z).val
        (fun _ : Fin 1 => mfderiv (𝓡 4) J (L).symm z v) =
      gOutgoing x d n S hn anchor w.B (G z).val •
        regularTensor x d n S hS hAb anchor R1 s (G z)
          (fun _ : Fin 1 => mfderiv (𝓡 4) J (L).symm z v) :=
    congrArg (fun T => T (fun _ : Fin 1 => mfderiv (𝓡 4) J (L).symm z v)) hTensor
  have hChart := P043OriginalOutgoingCylinderRegular.chart_read x d n L z0 hp0 z hz
  have hTensorPoint := congrArg
    (fun p0 : (OutgoingBoundary x d n) × ℝ => tensor x d n S hS hAb anchor R1 s hn w.B p0
      (fun _ : Fin 1 => mfderiv (𝓡 4) J (L).symm z v)) hChart
  have hScalarPoint := congrArg (gOutgoing x d n S hn anchor w.B) hChart
  have hScalarValue := congrArg
    (fun a : ℝ => a • regularTensor x d n S hS hAb anchor R1 s (G z)
      (fun _ : Fin 1 => mfderiv (𝓡 4) J (L).symm z v)) hScalarPoint
  have hActive := hTensorPoint.symm.trans (hEval.trans hScalarValue)
  have hComm := smul_comm (gOutgoing x d n S hn anchor w.B ((L).symm z))
    (fOutgoing x d n S hn anchor w.B ((L).symm z))
    (regularTensor x d n S hS hAb anchor R1 s (G z)
      (fun _ : Fin 1 => mfderiv (𝓡 4) J (L).symm z v))
  exact hWeighted.trans (hComm.trans (congrArg
    (fun v0 : V0 => fOutgoing x d n S hn anchor w.B ((L).symm z) • v0) hActive.symm))

#print axioms cutoff_f
#print axioms cutoff_g
#print axioms weighted_canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixedSeam

end
end SourceAssemblyPart8

end P043SourceLocalInverseAssemblyPart4
