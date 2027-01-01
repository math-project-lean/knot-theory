import K036OutgoingTwoAddition
import K036IncomingAltAdd
set_option linter.unusedSectionVars false

/-! Whole target assembly: complete original post-import bodies in closed scopes.
Compilation layout only; original public namespaces and statements are preserved. -/

/-! Preserved module: P043N04CompactTargetAssembly. -/
section P043WholeTargetAssemblyPart1
set_option maxErrors 1

/-! N04 compact target columns assembly. Each complete original helper body
is retained in its own closed section; public namespaces are unchanged. -/

/-! Cap-field linearity is independently checked in P043TargetCapFieldLinearity. -/

/-! Preserved helper module: P043RotationCompactCapsTargetLinear. -/
section P043N04CompactTargetAssemblyPart3

/-! Linearity of the actual same-Q two-cap scalar plus genuine SD2 target column. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsTarget
open Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P037OriginalSourceSections P037PairedNative P037Hodge P037BandFields P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor) (di mi dout mout : ℝ)
local instance k036CompactTargetTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B

abbrev Input :=
  (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 di mi).TargetCore ×
  (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 dout mout).TargetCore
theorem cap_sum_add
    {In Out I J Point fieldValue : Type*} [Add In] [Add Out] [Add fieldValue]
    (f : Out → I → Point → fieldValue) (incomingRead : In → J → Point → fieldValue)
    (a b : In × Out) (i : I ⊕ J) (z : Point)
    (hf : ∀ q, f (a.2 + b.2) q z = f a.2 q z + f b.2 q z)
    (hg : ∀ q, incomingRead (a.1 + b.1) q z = incomingRead a.1 q z + incomingRead b.1 q z) :
    Sum.elim (f ((a + b).2)) (incomingRead ((a + b).1)) i z =
      Sum.elim (f a.2) (incomingRead a.1) i z + Sum.elim (f b.2) (incomingRead b.1) i z := by
  cases i with
  | inl q => exact hf q
  | inr q => exact hg q

theorem cap_sum_smul
    {In Out I J Point fieldValue : Type*} [SMul ℝ fieldValue]
    (f : Out → I → Point → fieldValue) (incomingRead : In → J → Point → fieldValue)
    (a scaled : In × Out) (c : ℝ) (i : I ⊕ J) (z : Point)
    (hf : ∀ q, f scaled.2 q z = c • f a.2 q z)
    (hg : ∀ q, incomingRead scaled.1 q z = c • incomingRead a.1 q z) :
    Sum.elim (f scaled.2) (incomingRead scaled.1) i z = c • Sum.elim (f a.2) (incomingRead a.1) i z := by
  cases i with
  | inl q => exact hf q
  | inr q => exact hg q

theorem cutoff_add_from_read
    {FieldValue : Type*} [AddMonoid FieldValue] [DistribSMul ℝ FieldValue]
    (weight : ℝ) {whole left right : FieldValue} (h : whole = left + right) :
    weight • whole = weight • left + weight • right :=
  (congrArg (fun v : FieldValue => weight • v) h).trans (smul_add weight left right)

theorem cutoff_smul_from_read
    {FieldValue : Type*} [SMul ℝ FieldValue] [SMulCommClass ℝ ℝ FieldValue]
    (weight c : ℝ) {whole val : FieldValue} (h : whole = c • val) :
    weight • whole = c • (weight • val) :=
  (congrArg (fun v : FieldValue => weight • v) h).trans (smul_comm weight c val)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsTarget

end
end P043N04CompactTargetAssemblyPart3

end P043WholeTargetAssemblyPart1
