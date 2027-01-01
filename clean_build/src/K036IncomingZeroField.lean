import K036IncomingFieldCores
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0

/-! Original helper P043RotationIncomingMixedCap; exact post-import bytes follow. -/
section SourceAssemblyPart8

/-! The incoming cap mixed identity on the literal physical N01 source
core. The actual band identity is extended through the native axis by
the preserved dense regular set; both zero regions use proved cutoffs. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open Geometry.GG41Original Geometry.GG41Product
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat P037ActualNative
open P037IncomingGeometry P037IncomingAuxiliary
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043RotationPhysicalCutoff P043OriginalIncomingCylinderTensor P043RotationNativeCoordinates
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "ICS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "R" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor w.B
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor w.B
local notation "gN" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "O" => P043OriginalIncomingCylinderLocal.known x d n
local notation "V0" => InitialFibre x d S hS hAb anchor


variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1) (delta mu : ℝ) (a0 : incomingCapBall)
attribute [local instance] readBandField1 readBandField2 readBandField3
local notation "Cf" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1

private theorem agree_on_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (left right : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E4) V)
    (hl : left = 0) (hr : ∀ v, right v = 0) : left = right := by
  apply ContinuousMultilinearMap.ext
  intro v
  exact (DFunLike.congr_fun hl v).trans ((ContinuousMultilinearMap.zero_apply v).trans (hr v).symm)

private theorem weighted_zero_read {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : V) (weight : ℝ)
    (t : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => EuclideanSpace ℝ (Fin 3) × ℝ) V)
    (slots : Fin 1 → EuclideanSpace ℝ (Fin 3) × ℝ)
    (ht : t = 0) (hr : r = weight • t slots) : r = 0 := by
  have hz : t slots = (0 : V) :=
    (DFunLike.congr_fun ht slots).trans (ContinuousMultilinearMap.zero_apply slots)
  exact hr.trans ((congrArg (fun a : V => weight • a) hz).trans (smul_zero weight))

private theorem incoming_forward_apply_zero_of_g (s : OriginalCore S 1 R1) (z : E4)
    (hp : letI := ICS;(F).symm ((R).symm z)∈O)
    (hg : letI := ICS;gIncoming x d n S hn anchor w.B ((F).symm ((R).symm z))=0)
    (v : Fin 1→E4) :
    (rightCapSection x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s).val () z v=(0 : V0) := by
  letI := ICS
  let q : IncomingCylinder := (F).symm ((R).symm z)
  let dirs : Fin 1→EuclideanSpace ℝ (Fin 3)×ℝ := fun a =>
    mfderiv (𝓡 4) SphereTimeModel (F).symm ((R).symm z)
      (mfderiv (𝓡 4) (𝓡 4) (R).symm z (v a))
  p053_kernel_application (weighted_zero_read (V := V0))
    [(rightCapSection x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s).val () z v,
     fN ((R).symm z), tensor x d n S hS hAb anchor hR tau R1 s hn w.B q, dirs,
     tensor_zero_of_g x d n S hS hAb anchor hR tau hn w R1 s q hg,
     forward_toCap_field_known x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s z hp v]

theorem incoming_cap_eq_of_g_zero (s : OriginalCore S 1 R1) (z : E4)
    (ht : letI := ICS;(R).symm z∈(F).target)
    (hp : letI := ICS;(F).symm ((R).symm z)∈O) (hg : letI := ICS;gN ((R).symm z)=0) :
    (leftCapSection x d n S hS hAb pos anchor hR hn w D26 R1 a0 s).val () z=(rightCapSection x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s).val () z := by
  letI := ICS
  have hg' : gIncoming x d n S hn anchor w.B ((F).symm ((R).symm z))=0 :=
    (P043CoreCapCylinderTransitionBand.Incoming.g_match_target
      x d n S hn anchor w.B ((R).symm z) ht).symm.trans hg
  p053_kernel_application (agree_on_zero (V := V0))
    [((leftCapSection x d n S hS hAb pos anchor hR hn w D26 R1 a0 s).val () z), ((rightCapSection x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s).val () z),
     compact_cap_zero_of_g x d n S hS hAb pos anchor hR hn w D26 a0 (Cf s) z hg,
     incoming_forward_apply_zero_of_g x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s z hp hg']

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
end
end SourceAssemblyPart8
end K036ReusedSlice0
