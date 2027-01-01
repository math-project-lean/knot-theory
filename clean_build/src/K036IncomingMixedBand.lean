import P053KernelApplication
import P043SourceLocalInversePrefixAssembly02
import K036ColumnFullData
import P043SourceLocalInversePhysical029_032
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section SourceAssemblyPart4

/-! The literal compact-to-incoming column applied to the original
compact column. These formulas retain the original selected core and
its actual incoming quotient carrier, including the zero extensions. -/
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
  (incoming949Chart)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open Geometry.GG41Original Geometry.GG41Product
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat
open P037IncomingGeometry P037IncomingAuxiliary
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043RotationPhysicalCutoff P043OriginalIncomingCylinderTensor
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "ICS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "R" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor w.B
local notation "gN" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1) (a0 : incomingCapBall)
local notation "Cf" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1
local notation "Bg" => P043RotationCompactToIncoming.linear x d n S hS hAb anchor hn w pos hR D26 a0
local notation "π" => (incoming949Chart x d n S hn a0).projection
local notation "dom" => (incoming949Chart x d n S hn a0).domain

theorem cap_f_read (z : E4) (hz : z∈dom) : letI := ICS;
    fN ((R).symm z)=fC x d n S hn anchor w.B (π z) := by
  letI := ICS
  have hp : (R).symm z=capPoint x d (incoming863InverseChart a0 z) :=
    (P043RotationIncomingCapParameter.parameter_eq_radial_inverse x d w.B.gamma w.B.gamma_pos
      w.B.gamma_lt_width.le a0 z hz).symm
  let hCap := P043RotationIncomingCapCutoff.f_cap x d n S hn anchor w.B
    (incoming863InverseChart a0 z)
  p053_kernel_application ((congrArg fN hp).trans hCap) []

theorem cap_g_read (z : E4) (hz : z∈dom) : letI := ICS;
    gN ((R).symm z)=gC x d n S hn anchor w.B (π z) := by
  letI := ICS
  have hp : (R).symm z=capPoint x d (incoming863InverseChart a0 z) :=
    (P043RotationIncomingCapParameter.parameter_eq_radial_inverse x d w.B.gamma w.B.gamma_pos
      w.B.gamma_lt_width.le a0 z hz).symm
  let hCap := P043RotationIncomingCapCutoff.g_cap x d n S hn anchor w.B
    (incoming863InverseChart a0 z)
  p053_kernel_application ((congrArg gN hp).trans hCap) []

theorem compact_cap_zero_outside (s : Core) (z : E4) (hz : z∉dom) :
    (Bg s).val () z=0 := by
  have hk : z∉P043RotationIncomingInverseSupport.supportSet x d n S hn anchor w.B :=
    fun h=>hz (P043RotationIncomingInverseSupport.supportSet_domain x d n S hn anchor w.B a0 h)
  exact P043RotationCompactToIncoming.core_zero x d n S hS hAb anchor hn w pos hR D26 s a0 () z hk

private theorem compact_cap_value (s : Core) (z : E4) (hz : z∈dom) (v : Fin 1→E4) :
    (Bg s).val () z v =
      gC x d n S hn anchor w.B (π z) • initialFrame S hS hAb anchor
        ((P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s).value
          (.inr (.inl a0)) z v) := by
  have hCore := P043RotationCompactToIncoming.core_read x d n S hS hAb anchor hn w pos hR D26
    a0 s () z
  let hAt := DFunLike.congr_fun hCore v
  let hPoint := P043RotationIncomingCompactInverse.value_on
    n x d S hS hAb anchor hn w.Q.D7.charts.beta QF
    (P043RotationCompactToIncoming.fullData x d n S hS hAb anchor hn w pos hR s)
    a0 (gC x d n S hn anchor w.B) z hz v
  p053_kernel_application (hAt.trans hPoint) []



theorem compact_cap_zero_of_g (s : Core) (z : E4) (hg : letI := ICS;gN ((R).symm z)=0) :
    (Bg s).val () z=0 := by
  letI := ICS
  by_cases hz : z∈dom
  · apply ContinuousMultilinearMap.ext
    intro v
    let hRate := (cap_g_read x d n S anchor hn w a0 z hz).symm.trans hg
    let hValue := compact_cap_value x d n S hS hAb pos anchor hR hn w D26 a0 s z hz v
    let u := initialFrame S hS hAb anchor
      ((P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s).value
        (.inr (.inl a0)) z v)
    let hzValue := (congrArg (fun c : ℝ => c • u) hRate).trans (zero_smul ℝ u)
    p053_kernel_application (hValue.trans hzValue) []
  · exact compact_cap_zero_outside x d n S hS hAb pos anchor hR hn w D26 a0 s z hz

theorem original_cap_zero_of_f (s : OriginalCore S 1 R1) (z : E4)
    (hf : letI := ICS;fN ((R).symm z)=0) : (Bg (Cf s)).val () z=0 := by
  letI := ICS
  by_cases hz : z∈dom
  · have hfC : fC x d n S hn anchor w.B (π z)=0 :=
      (cap_f_read x d n S anchor hn w a0 z hz).symm.trans hf
    apply ContinuousMultilinearMap.ext
    intro v
    have hValue := compact_cap_value x d n S hS hAb pos anchor hR hn w D26 a0 (Cf s) z hz v
    have hDataZero := P043RotationCompactReadbacks.original_full_data_zero
      x d n S hS hAb anchor hn w pos hR R1 s (.inr (.inl a0)) z hz hfC
    have hValueZero := (congrArg (fun t => t v) hDataZero).trans
      (ContinuousMultilinearMap.zero_apply v)
    exact hValue.trans ((congrArg (fun value : AdjointModel =>
      gC x d n S hn anchor w.B (π z) • initialFrame S hS hAb anchor value) hValueZero).trans
      (by simp only [map_zero, smul_zero, ContinuousMultilinearMap.zero_apply]))
  · exact compact_cap_zero_outside x d n S hS hAb pos anchor hR hn w D26 a0 (Cf s) z hz

local notation "L" => P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B
local notation "G" => P043OriginalIncomingCylinderRegular.chart L

theorem original_cap_band (z0 : E4) (hp0 : (L).symm z0∈active)
    (s : OriginalCore S 1 R1) (z : E4) (hz : z∈(G z0 hp0).source) (v : Fin 1→E4) :
    (Bg (Cf s)).val () z v=fIncoming x d n S hn anchor w.B ((L).symm z) •
      tensor x d n S hS hAb anchor hR tau R1 s hn w.B ((L).symm z)
        (fun a=>mfderiv (𝓡 4) SphereTimeModel (L).symm z (v a)) := by
  have hzD := P043OriginalIncomingCanonicalRead.native_domain x d n S hn anchor w a0 z hz.1
  have hValue := compact_cap_value x d n S hS hAb pos anchor hR hn w D26 a0 (Cf s) z hzD v
  have hData := P043RotationCompactReadbacks.original_full_data
    x d n S hS hAb anchor hn w pos hR R1 s (.inr (.inl a0)) z hzD v
  have hRead := congrArg (fun value : AdjointModel =>
    gC x d n S hn anchor w.B (π z) • initialFrame S hS hAb anchor value) hData
  have hv : (fun a=>mfderiv (𝓡 4) SphereTimeModel (L).symm z (v a))=
      (fun _ : Fin 1=>mfderiv (𝓡 4) SphereTimeModel (L).symm z (v 0)) := by
    funext a
    rw [Subsingleton.elim a 0]
  have h := P043RotationIncomingMixedSeam.weighted_canonical
    x d n S hn anchor w a0 z0 hp0 hS hAb pos hR R1 s tau z hz (v 0)
  have hDirections := congrArg (fun dirs =>
    fIncoming x d n S hn anchor w.B ((L).symm z) •
      tensor x d n S hS hAb anchor hR tau R1 s hn w.B ((L).symm z) dirs) hv.symm
  exact hValue.trans (hRead.trans (h.trans hDirections))

#print axioms compact_cap_zero_of_g
#print axioms original_cap_zero_of_f
#print axioms original_cap_band
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed

end
end SourceAssemblyPart4
end K036ReusedSlice0
