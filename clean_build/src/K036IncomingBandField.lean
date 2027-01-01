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
local notation "L" => P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor w.B
local notation "O" => P043OriginalIncomingCylinderLocal.known x d n
local notation "V0" => InitialFibre x d S hS hAb anchor


variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1) (delta mu : ℝ) (a0 : incomingCapBall)
attribute [local instance] readBandField1 readBandField2 readBandField3

private theorem incoming_weighted_congr {P U V : Type*} [SMul ℝ V]
    (read : P → U → V) (weight : P → ℝ) {a : ℝ} {p q : P} {v w : U}
    (ha : a=weight p) (hp : p=q) (hv : v=w) :
    a • read p v=weight q • read q w := by
  subst a
  subst q
  subst w
  rfl

private theorem incoming_band_active (z : E4)
    (hzL : z∈(L).target) (hp : letI := ICS;(F).symm ((R).symm z)∈O) :
    (L).symm z∈active := by
  letI := ICS
  let r : IncomingCylinder := (L).symm z
  have he := P043CoreIncomingBandCoordinates.inverse_coordinate x d n S hn anchor w.B z hzL
  let hSource := P043OriginalIncomingBandParameter.coordinate_source x d n S hn anchor w.B
  let hband := Eq.mp (congrArg (fun D : Set IncomingCylinder => r ∈ D) hSource) ((L).map_target hzL)
  have htLower : 2<r.2 := by
    calc
      2 = (2 : ℝ)+0 := (add_zero 2).symm
      _ < 2+w.B.gamma/3 := add_lt_add_right
        (div_pos w.B.gamma_pos (by norm_num : (0 : ℝ)<3)) 2
      _ < r.2 := hband.1
  have hpL : r∈O := Eq.mp (congrArg (fun t : IncomingCylinder => t∈O) he) hp
  have hreg : incomingNativeSphereMap n r.1∉range unknotRepresentative :=
    Or.resolve_left hpL (not_lt_of_gt htLower)
  exact ⟨fun h => hreg
    ((KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001.incomingNativeSphereMap_divisor_iff
      n r.1).mpr h), (show (0 : ℝ)<2 by norm_num).trans htLower⟩

private theorem incoming_band_tensor_read (s : OriginalCore S 1 R1) (z : E4)
    (ht : letI := ICS;(R).symm z∈(F).target) (hzL : z∈(L).target)
    (v : Fin 1→E4) : letI := ICS;
    fN ((R).symm z) •
      tensor x d n S hS hAb anchor hR tau R1 s hn w.B ((F).symm ((R).symm z))
        (fun a=>mfderiv (𝓡 4) SphereTimeModel (F).symm ((R).symm z)
          (mfderiv (𝓡 4) (𝓡 4) (R).symm z (v a))) =
      fIncoming x d n S hn anchor w.B ((L).symm z) •
        tensor x d n S hS hAb anchor hR tau R1 s hn w.B ((L).symm z)
          (fun a=>mfderiv (𝓡 4) SphereTimeModel (L).symm z (v a)) := by
  letI := ICS
  have hder := funext fun a : Fin 1 =>
    P043CoreIncomingBandCoordinates.inverse_derivative x d n S hn anchor w.B z hzL (v a)
  p053_kernel_application (incoming_weighted_congr (V := V0)
    (fun (p : IncomingCylinder) (dirs : Fin 1→EuclideanSpace ℝ (Fin 3)×ℝ) =>
      tensor x d n S hS hAb anchor hR tau R1 s hn w.B p dirs)
    (fIncoming x d n S hn anchor w.B)
    (P043CoreCapCylinderIncoming.match_target x d n S hn anchor w.B ((R).symm z) ht)
    (P043CoreIncomingBandCoordinates.inverse_coordinate x d n S hn anchor w.B z hzL)
    hder) []

private theorem agree_on_band {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : (Fin 1 → E4) → V} (huv : ∀ d, v d = u d)
    (left right : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E4) V)
    (hl : ∀ d, left d = u d) (hr : ∀ d, right d = v d) : left = right := by
  apply ContinuousMultilinearMap.ext
  intro d
  exact (hl d).trans ((hr d).trans (huv d)).symm

theorem incoming_cap_eq_on_band (s : OriginalCore S 1 R1) (z : E4)
    (ht : letI := ICS;(R).symm z∈(F).target) (hzL : z∈(L).target)
    (hp : letI := ICS;(F).symm ((R).symm z)∈O) :
    (leftCapSection x d n S hS hAb pos anchor hR hn w D26 R1 a0 s).val () z=(rightCapSection x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s).val () z := by
  have hactive := incoming_band_active x d n S anchor hn w z hzL hp
  have hzG := P043OriginalIncomingCylinderRegular.chart_mem L z hzL hactive
  letI := ICS
  p053_kernel_application (agree_on_band (V := V0)
    (incoming_band_tensor_read x d n S hS hAb anchor hR tau hn w R1 s z ht hzL))
    [((leftCapSection x d n S hS hAb pos anchor hR hn w D26 R1 a0 s).val () z),
     ((rightCapSection x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s).val () z),
     original_cap_band x d n S hS hAb pos anchor hR tau hn w D26 R1 a0 z hactive s z hzG,
     forward_toCap_field_known x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s z hp]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
end
end SourceAssemblyPart8
end K036ReusedSlice0
