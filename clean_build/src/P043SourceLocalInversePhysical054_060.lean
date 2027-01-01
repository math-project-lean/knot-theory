import P043SourceLocalInversePhysical061_062
set_option linter.unusedSectionVars false

/-! Exact preserved original physical-end section; every remaining section is mandatory in the final aggregator. -/

section P043SourceLocalInverseAssemblyPart4
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

section SourceAssemblyPart10

/-! Concrete incoming g-column compositions. The actual colour and
physical derivative equivalences cancel in every slot. The remaining
scalar is precisely the square of the unchanged incoming cutoff. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingSourceRoundtrip
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037SameWitness P037ActualNative P039FlatSignedSource
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalIncomingInverseGeometry P043OriginalIncomingCylinderTensor
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001 (incomingNativeSphereMap_divisor_iff)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (delta mu : ℝ)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "channel" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "forward" => P043OriginalIncomingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "backward" => P043OriginalIncomingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "liftCore" => P043OriginalIncomingPhysicalInverse.liftCore x d n S hS hAb anchor hn w D26 delta mu
local notation "g" => gIncoming x d n S hn anchor w.B

p043_incoming_canonical_observe "physical_ends_054"
theorem forward_lift (s : OriginalCore S 1 R1) :
    liftCore (forward s)=P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w R1 s :=
  P043OriginalIncomingPhysicalForward.source_lift_read x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s

p043_incoming_canonical_observe "physical_ends_055"
theorem deep_known (p : deep) : p.val∈P043OriginalIncomingCylinderLocal.known x d n :=
  Or.inr (fun h=>p.property.1 ((incomingNativeSphereMap_divisor_iff n p.val.1).mp h))

p043_incoming_canonical_observe "physical_ends_056"
theorem inverse_forward_deep (s : OriginalCore S 1 R1) (p : deep) (v : Fin 1→Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    physicalTensor S R1 (backward (forward s)) (posting n x d S p) v=
      (g p.val)^2 • physicalTensor S R1 s (posting n x d S p) v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : ∀ i : (originalNativeAtlas S).Chart,
      SMul ℝ (NativeOrdered 4 1 (OriginalNativeColour S i)) :=
    fun i => P043OriginalIncomingCylinderTensor.originalScalar x d n S (r := 1) i
  let c : ℝ := (gIncoming x d n S hn anchor w.B p.val)^2
  have hLift := forward_lift x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s
  have hTensor := tensor_active x d n S hS hAb anchor hR tau R1 s hn w.B (activePoint p)
  have hScale := P043OriginalIncomingCylinderTensor.regularTensor_smul
    x d n S hS hAb anchor hR tau (r := 1) R1 c s (activePoint p)
  have hRegular : ∀ qv : Fin 1 → Model 3 × ℝ,
      regularTensor x d n S hS hAb anchor hR tau R1 (backward (forward s)) (activePoint p) qv =
      regularTensor x d n S hS hAb anchor hR tau R1 (c • s) (activePoint p) qv := by
    intro qv
    have hInverse := P043OriginalIncomingInverseRead.regularTensor_deep
      x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu (forward s) p qv
    have hLiftTangent := congrArg
      (fun core => tangent x d S hS hAb anchor J C cv core p.val qv) hLift
    have hCore := P043OriginalIncomingCylinderCore.core_tangent_read
      x d n S hS hAb anchor hR tau hn w R1 s p.val (deep_known x d n p) qv
    have hTensorEval :
        tensor x d n S hS hAb anchor hR tau R1 s hn w.B p.val qv =
        gIncoming x d n S hn anchor w.B p.val •
          regularTensor x d n S hS hAb anchor hR tau R1 s (activePoint p) qv :=
      congrArg (fun T => T qv) hTensor
    have hRead := hLiftTangent.trans (hCore.trans hTensorEval)
    have hWeighted := congrArg
      (fun a : InitialFibre x d S hS hAb anchor => gIncoming x d n S hn anchor w.B p.val • a)
      hRead
    have hSquare :
        gIncoming x d n S hn anchor w.B p.val •
          (gIncoming x d n S hn anchor w.B p.val •
            regularTensor x d n S hS hAb anchor hR tau R1 s (activePoint p) qv) =
        c • regularTensor x d n S hS hAb anchor hR tau R1 s (activePoint p) qv := by
      dsimp only [c]
      have hAssoc := _root_.smul_smul
        (gIncoming x d n S hn anchor w.B p.val)
        (gIncoming x d n S hn anchor w.B p.val)
        (regularTensor x d n S hS hAb anchor hR tau R1 s (activePoint p) qv)
      have hPower := congrArg
        (fun a : ℝ => a • regularTensor x d n S hS hAb anchor hR tau R1 s (activePoint p) qv)
        (_root_.pow_two (gIncoming x d n S hn anchor w.B p.val)).symm
      have hSquareExact := hAssoc.trans hPower
      exact hSquareExact
    have hScaleEval :
        regularTensor x d n S hS hAb anchor hR tau R1 (c • s) (activePoint p) qv =
        c • regularTensor x d n S hS hAb anchor hR tau R1 s (activePoint p) qv :=
      congrArg (fun T => T qv) hScale
    exact hInverse.trans (hWeighted.trans (hSquare.trans hScaleEval.symm))
  have hPhysical := P043OriginalIncomingInverseRead.physical_eq_of_regular
    x d n S hS hAb anchor hR tau R1 (backward (forward s)) (c • s) p hRegular
  have hEvaluated := congrArg (fun T => T v) hPhysical
  have hOriginalScale := (physicalTensorLinear S R1).map_smul c s
  have hOriginalEval :
      physicalTensor S R1 (c • s) (posting n x d S p) v =
      c • physicalTensor S R1 s (posting n x d S p) v :=
    congrArg (fun T : CovariantTensor S.bundle 1 => T (posting n x d S p) v) hOriginalScale
  exact hEvaluated.trans hOriginalEval

p043_incoming_canonical_observe "physical_ends_057"
theorem inverse_forward_outside (s : OriginalCore S 1 R1)
    (q : Complement S.completion) (hq : q∉range (posting n x d S)) :
    physicalTensor S R1 (backward (forward s)) q=0 :=
  P043OriginalIncomingPhysicalInverse.sourceLinear_outside x d n S hS hAb pos anchor hR tau hn w D26 R1
    delta mu (forward s) q hq

p043_incoming_canonical_observe "physical_ends_058"
theorem forward_inverse_deep (s : (channel).SourceCore) (p : deep) (v : Fin 1→Model 3×ℝ) :
    tangent x d S hS hAb anchor J C cv (liftCore (forward (backward s))) p.val v=
      (g p.val)^2 • tangent x d S hS hAb anchor J C cv (liftCore s) p.val v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hLift := forward_lift x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu (backward s)
  have hLiftTangent := congrArg
    (fun core => tangent x d S hS hAb anchor J C cv core p.val v) hLift
  have hCore := P043OriginalIncomingCylinderCore.core_tangent_read
    x d n S hS hAb anchor hR tau hn w R1 (backward s) p.val (deep_known x d n p) v
  have hTensor := tensor_active x d n S hS hAb anchor hR tau R1 (backward s) hn w.B (activePoint p)
  have hEval :
      tensor x d n S hS hAb anchor hR tau R1 (backward s) hn w.B p.val v =
      gIncoming x d n S hn anchor w.B p.val •
        regularTensor x d n S hS hAb anchor hR tau R1 (backward s) (activePoint p) v :=
    congrArg (fun T => T v) hTensor
  have hInverse := P043OriginalIncomingInverseRead.regularTensor_deep
    x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s p v
  have hScaled := congrArg
    (fun a : InitialFibre x d S hS hAb anchor => gIncoming x d n S hn anchor w.B p.val • a)
    hInverse
  have hSquare :
      gIncoming x d n S hn anchor w.B p.val •
        (gIncoming x d n S hn anchor w.B p.val •
          tangent x d S hS hAb anchor J C cv (liftCore s) p.val v) =
      (gIncoming x d n S hn anchor w.B p.val)^2 •
        tangent x d S hS hAb anchor J C cv (liftCore s) p.val v := by
    have hAssoc := _root_.smul_smul
      (gIncoming x d n S hn anchor w.B p.val)
      (gIncoming x d n S hn anchor w.B p.val)
      (tangent x d S hS hAb anchor J C cv (liftCore s) p.val v)
    have hPower := congrArg
      (fun a : ℝ => a • tangent x d S hS hAb anchor J C cv (liftCore s) p.val v)
      (_root_.pow_two (gIncoming x d n S hn anchor w.B p.val)).symm
    exact hAssoc.trans hPower
  exact hLiftTangent.trans (hCore.trans (hEval.trans (hScaled.trans hSquare)))


p043_incoming_canonical_observe "physical_ends_059"
theorem forward_inverse_known (s : (channel).SourceCore) (p : UnitS3×ℝ)
    (hp : p∈P043OriginalIncomingCylinderLocal.known x d n) (v : Fin 1→Model 3×ℝ) :
    tangent x d S hS hAb anchor J C cv (liftCore (forward (backward s))) p v=
      (g p)^2 • tangent x d S hS hAb anchor J C cv (liftCore s) p v := by
  by_cases ht : p.2≤2+w.B.gamma/3
  · have hLift := forward_lift x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu (backward s)
    have hLiftTangent := congrArg
      (fun core => tangent x d S hS hAb anchor J C cv core p v) hLift
    have hCore := P043OriginalIncomingCylinderCore.core_tangent_read
      x d n S hS hAb anchor hR tau hn w R1 (backward s) p hp v
    have hTensorLow := tensor_low x d n S hS hAb anchor hR tau R1 (backward s) hn w.B p ht
    have hTensorEval :
        tensor x d n S hS hAb anchor hR tau R1 (backward s) hn w.B p v =
        (0 : InitialFibre x d S hS hAb anchor) :=
      congrArg (fun T => T v) hTensorLow
    have hLeft := hLiftTangent.trans (hCore.trans hTensorEval)
    have hCutoff := (incoming_lower x d n S hn anchor w.B p ht).2
    have hPow := congrArg (fun a : ℝ => a ^ (2 : ℕ)) hCutoff
    have hPowZero := hPow.trans (zero_pow (by decide : (2 : ℕ) ≠ 0))
    have hScalar := congrArg
      (fun a : ℝ => a • tangent x d S hS hAb anchor J C cv (liftCore s) p v) hPowZero
    have hRight := hScalar.trans (zero_smul ℝ (tangent x d S hS hAb anchor J C cv (liftCore s) p v))
    exact hLeft.trans hRight.symm
  · have ht2 : 2<p.2 := by
      have hg : 0 < w.B.gamma := w.B.gamma_pos
      have hl := lt_of_not_ge ht
      linarith
    have hreg : p.1∉range KnotHolonomy.Unknotting.KnotType.unknotRepresentative := by
      rcases hp with hlo|hregular
      · exact False.elim (lt_asymm ht2 hlo)
      · exact fun h=>hregular ((incomingNativeSphereMap_divisor_iff n p.1).mpr h)
    let q : deep := ⟨p,hreg,by
      change (1 : ℝ) < p.2
      linarith only [ht2]⟩
    exact forward_inverse_deep x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s q v

p043_incoming_canonical_observe "physical_ends_060"
theorem forward_inverse_tangent (s : (channel).SourceCore) (p : UnitS3×ℝ) :
    tangent x d S hS hAb anchor J C cv (liftCore (forward (backward s))) p=
      (g p)^2 • tangent x d S hS hAb anchor J C cv (liftCore s) p := by
  apply P043NativeCoreDenseWeight.tangent_read x d S hS hAb anchor J C cv
    (P043OriginalIncomingCylinderLocal.known x d n)
    (P043OriginalIncomingCylinderCore.chart_dense x d n S hS anchor hn w)
    (liftCore s) (liftCore (forward (backward s))) (fun p=>(g p)^2)
    ((incoming_g_smooth x d n S hn anchor w.B).continuous.pow 2)
  intro q hq
  apply ContinuousMultilinearMap.ext
  exact forward_inverse_known x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s q hq

#print axioms inverse_forward_deep
#print axioms forward_inverse_tangent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingSourceRoundtrip

end
end SourceAssemblyPart10

end P043SourceLocalInverseAssemblyPart4
