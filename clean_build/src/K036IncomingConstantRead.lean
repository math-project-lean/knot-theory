import K036IncomingNativeBand
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
section SourceAssemblyPart12


/-! The incoming original-from-cap mixed identity on the actual open
transition band. Both columns use the preserved canonical cap reading,
the original connection frame, and the true posting derivative. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat P037ActualNative
open P037IncomingAuxiliary P037IncomingGeometry P037MetricGluing P026Ordinary
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043RotationNativeCoordinates
open P043RotationPhysicalCutoff P043OriginalIncomingCylinderTensor P043OriginalIncomingInverseGeometry
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (delta mu : ℝ)
local instance inPhysicalBand1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "CS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "IC" => P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26
local notation "OC" => P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1
local notation "Cg" b => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 b (0:OC)
local notation "GI" => P043OriginalIncomingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 delta mu delta mu
local notation "L" => P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor w.B
local notation "R" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "fZ" => fIncoming x d n S hn anchor w.B
local notation "gZ" => gIncoming x d n S hn anchor w.B
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance inPhysicalBand2 : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance inPhysicalBand3 : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

private theorem right_constant_slot {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (f g : ℝ) (right core : V) (readSlot : E4 → E4 → V)
    (z₁ z₂ v₁ v₂ : E4) (hz : z₁ = z₂) (hv : v₁ = v₂)
    (hb : right = g • core) (hc : core = f • readSlot z₁ v₁) :
    right = f • g • readSlot z₂ v₂ := by
  subst z₂
  subst v₂
  exact hb.trans ((congrArg (fun y : V => g • y) hc).trans (smul_comm g f (readSlot z₁ v₁)))

theorem backward_cap_cylinder_band (b : IC) (p : deep)
    (hf : fZ p.val≠0) (hg : gZ p.val≠0) (v : Model 3 × ℝ) :
    regularTensor x d n S hS hAb anchor hR tau R1 (GI (TZ b)) (activePoint p) (fun _=>v) =
      fZ p.val • gZ p.val • b.val () (L p.val)
        (fun _=>mfderiv SphereTimeModel (𝓡 4) L p.val v) := by
  letI := CS
  let slots : Fin 1→Model 3×ℝ := fun _=>v
  have hpL := P043RotationIncomingMixedSeam.cylinder_overlap x d n S hn anchor w p.val hf hg
  let readSlot := fun (z t : E4) => b.val () z (fun _ : Fin 1 => t)
  p053_kernel_application (right_constant_slot (V := V0))
    [fZ p.val, gZ p.val,
     regularTensor x d n S hS hAb anchor hR tau R1 (GI (TZ b)) (activePoint p) slots,
     P043RotationNativeCoordinates.tangent x d S hS hAb anchor SphereTimeModel
       P043IncomingCylinderAtlas.oldCharts P043IncomingCylinderAtlas.oldCharts_cover
       (P043OriginalIncomingPhysicalInverse.liftCore x d n S hS hAb anchor hn w D26 delta mu (TZ b))
       p.val slots,
     readSlot, R (F p.val), L p.val,
     mfderiv (𝓡 4) (𝓡 4) R (F p.val) (mfderiv SphereTimeModel (𝓡 4) F p.val v),
     mfderiv SphereTimeModel (𝓡 4) L p.val v,
     P043CoreIncomingBandCoordinates.coordinate_forward x d n S hn anchor w.B p.val hpL,
     P043CoreIncomingBandCoordinates.forward_derivative x d n S hn anchor w.B p.val hpL v,
     P043OriginalIncomingInverseRead.regularTensor_deep x d n S hS hAb
       pos anchor hR tau hn w D26 R1 delta mu (TZ b) p slots,
     P043CoreCapCylinderIncomingFieldRead.toCylinder_field x d n hn S hS hAb
       anchor w.B D26 delta mu delta mu b p.val slots]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed

end
end SourceAssemblyPart12

