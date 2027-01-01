import K036ExplicitApplication
import PointGap
import CapMassProduct
import K036PhysicalReturn

/-! Integrate the two native cap-to-cylinder error estimates using the
original quotient pushforward and the original restricted posting measures. -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 270000
set_option linter.unusedSectionVars false

open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal

namespace Knot036.Neck

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
  SourceCapBranchedCarrier SourceCapFilledHausdorff SourceCapFilledChartedSpace
open KnotHolonomy.P043OriginalWeight
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037IncomingAuxiliary P037IncomingGeometry
open P036OriginalTargetDensity P043GlobalOrderedChannelEnergy P043ChannelMeasureTransport

private theorem cap_single_cutoff_integrable {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (e g : M → ℝ) (he : Integrable e μ) (he₀ : ∀ p, 0 ≤ e p)
    (hg : Measurable g) (hRange : ∀ p, g p ∈ Icc (0 : ℝ) 1) :
    Integrable (fun p => g p * e p) μ := by
  refine he.mono' (hg.aestronglyMeasurable.mul he.aestronglyMeasurable)
    (Eventually.of_forall (fun p => ?_))
  rw [Real.norm_of_nonneg (mul_nonneg (hRange p).1 (he₀ p))]
  exact (mul_le_mul_of_nonneg_right (hRange p).2 (he₀ p)).trans_eq (one_mul _)

private theorem target_integral_on_posting
    {M N : Type*} [MeasurableSpace M] [MeasurableSpace N]
    (D : OriginalNativeAnalyticChannel) (t : D.TargetCore) (π : N → D.Base)
    (ν : Measure N) (hπ : Measurable π) (hmeasure : D.measure = Measure.map π ν)
    (F : N → M) (μ : Measure M) (U : Set N) (V : Set M)
    (hU : MeasurableSet U) (hF : AEMeasurable F (ν.restrict U))
    (hMap : Measure.map F (ν.restrict U) = μ.restrict V)
    (e : M → ℝ) (he : Integrable e μ) (he₀ : ∀ p, 0 ≤ e p)
    (C : ℝ) (hC : 0 ≤ C)
    (hZero : ∀ p ∉ U, targetEnergy D 0 t (π p) = 0)
    (hPoint : ∀ p ∈ U, targetEnergy D 0 t (π p) ≤ C * e (F p)) :
    ‖D.targetInsertion 0 t‖ ^ 2 ≤ C * (∫ p, e p ∂μ) := by
  let E := fun p => targetEnergy D 0 t (π p)
  have hMeasured : Integrable (targetEnergy D 0 t) (Measure.map π ν) :=
    (congrArg (fun m : Measure D.Base => Integrable (targetEnergy D 0 t) m) hmeasure).mp (targetEnergy_integrable D 0 t)
  have hE : Integrable E ν :=
    (integrable_map_measure (targetEnergy_continuous D 0 t).aestronglyMeasurable
      hπ.aemeasurable).mp hMeasured
  have hNorm := P043GlobalChannelEnergy.target_norm_sq_pullback D 0 π ν hπ hmeasure t
  have hSquare : (Real.sqrt C)^2 = C := Real.sq_sqrt hC
  have hPoint' (p : N) (hp : p ∈ U) : E p ≤ (Real.sqrt C)^2 * e (F p) := by
    exact (hPoint p hp).trans_eq (congrArg (fun c : ℝ => c * e (F p)) hSquare.symm)
  have hBound := P043GlobalPartialMeasureIntegration.integral_bound F μ ν U V
    hU hF hMap e E he hE he₀ hZero (Real.sqrt C) hPoint'
  exact hNorm.trans_le (hBound.trans_eq (congrArg (fun b : ℝ => b * (∫ p, e p ∂μ)) hSquare))

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  [NeZero n] (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)

local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

section Incoming

local notation "ICap" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor w.B
  (rate false) (μ₀ false)
local notation "ID" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26
  (rate false) (μ₀ false)
local notation "iν" => P043N01CylinderChannels.Incoming.physicalNativeMeasure x d n hn S hS
local notation "iπ" => P043PhysicalCylinderProjection.Incoming.projection n
local notation "iF" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor w.B
local notation "ig" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "iCS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le

local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩


/-- Integrate the incoming target error through the original incoming cap posting. -/
theorem incoming_cap_integral (s : (Cap false).SourceCore) (t : (ID).TargetCore)
    (C : ℝ) (hC : 0 ≤ C) : letI := iCS
    (∀ p ∉ (iF).source, targetEnergy ID 0 t (iπ p) = 0) →
    (∀ p ∈ (iF).source, targetEnergy ID 0 t (iπ p) ≤
      C * (ig (iF p) * energy ICap 1 0 (k036_call (P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)) [s]) (iF p))) →
    ‖(ID).targetInsertion 0 t‖ ^ 2 ≤
      C * incomingMass x d n hn S hS hAb anchor w D26 s := by
  letI := iCS
  intro hZero hPoint
  let coreArg := k036_call (P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)) [s]
  let density := k036_call (energy ICap 1 0) [coreArg]
  have densityInt := k036_call (energy_integrable ICap 1 0) [coreArg]
  have densityNonneg := k036_call (energy_nonneg ICap 1 0) [coreArg]
  let e : ActualIncomingNativeCap x d → ℝ := fun p => ig p * density p
  have hπ : Measurable iπ := (P043PhysicalCylinderProjection.Incoming.projection_continuous n).measurable
  have hMeasure := P043IncomingCylinderChannel.original_measure x d n hn S hS hAb anchor
    w.B D26 (rate false) (μ₀ false)
  have hRange (p : ActualIncomingNativeCap x d) : ig p ∈ Icc (0 : ℝ) 1 :=
    (Knot036.Quadrant.left x d n S hn anchor w.B p).2
  have hg : Measurable ig :=
    (P043RotationIncomingCapCutoff.g_smooth x d n S hn anchor w.B).continuous.measurable
  have he : Integrable e (ICap).measure :=
    k036_call (cap_single_cutoff_integrable (ICap).measure)
      [density, ig, densityInt, densityNonneg, hg, hRange]
  have he₀ (p : ActualIncomingNativeCap x d) : 0 ≤ e p :=
    mul_nonneg (hRange p).1 (densityNonneg p)
  have hMap := P043CoreCapCylinderMeasure.Incoming.toCap_map x d n hn S hS anchor w.B
  have hU := (iF).open_source.measurableSet
  have hF : AEMeasurable iF ((iν).restrict (iF).source) :=
    (iF).toOpenPartialHomeomorph.continuousOn.aemeasurable hU
  k036_done k036_call (target_integral_on_posting ID t iπ iν hπ hMeasure iF (ICap).measure
    (iF).source (iF).target) [hU, hF, hMap, e, he, he₀, C, hC, hZero, hPoint]

end Incoming

section Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩

local notation "OCap" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor w.B
  (rate true) (μ₀ true)
local notation "OD" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26
  (rate true) (μ₀ true)
local notation "oν" => P043N01CylinderChannels.Outgoing.physicalNativeMeasure x d n hn S anchor w.B
local notation "oπ" => P043PhysicalCylinderProjection.Outgoing.projection x d n
local notation "oF" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor w.B hS
local notation "og" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS
local notation "oCS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B


/-- Integrate the outgoing target error through the original outgoing cap posting. -/
theorem outgoing_cap_integral (s : (Cap true).SourceCore) (t : (OD).TargetCore)
    (C : ℝ) (hC : 0 ≤ C) : letI := oCS
    (∀ p ∉ (oF).source, targetEnergy OD 0 t (oπ p) = 0) →
    (∀ p ∈ (oF).source, targetEnergy OD 0 t (oπ p) ≤
      C * (og (oF p) * energy OCap 1 0 (k036_call (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)) [s]) (oF p))) →
    ‖(OD).targetInsertion 0 t‖ ^ 2 ≤
      C * outgoingMass x d n hn S hS hAb anchor w D26 s := by
  letI := oCS
  intro hZero hPoint
  let coreArg := k036_call (P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := 1)) [s]
  let density := k036_call (energy OCap 1 0) [coreArg]
  have densityInt := k036_call (energy_integrable OCap 1 0) [coreArg]
  have densityNonneg := k036_call (energy_nonneg OCap 1 0) [coreArg]
  let e : ActualOutgoingAuxiliaryNativeCap x d n hn → ℝ :=
    fun p => og p * density p
  have hπ : Measurable oπ :=
    (P043PhysicalCylinderProjection.Outgoing.projection_continuous x d n).measurable
  have hMeasure := P043OutgoingCylinderChannel.original_measure x d n hn S hS hAb anchor
    w.B D26 (rate true) (μ₀ true)
  have hRange (p : ActualOutgoingAuxiliaryNativeCap x d n hn) : og p ∈ Icc (0 : ℝ) 1 :=
    (Knot036.Quadrant.right x d n S hn anchor w.B hS p).2
  have hg : Measurable og :=
    (P043RotationOutgoingCapCutoff.g_smooth x d n S hn anchor w.B hS).continuous.measurable
  have he : Integrable e (OCap).measure :=
    k036_call (cap_single_cutoff_integrable (OCap).measure)
      [density, og, densityInt, densityNonneg, hg, hRange]
  have he₀ (p : ActualOutgoingAuxiliaryNativeCap x d n hn) : 0 ≤ e p :=
    mul_nonneg (hRange p).1 (densityNonneg p)
  have hMap := P043CoreCapCylinderMeasure.Outgoing.toCap_map x d n hn S hS anchor w.B
  have hU := (oF).open_source.measurableSet
  have hF : AEMeasurable oF ((oν).restrict (oF).source) :=
    (oF).toOpenPartialHomeomorph.continuousOn.aemeasurable hU
  k036_done k036_call (target_integral_on_posting OD t oπ oν hπ hMeasure oF (OCap).measure
    (oF).source (oF).target) [hU, hF, hMap, e, he, he₀, C, hC, hZero, hPoint]

end Outgoing


#print axioms incoming_cap_integral
#print axioms outgoing_cap_integral

end Knot036.Neck
end
