import K036CylinderIncomingPairing
set_option linter.unusedSectionVars false
set_option quotPrecheck false

/-! Exact full finite-jet inner products of the original physical cylinders.
The orientation-refined raw compact core and the literal quotient channel
have the same complete chart pairing. Pushing forward the original native
measure introduces precisely the original global factor 1/n; the alternating
normalization is exactly 1/q!, hence 1/2 in the genuine two-form component. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderPairing
open scoped P053E29Cap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product
open P037NativeAtlas P037OriginalFlat P037ActualNative P037ProductCalibration
open NativeFiniteJets NativeTargetJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) [NeZero n]
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "oldCover" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "Cs" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "D" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor G
local notation "z0" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "za" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "zo" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor G D26 delta mu
local notation "A0" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "g0" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor G
local notation "C0" => P053.SignedGlobalJets.connection A0 g0 V
local notation "Ra" q => P043LocalQuotientCoefficients.alternating x d S hS hAb anchor D26
  OutgoingNativeProductModel Cs F D q
local notation "Raw" q => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder q
local notation "E" q => P053N12OriginalCylinderCoreEquiv.Outgoing.equivalence x d n hn S hS hAb anchor G D26 q
local notation "plus" q => P053RefinedPairing.plusOrdered x d S hS hAb anchor OutgoingNativeProductModel
  (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn) (outgoingCylinderData x d n hn) q
local notation "nativeMu" => P053E29Cap.nativeMeasure x d S hS anchor hn G .outgoingCylinder
local notation "pi" => P043PhysicalCylinderProjection.Outgoing.projection x d n
local notation "nativeFinite" =>
  P053E29Cap.nativeMeasure_finiteOnCompacts x d S hS anchor hn G .outgoingCylinder

local instance : IsFiniteMeasureOnCompacts nativeMu := nativeFinite

def ordered (q : ℕ) (a : Raw q) :=
  alternatingCoreToOrdered (Ra q) ((C).ordered q) ((E q) a)

theorem ordered_value (q : ℕ) (a : Raw q) (p : P043OutgoingCylinderAtlas.ChartIndex x d n hn)
    (z : NativeE 4) (hz : z ∈ (Cs p).target) :
    (ordered x d n hn S hS hAb anchor G D26 delta mu q a).val p z =
      ((plus q) a.val).val p.1 z :=
  congrArg ContinuousAlternatingMap.toContinuousMultilinearMap
    (P053N12OriginalCylinderCoreEquiv.Outgoing.forward_value
      x d n hn S hS hAb anchor G D26 q a p z hz)

/-- Every covariant derivative order and every original alternating degree. -/
theorem pairing (q order : ℕ) (a b : Raw q) (p : P043OutgoingCylinderAtlas.ChartIndex x d n hn)
    (z : NativeE 4) (hz : z ∈ (Cs p).target) :
    nativeJetPairing (C).connection (C).metric
      (ordered x d n hn S hS hAb anchor G D26 delta mu q a)
      (ordered x d n hn S hS hAb anchor G D26 delta mu q b) order p z =
      nativeJetPairing C0 g0 ((plus q) a.val) ((plus q) b.val) order p.1 z := by
  let e := Geometry.GG37.nativeMetricFrame A0 g0 p.1 z
  have he : ∀ j k, (g0).tensor p.1 z (e j) (e k) = if j=k then 1 else 0 :=
    Geometry.GG37.nativeMetricFrame_orthonormal A0 g0 p.1 z
      (P043QuotientAtlasAllRefinement.charts_target_subset OutgoingNativeProductModel oldC F z0 za zo p hz)
  have heQ : ∀ j k, (C).metric.tensor p z (e j) (e k) = if j=k then 1 else 0 := he
  have hQuotient := P053.CrossAtlasTensorNaturality.native_finite_pairing
    (C).atlas (C).connection p (C).metric
    (ordered x d n hn S hS hAb anchor G D26 delta mu q a)
    (ordered x d n hn S hS hAb anchor G D26 delta mu q b) order z e heQ
  have hRaw := P053.CrossAtlasTensorNaturality.native_finite_pairing
    A0 C0 p.1 g0 ((plus q) a.val) ((plus q) b.val) order z e he
  have hFields := P053.CrossAtlasTensorNaturality.finite_pairing_congr_on
    ((C).connection.christoffel p) ((C).connection.coefficient p)
    ((C0).christoffel p.1) ((C0).coefficient p.1)
    (Cs p).target (Cs p).open_target (fun _ _ => rfl) (fun _ _ => rfl)
    ((ordered x d n hn S hS hAb anchor G D26 delta mu q a).val p)
    ((ordered x d n hn S hS hAb anchor G D26 delta mu q b).val p)
    (((plus q) a.val).val p.1) (((plus q) b.val).val p.1)
    (fun y hy => ordered_value x d n hn S hS hAb anchor G D26 delta mu q a p y hy)
    (fun y hy => ordered_value x d n hn S hS hAb anchor G D26 delta mu q b p y hy)
    order z hz e
  exact hQuotient.trans (hFields.trans hRaw.symm)

def quotientField (q order : ℕ) (a b : Raw q) : (C).Base → ℝ :=
  NativeFiniteJets.globalJetPairingField (C).atlasLaws (C).connection (C).metric
    (C).reference_smooth (C).lc_smooth (C).actual_first_covariant order (C).measure
    (ordered x d n hn S hS hAb anchor G D26 delta mu q a)
    (ordered x d n hn S hS hAb anchor G D26 delta mu q b)

local notation "LP" => P053.RawAtlasScalarDescent.liftComplete_of_diffeomorphicCover OutgoingNativeProductModel oldC oldCover
local notation "hC0" => P053.SignedGlobalJets.connection_smooth A0 g0 V
local notation "hG0" => P053.SignedGlobalJets.christoffel_smooth A0 g0 V
local notation "h0" => P053RefinedPairing.firstArrow x d S hS hAb anchor A0 g0
local notation "plusField[" q "," order "," a "," b "]" =>
  (let μ : Measure (OutgoingBoundary x d n × ℝ) := nativeMu
   letI : IsFiniteMeasureOnCompacts μ := nativeFinite
   P053RefinedPairing.plusPairingField x d S hS hAb anchor
     OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn) (outgoingCylinderData x d n hn) (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) μ q order a b)

/-- Exact full physical field, before integration, on the same original base. -/
theorem field_pullback (q order : ℕ) (a b : Raw q) :
    (fun p => quotientField x d n hn S hS hAb anchor G D26 delta mu q order a b (pi p)) =
      plusField[q, order, a.val, b.val] := by
  let μ : Measure (OutgoingBoundary x d n × ℝ) := nativeMu
  letI : IsFiniteMeasureOnCompacts μ := nativeFinite
  funext y
  obtain ⟨p,hp⟩ := (D).chart_cover y
  let z := Cs p y
  have hz : z ∈ (Cs p).target := (Cs p).map_source hp
  have hy : (Cs p).symm z = y := (Cs p).left_inv hp
  have hy0 : (oldC p.1).symm z = y := hy
  have hzo := P043QuotientAtlasAllRefinement.charts_target_subset OutgoingNativeProductModel oldC F z0 za zo p hz
  have hpImage := (P043OutgoingCylinderChannel.original_projection
    x d n hn S hS hAb anchor G D26 delta mu p z).trans (congrArg (pi) hy)
  calc
    quotientField x d n hn S hS hAb anchor G D26 delta mu q order a b (pi y) =
        quotientField x d n hn S hS hAb anchor G D26 delta mu q order a b
          ((C).atlas.projection p z) :=
      congrArg (quotientField x d n hn S hS hAb anchor G D26 delta mu q order a b) hpImage.symm
    _ = nativeJetPairing (C).connection (C).metric
        (ordered x d n hn S hS hAb anchor G D26 delta mu q a)
        (ordered x d n hn S hS hAb anchor G D26 delta mu q b) order p z :=
      NativeFiniteJets.globalJetPairingField_read (C).atlasLaws (C).connection (C).metric
        (C).reference_smooth (C).lc_smooth (C).actual_first_covariant order (C).measure _ _ p z hz
    _ = nativeJetPairing C0 g0 ((plus q) a.val) ((plus q) b.val) order p.1 z :=
      pairing x d n hn S hS hAb anchor G D26 delta mu q order a b p z hz
    _ = _ :=
      (P053.RawAtlasScalarDescent.globalJetPairingField_read LP C0 g0 hC0 hG0 h0
        order μ ((plus q) a.val) ((plus q) b.val) p.1 z hzo).symm.trans
          (congrArg (plusField[q, order, a.val, b.val]) hy0)

theorem measure_normalization : (C).measure =
    P053.PhysicalQuotientPairing.normalizedMeasure pi nativeMu (n : ℝ≥0∞)⁻¹ := by
  rw [P043OutgoingCylinderChannel.original_measure x d n hn S hS hAb anchor G D26 delta mu]
  change Measure.map pi ((n : ℝ≥0∞)⁻¹ • nativeMu) =
    (n : ℝ≥0∞)⁻¹ • Measure.map pi nativeMu
  exact Measure.map_smul _ (P043PhysicalCylinderProjection.Outgoing.projection_continuous x d n).measurable.aemeasurable

local notation "QForm[" q "," order "]" => NativeFiniteJets.globalFiniteJetPreInner (R:=(C).ordered q)
  (C).atlasLaws (C).connection (C).metric (C).reference_smooth (C).lc_smooth
  (C).actual_first_covariant order (C).measure
local notation "RForm[" q "," order "]" =>
  (let μ : Measure (OutgoingBoundary x d n × ℝ) := nativeMu
   letI : IsFiniteMeasureOnCompacts μ := nativeFinite
   P053RefinedPairing.rawForm x d S hS hAb anchor
     OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn) (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) μ q order)
local notation "raw" q => P053RefinedPairing.rawOrdered x d S hS hAb anchor OutgoingNativeProductModel
  (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn) q

theorem ordered_inner (q order : ℕ) (a b : Raw q) :
    (QForm[q, order]).inner (ordered x d n hn S hS hAb anchor G D26 delta mu q a)
      (ordered x d n hn S hS hAb anchor G D26 delta mu q b) =
      (n : ℝ)⁻¹ * (RForm[q, order]).inner ((raw q) a.val) ((raw q) b.val) := by
  let μ : Measure (OutgoingBoundary x d n × ℝ) := nativeMu
  letI : IsFiniteMeasureOnCompacts μ := nativeFinite
  let f := quotientField x d n hn S hS hAb anchor G D26 delta mu q order a b
  have hc : Continuous f :=
    (NativeFiniteJets.globalJetPairingField_spec (C).atlasLaws (C).connection (C).metric
      (C).reference_smooth (C).lc_smooth (C).actual_first_covariant order (C).measure _ _).1
  let π₀ : (OutgoingBoundary x d n × ℝ) → (C).Base := pi
  have hπ : AEMeasurable π₀ μ :=
    (P043PhysicalCylinderProjection.Outgoing.projection_continuous x d n).measurable.aemeasurable
  have hMap : (∫ y, f y ∂Measure.map π₀ μ) = ∫ y, f (π₀ y) ∂μ :=
    integral_map hπ hc.aestronglyMeasurable
  have hMeasure :
      (∫ y, f y ∂(C).measure) = ∫ y, f y ∂((n : ℝ≥0∞)⁻¹ • Measure.map π₀ μ) :=
    congrArg (fun ν : Measure (C).Base => ∫ y, f y ∂ν)
      (measure_normalization x d n hn S hS hAb anchor G D26 delta mu)
  have hScale :
      (∫ y, f y ∂((n : ℝ≥0∞)⁻¹ • Measure.map π₀ μ)) =
        (n : ℝ)⁻¹ * (∫ y, f y ∂Measure.map π₀ μ) := by
    rw [integral_smul_measure]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  have hf : (fun y => f (π₀ y)) = plusField[q, order, a.val, b.val] :=
    field_pullback x d n hn S hS hAb anchor G D26 delta mu q order a b
  have hPullback := congrArg (fun integrand036 : (OutgoingBoundary x d n × ℝ) → ℝ => ∫ y, integrand036 y ∂μ) hf
  have hRead :
      (∫ y, (plusField[q, order, a.val, b.val]) y ∂μ) =
        (RForm[q, order]).inner ((raw q) a.val) ((raw q) b.val) :=
    P053RefinedPairing.inner_readback x d S hS hAb anchor
      OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn) (outgoingCylinderData x d n hn) (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) μ q order a.val b.val
  exact hMeasure.trans (hScale.trans
    (congrArg (fun r : ℝ => (n : ℝ)⁻¹ * r) (hMap.trans (hPullback.trans hRead))))

/-- Same original alternating factor, with no second finite-cover factor. -/
theorem physical_inner (q order : ℕ) (a b : Raw q) :
    (Nat.factorial q : ℝ)⁻¹ * (QForm[q, order]).inner
      (ordered x d n hn S hS hAb anchor G D26 delta mu q a)
      (ordered x d n hn S hS hAb anchor G D26 delta mu q b) =
      (P053E29Cap.auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G .outgoingCylinder q order).inner a b := by
  rw [ordered_inner x d n hn S hS hAb anchor G D26 delta mu q order a b]
  unfold P053E29Cap.auxiliaryUnweightedForm
  rw [P053.PhysicalQuotientPairing.scalePullback_inner]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  change (Nat.factorial q : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (RForm[q, order]).inner ((raw q) a.val) ((raw q) b.val)) =
    ((n : ℝ)⁻¹ * (Nat.factorial q : ℝ)⁻¹) * (RForm[q, order]).inner ((raw q) a.val) ((raw q) b.val)
  ring

#print axioms pairing
#print axioms field_pullback
#print axioms measure_normalization
#print axioms ordered_inner
#print axioms physical_inner
end Outgoing

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderPairing
