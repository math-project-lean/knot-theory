import P053E29AuxiliaryGeometry
import P053RawAtlasScalarDescent
import P053PhysicalPreInner

/-! Construct the original four auxiliary unweighted finite-jet forms on
their actual global signed compact cores.  Raw chart orientation and a
global compact partition are unnecessary for this scalar norm. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option maxErrors 3
open Set Function MeasureTheory Filter Manifold
open scoped ContDiff Topology BigOperators Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open GG41Original GG41Product P037OriginalFlat P037ActualNative
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037IncomingAuxiliary
open Geometry.GG41IncomingMeasure Geometry.GG41IncomingPhysicalMeasure
open Geometry.GG41OutgoingPhysicalMeasure Geometry.GG41CollarMeasure
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativeEuclideanL2

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor) (part : AuxiliaryComponent)

local notation "A" => atlas x d S hS anchor hn G part
local notation "V" => fibres x d S hS hAb anchor hn G part
local notation "B" => adjoint x d S hS hAb anchor hn G part
local notation "g" => metric x d S hS anchor hn G part
local notation "C" => connection x d S hS hAb anchor hn G part
local notation "hC" => connection_coefficient_smooth x d S hS hAb anchor hn G part
local notation "hΓ" => connection_christoffel_smooth x d S hS hAb anchor hn G part

/-- Completeness of the existing literal pairwise chart overlaps. -/
theorem rawAtlas_liftComplete : P053.RawAtlasScalarDescent.LiftComplete A := by
  cases part with
  | outgoingCap =>
      letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor G
      exact P053.RawAtlasScalarDescent.liftComplete_of_diffeomorphicCover (𝓡 4)
        (outgoingMatchedCharts x d S hS anchor hn G)
        (P037OutgoingAtlas.charts_cover x d n hn S anchor G)
  | incomingCap =>
      letI := P037IncomingShort.chartedSpace x d G.gamma G.gamma_pos G.gamma_lt_width.le
      exact P053.RawAtlasScalarDescent.liftComplete_of_diffeomorphicCover (𝓡 4)
        (incomingMatchedCharts x d S anchor hn G)
        (P037IncomingShort.charts_cover x d G.gamma G.gamma_pos G.gamma_lt_width.le)
  | outgoingCylinder =>
      letI := outgoingBoundaryChartedSpace x d n hn
      exact P053.RawAtlasScalarDescent.liftComplete_of_diffeomorphicCover OutgoingNativeProductModel
        (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn)
  | incomingCylinder =>
      exact P053.RawAtlasScalarDescent.liftComplete_of_diffeomorphicCover SphereTimeModel
        incomingCylinderChartE4 incomingCylinderCharts_cover

theorem auxiliary_covariant_is_operator {q : ℕ} (i : (A).Chart)
    (s : (A).Model → NativeOrdered (A).dimension q (V i)) (z : (A).Model) :
    orderedCovariantTensor C i s z = orderedFlatDerivative x d S hS hAb anchor A g i s z := by
  ext a
  unfold orderedFlatDerivative P026NativeTensorOperator.operator
  rw [orderedCovariantTensor_apply, P026TensorAllSlots.derivative_apply,
    tangentSlotDifferential_apply]
  rfl

/-- The original P037 flat coefficient connection and actual LC derivative
provide the primitive I02 covariance. No higher-jet law is a new input. -/
theorem auxiliary_firstArrow : ActualFirstCovariantArrowLaw B C := by
  intro r f hs hf a z hz v
  let Rr := nativeOrdered x d S hS hAb anchor A r
  let Rr1 := nativeOrdered x d S hS hAb anchor A (r+1)
  have hread : ∀ y ∈ (A).arrowDomain a,
      f ((A).targetChart a) ((A).arrow a y) = Rr.overlap a y (f ((A).sourceChart a) y) := by
    intro y hy
    apply ContinuousMultilinearMap.ext
    intro w
    rw [Rr.overlap_apply a y hy]
    have hh := hf a y hy (fun j => ((A).derivative a y).symm (w j))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hh
  have hd := orderedFlatDerivative_arrow x d S hS hAb anchor A g a z hz
    (f ((A).sourceChart a)) (f ((A).targetChart a)) (hs _) (hs _) hread
  rw [← auxiliary_covariant_is_operator x d S hS hAb anchor hn G part,
    ← auxiliary_covariant_is_operator x d S hS hAb anchor hn G part] at hd
  have hv := congrArg (fun t => t (fun j => (A).derivative a z (v j))) hd
  rw [Rr1.overlap_apply a z hz] at hv
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hv

local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩

scoped instance nativeMeasurable : MeasurableSpace (Carrier x d hn part) := by
  cases part with
  | outgoingCap => exact borel _
  | incomingCap => exact borel _
  | outgoingCylinder => exact inferInstanceAs (MeasurableSpace (OutgoingBoundary x d n × ℝ))
  | incomingCylinder => exact inferInstanceAs (MeasurableSpace (UnitS3 × ℝ))

scoped instance nativeBorel : BorelSpace (Carrier x d hn part) := by
  cases part with
  | outgoingCap => exact ⟨rfl⟩
  | incomingCap => exact ⟨rfl⟩
  | outgoingCylinder => exact inferInstanceAs (BorelSpace (OutgoingBoundary x d n × ℝ))
  | incomingCylinder => exact inferInstanceAs (BorelSpace (UnitS3 × ℝ))

/-- The exact upstairs measures before the single global finite-cover factor. -/
def nativeMeasure : Measure (Carrier x d hn part) := by
  cases part with
  | outgoingCap => exact actualGG40NativeSeamMeasure x d n hn S anchor G
  | incomingCap => exact P037IncomingMeasure.nativeMeasure x d n hn S hS
  | outgoingCylinder => exact (sameOutgoingBoundaryMeasure x d n S hn anchor G).prod (volume : Measure ℝ)
  | incomingCylinder => exact (incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)

theorem physicalMeasure_eq_normalized_native :
    physicalMeasure x d S hS anchor hn G part =
      P053.PhysicalQuotientPairing.normalizedMeasure (physicalProjection x d hn part)
        (nativeMeasure x d S hS anchor hn G part) (n : ℝ≥0∞)⁻¹ := by
  cases part with
  | outgoingCap => rfl
  | incomingCap => rfl
  | outgoingCylinder =>
      letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor G
      exact Geometry.GG41ProductMeasure.normalizedCoverMeasure_prod n
        (outgoingBoundaryPhysicalProjection x d n) (sameOutgoingBoundaryMeasure x d n S hn anchor G)
        ((continuous_snd.comp continuous_subtype_val).measurable)
  | incomingCylinder =>
      letI := incomingBoundaryMeasure_finite x d S hS hn
      exact Geometry.GG41ProductMeasure.normalizedCoverMeasure_prod n
        (incomingNativeSphereMap n) (incomingBoundaryMeasure x d S hS hn)
        (incomingNativeSphereMap n).continuous.measurable

theorem nativeMeasure_finiteOnCompacts :
    IsFiniteMeasureOnCompacts (nativeMeasure x d S hS anchor hn G part) := by
  cases part with
  | outgoingCap =>
      exact ⟨fun K hK => actualGG40NativeSeamMeasure_compact_finite x d n hn S anchor G K hK⟩
  | incomingCap =>
      exact P037IncomingMeasure.nativeMeasure_finiteOnCompacts x d n hn S anchor G hS
  | outgoingCylinder =>
      letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor G
      change IsFiniteMeasureOnCompacts ((sameOutgoingBoundaryMeasure x d n S hn anchor G).prod (volume : Measure ℝ))
      infer_instance
  | incomingCylinder =>
      letI := incomingBoundaryMeasure_finite x d S hS hn
      change IsFiniteMeasureOnCompacts ((incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ))
      infer_instance

local instance nativeFinite : IsFiniteMeasureOnCompacts (nativeMeasure x d S hS anchor hn G part) :=
  nativeMeasure_finiteOnCompacts x d S hS anchor hn G part

local notation "L" => rawAtlas_liftComplete x d S hS anchor hn G part
local notation "hCov" => auxiliary_firstArrow x d S hS hAb anchor hn G part
local notation "μ" => nativeMeasure x d S hS anchor hn G part

/-- All covariant slots, evaluated on the actual original signed core. -/
def nativePairingField (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G part q) : Carrier x d hn part → ℝ :=
  fun p => (Nat.factorial q : ℝ)⁻¹ *
    P053.RawAtlasScalarDescent.globalJetPairingField L C g hC hΓ hCov m μ
      (orderedReadout x d S hS hAb anchor D26 hn G part q a)
      (orderedReadout x d S hS hAb anchor D26 hn G part q b) p

theorem nativePairingField_read (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G part q)
    (i : (A).Chart) (z : (A).Model) (hz : z ∈ (A).domain i) :
    nativePairingField x d S hS hAb anchor D26 hn G part q m a b ((A).projection i z) =
      nativePhysicalPairing x d S hS hAb anchor D26 hn G part q m a b i z := by
  unfold nativePairingField nativePhysicalPairing
  rw [P053.RawAtlasScalarDescent.globalJetPairingField_read L C g hC hΓ hCov m μ _ _ i z hz]

theorem nativePairingField_continuous (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G part q) :
    Continuous (nativePairingField x d S hS hAb anchor D26 hn G part q m a b) :=
  continuous_const.mul (P053.RawAtlasScalarDescent.globalJetPairingField_spec
    L C g hC hΓ hCov m μ
    (orderedReadout x d S hS hAb anchor D26 hn G part q a)
    (orderedReadout x d S hS hAb anchor D26 hn G part q b)).1

theorem nativePairingField_integrable (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G part q) :
    Integrable (nativePairingField x d S hS hAb anchor D26 hn G part q m a b) μ :=
  (P053.RawAtlasScalarDescent.globalJetPairingField_spec
    L C g hC hΓ hCov m μ
    (orderedReadout x d S hS hAb anchor D26 hn G part q a)
    (orderedReadout x d S hS hAb anchor D26 hn G part q b)).2.2.1.const_mul _

def auxiliaryUnweightedForm (q m : ℕ) :
    PreInnerProductSpace.Core ℝ (Core x d S hS hAb anchor D26 hn G part q) :=
  P053.PhysicalQuotientPairing.scalePullback
    ((n : ℝ≥0∞)⁻¹ * (Nat.factorial q : ℝ≥0∞)⁻¹)
    (P053.RawAtlasScalarDescent.globalFiniteJetPreInner L C g hC hΓ hCov m μ)
    (orderedReadout x d S hS hAb anchor D26 hn G part q)

theorem auxiliaryUnweightedForm_inner_native (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G part q) :
    (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q m).inner a b =
      (n : ℝ)⁻¹ * ∫ p, nativePairingField x d S hS hAb anchor D26 hn G part q m a b p ∂μ := by
  unfold auxiliaryUnweightedForm nativePairingField
  rw [P053.PhysicalQuotientPairing.scalePullback_inner, integral_const_mul]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [mul_assoc]
  rfl

theorem auxiliaryUnweightedForm_order_mono (q lo hi : ℕ) (hle : lo ≤ hi)
    (a : Core x d S hS hAb anchor D26 hn G part q) :
    (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q lo).inner a a ≤
      (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q hi).inner a a := by
  rw [auxiliaryUnweightedForm_inner_native,auxiliaryUnweightedForm_inner_native]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg n))
  apply integral_mono
    (nativePairingField_integrable x d S hS hAb anchor D26 hn G part q lo a a)
    (nativePairingField_integrable x d S hS hAb anchor D26 hn G part q hi a a)
  intro p
  obtain ⟨i,z,hz,rfl⟩ := (A).covers p
  rw [nativePairingField_read x d S hS hAb anchor D26 hn G part q lo a a i z hz,
    nativePairingField_read x d S hS hAb anchor D26 hn G part q hi a a i z hz]
  exact mul_le_mul_of_nonneg_left
    (P053.NativeOrder.jetPairing_order_le (ordered x d S hS hAb anchor hn G part q) C g
      lo hi hle (orderedReadout x d S hS hAb anchor D26 hn G part q a) i z hz)
    (inv_nonneg.mpr (Nat.cast_nonneg (Nat.factorial q)))

def auxiliaryOrderMap (q lo hi : ℕ) (hle : lo ≤ hi) :
    completedCore (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q hi) →L[ℝ]
      completedCore (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q lo) :=
  NativeSobolevInclusions.completionOrderMap _ _
    (auxiliaryUnweightedForm_order_mono x d S hS hAb anchor D26 hn G part q lo hi hle)

theorem auxiliaryOrderMap_core (q lo hi : ℕ) (hle : lo ≤ hi)
    (a : Core x d S hS hAb anchor D26 hn G part q) :
    auxiliaryOrderMap x d S hS hAb anchor D26 hn G part q lo hi hle
      (coreInsertion (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q hi) a) =
      coreInsertion (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q lo) a :=
  NativeSobolevInclusions.completionOrderMap_core _ _ _ a

theorem auxiliaryOrderMap_contraction (q lo hi : ℕ) (hle : lo ≤ hi)
    (a : completedCore (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q hi)) :
    ‖auxiliaryOrderMap x d S hS hAb anchor D26 hn G part q lo hi hle a‖ ≤ ‖a‖ :=
  NativeSobolevInclusions.completionOrderMap_contraction _ _ _ a

#print axioms rawAtlas_liftComplete
#print axioms auxiliary_firstArrow
#print axioms physicalMeasure_eq_normalized_native
#print axioms nativeMeasure_finiteOnCompacts
#print axioms nativePairingField_read
#print axioms auxiliaryUnweightedForm_inner_native
#print axioms auxiliaryOrderMap_core
#print axioms auxiliaryOrderMap_contraction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
