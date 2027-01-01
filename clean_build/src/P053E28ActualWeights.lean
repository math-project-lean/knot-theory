import P053E28Weighted
import P037ActualBandDiffeomorphs
import P037N01Weight
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.PhysicalPositiveCore

/-! The original common-band clock and weight suppliers, connected to the
same native product charts used by E28. The raw clock is 2+s and the
auxiliary outward clock is -s. This file does not construct a global cap
extension or any of the remaining N01 Sobolev/rotation data. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ActualWeights
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product P037ActualNative P037OrientedCharts
open P037OriginalProduct P037BandMaps P037BandPoints P037OpenPartial
open P053E28Weighted P053E28ProductFrames P038Geometry I07FirstOrderTransport

section Clock
variable {Y : Type*}

/-- The original outward exponential, in its own outward time variable. -/
def outwardRho (δ : ℝ) (p : Y × ℝ) : ℝ := Real.exp (-δ*p.2)

/-- The same outward exponential pulled back to the original raw clock. -/
def rawOutwardRho (δ : ℝ) (p : Y × ℝ) : ℝ := outwardRho δ (p.1,2-p.2)

theorem rawOutwardRho_positive (δ : ℝ) (p : Y × ℝ) :
    0 < rawOutwardRho δ p := Real.exp_pos _

theorem rawOutwardRho_weight (δ : ℝ) (p : Y × ℝ) :
    rawOutwardRho δ p = Real.exp (-2*δ) * P037N01Weight.weight δ p := by
  change Real.exp (-δ*(2-p.2)) = Real.exp (-2*δ) * Real.exp (δ*p.2)
  rw [← Real.exp_add]
  congr 1
  ring

theorem weight_rawOutwardRho (δ : ℝ) (p : Y × ℝ) :
    P037N01Weight.weight δ p = Real.exp (2*δ) * rawOutwardRho δ p := by
  change Real.exp (δ*p.2) = Real.exp (2*δ) * Real.exp (-δ*(2-p.2))
  rw [← Real.exp_add]
  congr 1
  ring

variable [TopologicalSpace Y] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H Y]
  (I : ModelWithCorners ℝ E H) (γ : ℝ) (hγ : 0 < γ)

/-- The original named postings supply both signs and the additive offset. -/
theorem original_band_clock (p : Y × BandOffset γ) :
    (bandToCylinder I γ hγ p).2 = 2-(bandToSigned I γ hγ p).2.val := by
  rw [bandToCylinder_value,bandToSigned_value]
  change 2+p.2.val = 2-(-p.2.val)
  ring

theorem original_band_N01_weight (δ : ℝ) (p : Y × BandOffset γ) :
    P037N01Weight.weight δ (bandToCylinder I γ hγ p) =
      Real.exp (2*δ) * Real.exp (-δ*(bandToSigned I γ hγ p).2.val) := by
  rw [bandToCylinder_value,bandToSigned_value]
  change Real.exp (δ*(2+p.2.val)) = Real.exp (2*δ) * Real.exp (-δ*(-p.2.val))
  rw [← Real.exp_add]
  congr 1
  ring

variable [IsManifold I ∞ Y]

theorem original_signed_band_rho (δ : ℝ)
    (q : Y × Geometry.GG40OutgoingAuxiliary.gg40SignedTailTime γ)
    (hq : q ∈ (signedBandToCylinder I γ hγ).source) :
    rawOutwardRho δ (signedBandToCylinder I γ hγ q) = Real.exp (-δ*q.2.val) := by
  rw [signedBandToCylinder_value I γ hγ q hq]
  change Real.exp (-δ*(2-(2-q.2.val))) = _
  congr 1
  ring
end Clock

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

local notation "inA" => P037ProductOriented.incomingCylinderAtlas
local notation "outA" => P037ProductOriented.outgoingCylinderAtlas x d n hn

section IncomingBand
/-- The literal N01 expression on the actual original same-B incoming map.
That map is the incomingMap field of GG42Data.ofSameWitness. -/
def incomingCapWeight (δ : ℝ) (p : P037IncomingAuxiliary.ActualIncomingNativeCap x d) : ℝ :=
  P037N01Weight.weight δ (incomingCapCylinder x d n hn S anchor B p)

theorem incoming_cap_weight_matching (δ : ℝ) (p : UnitS3 × BandOffset B.gamma) :
    incomingCapWeight x d n hn S anchor B δ (incomingCapPoint x d n hn S anchor B p) =
      Real.exp (δ*(2+p.2.val)) := by
  unfold incomingCapWeight
  rw [incomingCapCylinder_value]
  rfl

theorem incoming_cap_weight_outward (δ : ℝ) (p : UnitS3 × BandOffset B.gamma) :
    incomingCapWeight x d n hn S anchor B δ (incomingCapPoint x d n hn S anchor B p) =
      Real.exp (2*δ) * Real.exp (-δ*(bandToSigned (𝓡 3) B.gamma B.gamma_pos p).2.val) := by
  rw [incoming_cap_weight_matching,bandToSigned_value]
  change Real.exp (δ*(2+p.2.val)) = Real.exp (2*δ) * Real.exp (-δ*(-p.2.val))
  rw [← Real.exp_add]
  congr 1
  ring

local notation "inCharts" => P037OrientedGeometry.charts SphereTimeModel
  incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData

theorem incoming_original_band_chart_exists (p : UnitS3 × BandOffset B.gamma) :
    ∃ a, (p.1,2+p.2.val) ∈ (inCharts a).source :=
  P037OrientedGeometry.charts_cover SphereTimeModel incomingCylinderChartE4
    P037ProductCalibration.incomingCylinderData incomingCylinderCharts_cover _

/-- Both sides evaluate at the same original band point; the native inverse
chart is used directly, including its original orientation refinement. -/
theorem incoming_native_N01_matching (δ : ℝ) (p : UnitS3 × BandOffset B.gamma)
    (a : (IncomingChartIndex × ℝ) × Bool)
    (hp : (p.1,2+p.2.val) ∈ (inCharts a).source) :
    incomingWeight δ (a.1.1,a.2) a.1.2 (inCharts a (p.1,2+p.2.val)) =
      incomingCapWeight x d n hn S anchor B δ (incomingCapPoint x d n hn S anchor B p) := by
  change Real.exp (δ*((inCharts a).symm (inCharts a (p.1,2+p.2.val))).2) = _
  exact (congrArg (fun q : UnitS3 × ℝ => Real.exp (δ*q.2))
    ((inCharts a).left_inv hp)).trans
      (incoming_cap_weight_matching x d n hn S anchor B δ p).symm

end IncomingBand

section OutgoingBand
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
/-- The literal N01 expression on the actual original same-B outgoing map. -/
def outgoingCapWeight (δ : ℝ)
    (p : GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryNativeCap x d n hn) : ℝ :=
  P037N01Weight.weight δ (outgoingCapCylinder x d n hn S anchor B hS p)

theorem outgoing_cap_weight_matching (δ : ℝ) (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    outgoingCapWeight x d n hn S hS anchor B δ (outgoingCapPoint x d n hn S anchor B p) =
      Real.exp (δ*(2+p.2.val)) := by
  unfold outgoingCapWeight
  rw [outgoingCapCylinder_value]
  rfl

theorem outgoing_cap_weight_outward (δ : ℝ) (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    outgoingCapWeight x d n hn S hS anchor B δ (outgoingCapPoint x d n hn S anchor B p) =
      Real.exp (2*δ) * Real.exp (-δ*(bandToSigned 𝓘(ℝ,BoundaryCoord) B.gamma B.gamma_pos p).2.val) := by
  rw [outgoing_cap_weight_matching,bandToSigned_value]
  change Real.exp (δ*(2+p.2.val)) = Real.exp (2*δ) * Real.exp (-δ*(-p.2.val))
  rw [← Real.exp_add]
  congr 1
  ring

local notation "outCharts" => P037OrientedGeometry.charts OutgoingNativeProductModel
  (outgoingCylinderChartE4 x d n hn) (P037ProductCalibration.outgoingCylinderData x d n hn)

theorem outgoing_original_band_chart_exists (p : OutgoingBoundary x d n × BandOffset B.gamma) :
    ∃ a, (p.1,2+p.2.val) ∈ (outCharts a).source :=
  P037OrientedGeometry.charts_cover OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    (P037ProductCalibration.outgoingCylinderData x d n hn) (outgoingCylinderCharts_cover x d hn) _

theorem outgoing_native_N01_matching (δ : ℝ) (p : OutgoingBoundary x d n × BandOffset B.gamma)
    (a : (OutgoingChartIndex x d n hn × ℝ) × Bool)
    (hp : (p.1,2+p.2.val) ∈ (outCharts a).source) :
    outgoingWeight x d n hn δ (a.1.1,a.2) a.1.2 (outCharts a (p.1,2+p.2.val)) =
      outgoingCapWeight x d n hn S hS anchor B δ (outgoingCapPoint x d n hn S anchor B p) := by
  change Real.exp (δ*((outCharts a).symm (outCharts a (p.1,2+p.2.val))).2) = _
  exact (congrArg (fun q : OutgoingBoundary x d n × ℝ => Real.exp (δ*q.2))
    ((outCharts a).left_inv hp)).trans
      (outgoing_cap_weight_matching x d n hn S hS anchor B δ p).symm

end OutgoingBand

section NativeRho

/-- The actual outward weight in the positive native incoming chart. -/
def incomingRho (δ : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) : ℝ :=
  rawOutwardRho δ ((inA).projection ((ia.1,a),ia.2) z)

theorem incoming_rho_profile (δ : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) :
    incomingRho δ ia a = affineWeight (timeLinear ia.2) (a+2) δ := by
  funext z
  change Real.exp (-δ*(2-(timeLinear ia.2 z-a))) = Real.exp (δ*(timeLinear ia.2 z-(a+2)))
  congr 1
  ring

theorem incoming_rho_N01_offset (δ : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) :
    incomingWeight δ ia a z = Real.exp (2*δ) * incomingRho δ ia a z :=
  weight_rawOutwardRho δ _

theorem incoming_rho_smooth (δ : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) :
    ContDiff ℝ ∞ (incomingRho δ ia a) := by
  rw [incoming_rho_profile]
  exact affineWeight_smooth (timeLinear ia.2) (a+2) δ

theorem incoming_rho_logDerivative (δ : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ)
    (j : Fin 4) (z : E4) :
    (incomingRho δ ia a z)⁻¹ * I07FirstOrderTransport.coordinateDerivative (incomingRho δ ia a) j z =
      δ * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
  rw [incoming_rho_profile]
  exact affineWeight_logDerivative (timeLinear ia.2) (a+2) δ j z

def incomingOutwardZero (δ : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  P046.SymbolFourier.clmMatrix (P046.WeightConjugation.zero
    (incomingCoefficient x d n hn S hS hAb anchor ia a)
    (incomingZeroCoefficient x d n hn S hS hAb anchor ia a) (incomingRho δ ia a) z)

/-- The exact outward conjugated matrix equals the matrix used by the
same stationary E27 profile, with +delta in the original raw clock. -/
theorem incoming_outward_zero_eq (δ : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) :
    incomingOutwardZero x d n hn S hS hAb anchor δ ia a =
      incomingWeightedZero x d n hn S hS hAb anchor δ ia a := by
  funext z
  unfold incomingOutwardZero incomingWeightedZero P046.WeightConjugation.zero
  simp only [incoming_rho_logDerivative,incoming_weight_logDerivative]

theorem incoming_outward_zero_translate (δ : ℝ) (ia : IncomingChartIndex × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) :
    incomingOutwardZero x d n hn S hS hAb anchor δ ia a z =
      incomingOutwardZero x d n hn S hS hAb anchor δ ia b z := by
  rw [incoming_outward_zero_eq,incoming_outward_zero_eq]
  exact incoming_weighted_zero_translate x d n hn S hS hAb anchor δ ia a b z hz

/-- A genuine BaseWeight on this exact original product atlas. Its value
is the named N01 product exponential, not a new cap extension. -/
def incomingProductBaseWeight (δ : ℝ) : NativePositiveWeights.BaseWeight inA where
  val := P037N01Weight.weight δ
  pos := P037N01Weight.weight_positive δ
  smooth := fun i => (incoming_weight_smooth δ (i.1.1,i.2) i.1.2).contDiffOn

def incomingOutwardBaseWeight (δ : ℝ) : NativePositiveWeights.BaseWeight inA where
  val := rawOutwardRho δ
  pos := rawOutwardRho_positive δ
  smooth := fun i => (incoming_rho_smooth δ (i.1.1,i.2) i.1.2).contDiffOn

def incomingOutwardAdjoint (δ : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4) : EuclideanSpace ℝ (Fin 12) :=
  incomingRho δ ia a z • P053E28MetricFrames.localizedAdjoint (A := inA)
    (P037ProductOriented.incomingCylinderMetric x d n hn S hS)
    (P037OriginalFlat.nativeCoefficients x d S hS hAb anchor inA)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (incomingConnection x d n hn S hS hAb anchor) ((ia.1,a),ia.2)
    (fun y => (incomingRho δ ia a y)⁻¹ • v y) z

theorem incoming_outward_adjoint_coefficients (δ : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4)
    (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) (hv : DifferentiableAt ℝ v z) :
    incomingOutwardAdjoint x d n hn S hS hAb anchor δ ia a v z =
      P046.Composition.realDifferential (incomingRealLeading x d n hn S hS hAb anchor ia a)
        (incomingWeightedZero x d n hn S hS hAb anchor δ ia a) v z := by
  have hφ : DifferentiableAt ℝ (incomingRho δ ia a) z :=
    ((incoming_rho_smooth δ ia a).differentiable (by simp)).differentiableAt
  have hne : incomingRho δ ia a z ≠ 0 := Real.exp_ne_zero _
  have hwv : DifferentiableAt ℝ (fun y => (incomingRho δ ia a y)⁻¹ • v y) z :=
    (hφ.inv hne).smul hv
  have hc := P053E28MetricFrames.localizedAdjoint_coefficients
    (A := inA) (P037ProductOriented.incomingCylinderMetric x d n hn S hS)
    (P037OriginalFlat.nativeCoefficients x d S hS hAb anchor inA)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (incomingConnection x d n hn S hS hAb anchor) ((ia.1,a),ia.2)
    (fun y => (incomingRho δ ia a y)⁻¹ • v y) z hz hwv
  have hcoef : P053E28MetricFrames.localizedAdjoint
      (A := inA) (P037ProductOriented.incomingCylinderMetric x d n hn S hS)
      (P037OriginalFlat.nativeCoefficients x d S hS hAb anchor inA)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (incomingConnection x d n hn S hS hAb anchor) ((ia.1,a),ia.2)
      (fun y => (incomingRho δ ia a y)⁻¹ • v y) z =
      differential (incomingCoefficient x d n hn S hS hAb anchor ia a)
        (incomingZeroCoefficient x d n hn S hS hAb anchor ia a)
        (fun y => (incomingRho δ ia a y)⁻¹ • v y) z := by
    exact hc.trans (differential_standard_basis
      (incomingCoefficient x d n hn S hS hAb anchor ia a) (incomingZeroCoefficient x d n hn S hS hAb anchor ia a)
      (fun y => (incomingRho δ ia a y)⁻¹ • v y) z)
  have h := P046.WeightConjugation.differential_readback
    (incomingCoefficient x d n hn S hS hAb anchor ia a)
    (incomingZeroCoefficient x d n hn S hS hAb anchor ia a) (incomingRho δ ia a) v z hφ hne hv
  have hmatrix : incomingRho δ ia a z •
      differential (incomingCoefficient x d n hn S hS hAb anchor ia a)
        (incomingZeroCoefficient x d n hn S hS hAb anchor ia a)
        (fun y => (incomingRho δ ia a y)⁻¹ • v y) z =
      P046.Composition.realDifferential (incomingRealLeading x d n hn S hS hAb anchor ia a)
        (incomingOutwardZero x d n hn S hS hAb anchor δ ia a) v z := by
    simpa only [differential,coordinateDerivative,P046.Composition.realDifferential,
      incomingRealLeading,incomingOutwardZero,P046.SymbolFourier.clmMatrix_action,
      EuclideanSpace.basisFun_apply,incomingCoefficient,incomingZeroCoefficient] using h
  exact ((congrArg (fun w : EuclideanSpace ℝ (Fin 12) =>
      incomingRho δ ia a z • w) hcoef).trans hmatrix).trans
    (congrArg (fun Z : E4 → Matrix (Fin 12) (Fin 12) ℝ =>
      P046.Composition.realDifferential (incomingRealLeading x d n hn S hS hAb anchor ia a) Z v z)
      (incoming_outward_zero_eq x d n hn S hS hAb anchor δ ia a))

/-- The actual outward weight in the positive native outgoing chart. -/
def outgoingRho (δ : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) : ℝ :=
  rawOutwardRho δ ((outA).projection ((ia.1,a),ia.2) z)

theorem outgoing_rho_profile (δ : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) :
    outgoingRho x d n hn δ ia a = affineWeight (timeLinear ia.2) (a+2) δ := by
  funext z
  change Real.exp (-δ*(2-(timeLinear ia.2 z-a))) = Real.exp (δ*(timeLinear ia.2 z-(a+2)))
  congr 1
  ring

theorem outgoing_rho_N01_offset (δ : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) :
    outgoingWeight x d n hn δ ia a z = Real.exp (2*δ) * outgoingRho x d n hn δ ia a z :=
  weight_rawOutwardRho δ _

theorem outgoing_rho_smooth (δ : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) :
    ContDiff ℝ ∞ (outgoingRho x d n hn δ ia a) := by
  rw [outgoing_rho_profile]
  exact affineWeight_smooth (timeLinear ia.2) (a+2) δ

theorem outgoing_rho_logDerivative (δ : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ)
    (j : Fin 4) (z : E4) :
    (outgoingRho x d n hn δ ia a z)⁻¹ * I07FirstOrderTransport.coordinateDerivative (outgoingRho x d n hn δ ia a) j z =
      δ * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
  rw [outgoing_rho_profile]
  exact affineWeight_logDerivative (timeLinear ia.2) (a+2) δ j z

def outgoingOutwardZero (δ : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  P046.SymbolFourier.clmMatrix (P046.WeightConjugation.zero
    (outgoingCoefficient x d n hn S hS hAb anchor B ia a)
    (outgoingZeroCoefficient x d n hn S hS hAb anchor B ia a) (outgoingRho x d n hn δ ia a) z)

theorem outgoing_outward_zero_eq (δ : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) :
    outgoingOutwardZero x d n hn S hS hAb anchor B δ ia a =
      outgoingWeightedZero x d n hn S hS hAb anchor B δ ia a := by
  funext z
  unfold outgoingOutwardZero outgoingWeightedZero P046.WeightConjugation.zero
  simp only [outgoing_rho_logDerivative,outgoing_weight_logDerivative]

theorem outgoing_outward_zero_translate (δ : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) :
    outgoingOutwardZero x d n hn S hS hAb anchor B δ ia a z =
      outgoingOutwardZero x d n hn S hS hAb anchor B δ ia b z := by
  rw [outgoing_outward_zero_eq,outgoing_outward_zero_eq]
  exact outgoing_weighted_zero_translate x d n hn S hS hAb anchor B δ ia a b z hz

def outgoingProductBaseWeight (δ : ℝ) : NativePositiveWeights.BaseWeight outA where
  val := P037N01Weight.weight δ
  pos := P037N01Weight.weight_positive δ
  smooth := fun i => (outgoing_weight_smooth x d n hn δ (i.1.1,i.2) i.1.2).contDiffOn

def outgoingOutwardBaseWeight (δ : ℝ) : NativePositiveWeights.BaseWeight outA where
  val := rawOutwardRho δ
  pos := rawOutwardRho_positive δ
  smooth := fun i => (outgoing_rho_smooth x d n hn δ (i.1.1,i.2) i.1.2).contDiffOn

def outgoingOutwardAdjoint (δ : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4) : EuclideanSpace ℝ (Fin 12) :=
  outgoingRho x d n hn δ ia a z • P053E28MetricFrames.localizedAdjoint (A := outA)
    (P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B)
    (P037OriginalFlat.nativeCoefficients x d S hS hAb anchor outA)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (outgoingConnection x d n hn S hS hAb anchor B) ((ia.1,a),ia.2)
    (fun y => (outgoingRho x d n hn δ ia a y)⁻¹ • v y) z

theorem outgoing_outward_adjoint_coefficients (δ : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4)
    (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) (hv : DifferentiableAt ℝ v z) :
    outgoingOutwardAdjoint x d n hn S hS hAb anchor B δ ia a v z =
      P046.Composition.realDifferential (outgoingRealLeading x d n hn S hS hAb anchor B ia a)
        (outgoingWeightedZero x d n hn S hS hAb anchor B δ ia a) v z := by
  have hφ : DifferentiableAt ℝ (outgoingRho x d n hn δ ia a) z :=
    ((outgoing_rho_smooth x d n hn δ ia a).differentiable (by simp)).differentiableAt
  have hne : outgoingRho x d n hn δ ia a z ≠ 0 := Real.exp_ne_zero _
  have hwv : DifferentiableAt ℝ (fun y => (outgoingRho x d n hn δ ia a y)⁻¹ • v y) z :=
    (hφ.inv hne).smul hv
  have hc := P053E28MetricFrames.localizedAdjoint_coefficients
    (A := outA) (P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B)
    (P037OriginalFlat.nativeCoefficients x d S hS hAb anchor outA)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (outgoingConnection x d n hn S hS hAb anchor B) ((ia.1,a),ia.2)
    (fun y => (outgoingRho x d n hn δ ia a y)⁻¹ • v y) z hz hwv
  have hcoef : P053E28MetricFrames.localizedAdjoint
      (A := outA) (P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B)
      (P037OriginalFlat.nativeCoefficients x d S hS hAb anchor outA)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (outgoingConnection x d n hn S hS hAb anchor B) ((ia.1,a),ia.2)
      (fun y => (outgoingRho x d n hn δ ia a y)⁻¹ • v y) z =
      differential (outgoingCoefficient x d n hn S hS hAb anchor B ia a)
        (outgoingZeroCoefficient x d n hn S hS hAb anchor B ia a)
        (fun y => (outgoingRho x d n hn δ ia a y)⁻¹ • v y) z := by
    exact hc.trans (differential_standard_basis
      (outgoingCoefficient x d n hn S hS hAb anchor B ia a) (outgoingZeroCoefficient x d n hn S hS hAb anchor B ia a)
      (fun y => (outgoingRho x d n hn δ ia a y)⁻¹ • v y) z)
  have h := P046.WeightConjugation.differential_readback
    (outgoingCoefficient x d n hn S hS hAb anchor B ia a)
    (outgoingZeroCoefficient x d n hn S hS hAb anchor B ia a) (outgoingRho x d n hn δ ia a) v z hφ hne hv
  have hmatrix : outgoingRho x d n hn δ ia a z •
      differential (outgoingCoefficient x d n hn S hS hAb anchor B ia a)
        (outgoingZeroCoefficient x d n hn S hS hAb anchor B ia a)
        (fun y => (outgoingRho x d n hn δ ia a y)⁻¹ • v y) z =
      P046.Composition.realDifferential (outgoingRealLeading x d n hn S hS hAb anchor B ia a)
        (outgoingOutwardZero x d n hn S hS hAb anchor B δ ia a) v z := by
    simpa only [differential,coordinateDerivative,P046.Composition.realDifferential,
      outgoingRealLeading,outgoingOutwardZero,P046.SymbolFourier.clmMatrix_action,
      EuclideanSpace.basisFun_apply,outgoingCoefficient,outgoingZeroCoefficient] using h
  exact ((congrArg (fun w : EuclideanSpace ℝ (Fin 12) =>
      outgoingRho x d n hn δ ia a z • w) hcoef).trans hmatrix).trans
    (congrArg (fun Z : E4 → Matrix (Fin 12) (Fin 12) ℝ =>
      P046.Composition.realDifferential (outgoingRealLeading x d n hn S hS hAb anchor B ia a) Z v z)
      (outgoing_outward_zero_eq x d n hn S hS hAb anchor B δ ia a))

end NativeRho

#print axioms original_band_clock
#print axioms original_band_N01_weight
#print axioms original_signed_band_rho
#print axioms incoming_native_N01_matching
#print axioms outgoing_native_N01_matching
#print axioms incoming_outward_zero_eq
#print axioms outgoing_outward_zero_eq
#print axioms incoming_outward_adjoint_coefficients
#print axioms outgoing_outward_adjoint_coefficients

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ActualWeights
