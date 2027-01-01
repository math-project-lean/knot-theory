import P053E28Product
import P046WeightedCoefficients

attribute [local instance] Classical.propDecidable

/-! The literal original product weight, with both signs of the exponent.
The full native projection supplies time, including its orientation and
translation. Only its logarithmic derivative enters the conjugated operator;
the weight amplitude itself is never declared uniformly bounded. -/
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
open Set Function
open scoped ContDiff BigOperators Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28Weighted
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product P037ActualNative P037OrientedCharts P037OriginalProduct
open Geometry.GG41ProductMeasure
open Geometry.GG26CanonicalFibre Geometry.GG17 GG28Construction GG29Construction
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open P038Geometry P053E28ProductFrames P053E28ProductCutoffs P053E28ProductEllipticity
open P053E28ProductBudgets P053E28ActualCylinder P046.SymbolFourier I07FirstOrderTransport
open P053E28ProductUniform

/-- No coordinate sign is erased: this is the linear time part of the
actual inverse of the sign-refined original cylinder chart. -/
def timeLinear (sgn : Bool) : E4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ BoundaryCoord ℝ).comp
    (originalProductCoordinates.toContinuousLinearMap.comp
      (signEquiv (m := 4) sgn).symm.toContinuousLinearMap)

def affineWeight (L : E4 →L[ℝ] ℝ) (a lam : ℝ) (z : E4) : ℝ :=
  Real.exp (lam * (L z-a))

theorem affineWeight_smooth (L : E4 →L[ℝ] ℝ) (a lam : ℝ) :
    ContDiff ℝ ∞ (affineWeight L a lam) :=
  Real.contDiff_exp.comp (contDiff_const.mul (L.contDiff.sub contDiff_const))

theorem affineWeight_logDerivative (L : E4 →L[ℝ] ℝ) (a lam : ℝ)
    (j : Fin 4) (z : E4) :
    (affineWeight L a lam z)⁻¹ * coordinateDerivative (affineWeight L a lam) j z =
      lam * L (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
  have hd := (((L.hasFDerivAt (x := z)).sub_const a).const_mul lam).exp
  change HasFDerivAt (affineWeight L a lam)
    (affineWeight L a lam z • (lam • L)) z at hd
  rw [coordinateDerivative,hd.fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  have hne : affineWeight L a lam z ≠ 0 := Real.exp_ne_zero _
  rw [← mul_assoc,inv_mul_cancel₀ hne,one_mul]
  simp only [EuclideanSpace.basisFun_apply]

/-- The displayed orthonormal coordinate basis and the differential's
single-coordinate vectors are the same actual vectors. -/
theorem standard_basis_apply (j : Fin 4) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j = EuclideanSpace.single j 1 := by
  change EuclideanSpace.basisFun (Fin 4) ℝ j = EuclideanSpace.single j 1
  simp only [EuclideanSpace.basisFun_apply]

theorem differential_standard_basis
    (C : Fin 4 → E4 → EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12))
    (Z : E4 → EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12))
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4) :
    (∑ j : Fin 4, C j z (fderiv ℝ v z ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j))) +
        Z z (v z) = differential C Z v z := by
  apply congrArg (fun w : EuclideanSpace ℝ (Fin 12) => w + Z z (v z))
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun e : E4 => C j z (fderiv ℝ v z e)) (standard_basis_apply j)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (D : GG41OriginalSelection x d n S hn anchor)
local notation "inA" => P037ProductOriented.incomingCylinderAtlas
local notation "outA" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "inG" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "outG" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor D
local notation "V" => P037OriginalFlat.InitialFibre x d S hS hAb anchor
local notation "inB" => P037OriginalFlat.nativeCoefficients x d S hS hAb anchor inA
local notation "outB" => P037OriginalFlat.nativeCoefficients x d S hS hAb anchor outA
local notation "std" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

section incoming

/-- Literal exponential of the original physical product time. -/
def incomingWeight (lam : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) : ℝ :=
  Real.exp (lam * ((inA).projection ((ia.1,a),ia.2) z).2)

theorem incoming_time_readback (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) :
    ((inA).projection ((ia.1,a),ia.2) z).2 = timeLinear ia.2 z-a := rfl

theorem incoming_weight_profile (lam : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) :
    incomingWeight  lam ia a = affineWeight (timeLinear ia.2) a lam := rfl

theorem incoming_weight_smooth (lam : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) :
    ContDiff ℝ ∞ (incomingWeight  lam ia a) :=
  affineWeight_smooth (timeLinear ia.2) a lam

theorem incoming_weight_logDerivative (lam : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ)
    (j : Fin 4) (z : E4) :
    (incomingWeight  lam ia a z)⁻¹ * coordinateDerivative (incomingWeight  lam ia a) j z =
      lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j) :=
  affineWeight_logDerivative (timeLinear ia.2) a lam j z

def incomingWeightedZero (lam : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  clmMatrix (P046.WeightConjugation.zero
    (incomingCoefficient x d n hn S hS hAb anchor ia a) (incomingZeroCoefficient x d n hn S hS hAb anchor ia a)
    (incomingWeight  lam ia a) z)

theorem incoming_weighted_zero_expanded (lam : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) :
    incomingWeightedZero x d n hn S hS hAb anchor lam ia a z = incomingRealZero x d n hn S hS hAb anchor ia a z -
      ∑ j : Fin 4, (lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j)) •
        incomingRealLeading x d n hn S hS hAb anchor ia a j z := by
  change clmMatrixCLM ((incomingZeroCoefficient x d n hn S hS hAb anchor ia a z) -
    ∑ j, ((incomingWeight  lam ia a z)⁻¹ *
      coordinateDerivative (incomingWeight  lam ia a) j z) •
      incomingCoefficient x d n hn S hS hAb anchor ia a j z) = _
  rw [map_sub,map_sum]
  simp only [map_smul,incoming_weight_logDerivative]
  rfl

theorem incoming_weighted_zero_smooth (lam : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) :
    ContDiffOn ℝ ∞ (incomingWeightedZero x d n hn S hS hAb anchor lam ia a) ((inA).domain ((ia.1,a),ia.2)) := by
  have he : incomingWeightedZero x d n hn S hS hAb anchor lam ia a =
      fun z => incomingRealZero x d n hn S hS hAb anchor ia a z -
        ∑ j : Fin 4, (lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j)) •
          incomingRealLeading x d n hn S hS hAb anchor ia a j z :=
    funext (incoming_weighted_zero_expanded x d n hn S hS hAb anchor lam ia a)
  rw [he]
  apply (incoming_realZero_smooth x d n hn S hS hAb anchor ia a).sub
  apply ContDiffOn.sum
  intro j _
  exact (incoming_realLeading_smooth x d n hn S hS hAb anchor ia a j).const_smul
    (lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j))

theorem incoming_weighted_zero_translate (lam : ℝ) (ia : IncomingChartIndex × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) :
    incomingWeightedZero x d n hn S hS hAb anchor lam ia a z = incomingWeightedZero x d n hn S hS hAb anchor lam ia b z := by
  have hz0 := incoming_realZero_translate x d n hn S hS hAb anchor ia a b z hz
  have hlead :
      (∑ j : Fin 4, (lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j)) •
        incomingRealLeading x d n hn S hS hAb anchor ia a j z) =
      (∑ j : Fin 4, (lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j)) •
        incomingRealLeading x d n hn S hS hAb anchor ia b j z) := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun T : Matrix (Fin 12) (Fin 12) ℝ =>
      (lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j)) • T)
      (incoming_realLeading_translate x d n hn S hS hAb anchor ia a b j z hz)
  exact (incoming_weighted_zero_expanded x d n hn S hS hAb anchor lam ia a z).trans
    ((congrArg₂ (fun X Y : Matrix (Fin 12) (Fin 12) ℝ => X-Y) hz0 hlead).trans
      (incoming_weighted_zero_expanded x d n hn S hS hAb anchor lam ia b z).symm)

/-- The operator is the actual conjugation phi P-dagger phi-inverse of
that same product metric/connection/frame/density expression. -/
def incomingWeightedAdjoint (lam : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4) : EuclideanSpace ℝ (Fin 12) :=
  incomingWeight  lam ia a z • P053E28MetricFrames.localizedAdjoint (A := inA)
    inG inB std (incomingConnection x d n hn S hS hAb anchor) ((ia.1,a),ia.2)
    (fun y => (incomingWeight  lam ia a y)⁻¹ • v y) z

theorem incoming_weighted_adjoint_coefficients (lam : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4)
    (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) (hv : DifferentiableAt ℝ v z) :
    incomingWeightedAdjoint x d n hn S hS hAb anchor lam ia a v z =
      P046.Composition.realDifferential (incomingRealLeading x d n hn S hS hAb anchor ia a)
        (incomingWeightedZero x d n hn S hS hAb anchor lam ia a) v z := by
  have hφ : DifferentiableAt ℝ (incomingWeight  lam ia a) z :=
    ((incoming_weight_smooth  lam ia a).differentiable (by simp)).differentiableAt
  have hne : incomingWeight  lam ia a z ≠ 0 := Real.exp_ne_zero _
  have hwv : DifferentiableAt ℝ (fun y => (incomingWeight  lam ia a y)⁻¹ • v y) z :=
    (hφ.inv hne).smul hv
  have hc := P053E28MetricFrames.localizedAdjoint_coefficients
    (A := inA) inG inB std (incomingConnection x d n hn S hS hAb anchor) ((ia.1,a),ia.2)
    (fun y => (incomingWeight lam ia a y)⁻¹ • v y) z hz hwv
  have hcoef : P053E28MetricFrames.localizedAdjoint
      (A := inA) inG inB std (incomingConnection x d n hn S hS hAb anchor) ((ia.1,a),ia.2)
      (fun y => (incomingWeight lam ia a y)⁻¹ • v y) z =
      differential (incomingCoefficient x d n hn S hS hAb anchor ia a) (incomingZeroCoefficient x d n hn S hS hAb anchor ia a)
        (fun y => (incomingWeight lam ia a y)⁻¹ • v y) z := by
    exact hc.trans (differential_standard_basis
      (incomingCoefficient x d n hn S hS hAb anchor ia a) (incomingZeroCoefficient x d n hn S hS hAb anchor ia a)
      (fun y => (incomingWeight lam ia a y)⁻¹ • v y) z)
  have h := P046.WeightConjugation.differential_readback
    (incomingCoefficient x d n hn S hS hAb anchor ia a) (incomingZeroCoefficient x d n hn S hS hAb anchor ia a)
    (incomingWeight lam ia a) v z hφ hne hv
  apply (congrArg (fun w : EuclideanSpace ℝ (Fin 12) => incomingWeight lam ia a z • w) hcoef).trans
  simpa only [differential,coordinateDerivative,P046.Composition.realDifferential,
    incomingRealLeading,incomingWeightedZero,clmMatrix_action,EuclideanSpace.basisFun_apply,
    incomingCoefficient,incomingZeroCoefficient] using h

/-- Negative exponent in the original raw cylinder clock. The auxiliary
outward clock is different and is related in P053E28ActualWeights. -/
theorem incoming_raw_negative_weight (δ : ℝ) (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) :
    incomingWeight  (-δ) ia a z =
      Real.exp (-δ * ((inA).projection ((ia.1,a),ia.2) z).2) := rfl

/-- Uniform E27 uses the corrected original weighted zero matrix.
Principal matrices and the actual E17 inverse remain the same. -/
def incomingWeightedProfileZero (lam : ℝ) (j : IncomingProfileIndices) :
    E4 → Matrix (Fin 12) (Fin 12) ℝ :=
  incomingWeightedZero x d n hn S hS hAb anchor lam (j.1.1.1,j.1.2) (-(j.2 : ℝ))

theorem incomingWeightedProfileSmooth (lam : ℝ) (j : IncomingProfileIndices) :
    ContDiffOn ℝ ∞ (incomingWeightedProfileZero x d n hn S hS hAb anchor lam j)
      ((inA).domain (incomingProfileChart j)) :=
  incoming_weighted_zero_smooth x d n hn S hS hAb anchor lam (j.1.1.1,j.1.2) (-(j.2 : ℝ))

theorem incomingWeightedProfileStationary (lam : ℝ) (j : IncomingProfileIndices) :
    EqOn (incomingWeightedProfileZero x d n hn S hS hAb anchor lam j)
      (incomingWeightedProfileZero x d n hn S hS hAb anchor lam
        (incomingProfileReference (incomingProfileIndex j)))
      ((inA).domain (incomingProfileChart j)) :=
  fun z hz => incoming_weighted_zero_translate x d n hn S hS hAb anchor lam (j.1.1.1,j.1.2)
    (-(j.2 : ℝ)) (-((0 : ℤ) : ℝ)) z hz

def incomingWeightedProfileType (lam : ℝ) (s : ℤ) :=
  P053.E27Uniform.Profiles (A := inA) (κ := IncomingProfileLabels)
    incomingProfileChart incomingProfileSets (incomingProfileCuts n hn)
    (incomingProfileLeading x d n hn S hS hAb anchor) (incomingProfileLeadingSmooth x d n hn S hS hAb anchor)
    (incomingProfileInverse x d n hn S hS hAb anchor)
    (incomingWeightedProfileZero x d n hn S hS hAb anchor lam) (incomingWeightedProfileSmooth x d n hn S hS hAb anchor lam) s

def incomingWeightedProfiles (lam : ℝ) (s : ℤ) :
    incomingWeightedProfileType x d n hn S hS hAb anchor lam s :=
  P053.E27Uniform.stationaryProfiles (A := inA) (r := 12)
    incomingProfileChart incomingProfileSets (incomingProfileCuts n hn)
    (incomingProfileLeading x d n hn S hS hAb anchor) (incomingProfileLeadingSmooth x d n hn S hS hAb anchor)
    (incomingProfileInverse x d n hn S hS hAb anchor)
    (incomingWeightedProfileZero x d n hn S hS hAb anchor lam) (incomingWeightedProfileSmooth x d n hn S hS hAb anchor lam)
    incomingProfileIndex incomingProfileReference
    incomingProfileDomains (incomingProfileInner n hn)
    (incomingProfileMiddle n hn) (incomingProfileOuter n hn)
    (incomingProfileLeadingStationary x d n hn S hS hAb anchor)
    (incomingWeightedProfileStationary x d n hn S hS hAb anchor lam) s

local notation "VIndex" => (IncomingChartIndex × IncomingChartIndex) × Bool

def incoming_weighted_active_zero_jets (lam : ℝ) (m : ℕ) :=
  incoming_active_field_budget n hn
    (fun v a => incomingWeightedZero x d n hn S hS hAb anchor lam (v.1.1,v.2) a) m
    (finite_stationary_coefficient_jets (E := E4)
      (fun v : VIndex => (inA).domain ((v.1.1,0),v.2))
      (fun v => (incomingFixedNested n hn v).outer.carrier)
      (fun v a => incomingWeightedZero x d n hn S hS hAb anchor lam (v.1.1,v.2) a)
      (fun _ => (inA).domain_open _)
      (fun v => (incomingFixedNested n hn v).outer.compact_carrier)
      (fun v => (incomingFixedNested n hn v).outer.carrier_subset)
      (fun v => incoming_weighted_zero_smooth x d n hn S hS hAb anchor lam (v.1.1,v.2) 0)
      (fun v a z hz => incoming_weighted_zero_translate x d n hn S hS hAb anchor lam (v.1.1,v.2) a 0 z
        ((incoming_domain_translate  v.1.1 0 a v.2) ▸ hz)) m)

/-- The actual weighted lower term is bounded at the same fixed finite order. -/
def incoming_weighted_requested_zero_jets (lam : ℝ) (s : ℤ) :=
  incoming_weighted_active_zero_jets x d n hn S hS hAb anchor lam (P046.FiniteBudget.coefficientJetBudget 4 s)

end incoming


section outgoing

/-- Literal exponential of the original physical product time. -/
def outgoingWeight (lam : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) : ℝ :=
  Real.exp (lam * ((outA).projection ((ia.1,a),ia.2) z).2)

theorem outgoing_time_readback (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) :
    ((outA).projection ((ia.1,a),ia.2) z).2 = timeLinear ia.2 z-a := rfl

theorem outgoing_weight_profile (lam : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) :
    outgoingWeight x d n hn lam ia a = affineWeight (timeLinear ia.2) a lam := rfl

theorem outgoing_weight_smooth (lam : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) :
    ContDiff ℝ ∞ (outgoingWeight x d n hn lam ia a) :=
  affineWeight_smooth (timeLinear ia.2) a lam

theorem outgoing_weight_logDerivative (lam : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ)
    (j : Fin 4) (z : E4) :
    (outgoingWeight x d n hn lam ia a z)⁻¹ * coordinateDerivative (outgoingWeight x d n hn lam ia a) j z =
      lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j) :=
  affineWeight_logDerivative (timeLinear ia.2) a lam j z

def outgoingWeightedZero (lam : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  clmMatrix (P046.WeightConjugation.zero
    (outgoingCoefficient x d n hn S hS hAb anchor D ia a) (outgoingZeroCoefficient x d n hn S hS hAb anchor D ia a)
    (outgoingWeight x d n hn lam ia a) z)

theorem outgoing_weighted_zero_expanded (lam : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) :
    outgoingWeightedZero x d n hn S hS hAb anchor D lam ia a z = outgoingRealZero x d n hn S hS hAb anchor D ia a z -
      ∑ j : Fin 4, (lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j)) •
        outgoingRealLeading x d n hn S hS hAb anchor D ia a j z := by
  change clmMatrixCLM ((outgoingZeroCoefficient x d n hn S hS hAb anchor D ia a z) -
    ∑ j, ((outgoingWeight x d n hn lam ia a z)⁻¹ *
      coordinateDerivative (outgoingWeight x d n hn lam ia a) j z) •
      outgoingCoefficient x d n hn S hS hAb anchor D ia a j z) = _
  rw [map_sub,map_sum]
  simp only [map_smul,outgoing_weight_logDerivative]
  rfl

theorem outgoing_weighted_zero_smooth (lam : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) :
    ContDiffOn ℝ ∞ (outgoingWeightedZero x d n hn S hS hAb anchor D lam ia a) ((outA).domain ((ia.1,a),ia.2)) := by
  have he : outgoingWeightedZero x d n hn S hS hAb anchor D lam ia a =
      fun z => outgoingRealZero x d n hn S hS hAb anchor D ia a z -
        ∑ j : Fin 4, (lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j)) •
          outgoingRealLeading x d n hn S hS hAb anchor D ia a j z :=
    funext (outgoing_weighted_zero_expanded x d n hn S hS hAb anchor D lam ia a)
  rw [he]
  apply (outgoing_realZero_smooth x d n hn S hS hAb anchor D ia a).sub
  apply ContDiffOn.sum
  intro j _
  exact (outgoing_realLeading_smooth x d n hn S hS hAb anchor D ia a j).const_smul
    (lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j))

theorem outgoing_weighted_zero_translate (lam : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) :
    outgoingWeightedZero x d n hn S hS hAb anchor D lam ia a z = outgoingWeightedZero x d n hn S hS hAb anchor D lam ia b z := by
  have hz0 := outgoing_realZero_translate x d n hn S hS hAb anchor D ia a b z hz
  have hlead :
      (∑ j : Fin 4, (lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j)) •
        outgoingRealLeading x d n hn S hS hAb anchor D ia a j z) =
      (∑ j : Fin 4, (lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j)) •
        outgoingRealLeading x d n hn S hS hAb anchor D ia b j z) := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun T : Matrix (Fin 12) (Fin 12) ℝ =>
      (lam * timeLinear ia.2 (EuclideanSpace.basisFun (Fin 4) ℝ j)) • T)
      (outgoing_realLeading_translate x d n hn S hS hAb anchor D ia a b j z hz)
  exact (outgoing_weighted_zero_expanded x d n hn S hS hAb anchor D lam ia a z).trans
    ((congrArg₂ (fun X Y : Matrix (Fin 12) (Fin 12) ℝ => X-Y) hz0 hlead).trans
      (outgoing_weighted_zero_expanded x d n hn S hS hAb anchor D lam ia b z).symm)

/-- The operator is the actual conjugation phi P-dagger phi-inverse of
that same product metric/connection/frame/density expression. -/
def outgoingWeightedAdjoint (lam : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4) : EuclideanSpace ℝ (Fin 12) :=
  outgoingWeight x d n hn lam ia a z • P053E28MetricFrames.localizedAdjoint (A := outA)
    outG outB std (outgoingConnection x d n hn S hS hAb anchor D) ((ia.1,a),ia.2)
    (fun y => (outgoingWeight x d n hn lam ia a y)⁻¹ • v y) z

theorem outgoing_weighted_adjoint_coefficients (lam : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4)
    (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) (hv : DifferentiableAt ℝ v z) :
    outgoingWeightedAdjoint x d n hn S hS hAb anchor D lam ia a v z =
      P046.Composition.realDifferential (outgoingRealLeading x d n hn S hS hAb anchor D ia a)
        (outgoingWeightedZero x d n hn S hS hAb anchor D lam ia a) v z := by
  have hφ : DifferentiableAt ℝ (outgoingWeight x d n hn lam ia a) z :=
    ((outgoing_weight_smooth x d n hn lam ia a).differentiable (by simp)).differentiableAt
  have hne : outgoingWeight x d n hn lam ia a z ≠ 0 := Real.exp_ne_zero _
  have hwv : DifferentiableAt ℝ (fun y => (outgoingWeight x d n hn lam ia a y)⁻¹ • v y) z :=
    (hφ.inv hne).smul hv
  have hc := P053E28MetricFrames.localizedAdjoint_coefficients
    (A := outA) outG outB std (outgoingConnection x d n hn S hS hAb anchor D) ((ia.1,a),ia.2)
    (fun y => (outgoingWeight x d n hn lam ia a y)⁻¹ • v y) z hz hwv
  have hcoef : P053E28MetricFrames.localizedAdjoint
      (A := outA) outG outB std (outgoingConnection x d n hn S hS hAb anchor D) ((ia.1,a),ia.2)
      (fun y => (outgoingWeight x d n hn lam ia a y)⁻¹ • v y) z =
      differential (outgoingCoefficient x d n hn S hS hAb anchor D ia a) (outgoingZeroCoefficient x d n hn S hS hAb anchor D ia a)
        (fun y => (outgoingWeight x d n hn lam ia a y)⁻¹ • v y) z := by
    exact hc.trans (differential_standard_basis
      (outgoingCoefficient x d n hn S hS hAb anchor D ia a) (outgoingZeroCoefficient x d n hn S hS hAb anchor D ia a)
      (fun y => (outgoingWeight x d n hn lam ia a y)⁻¹ • v y) z)
  have h := P046.WeightConjugation.differential_readback
    (outgoingCoefficient x d n hn S hS hAb anchor D ia a) (outgoingZeroCoefficient x d n hn S hS hAb anchor D ia a)
    (outgoingWeight x d n hn lam ia a) v z hφ hne hv
  apply (congrArg (fun w : EuclideanSpace ℝ (Fin 12) => outgoingWeight x d n hn lam ia a z • w) hcoef).trans
  simpa only [differential,coordinateDerivative,P046.Composition.realDifferential,
    outgoingRealLeading,outgoingWeightedZero,clmMatrix_action,EuclideanSpace.basisFun_apply,
    outgoingCoefficient,outgoingZeroCoefficient] using h

/-- Negative exponent in the original raw cylinder clock. The auxiliary
outward clock is different and is related in P053E28ActualWeights. -/
theorem outgoing_raw_negative_weight (δ : ℝ) (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) :
    outgoingWeight x d n hn (-δ) ia a z =
      Real.exp (-δ * ((outA).projection ((ia.1,a),ia.2) z).2) := rfl

/-- Uniform E27 uses the corrected original weighted zero matrix.
Principal matrices and the actual E17 inverse remain the same. -/
def outgoingWeightedProfileZero (lam : ℝ) (j : (OutgoingProfileIndices x d n hn)) :
    E4 → Matrix (Fin 12) (Fin 12) ℝ :=
  outgoingWeightedZero x d n hn S hS hAb anchor D lam (j.1.1.1,j.1.2) (-(j.2 : ℝ))

theorem outgoingWeightedProfileSmooth (lam : ℝ) (j : (OutgoingProfileIndices x d n hn)) :
    ContDiffOn ℝ ∞ (outgoingWeightedProfileZero x d n hn S hS hAb anchor D lam j)
      ((outA).domain (outgoingProfileChart x d n hn j)) :=
  outgoing_weighted_zero_smooth x d n hn S hS hAb anchor D lam (j.1.1.1,j.1.2) (-(j.2 : ℝ))

theorem outgoingWeightedProfileStationary (lam : ℝ) (j : (OutgoingProfileIndices x d n hn)) :
    EqOn (outgoingWeightedProfileZero x d n hn S hS hAb anchor D lam j)
      (outgoingWeightedProfileZero x d n hn S hS hAb anchor D lam
        (outgoingProfileReference x d n hn (outgoingProfileIndex x d n hn j)))
      ((outA).domain (outgoingProfileChart x d n hn j)) :=
  fun z hz => outgoing_weighted_zero_translate x d n hn S hS hAb anchor D lam (j.1.1.1,j.1.2)
    (-(j.2 : ℝ)) (-((0 : ℤ) : ℝ)) z hz

def outgoingWeightedProfileType (lam : ℝ) (s : ℤ) :=
  P053.E27Uniform.Profiles (A := outA) (κ := (OutgoingProfileLabels x d n hn))
    (outgoingProfileChart x d n hn) (outgoingProfileSets x d n hn) (outgoingProfileCuts x d n hn)
    (outgoingProfileLeading x d n hn S hS hAb anchor D) (outgoingProfileLeadingSmooth x d n hn S hS hAb anchor D)
    (outgoingProfileInverse x d n hn S hS hAb anchor D)
    (outgoingWeightedProfileZero x d n hn S hS hAb anchor D lam) (outgoingWeightedProfileSmooth x d n hn S hS hAb anchor D lam) s

def outgoingWeightedProfiles (lam : ℝ) (s : ℤ) :
    outgoingWeightedProfileType x d n hn S hS hAb anchor D lam s :=
  P053.E27Uniform.stationaryProfiles (A := outA) (r := 12)
    (outgoingProfileChart x d n hn) (outgoingProfileSets x d n hn) (outgoingProfileCuts x d n hn)
    (outgoingProfileLeading x d n hn S hS hAb anchor D) (outgoingProfileLeadingSmooth x d n hn S hS hAb anchor D)
    (outgoingProfileInverse x d n hn S hS hAb anchor D)
    (outgoingWeightedProfileZero x d n hn S hS hAb anchor D lam) (outgoingWeightedProfileSmooth x d n hn S hS hAb anchor D lam)
    (outgoingProfileIndex x d n hn) (outgoingProfileReference x d n hn)
    (outgoingProfileDomains x d n hn) (outgoingProfileInner x d n hn)
    (outgoingProfileMiddle x d n hn) (outgoingProfileOuter x d n hn)
    (outgoingProfileLeadingStationary x d n hn S hS hAb anchor D)
    (outgoingWeightedProfileStationary x d n hn S hS hAb anchor D lam) s

local notation "VIndex" => (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool

def outgoing_weighted_active_zero_jets (lam : ℝ) (m : ℕ) :=
  outgoing_active_field_budget x d n hn
    (fun v a => outgoingWeightedZero x d n hn S hS hAb anchor D lam (v.1.1,v.2) a) m
    (finite_stationary_coefficient_jets (E := E4)
      (fun v : VIndex => (outA).domain ((v.1.1,0),v.2))
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier)
      (fun v a => outgoingWeightedZero x d n hn S hS hAb anchor D lam (v.1.1,v.2) a)
      (fun _ => (outA).domain_open _)
      (fun v => (outgoingFixedNested x d n hn v).outer.compact_carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier_subset)
      (fun v => outgoing_weighted_zero_smooth x d n hn S hS hAb anchor D lam (v.1.1,v.2) 0)
      (fun v a z hz => outgoing_weighted_zero_translate x d n hn S hS hAb anchor D lam (v.1.1,v.2) a 0 z
        ((outgoing_domain_translate x d n hn v.1.1 0 a v.2) ▸ hz)) m)

/-- The actual weighted lower term is bounded at the same fixed finite order. -/
def outgoing_weighted_requested_zero_jets (lam : ℝ) (s : ℤ) :=
  outgoing_weighted_active_zero_jets x d n hn S hS hAb anchor D lam (P046.FiniteBudget.coefficientJetBudget 4 s)

end outgoing

#print axioms incoming_weighted_adjoint_coefficients
#print axioms outgoing_weighted_adjoint_coefficients
#print axioms incomingWeightedProfiles
#print axioms outgoingWeightedProfiles
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28Weighted
end

/-! The original global signed core is preserved by the original invariant
partition and by the original time weight. Local chart refinement is never
mistaken for a globally invariant scalar. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28PhysicalPartition
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open P037NativeAtlas I17FlatCapCoreInternal P037OriginalFlat P053E28
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
  (base : ZMod n → Diffeomorph I I M M ∞)
local notation "A" => ofDiffeomorphicCover I C covers
local notation "F" => nativeFibres x d S hS hAb anchor A
local notation "R" => nativeAlternating x d S hS hAb anchor A

/-- Literal native scalar action, before restricting to global signed data. -/
def atlasScalar (q : ℕ) (ψ : M → ℝ)
    (hψ : ∀ i, ContDiffOn ℝ ∞ (fun z => ψ ((C i).symm z)) (C i).target) :
    AtlasCore x d S hS hAb anchor I C covers q →ₗ[ℝ]
      AtlasCore x d S hS hAb anchor I C covers q :=
  nativeScalar A (fun i => NativeAlternating m q (F i))
    (R q).toNativeLinearTransport ψ hψ

theorem atlasScalar_globalSigned (q : ℕ) (ψ : M → ℝ)
    (hψ : ∀ i, ContDiffOn ℝ ∞ (fun z => ψ ((C i).symm z)) (C i).target)
    (hinv : ∀ k p, ψ (base k p) = ψ p)
    (s : AtlasCore x d S hS hAb anchor I C covers q)
    (hs : GlobalSignedCompatible x d S hS hAb anchor D26 I C covers base q s) :
    GlobalSignedCompatible x d S hS hAb anchor D26 I C covers base q
      (atlasScalar x d S hS hAb anchor I C covers q ψ hψ s) := by
  intro k i j z hz
  have hp : (C j).symm (globalDeckChange I C base k i j z) = base k ((C i).symm z) := by
    change (C j).symm (C j (base k ((C i).symm z))) = _
    exact (C j).left_inv hz.2
  apply ContinuousAlternatingMap.ext
  intro a
  change ψ ((C j).symm (globalDeckChange I C base k i j z)) •
      s.val j (globalDeckChange I C base k i j z)
        (fun b => fderiv ℝ (globalDeckChange I C base k i j) z (a b)) =
    signedTransport x d S hS hAb anchor D26 k (ψ ((C i).symm z) • s.val i z a)
  rw [map_smul,hp,hinv]
  exact congrArg (fun b => ψ ((C i).symm z) • b)
    (globalSigned_all_slots x d S hS hAb anchor D26 I C covers base q s hs k i j z hz a)

def physicalScalar (q : ℕ) (ψ : M → ℝ)
    (hψ : ∀ i, ContDiffOn ℝ ∞ (fun z => ψ ((C i).symm z)) (C i).target)
    (hinv : ∀ k p, ψ (base k p) = ψ p) :
    physicalCore x d S hS hAb anchor D26 I C covers base q →ₗ[ℝ]
      physicalCore x d S hS hAb anchor D26 I C covers base q where
  toFun s := ⟨atlasScalar x d S hS hAb anchor I C covers q ψ hψ s.val,
    atlasScalar_globalSigned x d S hS hAb anchor D26 I C covers base q ψ hψ hinv s.val s.property⟩
  map_add' s t := Subtype.ext (map_add (atlasScalar x d S hS hAb anchor I C covers q ψ hψ) s.val t.val)
  map_smul' c s := Subtype.ext (map_smul (atlasScalar x d S hS hAb anchor I C covers q ψ hψ) c s.val)

@[simp] theorem physicalScalar_readback (q : ℕ) (ψ : M → ℝ)
    (hψ : ∀ i, ContDiffOn ℝ ∞ (fun z => ψ ((C i).symm z)) (C i).target)
    (hinv : ∀ k p, ψ (base k p) = ψ p)
    (s : physicalCore x d S hS hAb anchor D26 I C covers base q)
    (i : ι) (z : NativeE m) :
    (physicalScalar x d S hS hAb anchor D26 I C covers base q ψ hψ hinv s).val.val i z =
      ψ ((C i).symm z) • s.val.val i z := rfl

theorem physicalScalar_commute (q : ℕ) (ψ η : M → ℝ)
    (hψ : ∀ i, ContDiffOn ℝ ∞ (fun z => ψ ((C i).symm z)) (C i).target)
    (hη : ∀ i, ContDiffOn ℝ ∞ (fun z => η ((C i).symm z)) (C i).target)
    (hψinv : ∀ k p, ψ (base k p) = ψ p)
    (hηinv : ∀ k p, η (base k p) = η p)
    (s : physicalCore x d S hS hAb anchor D26 I C covers base q) :
    physicalScalar x d S hS hAb anchor D26 I C covers base q ψ hψ hψinv
      (physicalScalar x d S hS hAb anchor D26 I C covers base q η hη hηinv s) =
    physicalScalar x d S hS hAb anchor D26 I C covers base q η hη hηinv
      (physicalScalar x d S hS hAb anchor D26 I C covers base q ψ hψ hψinv s) := by
  apply Subtype.ext
  apply NativeCompactCore.ext
  intro i z
  change ψ ((C i).symm z) • (η ((C i).symm z) • s.val.val i z) =
    η ((C i).symm z) • (ψ ((C i).symm z) • s.val.val i z)
  exact smul_comm _ _ _

theorem physicalScalar_inverse (q : ℕ) (ψ η : M → ℝ)
    (hψ : ∀ i, ContDiffOn ℝ ∞ (fun z => ψ ((C i).symm z)) (C i).target)
    (hη : ∀ i, ContDiffOn ℝ ∞ (fun z => η ((C i).symm z)) (C i).target)
    (hψinv : ∀ k p, ψ (base k p) = ψ p)
    (hηinv : ∀ k p, η (base k p) = η p)
    (hcancel : ∀ p, η p * ψ p = 1)
    (s : physicalCore x d S hS hAb anchor D26 I C covers base q) :
    physicalScalar x d S hS hAb anchor D26 I C covers base q η hη hηinv
      (physicalScalar x d S hS hAb anchor D26 I C covers base q ψ hψ hψinv s) = s := by
  apply Subtype.ext
  apply NativeCompactCore.ext
  intro i z
  change η ((C i).symm z) • (ψ ((C i).symm z) • s.val.val i z) = s.val.val i z
  rw [smul_smul,hcancel,one_smul]

theorem physical_partition_reconstruction {κ : Type*}
    (q : ℕ) (χ : κ → M → ℝ)
    (hχ : ∀ a i, ContDiffOn ℝ ∞ (fun z => χ a ((C i).symm z)) (C i).target)
    (hinv : ∀ a k p, χ a (base k p) = χ a p)
    (hloc : LocallyFinite (fun a => tsupport (χ a)))
    (hsquare : ∀ p, ∑ᶠ a, χ a p ^ 2 = 1)
    (s : physicalCore x d S hS hAb anchor D26 I C covers base q) :
    ∃ J : Finset κ, ∑ a ∈ J,
      physicalScalar x d S hS hAb anchor D26 I C covers base q (χ a) (hχ a) (hinv a)
        (physicalScalar x d S hS hAb anchor D26 I C covers base q (χ a) (hχ a) (hinv a) s) = s := by
  obtain ⟨J,hJ⟩ := native_locallyFinite_partition A (fun i => NativeAlternating m q (F i))
    (R q).toNativeLinearTransport χ hχ hloc hsquare s.val
  refine ⟨J,?_⟩
  apply Subtype.ext
  apply NativeCompactCore.ext
  intro i z
  have hp := congrArg (fun t : NativeCompactCore.Core A
    (fun i => NativeAlternating m q (F i)) (R q).toNativeLinearTransport => t.val i z) hJ
  simp only [Submodule.coe_sum,Finset.sum_apply,nativeScalar_apply] at hp
  simp only [Submodule.coe_sum,Finset.sum_apply]
  change (∑ a ∈ J, χ a ((C i).symm z) •
    (χ a ((C i).symm z) • s.val.val i z)) = s.val.val i z
  exact hp

theorem physical_partition_distribution {κ G : Type*} [AddCommMonoid G] [Module ℝ G]
    (q : ℕ) (χ : κ → M → ℝ)
    (hχ : ∀ a i, ContDiffOn ℝ ∞ (fun z => χ a ((C i).symm z)) (C i).target)
    (hinv : ∀ a k p, χ a (base k p) = χ a p)
    (hloc : LocallyFinite (fun a => tsupport (χ a)))
    (hsquare : ∀ p, ∑ᶠ a, χ a p ^ 2 = 1)
    (T : physicalCore x d S hS hAb anchor D26 I C covers base q →ₗ[ℝ] G)
    (s : physicalCore x d S hS hAb anchor D26 I C covers base q) :
    ∃ J : Finset κ, ∑ a ∈ J,
      T (physicalScalar x d S hS hAb anchor D26 I C covers base q (χ a) (hχ a) (hinv a)
        (physicalScalar x d S hS hAb anchor D26 I C covers base q (χ a) (hχ a) (hinv a) s)) = T s := by
  obtain ⟨J,hJ⟩ := physical_partition_reconstruction x d S hS hAb anchor D26 I C covers base q χ hχ hinv hloc hsquare s
  exact ⟨J,by rw [← map_sum,hJ]⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28PhysicalPartition
end

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28PhysicalPartition
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open GG41Original GG41Product P037OriginalFlat P037ActualNative P053E28ActualCylinder
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (D26 : GG26Data x d S hS hAb anchor)

section incoming


theorem incoming_actual_partition_invariant (ik : IncomingChartIndex × ℤ) (k : ZMod n) (p : IncomingCylinder) :
    GG39bCylinders.incomingField n hn false ik (incomingCylinderFiniteDiffeomorph n k p) =
      GG39bCylinders.incomingField n hn false ik p := by
  change GG39bCylinders.incomingField n hn false ik
    (nativeFiniteDeck (incomingCylinderPositive n) k p) = _
  rw [nativeFiniteDeck,nativeIterateHomeomorph_apply]
  have h : Semiconj (GG39bCylinders.incomingField n hn false ik) (incomingCylinderPositive n) id := by
    intro q
    exact GG39bCylinders.incoming_deck n hn false ik q
  simpa using h.iterate_right k.val p

def incomingOriginalPhysicalCut (q : ℕ) (ik : IncomingChartIndex × ℤ) :=
  physicalScalar x d S hS hAb anchor D26 SphereTimeModel incomingCylinderChartE4 incomingCylinderCharts_cover
    (incomingCylinderFiniteDiffeomorph n) q (GG39bCylinders.incomingField n hn false ik)
    (incoming_partition_native_smooth n hn false ik) (incoming_actual_partition_invariant n hn ik)

theorem incoming_original_physical_distribution {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (q : ℕ) (T : incomingCylinderPhysicalCore x d S hS hAb anchor D26  q →ₗ[ℝ] G)
    (s : incomingCylinderPhysicalCore x d S hS hAb anchor D26  q) :
    ∃ J : Finset (IncomingChartIndex × ℤ), ∑ ik ∈ J,
      T (incomingOriginalPhysicalCut x d n hn S hS hAb anchor D26 q ik
        (incomingOriginalPhysicalCut x d n hn S hS hAb anchor D26 q ik s)) = T s :=
  physical_partition_distribution x d S hS hAb anchor D26 SphereTimeModel incomingCylinderChartE4 incomingCylinderCharts_cover
    (incomingCylinderFiniteDiffeomorph n) q (GG39bCylinders.incomingField n hn false)
    (incoming_partition_native_smooth n hn false) (incoming_actual_partition_invariant n hn)
    (GG39bCylinders.incoming_locallyFinite n hn false) (incoming_partition_square n hn) T s

/-- Literal multiplication by the original time weight on the original
GLOBAL signed compact core, including every tangent slot. -/
def incomingOriginalWeightCore (lam : ℝ) (q : ℕ) :=
  physicalScalar x d S hS hAb anchor D26 SphereTimeModel incomingCylinderChartE4 incomingCylinderCharts_cover
    (incomingCylinderFiniteDiffeomorph n) q (fun p : IncomingCylinder => Real.exp (lam*p.2))
    (fun i => Real.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul (incoming_height_smooth  i)))
    (fun k p => congrArg (fun t : ℝ => Real.exp (lam*t)) (incomingCylinderFinite_clock n k p))

end incoming


section outgoing
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)

theorem outgoing_actual_partition_invariant (ik : OutgoingChartIndex x d n hn × ℤ) (k : ZMod n) (p : OutgoingCylinder x d n) :
    GG39bCylinders.outgoingField n hn x d false ik (outgoingCylinderFiniteDiffeomorph x d n hn k p) =
      GG39bCylinders.outgoingField n hn x d false ik p := by
  change GG39bCylinders.outgoingField n hn x d false ik
    (nativeFiniteDeck (outgoingCylinderPositive x d n hn) k p) = _
  rw [nativeFiniteDeck,nativeIterateHomeomorph_apply]
  have h : Semiconj (GG39bCylinders.outgoingField n hn x d false ik) (outgoingCylinderPositive x d n hn) id := by
    intro q
    exact GG39bCylinders.outgoing_deck n hn x d false ik q
  simpa using h.iterate_right k.val p

def outgoingOriginalPhysicalCut (q : ℕ) (ik : OutgoingChartIndex x d n hn × ℤ) :=
  physicalScalar x d S hS hAb anchor D26 OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn)
    (outgoingCylinderFiniteDiffeomorph x d n hn) q (GG39bCylinders.outgoingField n hn x d false ik)
    (outgoing_partition_native_smooth x d n hn false ik) (outgoing_actual_partition_invariant x d n hn ik)

theorem outgoing_original_physical_distribution {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (q : ℕ) (T : outgoingCylinderPhysicalCore x d S hS hAb anchor D26 hn q →ₗ[ℝ] G)
    (s : outgoingCylinderPhysicalCore x d S hS hAb anchor D26 hn q) :
    ∃ J : Finset (OutgoingChartIndex x d n hn × ℤ), ∑ ik ∈ J,
      T (outgoingOriginalPhysicalCut x d n hn S hS hAb anchor D26 q ik
        (outgoingOriginalPhysicalCut x d n hn S hS hAb anchor D26 q ik s)) = T s :=
  physical_partition_distribution x d S hS hAb anchor D26 OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn)
    (outgoingCylinderFiniteDiffeomorph x d n hn) q (GG39bCylinders.outgoingField n hn x d false)
    (outgoing_partition_native_smooth x d n hn false) (outgoing_actual_partition_invariant x d n hn)
    (GG39bCylinders.outgoing_locallyFinite n hn x d false) (outgoing_partition_square x d n hn) T s

/-- Literal multiplication by the original time weight on the original
GLOBAL signed compact core, including every tangent slot. -/
def outgoingOriginalWeightCore (lam : ℝ) (q : ℕ) :=
  physicalScalar x d S hS hAb anchor D26 OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn)
    (outgoingCylinderFiniteDiffeomorph x d n hn) q (fun p : OutgoingCylinder x d n => Real.exp (lam*p.2))
    (fun i => Real.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul (outgoing_height_smooth x d n hn i)))
    (fun k p => congrArg (fun t : ℝ => Real.exp (lam*t)) (outgoingCylinderFinite_clock x d n hn k p))

end outgoing

#print axioms incoming_original_physical_distribution
#print axioms outgoing_original_physical_distribution
#print axioms incomingOriginalWeightCore
#print axioms outgoingOriginalWeightCore
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28PhysicalPartition
end
