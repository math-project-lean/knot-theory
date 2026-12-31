import KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
import KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMinimalHessian
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCollarResidual
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeSource
import KnotHolonomy.Dots.Development.SphereIntegration.ConeInnerPolarDensity
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeConeFrameMetric
import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceCoframe
import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalExponentialCalculus
import KnotHolonomy.Handoff20261011.BirthMeridionalRestriction
import KnotHolonomy.Handoff20261011.BirthMeridionalDeRham
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
Actual kernel-measure component, source draft for the fixed 6.8 contracts.
Only complete declarations occur below. No native or elaboration run has been
performed for this new source. The reviewed mathematical model is unchanged.
Runtime namespace uses the existing approved ProofExecution20261021 environment.
Classes-dependent contracts KM3/KM4 remain outside the current declaration set.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

open Set Function Filter Topology Manifold MeasureTheory Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
open KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph
open scoped BigOperators ENNReal NNReal Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

local instance kmPositiveAngularPeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

namespace KnotHolonomy.ProofExecution20261021.Task0608KernelMeasure

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
private abbrev kmMatrixChartedSpace : ChartedSpace Matrix2 Matrix2 :=
  _root_.chartedSpaceSelf Matrix2
attribute [local instance] kmMatrixChartedSpace
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

private theorem kmMatrixChartedSpace_rfl :
    kmMatrixChartedSpace = _root_.chartedSpaceSelf Matrix2 := rfl

section ActualData

def kmRadius (K : Representative) (rA : ℝ) : ℝ := min (innerRadius K) rA / 2

def kmBetaLift (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (s : ℝ) : ℝ := beta (Circle.exp s)
      (DiagramReparametrization.angularDirection (Circle.exp s))

def kmBetaPrimitive (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, kmBetaLift beta t

def kmCollarGauge (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (theta s : ℝ) : SU2 := KnotHolonomy.Family.SU2Characters.meridian
      (omega * theta - kmBetaPrimitive beta s)

def kmMeridianMonodromy (omega : ℝ) : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2 :=
  _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
    (KnotHolonomy.Family.SU2Characters.meridian (omega * (2 * Real.pi)) : Matrix2)

def kmLongitudeMonodromy
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) :
    HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2 :=
  _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
    (KnotHolonomy.Family.SU2Characters.meridian
      (-kmBetaPrimitive beta (2 * Real.pi)) : Matrix2)

def kmInvariantSpace (M : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2) :
    Submodule ℝ HilbertSU2 := LinearMap.ker (M.toLinearMap - LinearMap.id)

def kmInvariantProjection (M : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2) :
    HilbertSU2 →L[ℝ] HilbertSU2 := (kmInvariantSpace M).starProjection

def kmEnergy (K : Representative) (nu : ℝ) (z0 : Circle)
    (a : ∀ p : Complement K, NativeOneForm K p) (p : Complement K) : ℝ :=
  coloredCometric K nu z0 p (a p) (a p)

def kmLiftSource (K : Representative) (r : TubeRadial K) (theta s : ℝ) :
    nativeTubeSourceOpen K := by
  refine ⟨(Circle.exp s, (r : ℝ) • circleCoordinates (Circle.exp theta)), ?_, ?_⟩
  · change ‖(r : ℝ) • circleCoordinates (Circle.exp theta)‖ < tubeRadius K
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos r.property.1,
      circleCoordinates_norm, mul_one] using r.property.2
  · intro hz
    have hn := congrArg norm hz
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos r.property.1,
      circleCoordinates_norm, mul_one, norm_zero] at hn
    exact (ne_of_gt r.property.1) hn

def kmLiftPoint (K : Representative) (r : TubeRadial K) (theta s : ℝ) :
    Complement K := nativeTubeParam K (kmLiftSource K r theta s)

def kmLiftTangents (K : Representative) (nu : ℝ) (r : TubeRadial K)
    (theta s : ℝ) : Fin 3 → TangentSpace (𝓡 3) (kmLiftPoint K r theta s) :=
  ![tubeLongitudinalSpeed K (Circle.exp s) •
      nativeTubeConeFrame K nu (kmLiftSource K r theta s) 0,
    nativeTubeConeFrame K nu (kmLiftSource K r theta s) 1,
    ((r : ℝ) / nu) • nativeTubeConeFrame K nu (kmLiftSource K r theta s) 2]

def kmLiftPhysicalCoefficient (K : Representative) (nu : ℝ)
    (a : ∀ p : Complement K, NativeOneForm K p) (r : TubeRadial K)
    (theta s : ℝ) (i : Fin 3) : HilbertSU2 :=
  a (kmLiftPoint K r theta s) (kmLiftTangents K nu r theta s i)

def kmLiftFlatCoefficient (K : Representative) (nu omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (a : ∀ p : Complement K, NativeOneForm K p) (r : TubeRadial K)
    (theta s : ℝ) (i : Fin 3) : HilbertSU2 :=
  _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
    ((kmCollarGauge omega beta theta s : Matrix2)⁻¹)
    (kmLiftPhysicalCoefficient K nu a r theta s i)

def kmResidue (K : Representative) (nu omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (a : ∀ p : Complement K, NativeOneForm K p) (r : TubeRadial K)
    (s : ℝ) : HilbertSU2 :=
  ∫ theta in (0 : ℝ)..(2 * Real.pi),
    kmInvariantProjection (kmMeridianMonodromy omega)
      (kmLiftFlatCoefficient K nu omega beta a r theta s 2)


def kmMeasurableCoordinates (K : Representative) (nu : ℝ) (z0 : Circle)
    (N : NativeField K) (hN : NativeMemL2 K nu z0 N) :
    Complement K → KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm :=
  hN.aestronglyMeasurable.mk (fieldCoordinates K nu z0 N)

def kmMeasurableScalar (K : Representative) (nu : ℝ)
    (f : Complement K → HilbertSU2)
    (hf : AEStronglyMeasurable f (patchedConeMeasure K nu)) :
    Complement K → HilbertSU2 := hf.mk f


theorem kmRadius_whole_rfl :
    @kmRadius = (fun (K : Representative) (rA : ℝ) => min (innerRadius K) rA / 2) := rfl

theorem kmBetaLift_whole_rfl :
    @kmBetaLift = (fun (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (s : ℝ) => beta (Circle.exp s) (DiagramReparametrization.angularDirection (Circle.exp s))) := rfl

theorem kmBetaPrimitive_whole_rfl :
    @kmBetaPrimitive = (fun (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (s : ℝ) => ∫ t in (0 : ℝ)..s, kmBetaLift beta t) := rfl

theorem kmCollarGauge_whole_rfl :
    @kmCollarGauge = (fun (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (theta s : ℝ) => KnotHolonomy.Family.SU2Characters.meridian (omega * theta - kmBetaPrimitive beta s)) := rfl

theorem kmMeridianMonodromy_whole_rfl :
    @kmMeridianMonodromy = (fun (omega : ℝ) => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (KnotHolonomy.Family.SU2Characters.meridian (omega * (2 * Real.pi)) : Matrix2)) := rfl

theorem kmLongitudeMonodromy_whole_rfl :
    @kmLongitudeMonodromy = (fun (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (KnotHolonomy.Family.SU2Characters.meridian (-kmBetaPrimitive beta (2 * Real.pi)) : Matrix2)) := rfl

theorem kmInvariantSpace_whole_rfl :
    @kmInvariantSpace = (fun (M : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2) => LinearMap.ker (M.toLinearMap - LinearMap.id)) := rfl

theorem kmInvariantProjection_whole_rfl :
    @kmInvariantProjection = (fun (M : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2) => (kmInvariantSpace M).starProjection) := rfl

theorem kmEnergy_whole_rfl :
    @kmEnergy = (fun (K : Representative) (nu : ℝ) (z0 : Circle) (a : ∀ p : Complement K, NativeOneForm K p) (p : Complement K) => coloredCometric K nu z0 p (a p) (a p)) := rfl

theorem kmLiftPoint_whole_rfl :
    @kmLiftPoint = (fun (K : Representative) (r : TubeRadial K) (theta s : ℝ) => nativeTubeParam K (kmLiftSource K r theta s)) := rfl

theorem kmLiftTangents_whole_rfl :
    @kmLiftTangents = (fun (K : Representative) (nu : ℝ) (r : TubeRadial K) (theta s : ℝ) => ![tubeLongitudinalSpeed K (Circle.exp s) • nativeTubeConeFrame K nu (kmLiftSource K r theta s) 0, nativeTubeConeFrame K nu (kmLiftSource K r theta s) 1, ((r : ℝ) / nu) • nativeTubeConeFrame K nu (kmLiftSource K r theta s) 2]) := rfl

theorem kmLiftPhysicalCoefficient_whole_rfl :
    @kmLiftPhysicalCoefficient = (fun (K : Representative) (nu : ℝ) (a : ∀ p : Complement K, NativeOneForm K p) (r : TubeRadial K) (theta s : ℝ) (i : Fin 3) => a (kmLiftPoint K r theta s) (kmLiftTangents K nu r theta s i)) := rfl

theorem kmLiftFlatCoefficient_whole_rfl :
    @kmLiftFlatCoefficient = (fun (K : Representative) (nu omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (a : ∀ p : Complement K, NativeOneForm K p) (r : TubeRadial K) (theta s : ℝ) (i : Fin 3) => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction ((kmCollarGauge omega beta theta s : Matrix2)⁻¹) (kmLiftPhysicalCoefficient K nu a r theta s i)) := rfl

theorem kmResidue_whole_rfl :
    @kmResidue = (fun (K : Representative) (nu omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (a : ∀ p : Complement K, NativeOneForm K p) (r : TubeRadial K) (s : ℝ) => ∫ theta in (0 : ℝ)..(2 * Real.pi), kmInvariantProjection (kmMeridianMonodromy omega) (kmLiftFlatCoefficient K nu omega beta a r theta s 2)) := rfl

theorem kmMeasurableCoordinates_whole_rfl :
    @kmMeasurableCoordinates = (fun (K : Representative) (nu : ℝ) (z0 : Circle) (N : NativeField K) (hN : NativeMemL2 K nu z0 N) => hN.aestronglyMeasurable.mk (fieldCoordinates K nu z0 N)) := rfl

theorem kmMeasurableScalar_whole_rfl :
    @kmMeasurableScalar = (fun (K : Representative) (nu : ℝ) (f : Complement K → HilbertSU2) (hf : AEStronglyMeasurable f (patchedConeMeasure K nu)) => hf.mk f) := rfl

theorem kmLiftSource_whole_rfl :
    @kmLiftSource =
      (fun (K : Representative) (r : TubeRadial K) (theta s : ℝ) => by
        refine ⟨(Circle.exp s, (r : ℝ) • circleCoordinates (Circle.exp theta)), ?_, ?_⟩
        · change ‖(r : ℝ) • circleCoordinates (Circle.exp theta)‖ < tubeRadius K
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos r.property.1,
            circleCoordinates_norm, mul_one] using r.property.2
        · intro hz
          have hn := congrArg norm hz
          simp only [norm_smul, Real.norm_eq_abs, abs_of_pos r.property.1,
            circleCoordinates_norm, mul_one, norm_zero] at hn
          exact (ne_of_gt r.property.1) hn
      ) := rfl

theorem kmLiftSource_value_rfl :
    ∀ (K : Representative) (r : TubeRadial K) (theta s : ℝ), ((kmLiftSource K r theta s : nativeTubeSourceOpen K) : KnotHolonomy.Family.KnotTubeMap.Source) = (Circle.exp s, (r : ℝ) • circleCoordinates (Circle.exp theta)) := by
  intro K r theta s
  rfl

end ActualData

section ActualRadiusAndMeasurability

theorem kmRadius_pos (K : Representative) {rA : ℝ} (hrA : 0 < rA) :
    0 < kmRadius K rA := by
  exact div_pos (lt_min (innerRadius_pos K) hrA) (by norm_num)

theorem kmRadius_lt_inner (K : Representative) {rA : ℝ} (hrA : 0 < rA) :
    kmRadius K rA < innerRadius K := by
  have hm : 0 < min (innerRadius K) rA := lt_min (innerRadius_pos K) hrA
  exact lt_of_lt_of_le (by simpa only [kmRadius] using half_lt_self hm) (min_le_left _ _)

theorem kmRadius_lt_collar (K : Representative) {rA : ℝ} (hrA : 0 < rA) :
    kmRadius K rA < rA := by
  have hm : 0 < min (innerRadius K) rA := lt_min (innerRadius_pos K) hrA
  exact lt_of_lt_of_le (by simpa only [kmRadius] using half_lt_self hm) (min_le_right _ _)

theorem kmRadius_lt_tube (K : Representative) {rA : ℝ} (hrA : 0 < rA) :
    kmRadius K rA < tubeRadius K :=
  (kmRadius_lt_inner K hrA).trans
    ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K))

theorem kmMeasurableCoordinates_measurable (K : Representative) (nu : ℝ) (z0 : Circle)
    (N : NativeField K) (hN : NativeMemL2 K nu z0 N) :
    Measurable (kmMeasurableCoordinates K nu z0 N hN) :=
  hN.aestronglyMeasurable.measurable_mk

theorem kmMeasurableCoordinates_ae (K : Representative) (nu : ℝ) (z0 : Circle)
    (N : NativeField K) (hN : NativeMemL2 K nu z0 N) :
    fieldCoordinates K nu z0 N =ᵐ[patchedConeMeasure K nu]
      kmMeasurableCoordinates K nu z0 N hN :=
  hN.aestronglyMeasurable.ae_eq_mk

theorem kmMeasurableScalar_measurable (K : Representative) (nu : ℝ)
    (f : Complement K → HilbertSU2)
    (hf : AEStronglyMeasurable f (patchedConeMeasure K nu)) :
    Measurable (kmMeasurableScalar K nu f hf) := hf.measurable_mk

theorem kmMeasurableScalar_ae (K : Representative) (nu : ℝ)
    (f : Complement K → HilbertSU2)
    (hf : AEStronglyMeasurable f (patchedConeMeasure K nu)) :
    f =ᵐ[patchedConeMeasure K nu] kmMeasurableScalar K nu f hf := hf.ae_eq_mk

theorem kmLiftSource_normal_norm (K : Representative) (r : TubeRadial K)
    (theta s : ℝ) : ‖(kmLiftSource K r theta s).1.2‖ = (r : ℝ) := by
  change ‖(r : ℝ) • circleCoordinates (Circle.exp theta)‖ = (r : ℝ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.property.1, circleCoordinates_norm, mul_one]

theorem kmLiftFlatCoefficient_norm (K : Representative) (nu omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (a : ∀ p : Complement K, NativeOneForm K p) (r : TubeRadial K)
    (theta s : ℝ) (i : Fin 3) :
    ‖kmLiftFlatCoefficient K nu omega beta a r theta s i‖ =
      ‖kmLiftPhysicalCoefficient K nu a r theta s i‖ := by
  exact (kphiNativeGaugeAction ((kmCollarGauge omega beta theta s : Matrix2)⁻¹)).norm_map _

theorem kmEnergy_nonneg (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (a : ∀ p : Complement K, NativeOneForm K p) (p : Complement K) :
    0 ≤ kmEnergy K nu z0 a p := by
  rw [kmEnergy, coloredCometric_frame K hnu.ne' z0]
  apply Finset.sum_nonneg
  intro i hi
  rw [real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem km_coordinate_energy_haarPolar (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle) (N : NativeField K)
    (hN : NativeMemL2 K nu z0 N) {R : ℝ} (hR : R ≤ innerRadius K) :
    (∫⁻ p in complementTubeBall K R,
      ENNReal.ofReal (‖kmMeasurableCoordinates K nu z0 N hN p‖ ^ 2)
        ∂patchedConeMeasure K nu) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) * ∫⁻ s : TubeAngle,
        (∫⁻ r : TubeRadial K in {r : TubeRadial K | (r : ℝ) < R},
          ENNReal.ofReal (r : ℝ) * ENNReal.ofReal
            (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) *
              (∫⁻ z : TubeAngle,
                ENNReal.ofReal (‖kmMeasurableCoordinates K nu z0 N hN
                  (tubePolarPoint K s r z)‖ ^ 2) ∂AddCircle.haarAddCircle)
            ∂tubeRadialMeasure K) ∂AddCircle.haarAddCircle := by
  apply patchedConeMeasure_lintegral_inner_haarPolar K hnu hR
  exact ((kmMeasurableCoordinates_measurable K nu z0 N hN).norm.pow_const 2).ennreal_ofReal

end ActualRadiusAndMeasurability

section CyclicInvariantAlgebra

private theorem kmProjection_zero_iff_range_difference_finite
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (M : E ≃ₗᵢ[ℝ] E) :
    let V : Submodule ℝ E := LinearMap.ker (M.toLinearMap - LinearMap.id)
    ∀ v : E, V.starProjection v = 0 ↔
      v ∈ LinearMap.range (M.toLinearMap - LinearMap.id) := by
  dsimp only
  intro v
  let D : E →ₗ[ℝ] E := M.toLinearMap - LinearMap.id
  let A : E →ₗ[ℝ] E := M.symm.toLinearMap - LinearMap.id
  have hker : A.ker = D.ker := by
    ext x
    change M.symm x - x = 0 ↔ M x - x = 0
    rw [sub_eq_zero, sub_eq_zero]
    constructor
    · intro hx
      have h := congrArg M hx
      simpa only [M.apply_symm_apply] using h.symm
    · intro hx
      have h := congrArg M.symm hx
      simpa only [M.symm_apply_apply] using h.symm
  have hadj : A.adjoint = D := by
    change (M.symm.toLinearMap - (LinearMap.id : E →ₗ[ℝ] E)).adjoint =
      M.toLinearMap - LinearMap.id
    rw [map_sub, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm,
      LinearIsometryEquiv.symm_symm, LinearMap.adjoint_id]
  have horth : D.kerᗮ = D.range := by
    rw [← hker, LinearMap.orthogonal_ker, hadj]
  change D.ker.starProjection v = 0 ↔ v ∈ D.range
  rw [Submodule.starProjection_apply_eq_zero_iff, horth]

/-- For the SAME physical three-dimensional trace-Hilbert adjoint fiber,
zero invariant projection is exactly an actual cyclic coboundary value. -/
theorem kmInvariantProjection_zero_iff_range_difference
    (M : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2) :
    let V : Submodule ℝ HilbertSU2 :=
      LinearMap.ker (M.toLinearMap - LinearMap.id)
    ∀ v : HilbertSU2, V.starProjection v = 0 ↔
      v ∈ LinearMap.range (M.toLinearMap - LinearMap.id) :=
  kmProjection_zero_iff_range_difference_finite M

end CyclicInvariantAlgebra

section OriginalCorePairings

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
variable (A : TangentMatrixForm (𝓡 3) (M := Complement K))
variable (hA : ∀ p v, A p v ∈ su2)
variable (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
  (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

private theorem km_physical_pairings_integrable
    (f : Complement K → HilbertSU2)
    (a : ∀ p : Complement K, NativeOneForm K p)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a))
    (v : compactSmoothCore K nu z0) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    Integrable (fun p => inner ℝ (f p)
      ((coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov v.val.2) p))
      (patchedConeMeasure K nu) ∧
    Integrable (fun p => coloredCometric K nu z0 p (a p) (v.val.2 p))
      (patchedConeMeasure K nu) := by
  have hv := smoothNativeField_memL2 K hnu z0 v.val v.property
  have hTv := compactHessian_output_memL2 K hnu z0 A hA hreg v.val v.property
  have hleft := native_pairing_integrable K hnu.ne' z0
    (nativeZeroForm K f)
    (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg v.val))
    hf hTv
  have hright := native_pairing_integrable K hnu.ne' z0
    (kphi_scalar_native_oneform K a) (smoothNativeField K v.val) ha hv
  constructor
  · simpa only [extendedInner, nativeZeroForm, smoothNativeField,
      nativeConeExtendedHessian, coneSmoothExtendedHessian_apply,
      coloredCometric_frame K hnu.ne', ContinuousLinearMap.zero_apply,
      inner_zero_left, Finset.sum_const_zero, add_zero] using hleft
  · simpa only [extendedInner, kphi_scalar_native_oneform, smoothNativeField,
      inner_zero_left, zero_add] using hright

private theorem km_scalar_hessian_pairing
    (f : Complement K → HilbertSU2)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (v : compactSmoothCore K nu z0) :
    inner ℝ (toH K nu z0 (nativeZeroForm K f) hf)
      (toH K nu z0
        (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg v.val))
        (compactHessian_output_memL2 K hnu z0 A hA hreg v.val v.property)) =
      let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
      let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
      ∫ p, inner ℝ (f p)
        ((coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov v.val.2) p)
        ∂patchedConeMeasure K nu := by
  rw [toH_inner K hnu.ne' z0]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    simp only [extendedInner, nativeZeroForm, smoothNativeField,
      nativeConeExtendedHessian, coneSmoothExtendedHessian_apply,
      coloredCometric_frame K hnu.ne', ContinuousLinearMap.zero_apply,
      inner_zero_left, Finset.sum_const_zero, add_zero])

private theorem km_oneform_core_pairing
    (a : ∀ p : Complement K, NativeOneForm K p)
    (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a))
    (v : compactSmoothCore K nu z0) :
    inner ℝ (toH K nu z0 (kphi_scalar_native_oneform K a) ha)
      (compactCoreToH K z0 hnu v) =
      ∫ p, coloredCometric K nu z0 p (a p) (v.val.2 p)
        ∂patchedConeMeasure K nu := by
  change inner ℝ (toH K nu z0 (kphi_scalar_native_oneform K a) ha)
    (toH K nu z0 (smoothNativeField K v.val)
      (smoothNativeField_memL2 K hnu z0 v.val v.property)) = _
  rw [toH_inner K hnu.ne' z0]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    simp only [extendedInner, kphi_scalar_native_oneform, smoothNativeField,
      inner_zero_left, zero_add])


/-- KM5. The original physical degree-zero weak derivative is exactly the
negative SAME-H pairing for every original full compact smooth core test. -/
theorem km_physical_weak_gradient_iff_core_pairings
    (f : Complement K → HilbertSU2)
    (a : ∀ p : Complement K, NativeOneForm K p)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a)) :
    kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg f a ↔
    ∀ v : compactSmoothCore K nu z0,
      inner ℝ (toH K nu z0 (nativeZeroForm K f) hf)
        (compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg v)) =
      -inner ℝ (toH K nu z0 (kphi_scalar_native_oneform K a) ha)
        (compactCoreToH K z0 hnu v) := by
  constructor
  · intro hw v
    change inner ℝ (toH K nu z0 (nativeZeroForm K f) hf)
      (toH K nu z0
        (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg v.val))
        (compactHessian_output_memL2 K hnu z0 A hA hreg v.val v.property)) = _
    rw [km_scalar_hessian_pairing K hnu z0 A hA hreg f hf v,
      km_oneform_core_pairing K hnu z0 a ha v]
    exact hw v
  · intro hw v
    have hv := hw v
    change inner ℝ (toH K nu z0 (nativeZeroForm K f) hf)
      (toH K nu z0
        (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg v.val))
        (compactHessian_output_memL2 K hnu z0 A hA hreg v.val v.property)) = _ at hv
    rw [km_scalar_hessian_pairing K hnu z0 A hA hreg f hf v,
      km_oneform_core_pairing K hnu z0 a ha v] at hv
    exact hv

/-- KM6. Actual compact-graph closure and the scalar L2 weak primitive force
an actual pure-one-form kernel vector to vanish. The primitive is only in H. -/
theorem km_minimal_zero_graph_of_L2_weak_gradient
    (f : Complement K → HilbertSU2)
    (a : ∀ p : Complement K, NativeOneForm K p)
    (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
    (ha : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K a))
    (hw : kphi_scalar_physical_weak_gradient K hnu z0 A hA hreg f a)
    (hgraph : (toH K nu z0 (kphi_scalar_native_oneform K a) ha, 0) ∈
      (minimalHessian K hnu z0 A hA hreg).graph) :
    toH K nu z0 (kphi_scalar_native_oneform K a) ha = 0 := by
  let xi : H K nu := toH K nu z0 (nativeZeroForm K f) hf
  let q : H K nu := toH K nu z0 (kphi_scalar_native_oneform K a) ha
  have hpair := (km_physical_weak_gradient_iff_core_pairings
    K hnu z0 A hA hreg f a hf ha).mp hw
  let F : H K nu × H K nu → ℝ :=
    fun p => inner ℝ xi p.2 + inner ℝ q p.1
  have hF : Continuous F :=
    (continuous_const.inner continuous_snd).add (continuous_const.inner continuous_fst)
  have hclosed : IsClosed {p : H K nu × H K nu | F p = 0} :=
    isClosed_eq hF continuous_const
  have hcompact : compactHessianGraph K hnu z0 A hA hreg ⊆
      {p : H K nu × H K nu | F p = 0} := by
    rintro p ⟨c, hc, rfl⟩
    have hp := hpair (⟨c, hc⟩ : compactSmoothCore K nu z0)
    change inner ℝ xi
      (toH K nu z0
        (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg c))
        (compactHessian_output_memL2 K hnu z0 A hA hreg c hc)) =
      -inner ℝ q (toH K nu z0 (smoothNativeField K c)
        (smoothNativeField_memL2 K hnu z0 c hc)) at hp
    change inner ℝ xi
      (toH K nu z0
        (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg c))
        (compactHessian_output_memL2 K hnu z0 A hA hreg c hc)) +
      inner ℝ q (toH K nu z0 (smoothNativeField K c)
        (smoothNativeField_memL2 K hnu z0 c hc)) = 0
    linarith
  have hclosure := closure_minimal hcompact hclosed
  have hk : (q, 0) ∈ closure (compactHessianGraph K hnu z0 A hA hreg) := by
    change (q, 0) ∈ ((minimalHessian K hnu z0 A hA hreg).graph :
      Set (H K nu × H K nu)) at hgraph
    rw [minimalHessian_graph K hnu z0 A hA hreg] at hgraph
    exact hgraph
  have hz : F (q, 0) = 0 := hclosure hk
  have hqq : inner ℝ q q = 0 := by
    simpa only [F, inner_zero_right, zero_add] using hz
  change q = 0
  exact inner_self_eq_zero.mp hqq

end OriginalCorePairings

end KnotHolonomy.ProofExecution20261021.Task0608KernelMeasure
