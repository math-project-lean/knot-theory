import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketBoundarySafeCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Compactness.Compact
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
M442 SOURCE ONLY: actual SAME-packet relative regular boundary-safe Circle map.
Select ONE complete M429R1 bundle and retain every original29398-byte output.
New cutoffs/global scalar/gradient/alpha/finiteQ/beta are constructed internally.
The entire sigma tube and closed exterior are fixed; old nuInward and delta
remain the same. New exact germ radius is sigma, not the old fullrho.
Actual scalar right-arc regularity is supplied only on an ambient OPEN subset
of the complement containing the ENTIRE new1-fibre. No gradient/submersion/
regular-value provider is added to the original packet hypotheses.
No native/printer/probe/registration/canonical or W/Gauss/core-completion claim.
-/
set_option maxRecDepth 4096
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function Filter CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace
open MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace BigOperators
open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeNormalTransitions
open KnotHolonomy.ProofExecution20261021.Task0304ActualGeometricPathAvoidance
open KnotHolonomy.ProofExecution20261021.Task0304ActualLocalMeridianFunctional
open KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallMeridianIso
open KnotHolonomy.ProofExecution20261021.Task0304ActualWholeOverlapRelativeAgreement
open KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianFunctional
open KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianMonodromy
open KnotHolonomy.ProofExecution20261021.Task0304ActualConvexMeridianCocycle
open KnotHolonomy.ProofExecution20261021.Task0304ActualCechPartitionCircle
open KnotHolonomy.ProofExecution20261021.Task0304ActualCircleCharacterRealization
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCircleMeridianMap
open KnotHolonomy.ProofExecution20261021.Task0304ActualSameCirclePatchLog
open KnotHolonomy.ProofExecution20261021.Task0304ActualCutoffCircleHomotopy
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveNormalCircle
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Unknotting.SphereChart
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmoothNormalProjector
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothNormalFrame
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCoherentPolarComparison
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketPolarCircleGerm
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketBoundarySafeCircle

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketRegularBoundarySafeCircle

section RightArcHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private def periodOneCircle (t : ℝ) : Circle :=
  Circle.exp (2 * Real.pi * t)

private lemma periodOneCircle_add (s t : ℝ) :
    periodOneCircle (s+t) = periodOneCircle s * periodOneCircle t := by
  simp only [periodOneCircle, mul_add, Circle.exp_add]

private lemma circleTime_eq_periodOneCircle (t : ℝ) :
    AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
      (t : AddCircle (1 : ℝ)) = periodOneCircle t := by
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  simp only [div_one, periodOneCircle]

private def rightArcPhase (z : Circle) : ℝ :=
  Real.arctan ((z : ℂ).im / (z : ℂ).re) / (2 * Real.pi)

private lemma rightArcPhase_eq_arg (z : Circle) (hz : 0 < (z : ℂ).re) :
    rightArcPhase z = Complex.arg (z : ℂ) / (2 * Real.pi) := by
  have ha := abs_lt.mp
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  simp only [rightArcPhase]
  rw [← Complex.tan_arg (z : ℂ), Real.arctan_tan ha.1 ha.2]

private lemma rightArcPhase_mem (z : Circle) (hz : 0 < (z : ℂ).re) :
    |rightArcPhase z| < (1/4 : ℝ) := by
  have ha : |Complex.arg (z : ℂ)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [rightArcPhase_eq_arg z hz, abs_div,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
  nlinarith

private lemma periodOneCircle_rightArcPhase (z : Circle)
    (hz : 0 < (z : ℂ).re) : periodOneCircle (rightArcPhase z) = z := by
  rw [periodOneCircle, rightArcPhase_eq_arg z hz]
  have hc : 2 * Real.pi * (Complex.arg (z : ℂ) / (2 * Real.pi)) =
      Complex.arg (z : ℂ) := by
    field_simp [Real.pi_ne_zero] <;> ring
  rw [hc, Circle.exp_arg]

private lemma rightArcPhase_periodOneCircle (t : ℝ) (ht : |t| < (1/4 : ℝ)) :
    rightArcPhase (periodOneCircle t) = t := by
  have hp := Real.pi_pos
  have hab := abs_lt.mp ht
  have hsmall : -(Real.pi / 2) < 2 * Real.pi * t ∧
      2 * Real.pi * t < Real.pi / 2 := by
    constructor
    · have hm := mul_lt_mul_of_pos_left hab.1 (by positivity : 0 < 2 * Real.pi)
      nlinarith
    · have hm := mul_lt_mul_of_pos_left hab.2 (by positivity : 0 < 2 * Real.pi)
      nlinarith
  have harg : Complex.arg (Circle.exp (2 * Real.pi * t) : ℂ) =
      2 * Real.pi * t :=
    Circle.arg_exp (by nlinarith) (by nlinarith)
  simp only [rightArcPhase, periodOneCircle]
  rw [← Complex.tan_arg (Circle.exp (2 * Real.pi * t) : ℂ), harg,
    Real.arctan_tan hsmall.1 hsmall.2]
  field_simp [Real.pi_ne_zero] <;> ring

private lemma rightArcPhase_time_mul_eventually (z : Circle)
    (hz : 0 < (z : ℂ).re) :
    (fun t : ℝ => rightArcPhase (periodOneCircle t * z)) =ᶠ[𝓝 0]
      (fun t : ℝ => t + rightArcPhase z) := by
  have hb := abs_lt.mp (rightArcPhase_mem z hz)
  have hc : ContinuousAt (fun t : ℝ => t + rightArcPhase z) 0 :=
    continuousAt_id.add continuousAt_const
  have hn : ∀ᶠ t : ℝ in 𝓝 0,
      t + rightArcPhase z ∈ Ioo (-(1/4 : ℝ)) (1/4 : ℝ) :=
    hc.eventually (Ioo_mem_nhds (by simpa using hb.1) (by simpa using hb.2))
  filter_upwards [hn] with t ht
  have he : periodOneCircle t * z = periodOneCircle (t + rightArcPhase z) := by
    rw [periodOneCircle_add, periodOneCircle_rightArcPhase z hz]
  rw [he]
  exact rightArcPhase_periodOneCircle _ (abs_lt.mpr ht)

private lemma rightArcPhase_contDiffAt {F : E → Circle} {x : E}
    (hF : ContDiffAt ℝ ∞ (fun y => (F y : ℂ)) x)
    (hx : 0 < (F x : ℂ).re) :
    ContDiffAt ℝ ∞ (fun y => rightArcPhase (F y)) x := by
  have hre : ContDiffAt ℝ ∞ (fun y => (F y : ℂ).re) x := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using
      (Complex.reCLM.contDiff.contDiffAt.comp x hF)
  have him : ContDiffAt ℝ ∞ (fun y => (F y : ℂ).im) x := by
    simpa only [Function.comp_def, Complex.imCLM_apply] using
      (Complex.imCLM.contDiff.contDiffAt.comp x hF)
  have hratio : ContDiffAt ℝ ∞
      (fun y => (F y : ℂ).im / (F y : ℂ).re) x := by
    have hNs : (NormedField.toNormedSpace : NormedSpace ℝ ℝ) =
        (RCLike.toInnerProductSpaceReal : InnerProductSpace ℝ ℝ).toNormedSpace := by
      ext a b <;> rfl
    have hdiv := him.div hre (ne_of_gt hx)
    simp +instances only [hNs, Pi.div_apply] at hdiv
    convert hdiv using 1 <;> first
      | rfl
      | (funext z; rfl)
      | (ext a b <;> rfl)
  have hangle : ContDiffAt ℝ ∞
      (fun y => Real.arctan ((F y : ℂ).im / (F y : ℂ).re)) x := hratio.arctan
  simpa only [rightArcPhase, div_eq_mul_inv, smul_eq_mul, mul_comm] using
    (ContDiffAt.const_smul ((2 * Real.pi)⁻¹) hangle)

private lemma rightArcPhase_contDiffOn {F : E → Circle} {U : Set E}
    (hF : ContDiffOn ℝ ∞ (fun y => (F y : ℂ)) U)
    (hU : ∀ x ∈ U, 0 < (F x : ℂ).re) :
    ContDiffOn ℝ ∞ (fun y => rightArcPhase (F y)) U := by
  have hre : ContDiffOn ℝ ∞ (fun y => (F y : ℂ).re) U := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using
      (Complex.reCLM.contDiff.comp_contDiffOn hF)
  have him : ContDiffOn ℝ ∞ (fun y => (F y : ℂ).im) U := by
    simpa only [Function.comp_def, Complex.imCLM_apply] using
      (Complex.imCLM.contDiff.comp_contDiffOn hF)
  intro y hy
  have hratio : ContDiffWithinAt ℝ ∞
      (fun z => (F z : ℂ).im / (F z : ℂ).re) U y := by
    have hNs : (NormedField.toNormedSpace : NormedSpace ℝ ℝ) =
        (RCLike.toInnerProductSpaceReal : InnerProductSpace ℝ ℝ).toNormedSpace := by
      ext a b <;> rfl
    have hdiv := (him y hy).div (hre y hy) (ne_of_gt (hU y hy))
    simp +instances only [hNs, Pi.div_apply] at hdiv
    convert hdiv using 1 <;> first
      | rfl
      | (funext z; rfl)
      | (ext a b <;> rfl)
  have hangle : ContDiffWithinAt ℝ ∞
      (fun z => Real.arctan ((F z : ℂ).im / (F z : ℂ).re)) U y := hratio.arctan
  simpa only [rightArcPhase, div_eq_mul_inv, smul_eq_mul, mul_comm] using
    (ContDiffWithinAt.const_smul ((2 * Real.pi)⁻¹) hangle)

private def ambientCircle (O : TopologicalSpace.Opens E) (F : O → Circle) : E → Circle :=
  Function.extend Subtype.val F (fun _ => 1)

private lemma ambientCircle_apply (O : TopologicalSpace.Opens E) (F : O → Circle)
    (x : O) : ambientCircle O F x.val = F x := by
  exact Subtype.val_injective.extend_apply F (fun _ => 1) x

private lemma ambientCircle_coe_contDiffAt (O : TopologicalSpace.Opens E)
    (F : O → Circle) (hF : ContMDiff 𝓘(ℝ,E) (𝓡 1) ∞ F) (x : O) :
    ContDiffAt ℝ ∞ (fun y : E => (ambientCircle O F y : ℂ)) x.val := by
  let circleChart : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle := inferInstance
  letI circleChartUnfolded :
      ChartedSpace (EuclideanSpace ℝ (Fin 1)) ↥(Submonoid.unitSphere ℂ) := circleChart
  letI : Fact (Module.finrank ℝ ℂ = 1+1) := Complex.finrank_real_complex_fact
  have heq : (fun y : O => ambientCircle O F y.val) = F := by
    change (Function.extend Subtype.val F (fun _ => 1)) ∘ Subtype.val = F
    exact Function.extend_comp Subtype.val_injective F (fun _ => 1)
  have hsub : ContMDiffAt 𝓘(ℝ,E) (𝓡 1) ∞
      (fun y : O => ambientCircle O F y.val) x := by
    rw [heq]
    exact hF.contMDiffAt
  have hat : ContMDiffAt 𝓘(ℝ,E) (𝓡 1) ∞ (ambientCircle O F) x.val :=
    contMDiffAt_subtype_iff.mp hsub
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ ((↑) : Circle → ℂ) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  simpa only [Function.comp_def] using (hcoe.contMDiffAt.comp x.val hat).contDiffAt

private lemma rightArcPhase_fderiv_ne_zero_of_rotation
    (F : E → Circle) (center v w : E) (r : ℝ)
    (hF : ContDiffAt ℝ ∞ (fun y => (F y : ℂ)) (center + r • v))
    (hx : 0 < (F (center + r • v) : ℂ).re)
    (hOrbit : ∀ t : ℝ,
      F (center + r • (Real.cos (2 * Real.pi * t) • v +
        Real.sin (2 * Real.pi * t) • w)) =
      periodOneCircle t * F (center + r • v)) :
    fderiv ℝ (fun y => rightArcPhase (F y)) (center + r • v) ≠ 0 := by
  let gamma : ℝ → E := fun t => center + r •
    (Real.cos (2 * Real.pi * t) • v + Real.sin (2 * Real.pi * t) • w)
  have hgamma0 : gamma 0 = center + r • v := by simp [gamma]
  have hgamma : ContDiff ℝ ∞ gamma := by
    dsimp [gamma]
    fun_prop
  have hgammaD : HasDerivAt gamma (deriv gamma 0) 0 :=
    (hgamma.differentiable (by simp) (0 : ℝ)).hasDerivAt
  have hphase := rightArcPhase_contDiffAt hF hx
  have hchain := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    ((hphase.differentiableAt (by simp)).hasFDerivAt) hgammaD hgamma0.symm
  have hevent : ((fun y => rightArcPhase (F y)) ∘ gamma) =ᶠ[𝓝 0]
      (fun t : ℝ => t + rightArcPhase (F (center + r • v))) := by
    filter_upwards [rightArcPhase_time_mul_eventually (F (center + r • v)) hx] with t ht
    simpa only [Function.comp_def, gamma, hOrbit t] using ht
  have hone : HasDerivAt ((fun y => rightArcPhase (F y)) ∘ gamma) 1 0 :=
    ((hasDerivAt_id' (0 : ℝ)).add_const _).congr_of_eventuallyEq hevent
  have heq : (fderiv ℝ (fun y => rightArcPhase (F y)) (center + r • v))
      (deriv gamma 0) = 1 := hchain.unique hone
  intro hz
  rw [hz] at heq
  simpa using heq

private lemma circle_equivariance_of_add_phase {Y : Type*}
    (rot : ℝ → Y → Y) (psi : Y → Circle) (phi : Y → AddCircle (1 : ℝ))
    (hphi : ∀ y, phi y =
      (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm (psi y))
    (hequiv : ∀ t y, phi (rot t y) = (t : AddCircle (1 : ℝ)) + phi y) :
    ∀ t y, psi (rot t y) = periodOneCircle t * psi y := by
  let h : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hp : ∀ y, h (phi y) = psi y := by
    intro y
    rw [hphi y]
    exact h.apply_symm_apply (psi y)
  intro t y
  calc
    psi (rot t y) = h (phi (rot t y)) := (hp _).symm
    _ = h ((t : AddCircle (1 : ℝ)) + phi y) := congrArg h (hequiv t y)
    _ = h (t : AddCircle (1 : ℝ)) * h (phi y) := by
      simp only [h, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
    _ = periodOneCircle t * psi y := by
      rw [hp y]
      change AddCircle.homeomorphCircle one_ne_zero (t : AddCircle (1 : ℝ)) * psi y = _
      rw [circleTime_eq_periodOneCircle]

/-- 실제 Ru의 base/vector 식과 기존 polar 식만 받는 점별 소비. -/
private lemma rightArcPhase_fderiv_ne_zero_of_actual_polar_data {Y : Type*}
    (F : E → Circle) (rot : ℝ → Y → Y)
    (center vec quarter : Y → E) (angle : Y → ℝ) (psi : Y → Circle) (r : ℝ)
    (hcenter : ∀ t y, center (rot t y) = center y)
    (hangle : ∀ t y, angle (rot t y) = angle y)
    (hvec : ∀ t y, vec (rot t y) =
      Real.cos (2 * Real.pi * t) • vec y + Real.sin (2 * Real.pi * t) • quarter y)
    (hpsi : ∀ t y, psi (rot t y) = periodOneCircle t * psi y)
    (hpolar : ∀ y, F (center y + r • vec y) = periodOneCircle (-angle y) * psi y)
    (y : Y)
    (hF : ContDiffAt ℝ ∞ (fun z => (F z : ℂ)) (center y + r • vec y))
    (hx : 0 < (F (center y + r • vec y) : ℂ).re) :
    fderiv ℝ (fun z => rightArcPhase (F z)) (center y + r • vec y) ≠ 0 := by
  apply rightArcPhase_fderiv_ne_zero_of_rotation F (center y) (vec y) (quarter y) r hF hx
  intro t
  have hp := hpolar (rot t y)
  rw [hcenter t y, hvec t y, hangle t y, hpsi t y] at hp
  calc
    F (center y + r • (Real.cos (2 * Real.pi * t) • vec y +
      Real.sin (2 * Real.pi * t) • quarter y)) =
      periodOneCircle (-angle y) * (periodOneCircle t * psi y) := hp
    _ = periodOneCircle t * (periodOneCircle (-angle y) * psi y) := by ac_rfl
    _ = periodOneCircle t * F (center y + r • vec y) := by rw [hpolar y]

end RightArcHelpers

private theorem exists_small_nonzero_regular_value_actualE4
    (G : SphereChart.E4 → SphereChart.E4) (hG : ContDiff ℝ ∞ G) :
    ∀ eta : ℝ, 0 < eta →
      ∃ alpha : SphereChart.E4, alpha ≠ 0 ∧ ‖alpha‖ < eta ∧
        ∀ x : SphereChart.E4, G x = alpha → (fderiv ℝ G x).det ≠ 0 := by
  intro eta heta
  classical
  let mu : Measure SphereChart.E4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.addHaar
  letI : IsAddHaarMeasure mu := by
    dsimp only [mu]
    infer_instance
  letI : IsOpenPosMeasure mu := by infer_instance
  letI : NullSingletonClass mu := by infer_instance
  have hDiff : Differentiable ℝ G := hG.differentiable (by simp)
  let critical : Set SphereChart.E4 := {x | (fderiv ℝ G x).det = 0}
  have hcritical : mu (G '' critical) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (s := critical) (f := G) (f' := fun x => fderiv ℝ G x) mu
      (fun x _ => (hDiff x).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => hx)
  have hzero : mu ({0} : Set SphereChart.E4) = 0 := measure_singleton (0 : SphereChart.E4)
  let bad : Set SphereChart.E4 := (G '' critical) ∪ {0}
  have hbadNull : mu bad = 0 := measure_union_null hcritical hzero
  have hballPos : 0 < mu (Metric.ball (0 : SphereChart.E4) eta) :=
    Metric.measure_ball_pos mu (0 : SphereChart.E4) heta
  have hnotSubset : ¬ Metric.ball (0 : SphereChart.E4) eta ⊆ bad := by
    intro hsub
    have hballNull : mu (Metric.ball (0 : SphereChart.E4) eta) = 0 :=
      measure_mono_null hsub hbadNull
    exact (ne_of_gt hballPos) hballNull
  have hexists : ∃ alpha : SphereChart.E4,
      alpha ∈ Metric.ball (0 : SphereChart.E4) eta ∧ alpha ∉ bad := by
    by_contra h
    apply hnotSubset
    intro alpha halpha
    by_contra hnot
    exact h ⟨alpha,halpha,hnot⟩
  obtain ⟨alpha,halphaBall,halphaBad⟩ := hexists
  have halphaNorm : ‖alpha‖ < eta := by
    simpa only [Metric.mem_ball,dist_zero_right] using halphaBall
  refine ⟨alpha,?_,halphaNorm,?_⟩
  · intro h0
    apply halphaBad
    exact Or.inr (Set.mem_singleton_iff.mpr h0)
  · intro x hx hdet
    apply halphaBad
    exact Or.inl ⟨x,hdet,hx⟩


private theorem exists_local_injective_of_fderiv_det_ne_zero
    (G : SphereChart.E4 → SphereChart.E4) (hG : ContDiff ℝ ∞ G) (x : SphereChart.E4)
    (hdet : (fderiv ℝ G x).det ≠ 0) :
    ∃ U : Set SphereChart.E4, IsOpen U ∧ x ∈ U ∧ Set.InjOn G U := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hs : ContDiffAt ℝ ∞ G x := hG.contDiffAt
  have hd : HasFDerivAt G (fderiv ℝ G x) x :=
    (hs.differentiableAt hn).hasFDerivAt
  let e : SphereChart.E4 ≃L[ℝ] SphereChart.E4 :=
    (fderiv ℝ G x).toContinuousLinearEquivOfDetNeZero hdet
  have he : (e : SphereChart.E4 →L[ℝ] SphereChart.E4) = fderiv ℝ G x :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero (fderiv ℝ G x) hdet
  have hdEquiv : HasFDerivAt G (e : SphereChart.E4 →L[ℝ] SphereChart.E4) x := by
    simpa only [he] using hd
  let eLocal : OpenPartialHomeomorph SphereChart.E4 SphereChart.E4 :=
    hs.toOpenPartialHomeomorph G hdEquiv hn
  have hforward : (eLocal : SphereChart.E4 → SphereChart.E4) = G := rfl
  have hsource : x ∈ eLocal.source :=
    hs.mem_toOpenPartialHomeomorph_source hdEquiv hn
  refine ⟨eLocal.source, eLocal.open_source, hsource, ?_⟩
  simpa only [hforward] using eLocal.injOn

/-- Compact support excludes a nonzero fibre from infinity; IFT makes that fibre discrete. -/
private theorem compact_support_regular_finite_fibre
    (G : SphereChart.E4 → SphereChart.E4) (hG : ContDiff ℝ ∞ G) (hSupport : HasCompactSupport G)
    (alpha : SphereChart.E4) (halpha : alpha ≠ 0)
    (hRegular : ∀ x : SphereChart.E4, G x = alpha → (fderiv ℝ G x).det ≠ 0) :
    Set.Finite (G ⁻¹' ({alpha} : Set SphereChart.E4)) := by
  have hZero : (0 : SphereChart.E4) ∉ ({alpha} : Set SphereChart.E4) := by
    intro h
    exact halpha (Set.mem_singleton_iff.mp h).symm
  have hCompact : IsCompact (G ⁻¹' ({alpha} : Set SphereChart.E4)) :=
    hSupport.isCompact_preimage hG.continuous isClosed_singleton hZero
  have hDiscrete : IsDiscrete (G ⁻¹' ({alpha} : Set SphereChart.E4)) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    change G x = alpha at hx
    obtain ⟨U, hU, hxU, hInj⟩ :=
      exists_local_injective_of_fderiv_det_ne_zero G hG x (hRegular x hx)
    refine ⟨U, hU, ?_⟩
    ext y
    constructor
    · rintro ⟨hyU, hy⟩
      change G y = alpha at hy
      have hyx : y = x := hInj hyU hxU (hy.trans hx.symm)
      exact Set.mem_singleton_iff.mpr hyx
    · intro hy
      have hyx : y = x := Set.mem_singleton_iff.mp hy
      subst y
      exact ⟨hxU, hx⟩
  exact hCompact.finite hDiscrete


private theorem actual_compact_support_small_regular_finite_fibre
    (G : SphereChart.E4 → SphereChart.E4)
    (hG : ContDiff ℝ ∞ G) (hSupport : HasCompactSupport G)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ alpha : SphereChart.E4, alpha ≠ 0 ∧ ‖alpha‖ < eta ∧
      (∀ x : SphereChart.E4, G x = alpha → (fderiv ℝ G x).det ≠ 0) ∧
      Set.Finite (G ⁻¹' ({alpha} : Set SphereChart.E4)) := by
  obtain ⟨alpha,halpha,halphaSmall,hRegular⟩ :=
    exists_small_nonzero_regular_value_actualE4 G hG eta heta
  exact ⟨alpha,halpha,halphaSmall,hRegular,
    compact_support_regular_finite_fibre G hG hSupport alpha halpha hRegular⟩


section Coordinates
variable {E : Type*} [NormedAddCommGroup E]
private def coordinateCarrier (U : TopologicalSpace.Opens E) (nu : U → E)
    (r : ℝ) : Set E :=
  (Subtype.val : U → E) '' {y : U | ‖nu y‖ ≤ r}

private def coordinateNeighborhood (U : TopologicalSpace.Opens E) (nu : U → E)
    (r : ℝ) : Set E :=
  (Subtype.val : U → E) '' {y : U | ‖nu y‖ < r}

private theorem compact_lift_to_open (U : TopologicalSpace.Opens E) (C : Set E)
    (hC : IsCompact C) (hCU : C ⊆ (U : Set E)) :
    IsCompact {y : U | (y : E) ∈ C} := by
  have hRange : C ⊆ Set.range (Subtype.val : U → E) := by
    intro x hx
    exact ⟨⟨x, hCU hx⟩, rfl⟩
  exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hC hRange

private theorem coordinateCarrier_mem (U : TopologicalSpace.Opens E) (nu : U → E)
    (r : ℝ) (y : U) :
    (y : E) ∈ coordinateCarrier U nu r ↔ ‖nu y‖ ≤ r := by
  constructor
  · rintro ⟨z, hz, hzy⟩
    have h : z = y := Subtype.ext hzy
    change ‖nu z‖ ≤ r at hz
    simpa only [h] using hz
  · intro hy
    exact ⟨y, hy, rfl⟩

/-- Smaller carriers are closed sublevels INSIDE the actual compact lifted carrier. -/
private theorem coordinateCarrier_compact (U : TopologicalSpace.Opens E) (nu : U → E)
    (hnu : Continuous nu) (C : Set E) (hC : IsCompact C) (hCU : C ⊆ (U : Set E))
    (R : ℝ) (hCr : ∀ y : U, (y : E) ∈ C ↔ ‖nu y‖ ≤ R)
    (r : ℝ) (hrR : r ≤ R) :
    IsCompact (coordinateCarrier U nu r) ∧
      IsClosed (coordinateCarrier U nu r) ∧
      coordinateCarrier U nu r ⊆ (U : Set E) := by
  have hK : IsCompact {y : U | (y : E) ∈ C} := compact_lift_to_open U C hC hCU
  have hsub : {y : U | ‖nu y‖ ≤ r} ⊆ {y : U | (y : E) ∈ C} := by
    intro y hy
    exact (hCr y).2 (le_trans hy hrR)
  have hsmall : IsCompact {y : U | ‖nu y‖ ≤ r} :=
    IsCompact.of_isClosed_subset hK (isClosed_le hnu.norm continuous_const) hsub
  have hambient : IsCompact (coordinateCarrier U nu r) :=
    hsmall.image continuous_subtype_val
  refine ⟨hambient, hambient.isClosed, ?_⟩
  rintro x ⟨y, hy, rfl⟩
  exact y.property

private theorem coordinateNeighborhood_open (U : TopologicalSpace.Opens E)
    (nu : U → E) (hnu : Continuous nu) (r : ℝ) :
    IsOpen (coordinateNeighborhood U nu r) :=
  U.isOpen.isOpenMap_subtype_val _ (isOpen_lt hnu.norm continuous_const)

/-- Only relative closedness is asserted after puncturing; no compactness of S is claimed. -/
private theorem relative_carrier_neighborhood (U O : TopologicalSpace.Opens E)
    (nu : U → E) (hnu : Continuous nu) (r R : ℝ) (hrR : r < R)
    (hclosed : IsClosed (coordinateCarrier U nu r)) :
    let S : Set O := {x | (x : E) ∈ coordinateCarrier U nu r}
    let N : Set O := {x | (x : E) ∈ coordinateNeighborhood U nu R}
    IsClosed S ∧ IsOpen N ∧ S ⊆ N ∧ N ∈ 𝓝ˢ S := by
  dsimp only
  have hN : IsOpen {x : O | (x : E) ∈ coordinateNeighborhood U nu R} :=
    (coordinateNeighborhood_open U nu hnu R).preimage continuous_subtype_val
  have hSN : {x : O | (x : E) ∈ coordinateCarrier U nu r} ⊆
      {x : O | (x : E) ∈ coordinateNeighborhood U nu R} := by
    intro x hx
    rcases hx with ⟨y, hy, hyx⟩
    exact ⟨y, lt_of_le_of_lt hy hrR, hyx⟩
  exact ⟨hclosed.preimage continuous_subtype_val, hN, hSN, hN.mem_nhdsSet.mpr hSN⟩

end Coordinates

private theorem actual_tube_point_coordinates
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (epsilonTube : ℝ)
    (U : TopologicalSpace.Opens SphereChart.E4)
    (H : {z : normalTotalSpace X i // ‖z.val.2‖ < epsilonTube} ≃ₜ U)
    (hForward : ∀ z, (H z).val = i z.val.val.1 + z.val.val.2)
    (p : X) (v : SphereChart.E4) (hv : v ∈ normalPlane X i p)
    (hn : ‖v‖ < epsilonTube) :
    ∃ y : U, y.val = i p + v ∧
      (H.symm y).val.val.1 = p ∧ (H.symm y).val.val.2 = v := by
  let z : {z : normalTotalSpace X i // ‖z.val.2‖ < epsilonTube} :=
    ⟨⟨(p,v),hv⟩,hn⟩
  refine ⟨H z,hForward z,?_,?_⟩
  · rw [H.symm_apply_apply]
  · rw [H.symm_apply_apply]

/-- The geometric carrier is the closed sublevel of the SAME inverse radius. -/
private theorem actual_geometric_coordinate_carrier_eq
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (epsilonTube : ℝ)
    (U : TopologicalSpace.Opens SphereChart.E4)
    (H : {z : normalTotalSpace X i // ‖z.val.2‖ < epsilonTube} ≃ₜ U)
    (hForward : ∀ z, (H z).val = i z.val.val.1 + z.val.val.2)
    (r : ℝ) (hr : r < epsilonTube) :
    (fun z : X × SphereChart.E4 => i z.1 + z.2) ''
        {z : X × SphereChart.E4 | z.2 ∈ normalPlane X i z.1 ∧ ‖z.2‖ ≤ r} =
      coordinateCarrier U (fun y => (H.symm y).val.val.2) r := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨p,v⟩,⟨hv,hn⟩,rfl⟩
    obtain ⟨y,hy,hpi,hnu⟩ :=
      actual_tube_point_coordinates X i epsilonTube U H hForward p v hv (lt_of_le_of_lt hn hr)
    refine ⟨y,?_,hy⟩
    change ‖(H.symm y).val.val.2‖ ≤ r
    rw [hnu]
    exact hn
  · rintro x ⟨y,hn,hyx⟩
    let p : X := (H.symm y).val.val.1
    let v : SphereChart.E4 := (H.symm y).val.val.2
    have hv : v ∈ normalPlane X i p := (H.symm y).val.property
    refine ⟨(p,v),⟨hv,hn⟩,?_⟩
    calc
      i p + v = (H (H.symm y)).val := (hForward (H.symm y)).symm
      _ = y.val := congrArg Subtype.val (H.apply_symm_apply y)
      _ = x := hyx



private theorem exists_smooth_compact_cutoff
    {C D : Set SphereChart.E4} (hC : IsCompact C) (hD : IsOpen D) (hCD : C ⊆ D) :
    ∃ chi : SphereChart.E4 → ℝ, ∃ U0 : Set SphereChart.E4,
      IsOpen U0 ∧ C ⊆ U0 ∧ U0 ⊆ D ∧
      ContDiff ℝ ∞ chi ∧
      (∀ x, 0 ≤ chi x ∧ chi x ≤ 1) ∧
      HasCompactSupport chi ∧ tsupport chi ⊆ D ∧
      EqOn chi (fun _ => 1) U0 := by
  obtain ⟨W, hWo, hCW, hclWD, hclWcompact⟩ :=
    exists_open_between_and_isCompact_closure hC hD hCD
  obtain ⟨U0, hU0o, hCU0, hclU0W, _⟩ :=
    exists_open_between_and_isCompact_closure hC hWo hCW
  obtain ⟨chi, hchiSmooth, hchiRange, hchiSupport, hchiOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff
      (n := (⊤ : ℕ∞)) hWo isClosed_closure hclU0W
  have hU0D : U0 ⊆ D := by
    intro x hx
    exact hclWD (subset_closure (hclU0W (subset_closure hx)))
  refine ⟨chi, U0, hU0o, hCU0, hU0D, hchiSmooth, ?_, ?_, ?_, ?_⟩
  · intro x
    exact hchiRange ⟨x, rfl⟩
  · change IsCompact (tsupport chi)
    rw [tsupport, hchiSupport]
    exact hclWcompact
  · simpa only [tsupport, hchiSupport] using hclWD
  · intro x hx
    exact (hchiOne x).mp (subset_closure hx)

/-- Actual compactly supported scalar extension, equal to f on an OPEN neighborhood of H. -/
private theorem exists_compact_scalar_extension
    (V : TopologicalSpace.Opens SphereChart.E4) (H : Set SphereChart.E4)
    (hH : IsCompact H) (hHV : H ⊆ (V : Set SphereChart.E4))
    (f : SphereChart.E4 → ℝ) (hf : ContDiffOn ℝ ∞ f (V : Set SphereChart.E4)) :
    ∃ chiPrime g : SphereChart.E4 → ℝ, ∃ U0 : Set SphereChart.E4,
      IsOpen U0 ∧ H ⊆ U0 ∧ U0 ⊆ (V : Set SphereChart.E4) ∧
      ContDiff ℝ ∞ chiPrime ∧ HasCompactSupport chiPrime ∧
      tsupport chiPrime ⊆ (V : Set SphereChart.E4) ∧
      (∀ x, 0 ≤ chiPrime x ∧ chiPrime x ≤ 1) ∧
      EqOn chiPrime (fun _ => 1) U0 ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ y : V, g (y : SphereChart.E4) = chiPrime (y : SphereChart.E4) * f (y : SphereChart.E4)) ∧
      (∀ x : SphereChart.E4, x ∉ (V : Set SphereChart.E4) → g x = 0) ∧ EqOn g f U0 := by
  classical
  obtain ⟨chiPrime, U0, hU0o, hHU0, hU0V, hchi, hbounds, hchiSupport, hchiV, hchiOne⟩ :=
    exists_smooth_compact_cutoff hH V.isOpen hHV
  let fLocal : V → ℝ := fun y => chiPrime (y : SphereChart.E4) * f (y : SphereChart.E4)
  have hfV : ContMDiff 𝓘(ℝ, SphereChart.E4) 𝓘(ℝ) ∞ (fun y : V => f (y : SphereChart.E4)) :=
    hf.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun y => y.property)
  have hchiVdiff : ContMDiff 𝓘(ℝ, SphereChart.E4) 𝓘(ℝ) ∞
      (fun y : V => chiPrime (y : SphereChart.E4)) :=
    hchi.contMDiff.comp contMDiff_subtype_val
  have hfLocal : ContMDiff 𝓘(ℝ, SphereChart.E4) 𝓘(ℝ) ∞ fLocal := by
    have hB : IsBoundedBilinearMap ℝ (fun p : ℝ × ℝ => p.1 * p.2) :=
      { add_left := fun x₁ x₂ y => add_mul x₁ x₂ y
        smul_left := fun c x y => by
          simpa only [smul_eq_mul] using (mul_assoc c x y)
        add_right := fun x y₁ y₂ => mul_add x y₁ y₂
        smul_right := fun c x y => by
          simpa only [smul_eq_mul] using (mul_left_comm x c y)
        bound := ⟨1, zero_lt_one, fun x y => by
          simpa only [one_mul] using (norm_mul_le x y)⟩ }
    have hMulSmooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * p.2) :=
      hB.contDiff
    have hMulMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
        (fun p : ℝ × ℝ => p.1 * p.2) :=
      hMulSmooth.contMDiff
    have hLocalEq : fLocal =
        (fun p : ℝ × ℝ => p.1 * p.2) ∘
          (fun y : V => (chiPrime (y : SphereChart.E4), f (y : SphereChart.E4))) := by
      funext y
      rfl
    rw [hLocalEq]
    exact hMulMDiff.comp (hchiVdiff.prodMk_space hfV)
  have hK : IsCompact (tsupport chiPrime) := hchiSupport
  have hRange : tsupport chiPrime ⊆ Set.range (Subtype.val : V → SphereChart.E4) := by
    intro x hx
    exact ⟨⟨x, hchiV hx⟩, rfl⟩
  have hKV : IsCompact {y : V | (y : SphereChart.E4) ∈ tsupport chiPrime} :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK hRange
  have hfLocalSupport : HasCompactSupport fLocal := by
    apply HasCompactSupport.intro hKV
    intro y hy
    have hzero : chiPrime (y : SphereChart.E4) = 0 := by
      by_contra hne
      exact hy (subset_tsupport chiPrime hne)
    simp only [fLocal, hzero, zero_mul]
  let g : SphereChart.E4 → ℝ := (Subtype.val : V → SphereChart.E4).extend fLocal (fun _ : SphereChart.E4 => 0)
  have hg : ContDiff ℝ ∞ g :=
    (ContMDiff.extend_zero hfLocalSupport hfLocal).contDiff
  have hgSupport : HasCompactSupport g :=
    hfLocalSupport.extend_zero continuous_subtype_val
  have hOn : ∀ y : V, g (y : SphereChart.E4) = chiPrime (y : SphereChart.E4) * f (y : SphereChart.E4) := by
    intro y
    exact Subtype.val_injective.extend_apply fLocal (fun _ : SphereChart.E4 => 0) y
  have hOutside : ∀ x : SphereChart.E4, x ∉ (V : Set SphereChart.E4) → g x = 0 := by
    intro x hx
    have hn : ¬∃ y : V, (y : SphereChart.E4) = x := by
      rintro ⟨y, rfl⟩
      exact hx y.property
    exact Function.extend_apply' (f := (Subtype.val : V → SphereChart.E4))
      fLocal (fun _ : SphereChart.E4 => 0) x hn
  refine ⟨chiPrime, g, U0, hU0o, hHU0, hU0V, hchi, hchiSupport, hchiV,
    hbounds, hchiOne, hg, hgSupport, hOn, hOutside, ?_⟩
  intro x hx
  have hxV : x ∈ (V : Set SphereChart.E4) := hU0V hx
  calc
    g x = chiPrime x * f x := hOn ⟨x, hxV⟩
    _ = f x := by rw [hchiOne hx, one_mul]


private def actualGradient (g : SphereChart.E4 → ℝ) : SphereChart.E4 → SphereChart.E4 :=
  fun x => (InnerProductSpace.toDual ℝ SphereChart.E4).symm (fderiv ℝ g x)

private theorem actualGradient_properties
    (g : SphereChart.E4 → ℝ) (hg : ContDiff ℝ ∞ g) (hSupport : HasCompactSupport g) :
    ContDiff ℝ ∞ (actualGradient g) ∧
      HasCompactSupport (actualGradient g) ∧
      ∀ x alpha : SphereChart.E4,
        actualGradient g x = alpha ↔ fderiv ℝ g x = innerSL ℝ alpha := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ g) :=
    hg.fderiv_right (by simp [ENat.coe_top_add_one])
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ ∞
      ((fun L : StrongDual ℝ SphereChart.E4 =>
          (InnerProductSpace.toDual ℝ SphereChart.E4).symm L) ∘ fderiv ℝ g)
    exact
      ((InnerProductSpace.toDual ℝ SphereChart.E4).symm.toLinearIsometry.contDiff
        (n := ∞)).comp hD
  · change HasCompactSupport
      ((fun L : StrongDual ℝ SphereChart.E4 =>
          (InnerProductSpace.toDual ℝ SphereChart.E4).symm L) ∘ fderiv ℝ g)
    exact (hSupport.fderiv ℝ).comp_left
      (map_zero (InnerProductSpace.toDual ℝ SphereChart.E4).symm)
  · intro x alpha
    change
      (InnerProductSpace.toDual ℝ SphereChart.E4).symm (fderiv ℝ g x) = alpha ↔
        fderiv ℝ g x = (InnerProductSpace.toDual ℝ SphereChart.E4) alpha
    exact (InnerProductSpace.toDual ℝ SphereChart.E4).symm_apply_eq


private theorem compact_derivative_lower_bound_empty_safe
    (K U : Set SphereChart.E4) (hK : IsCompact K) (hU : IsOpen U)
    (f : SphereChart.E4 → ℝ)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hnz : ∀ x ∈ K \ U, fderiv ℝ f x ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K \ U, m ≤ ‖fderiv ℝ f x‖ := by
  have hS : IsCompact (K \ U) := hK.diff hU
  have hcont : ContinuousOn (fun x => ‖fderiv ℝ f x‖) (K \ U) := by
    intro x hx
    exact ((hf x hx.1).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  by_cases hne : (K \ U).Nonempty
  · obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn hne hcont
    refine ⟨‖fderiv ℝ f x‖,norm_pos_iff.mpr (hnz x hx),?_⟩
    intro y hy
    exact hmin hy
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx
    exact (hne ⟨x,hx⟩).elim

private theorem compact_derivative_upper_bound_empty_safe
    (K : Set SphereChart.E4) (hK : IsCompact K)
    (chi : SphereChart.E4 → ℝ)
    (hchi : ∀ x ∈ K, ContDiffAt ℝ ∞ chi x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖fderiv ℝ chi x‖ ≤ M := by
  have hcont : ContinuousOn (fun x => ‖fderiv ℝ chi x‖) K := by
    intro x hx
    exact ((hchi x hx).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  obtain ⟨C,hC⟩ := hK.bddAbove_image hcont
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro x hx
  exact (hC ⟨x,hx,rfl⟩).trans (le_max_right _ _)

private def parameterGauge (chi : SphereChart.E4 → ℝ) (alpha : SphereChart.E4) (beta : ℝ)
    (x : SphereChart.E4) : ℝ := chi x * (inner ℝ alpha x + beta)

private theorem abs_inner_affine_le_on_unitball
    (alpha x : SphereChart.E4) (beta : ℝ) (hx : ‖x‖ ≤ 1) :
    |inner ℝ alpha x + beta| ≤ ‖alpha‖ + |beta| := by
  calc
    |inner ℝ alpha x + beta| ≤ |inner ℝ alpha x| + |beta| := abs_add_le _ _
    _ ≤ ‖alpha‖ * ‖x‖ + |beta| :=
      add_le_add (abs_real_inner_le_norm alpha x) le_rfl
    _ ≤ ‖alpha‖ + |beta| := add_le_add
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (norm_nonneg alpha)) le_rfl

private theorem kappa_global_C0_bound
    (chi : SphereChart.E4 → ℝ)
    (hrange : ∀ x : SphereChart.E4, 0 ≤ chi x ∧ chi x ≤ 1)
    (hsupport : Function.support chi ⊆ Metric.ball (0 : SphereChart.E4) 1)
    (alpha : SphereChart.E4) (beta : ℝ) (x : SphereChart.E4) :
    |parameterGauge chi alpha beta x| ≤ ‖alpha‖ + |beta| := by
  change |chi x * (inner ℝ alpha x + beta)| ≤ ‖alpha‖ + |beta|
  by_cases hz : chi x = 0
  · simpa only [hz,zero_mul,abs_zero] using
      (add_nonneg (norm_nonneg alpha) (abs_nonneg beta))
  · have hxBall : x ∈ Metric.ball (0 : SphereChart.E4) 1 :=
      hsupport (show x ∈ Function.support chi from hz)
    have hx : ‖x‖ ≤ 1 :=
      (show ‖x‖ < 1 from by
        simpa only [Metric.mem_ball,dist_zero_right] using hxBall).le
    rw [abs_mul,abs_of_nonneg (hrange x).1]
    calc
      chi x * |inner ℝ alpha x + beta| ≤ 1 * |inner ℝ alpha x + beta| :=
        mul_le_mul_of_nonneg_right (hrange x).2 (abs_nonneg _)
      _ ≤ ‖alpha‖ + |beta| := by
        simpa only [one_mul] using abs_inner_affine_le_on_unitball alpha x beta hx

private theorem kappa_fderiv_explicit
    (chi : SphereChart.E4 → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (alpha : SphereChart.E4) (beta : ℝ) (x : SphereChart.E4) :
    fderiv ℝ (parameterGauge chi alpha beta) x =
      chi x • innerSL ℝ alpha + (inner ℝ alpha x + beta) • fderiv ℝ chi x := by
  have hc : HasFDerivAt chi (fderiv ℝ chi x) x :=
    ((hchi.differentiable (by simp)) x).hasFDerivAt
  have hl : HasFDerivAt (fun y : SphereChart.E4 => inner ℝ alpha y + beta)
      (innerSL ℝ alpha) x :=
    (innerSL ℝ alpha).hasFDerivAt.add_const beta
  exact (hc.mul hl).fderiv

private theorem kappa_C1_bound_on_unitball
    (chi : SphereChart.E4 → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hrange : ∀ x : SphereChart.E4, 0 ≤ chi x ∧ chi x ≤ 1)
    (alpha : SphereChart.E4) (beta M : ℝ) (x : SphereChart.E4)
    (hx : ‖x‖ ≤ 1) (hD : ‖fderiv ℝ chi x‖ ≤ M) :
    ‖fderiv ℝ (parameterGauge chi alpha beta) x‖ ≤
      (1 + M) * ‖alpha‖ + M * |beta| := by
  have hAbsChi : |chi x| ≤ 1 := by
    simpa only [abs_of_nonneg (hrange x).1] using (hrange x).2
  have hAffine := abs_inner_affine_le_on_unitball alpha x beta hx
  rw [kappa_fderiv_explicit chi hchi alpha beta x]
  calc
    ‖chi x • innerSL ℝ alpha + (inner ℝ alpha x + beta) • fderiv ℝ chi x‖ ≤
        ‖chi x • innerSL ℝ alpha‖ + ‖(inner ℝ alpha x + beta) • fderiv ℝ chi x‖ :=
      norm_add_le _ _
    _ = |chi x| * ‖alpha‖ + |inner ℝ alpha x + beta| * ‖fderiv ℝ chi x‖ := by
      simp only [norm_smul,Real.norm_eq_abs,innerSL_apply_norm]
    _ ≤ 1 * ‖alpha‖ + (‖alpha‖ + |beta|) * M :=
      add_le_add
        (mul_le_mul_of_nonneg_right hAbsChi (norm_nonneg alpha))
        (mul_le_mul hAffine hD (norm_nonneg _) (add_nonneg (norm_nonneg alpha) (abs_nonneg beta)))
    _ = (1 + M) * ‖alpha‖ + M * |beta| := by ring


private theorem quantitativeEtaArithmetic
    {m M η a b : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M)
    (hη : η = min (1 / 768 : ℝ) (m / (4 * (1 + M))))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haη : a < η) (hbη : b < η) :
    0 < η ∧ a + b < (1 / 384 : ℝ) ∧
      (1 + M) * a + M * b < m / 2 := by
  subst η
  have hden : 0 < 4 * (1 + M) := by
    nlinarith only [hM]
  have hηpos : 0 < min (1 / 768 : ℝ) (m / (4 * (1 + M))) := by
    exact lt_min (by norm_num) (div_pos hm hden)
  have hηcap : min (1 / 768 : ℝ) (m / (4 * (1 + M))) ≤
      (1 / 768 : ℝ) :=
    min_le_left _ _
  have hsum : a + b < (1 / 384 : ℝ) := by
    linarith only [haη, hbη, hηcap]
  have hηfrac : min (1 / 768 : ℝ) (m / (4 * (1 + M))) ≤
      m / (4 * (1 + M)) :=
    min_le_right _ _
  have haFrac : a < m / (4 * (1 + M)) :=
    lt_of_lt_of_le haη hηfrac
  have hbFrac : b < m / (4 * (1 + M)) :=
    lt_of_lt_of_le hbη hηfrac
  have haProd : a * (4 * (1 + M)) < m :=
    (lt_div_iff₀ hden).mp haFrac
  have hbProd : b * (4 * (1 + M)) < m :=
    (lt_div_iff₀ hden).mp hbFrac
  have hweighted : (1 + M) * a + M * b < m / 2 := by
    nlinarith only [ha, hb, haProd, hbProd]
  exact ⟨hηpos, hsum, hweighted⟩

private theorem exists_small_beta_avoiding_finite_image
    {E : Type*} (Q : Set E) (hQ : Q.Finite) (gAlpha : E → ℝ)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ beta : ℝ, |beta| < eta ∧ beta ∉ gAlpha '' Q := by
  have hfinite : (gAlpha '' Q).Finite := hQ.image gAlpha
  have hinterval : (Set.Ioo (-eta) eta).Infinite :=
    Set.Ioo_infinite (lt_trans (neg_lt_zero.mpr heta) heta)
  obtain ⟨beta, hbeta, havoid⟩ := hinterval.exists_notMem_finite hfinite
  exact ⟨beta, abs_lt.mpr hbeta, havoid⟩

private theorem m442_compact_restricted_pullback
    {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (O B : Set X) (hB : IsCompact B) (hBO : B ⊆ O)
    (F : C(O, Y)) (A : Set Y) (hA : IsClosed A) :
    IsCompact {x : X | ∃ hx : x ∈ B, F ⟨x, hBO hx⟩ ∈ A} := by
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let bToO : B → O := fun b => ⟨b.val, hBO b.property⟩
  have hbToO : Continuous bToO := continuous_subtype_val.subtype_mk _
  have hpre : IsClosed {b : B | F (bToO b) ∈ A} :=
    hA.preimage (F.continuous.comp hbToO)
  have hset : Subtype.val '' {b : B | F (bToO b) ∈ A} =
      {x : X | ∃ hx : x ∈ B, F ⟨x, hBO hx⟩ ∈ A} := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.property, hb⟩
    · rintro ⟨hx, hFx⟩
      exact ⟨⟨x, hx⟩, hFx, rfl⟩
  rw [← hset]
  exact hpre.isCompact.image continuous_subtype_val

private def m442_arc_middle
    {E : Type*} [NormedAddCommGroup E]
    (K Usigma : Set E) (hKU : K ⊆ Usigma)
    (F : C(↥(Kᶜ), Circle)) (A : Set Circle) : Set E :=
  {x | ∃ hx : x ∈ Metric.closedBall (0 : E) 1 \ Usigma,
    F ⟨x, fun hxK => hx.2 (hKU hxK)⟩ ∈ A}

private theorem m442_arc_middle_compact
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (K Usigma : Set E) (hK : IsClosed K) (hU : IsOpen Usigma)
    (hKU : K ⊆ Usigma) (F : C(↥(Kᶜ), Circle)) (A : Set Circle)
    (hA : IsClosed A)
    (hOutside : ∀ x : ↥(Kᶜ), 1 ≤ ‖x.val‖ → F x ∉ A) :
    IsOpen Kᶜ ∧ IsCompact (m442_arc_middle K Usigma hKU F A) ∧
      m442_arc_middle K Usigma hKU F A ⊆ Metric.ball (0 : E) 1 ∧
      m442_arc_middle K Usigma hKU F A ⊆ Kᶜ := by
  let B : Set E := Metric.closedBall (0 : E) 1 \ Usigma
  have hB : IsCompact B := (isCompact_closedBall (0 : E) 1).diff hU
  have hBO : B ⊆ Kᶜ := by
    intro x hx hxK
    exact hx.2 (hKU hxK)
  have hCompact : IsCompact (m442_arc_middle K Usigma hKU F A) :=
    m442_compact_restricted_pullback Kᶜ B hB hBO F A hA
  have hO : m442_arc_middle K Usigma hKU F A ⊆ Kᶜ := by
    rintro x ⟨hx, _hFx⟩ hxK
    exact hx.2 (hKU hxK)
  have hBall : m442_arc_middle K Usigma hKU F A ⊆ Metric.ball (0 : E) 1 := by
    rintro x ⟨hx, hFx⟩
    have hxO : x ∈ Kᶜ := fun hxK => hx.2 (hKU hxK)
    have hnorm : ‖x‖ < 1 := by
      by_contra hn
      exact (hOutside ⟨x, hxO⟩ (le_of_not_gt hn)) hFx
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hnorm
  exact ⟨hK.isOpen_compl, hCompact, hBall, hO⟩

private def m442_critical_middle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K1 : Set E) (f : E → ℝ) : Set E :=
  {x | x ∈ K1 ∧ fderiv ℝ f x = 0}

private def m442_critical_support_domain
    {E : Type*} [NormedAddCommGroup E]
    (V Csigma : Set E) (f : E → ℝ) : Set E :=
  (((Metric.ball (0 : E) 1) ∩ V) ∩ {x | |f x| < (1 : ℝ) / 64}) \ Csigma

private theorem m442_critical_middle_compact_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K K1 Csigma V : Set E) (hK1 : IsCompact K1)
    (hK1ball : K1 ⊆ Metric.ball (0 : E) 1) (hK1O : K1 ⊆ Kᶜ)
    (hCsigma : IsCompact Csigma) (hV : IsOpen V) (hK1V : K1 ⊆ V)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f V)
    (hPhase : ∀ x ∈ K1, |f x| ≤ (1 : ℝ) / 96)
    (hPolar : ∀ x : E, x ∈ Csigma → x ∉ K → x ∈ V → fderiv ℝ f x ≠ 0) :
    IsCompact (m442_critical_middle K1 f) ∧
      Disjoint (m442_critical_middle K1 f) Csigma ∧
      IsOpen (m442_critical_support_domain V Csigma f) ∧
      m442_critical_middle K1 f ⊆ m442_critical_support_domain V Csigma f := by
  have hdfV : ContinuousOn (fderiv ℝ f) V :=
    hf.continuousOn_fderiv_of_isOpen hV (by simp)
  have hdfK1 : ContinuousOn (fderiv ℝ f) K1 := hdfV.mono hK1V
  have hCritClosed : IsClosed (m442_critical_middle K1 f) := by
    change IsClosed (K1 ∩ (fderiv ℝ f) ⁻¹' ({0} : Set (E →L[ℝ] ℝ)))
    exact hdfK1.preimage_isClosed_of_isClosed hK1.isClosed isClosed_singleton
  have hCritCompact : IsCompact (m442_critical_middle K1 f) :=
    hK1.of_isClosed_subset hCritClosed (fun _ hx => hx.1)
  have hNotCsigma : ∀ x ∈ m442_critical_middle K1 f, x ∉ Csigma := by
    intro x hx hxC
    exact (hPolar x hxC (hK1O hx.1) (hK1V hx.1)) hx.2
  have hDisjoint : Disjoint (m442_critical_middle K1 f) Csigma :=
    Set.disjoint_left.mpr (fun _ hx => hNotCsigma _ hx)
  have hBand : IsOpen {r : ℝ | |r| < (1 : ℝ) / 64} :=
    isOpen_lt continuous_abs continuous_const
  have hWindow : IsOpen (V ∩ {x : E | |f x| < (1 : ℝ) / 64}) := by
    change IsOpen (V ∩ f ⁻¹' {r : ℝ | |r| < (1 : ℝ) / 64})
    exact hf.continuousOn.isOpen_inter_preimage hV hBand
  have hD : IsOpen (m442_critical_support_domain V Csigma f) := by
    change IsOpen ((((Metric.ball (0 : E) 1) ∩ V) ∩
      {x : E | |f x| < (1 : ℝ) / 64}) \ Csigma)
    simpa only [Set.inter_assoc] using
      ((Metric.isOpen_ball.inter hWindow).sdiff hCsigma.isClosed)
  have hSub : m442_critical_middle K1 f ⊆ m442_critical_support_domain V Csigma f := by
    intro x hx
    have hsmall : |f x| < (1 : ℝ) / 64 :=
      lt_of_le_of_lt (hPhase x hx.1) (by norm_num)
    exact ⟨⟨⟨hK1ball hx.1, hK1V hx.1⟩, hsmall⟩, hNotCsigma x hx⟩
  exact ⟨hCritCompact, hDisjoint, hD, hSub⟩

private theorem m442_actual_arc_critical_topology
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (K Usigma Csigma V : Set E) (hK : IsClosed K) (hU : IsOpen Usigma)
    (hKU : K ⊆ Usigma) (F : C(↥(Kᶜ), Circle)) (A : Set Circle) (hA : IsClosed A)
    (hOutside : ∀ x : ↥(Kᶜ), 1 ≤ ‖x.val‖ → F x ∉ A)
    (hCsigma : IsCompact Csigma) (hV : IsOpen V)
    (hArcV : m442_arc_middle K Usigma hKU F A ⊆ V)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f V)
    (hPhase : ∀ x ∈ m442_arc_middle K Usigma hKU F A, |f x| ≤ (1 : ℝ) / 96)
    (hPolar : ∀ x : E, x ∈ Csigma → x ∉ K → x ∈ V → fderiv ℝ f x ≠ 0) :
    IsCompact (m442_arc_middle K Usigma hKU F A) ∧
      m442_arc_middle K Usigma hKU F A ⊆ Metric.ball (0 : E) 1 ∧
      IsCompact (m442_critical_middle (m442_arc_middle K Usigma hKU F A) f) ∧
      Disjoint (m442_critical_middle (m442_arc_middle K Usigma hKU F A) f) Csigma ∧
      IsOpen (m442_critical_support_domain V Csigma f) ∧
      m442_critical_middle (m442_arc_middle K Usigma hKU F A) f ⊆
        m442_critical_support_domain V Csigma f := by
  obtain ⟨_hOopen, hMiddle, hBall, hO⟩ :=
    m442_arc_middle_compact K Usigma hK hU hKU F A hA hOutside
  obtain ⟨hCrit, hDisjoint, hD, hSub⟩ :=
    m442_critical_middle_compact_support K (m442_arc_middle K Usigma hKU F A)
      Csigma V hMiddle hBall hO hCsigma hV hArcV f hf hPhase hPolar
  exact ⟨hMiddle, hBall, hCrit, hDisjoint, hD, hSub⟩

/-- Exact strict geometric tube: this is a neighborhood of the whole zero section. -/
private theorem actual_geometric_coordinate_neighborhood_eq
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (epsilonTube : ℝ)
    (U : TopologicalSpace.Opens SphereChart.E4)
    (H : {z : normalTotalSpace X i // ‖z.val.2‖ < epsilonTube} ≃ₜ U)
    (hForward : ∀ z, (H z).val = i z.val.val.1 + z.val.val.2)
    (r : ℝ) (hr : r ≤ epsilonTube) :
    (fun z : X × SphereChart.E4 => i z.1 + z.2) ''
      {z : X × SphereChart.E4 | z.2 ∈ normalPlane X i z.1 ∧ ‖z.2‖ < r} =
      coordinateNeighborhood U (fun y => (H.symm y).val.val.2) r := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨p,v⟩,⟨hv,hn⟩,rfl⟩
    obtain ⟨y,hy,hpi,hnu⟩ :=
      actual_tube_point_coordinates X i epsilonTube U H hForward p v hv (lt_of_lt_of_le hn hr)
    exact ⟨y,by change ‖(H.symm y).val.val.2‖ < r; rw [hnu]; exact hn,hy⟩
  · rintro x ⟨y,hn,hy⟩
    refine ⟨((H.symm y).val.val.1,(H.symm y).val.val.2),
      ⟨(H.symm y).val.property,hn⟩,?_⟩
    exact (hForward (H.symm y)).symm.trans
      ((congrArg Subtype.val (H.apply_symm_apply y)).trans hy)

private theorem periodOneCircle_zero : periodOneCircle 0 = 1 := by
  simp [periodOneCircle]

private theorem periodOneCircle_contMDiff :
    ContMDiff 𝓘(ℝ) (𝓡 1) ∞ periodOneCircle := by
  exact contMDiff_circleExp.comp (contMDiff_const.mul contMDiff_id)

/-- A common REAL sheet, rather than merely equality modulo integers. -/
private theorem exterior_sheet_avoids_small_arc (t s : ℝ)
    (ht : -(63/64 : ℝ) < t ∧ t < -(1/64 : ℝ))
    (hs : |s| ≤ (1/96 : ℝ)) : periodOneCircle t ≠ periodOneCircle s := by
  intro heq
  have hadd : periodOneCircle (t-s) = 1 := by
    have := congrArg (fun z : Circle => z * periodOneCircle (-s)) heq
    simpa only [← periodOneCircle_add,add_neg_cancel,periodOneCircle_zero,sub_eq_add_neg] using this
  have hz : ((t-s : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    apply (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).injective
    calc
      AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          ((t-s : ℝ) : AddCircle (1 : ℝ)) = periodOneCircle (t-s) :=
        circleTime_eq_periodOneCircle (t-s)
      _ = 1 := hadd
      _ = AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) 0 := by
        simp [AddCircle.homeomorphCircle_apply]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  have hnReal : (n : ℝ) = t-s := by simpa using hn
  obtain ⟨hsl,hsu⟩ := abs_le.mp hs
  have hlo : (-1 : ℤ) < n := by
    exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by rw [hnReal]; linarith [ht.1])
  have hhi : n < (0 : ℤ) := by
    exact_mod_cast (show (n : ℝ) < 0 by rw [hnReal]; linarith [ht.2])
  omega

/-- Actual fibre rotations make the principal phase noncritical throughout the
punctured protected carrier wherever the right-arc phase is smooth. -/
private theorem actual_polar_phase_regular_on_carrier
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (K : Set SphereChart.E4)
    (hRange : Set.range i = K) (hK : IsClosed K)
    (epsilonTube rho sigma : ℝ) (hRho : rho < epsilonTube) (hSigma : sigma < rho)
    (quarter : X → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (Ru : C(Circle × unitNormalTotalSpace X i,unitNormalTotalSpace X i))
    (hBase : ∀ z v, (Ru (z,v)).val.1 = v.val.1)
    (hVector : ∀ z v, (Ru (z,v)).val.2 =
      (z : ℂ).re • v.val.2 + (z : ℂ).im • quarter v.val.1 v.val.2)
    (psi : C(unitNormalTotalSpace X i,Circle))
    (hPsi : ∀ t v, psi (Ru (periodOneCircle t,v)) = periodOneCircle t * psi v)
    (angle : X → ℝ)
    (Ejoint : C((Set.Ioo (0 : ℝ) epsilonTube) × unitNormalTotalSpace X i,
      ULift.{u} ↥(Kᶜ)))
    (hPhysical : ∀ rv, (Ejoint rv).down.val = i rv.2.val.1 + rv.1.val • rv.2.val.2)
    (F : (⟨Kᶜ, hK.isOpen_compl⟩ : TopologicalSpace.Opens SphereChart.E4) → Circle)
    (hF : ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞ F)
    (hGerm : ∀ rv, (rv.1 : ℝ) < rho → F (Ejoint rv).down =
      periodOneCircle (-angle rv.2.val.1) * psi rv.2)
    (x : SphereChart.E4)
    (hxC : x ∈ (fun z : X × SphereChart.E4 => i z.1+z.2) ''
      {z | z.2 ∈ normalPlane X i z.1 ∧ ‖z.2‖ ≤ sigma})
    (hxO : x ∉ K)
    (hxRe : 0 < ((ambientCircle ⟨Kᶜ,hK.isOpen_compl⟩ F x : Circle) : ℂ).re) :
    fderiv ℝ (fun y => rightArcPhase (ambientCircle ⟨Kᶜ,hK.isOpen_compl⟩ F y)) x ≠ 0 := by
  rcases hxC with ⟨⟨p,v⟩,⟨hv,hn⟩,hpoint⟩
  have hv0 : v ≠ 0 := by
    intro heq
    apply hxO
    rw [← hRange]
    exact ⟨p,by simpa [heq] using hpoint⟩
  let r : ℝ := ‖v‖
  have hr : 0 < r := norm_pos_iff.mpr hv0
  have hrE : r < epsilonTube := lt_of_le_of_lt hn (hSigma.trans hRho)
  let vn : SphereChart.E4 := r⁻¹ • v
  have hvn : vn ∈ normalPlane X i p := (normalPlane X i p).smul_mem _ hv
  have hvnNorm : ‖vn‖ = 1 := by
    simp only [vn,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    exact inv_mul_cancel₀ (ne_of_gt hr)
  let y : unitNormalTotalSpace X i := ⟨(p,vn),hvn,hvnNorm⟩
  have hrv : r • vn = v := by
    simp only [vn,smul_smul,mul_inv_cancel₀ (ne_of_gt hr),one_smul]
  have hxy : i y.val.1 + r • y.val.2 = x := by
    change i p + r • vn = x
    rw [hrv]
    exact hpoint
  let O : TopologicalSpace.Opens SphereChart.E4 := ⟨Kᶜ,hK.isOpen_compl⟩
  let Fa : SphereChart.E4 → Circle := ambientCircle O F
  have hpolar (w : unitNormalTotalSpace X i) :
      Fa (i w.val.1 + r • w.val.2) = periodOneCircle (-angle w.val.1) * psi w := by
    let rv : (Set.Ioo (0 : ℝ) epsilonTube) × unitNormalTotalSpace X i := (⟨r,hr,hrE⟩,w)
    rw [← hPhysical rv]
    exact (ambientCircle_apply O F (Ejoint rv).down).trans
      (hGerm rv (lt_of_le_of_lt hn hSigma))
  have hvec (t : ℝ) (w : unitNormalTotalSpace X i) :
      (Ru (periodOneCircle t,w)).val.2 =
        Real.cos (2*Real.pi*t) • w.val.2 +
          Real.sin (2*Real.pi*t) • quarter w.val.1 w.val.2 := by
    simpa only [periodOneCircle,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] using hVector (periodOneCircle t) w
  have hSmooth : ContDiffAt ℝ ∞ (fun z => (Fa z : ℂ)) x :=
    ambientCircle_coe_contDiffAt O F hF ⟨x,hxO⟩
  have h := rightArcPhase_fderiv_ne_zero_of_actual_polar_data Fa
    (fun t w => Ru (periodOneCircle t,w)) (fun w => i w.val.1) (fun w => w.val.2)
    (fun w => quarter w.val.1 w.val.2) (fun w => angle w.val.1) psi r
    (fun t w => congrArg i (hBase _ _))
    (fun t w => congrArg angle (hBase _ _)) hvec hPsi hpolar y
    (by simpa only [hxy] using hSmooth) (by simpa only [hxy] using hxRe)
  simpa only [hxy] using h


/- SOURCE ONLY: namespace-body fragment, not elaborated/kernel checked.
Insert in Task0304ActualPacketRegularBoundarySafeCircle after its existing
RightArcHelpers. Existing private dependencies are referenced, not copied:
periodOneCircle, circleTime_eq_periodOneCircle, rightArcPhase,
rightArcPhase_periodOneCircle, rightArcPhase_mem,
periodOneCircle_rightArcPhase, rightArcPhase_contDiffAt,
ambientCircle, ambientCircle_apply, ambientCircle_coe_contDiffAt.
No continuity of ambientCircle outside O is assumed or asserted. -/

private lemma m442_periodOneCircle_zero : periodOneCircle (0 : ℝ) = (1 : Circle) := by
  simp only [periodOneCircle, mul_zero, Circle.exp_zero]

private lemma m442_rightArcPhase_one : rightArcPhase (1 : Circle) = 0 := by
  have hzero := rightArcPhase_periodOneCircle (0 : ℝ)
    (by norm_num : |(0 : ℝ)| < (1 / 4 : ℝ))
  simpa only [m442_periodOneCircle_zero] using hzero

private def m442_actual_rightarc_domain
    (O : TopologicalSpace.Opens SphereChart.E4) (F : O → Circle) : Set SphereChart.E4 :=
  {x | x ∈ (O : Set SphereChart.E4) ∧ 0 < (ambientCircle O F x : ℂ).re}

private def m442_actual_rightarc_scalar
    (O : TopologicalSpace.Opens SphereChart.E4) (F : O → Circle)
    (x : SphereChart.E4) : ℝ :=
  rightArcPhase (ambientCircle O F x)

private lemma m442_actual_rightarc_domain_facts
    (O : TopologicalSpace.Opens SphereChart.E4) (F : O → Circle)
    (hF : ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞ F) :
    IsOpen (m442_actual_rightarc_domain O F) ∧
    ∃ hVO : m442_actual_rightarc_domain O F ⊆ (O : Set SphereChart.E4),
      ContDiffOn ℝ ∞ (m442_actual_rightarc_scalar O F)
        (m442_actual_rightarc_domain O F) ∧
      (∀ (x : SphereChart.E4) (hx : x ∈ m442_actual_rightarc_domain O F),
        periodOneCircle (m442_actual_rightarc_scalar O F x) = F ⟨x,hVO hx⟩ ∧
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (m442_actual_rightarc_scalar O F x : AddCircle (1 : ℝ)) = F ⟨x,hVO hx⟩ ∧
        |m442_actual_rightarc_scalar O F x| < (1 / 4 : ℝ) ∧
        (m442_actual_rightarc_scalar O F x = 0 ↔ F ⟨x,hVO hx⟩ = 1)) ∧
      ∀ x : O, F x = 1 → x.val ∈ m442_actual_rightarc_domain O F := by
  have hAmbOn : ContinuousOn
      (fun x : SphereChart.E4 => (ambientCircle O F x : ℂ))
      (O : Set SphereChart.E4) := by
    intro x hx
    exact (ambientCircle_coe_contDiffAt O F hF (⟨x,hx⟩ : O)).continuousAt.continuousWithinAt
  have hReOn : ContinuousOn
      (fun x : SphereChart.E4 => (ambientCircle O F x : ℂ).re)
      (O : Set SphereChart.E4) := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.continuous.comp_continuousOn hAmbOn
  have hVopen : IsOpen (m442_actual_rightarc_domain O F) := by
    change IsOpen ((O : Set SphereChart.E4) ∩
      (fun x : SphereChart.E4 => (ambientCircle O F x : ℂ).re) ⁻¹' Set.Ioi (0 : ℝ))
    exact hReOn.isOpen_inter_preimage O.isOpen isOpen_Ioi
  have hVO : m442_actual_rightarc_domain O F ⊆ (O : Set SphereChart.E4) :=
    fun _ hx => hx.1
  have hSmooth : ContDiffOn ℝ ∞ (m442_actual_rightarc_scalar O F)
      (m442_actual_rightarc_domain O F) := by
    intro x hx
    have hAt := ambientCircle_coe_contDiffAt O F hF (⟨x,hx.1⟩ : O)
    exact (rightArcPhase_contDiffAt (F := ambientCircle O F) (x := x)
      hAt hx.2).contDiffWithinAt
  refine ⟨hVopen, hVO, hSmooth, ?_, ?_⟩
  · intro x hx
    have hq : periodOneCircle (m442_actual_rightarc_scalar O F x) = F ⟨x,hVO hx⟩ := by
      calc
        periodOneCircle (m442_actual_rightarc_scalar O F x) = ambientCircle O F x :=
          periodOneCircle_rightArcPhase _ hx.2
        _ = F ⟨x,hVO hx⟩ := ambientCircle_apply O F (⟨x,hVO hx⟩ : O)
    have hqCircle :
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (m442_actual_rightarc_scalar O F x : AddCircle (1 : ℝ)) = F ⟨x,hVO hx⟩ := by
      rw [circleTime_eq_periodOneCircle]
      exact hq
    have hbound : |m442_actual_rightarc_scalar O F x| < (1 / 4 : ℝ) :=
      rightArcPhase_mem _ hx.2
    have hzero : m442_actual_rightarc_scalar O F x = 0 ↔ F ⟨x,hVO hx⟩ = 1 := by
      constructor
      · intro hx0
        have hq0 := hq
        rw [hx0, m442_periodOneCircle_zero] at hq0
        exact hq0.symm
      · intro hF1
        change rightArcPhase (ambientCircle O F x) = 0
        rw [ambientCircle_apply O F (⟨x,hVO hx⟩ : O), hF1]
        exact m442_rightArcPhase_one
    exact ⟨hq, hqCircle, hbound, hzero⟩
  · intro x hF1
    change x.val ∈ (O : Set SphereChart.E4) ∧ 0 < (ambientCircle O F x.val : ℂ).re
    refine ⟨x.property, ?_⟩
    rw [ambientCircle_apply O F x, hF1]
    norm_num
/-
SOURCE-ONLY integration fragment. Insert these declarations in the consumer's existing
RightArcHelpers scope, after its private periodOneCircle/rightArcPhase helpers.
This is deliberately not a standalone module: private dependencies are not imported.
No native Lean, printer, probe, or kernel check has been performed on this fragment.
-/

section LocalPhaseGaugeFragment

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma gauge_periodOneCircle_re_pos (t : ℝ) (ht : |t| < (1/4 : ℝ)) :
    0 < (periodOneCircle t : ℂ).re := by
  change 0 < (Circle.exp (2 * Real.pi * t) : ℂ).re
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  have hTwoPi : 0 < (2 : ℝ) * Real.pi := by positivity
  have hlo := mul_lt_mul_of_pos_left hl hTwoPi
  have hhi := mul_lt_mul_of_pos_left hu hTwoPi
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hlo], by nlinarith [hhi]⟩

private lemma local_phase_gauge_base_values {F : E → Circle} {k : E → ℝ} {x : E}
    (hGauge : periodOneCircle (-k x) * F x = 1)
    (hkSmall : |k x| < (1/4 : ℝ)) :
    0 < (F x : ℂ).re ∧ rightArcPhase (F x) = k x := by
  have hq0 : periodOneCircle 0 = 1 := by
    simp only [periodOneCircle, mul_zero, Circle.exp_zero]
  have hprod : periodOneCircle (-k x) * F x =
      periodOneCircle (-k x) * periodOneCircle (k x) := by
    rw [hGauge, ← periodOneCircle_add, neg_add_cancel, hq0]
  have hFx : F x = periodOneCircle (k x) := mul_left_cancel hprod
  constructor
  · rw [hFx]
    exact gauge_periodOneCircle_re_pos _ hkSmall
  · rw [hFx]
    exact rightArcPhase_periodOneCircle _ hkSmall

private theorem local_phase_gauge_eventually {F : E → Circle} {k : E → ℝ} {x : E}
    (hF : ContDiffAt ℝ ∞ (fun y => (F y : ℂ)) x)
    (hk : ContinuousAt k x)
    (hGauge : periodOneCircle (-k x) * F x = 1)
    (hkSmall : |k x| < (1/4 : ℝ)) :
    (fun y => rightArcPhase (periodOneCircle (-k y) * F y)) =ᶠ[𝓝 x]
      (fun y => rightArcPhase (F y) - k y) := by
  obtain ⟨hFx, hPhase0⟩ := local_phase_gauge_base_values hGauge hkSmall
  let d : E → ℝ := fun y => rightArcPhase (F y) - k y
  have hdCont : ContinuousAt d x :=
    (rightArcPhase_contDiffAt hF hFx).continuousAt.sub hk
  have hd0 : d x = 0 := by
    change rightArcPhase (F x) - k x = 0
    rw [hPhase0, sub_self]
  have hdMem : d x ∈ Ioo (-(1/4 : ℝ)) (1/4 : ℝ) := by
    rw [hd0]
    constructor <;> norm_num
  have hSmall : ∀ᶠ y in 𝓝 x, d y ∈ Ioo (-(1/4 : ℝ)) (1/4 : ℝ) :=
    hdCont.eventually_mem (isOpen_Ioo.mem_nhds hdMem)
  have hReCont : ContinuousAt (fun y => (F y : ℂ).re) x :=
    Complex.continuous_re.continuousAt.comp hF.continuousAt
  have hRePos : ∀ᶠ y in 𝓝 x, 0 < (F y : ℂ).re :=
    hReCont.eventually_mem (isOpen_Ioi.mem_nhds hFx)
  filter_upwards [hRePos, hSmall] with y hyRe hySmall
  have he : periodOneCircle (-k y) * F y = periodOneCircle (d y) := by
    change periodOneCircle (-k y) * F y =
      periodOneCircle (rightArcPhase (F y) - k y)
    rw [sub_eq_add_neg, periodOneCircle_add, periodOneCircle_rightArcPhase (F y) hyRe]
    exact mul_comm _ _
  rw [he]
  exact rightArcPhase_periodOneCircle _ (abs_lt.mpr hySmall)

private theorem local_phase_gauge_fderiv_eq {F : E → Circle} {k : E → ℝ} {x : E}
    (hF : ContDiffAt ℝ ∞ (fun y => (F y : ℂ)) x)
    (hk : ContinuousAt k x)
    (hGauge : periodOneCircle (-k x) * F x = 1)
    (hkSmall : |k x| < (1/4 : ℝ)) :
    fderiv ℝ (fun y => rightArcPhase (periodOneCircle (-k y) * F y)) x =
      fderiv ℝ (fun y => rightArcPhase (F y) - k y) x :=
  (local_phase_gauge_eventually hF hk hGauge hkSmall).fderiv_eq

end LocalPhaseGaugeFragment

/-!
M442 SOURCE-ONLY splice fragment, NOT a standalone imported module.
Paste after the existing completed helper declarations in the SAME central module
and namespace:
  KnotHolonomy.ProofExecution20261021.Task0304ActualPacketRegularBoundarySafeCircle

Central reference: proof/m442_actual_packet_regular_boundary_safe_circle/
Task0304ActualPacketRegularBoundarySafeCircle.lean.
Only its exact helper HEADERS and namespace metadata were inspected; helper bodies
are called, never copied. No native Lean/printer/probe, old-artifact edit, central
source edit, new map/domain/geometry tuple, or gradient/fibre-provider input.

The actual geometric gate supplies hCritical/hCriticalD and actual open D⊆ball∩V.
They are derived internal facts, not new final-public assumptions. In particular
Root instantiates D with its actual critical-support domain (also disjoint from
Csigma); tsupport kappa⊆D then gives the required zeros there and outside the ball.
All proof bodies below are complete candidates, unelaborated and uncompiled.
-/
open scoped ContDiff Topology

private theorem m442_exists_regular_perturbation_core
    (K1 D : Set SphereChart.E4) (V : TopologicalSpace.Opens SphereChart.E4)
    (hK1 : IsCompact K1)
    (hK1ball : K1 ⊆ Metric.ball (0 : SphereChart.E4) 1)
    (hK1V : K1 ⊆ (V : Set SphereChart.E4))
    (hD : IsOpen D) (hDball : D ⊆ Metric.ball (0 : SphereChart.E4) 1)
    (hDV : D ⊆ (V : Set SphereChart.E4))
    (f : SphereChart.E4 → ℝ) (hf : ContDiffOn ℝ ∞ f (V : Set SphereChart.E4))
    (hCritical : IsCompact {x : SphereChart.E4 | x ∈ K1 ∧ fderiv ℝ f x = 0})
    (hCriticalD : {x : SphereChart.E4 | x ∈ K1 ∧ fderiv ℝ f x = 0} ⊆ D) :
    ∃ kappa : SphereChart.E4 → ℝ,
      ContDiff ℝ ∞ kappa ∧ HasCompactSupport kappa ∧ tsupport kappa ⊆ D ∧
      (∀ x : SphereChart.E4, |kappa x| < (1 / 384 : ℝ)) ∧
      ∀ x ∈ K1, f x = kappa x →
        fderiv ℝ (fun y => f y - kappa y) x ≠ 0 := by
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M496_PROGRESS CORE_ENTRY {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M496_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  classical
  -- 1. Actual critical plateau from the existing cutoff constructor.
  obtain ⟨chi, U0, hU0, hCriticalU0, _hU0D, hchi, hchiRange, hchiSupport,
      hchiD, hchiOne⟩ :=
    exists_smooth_compact_cutoff hCritical hD hCriticalD
  -- 2. Actual scalar extension, equal to f on an OPEN neighborhood of K1
  --    and of the whole cutoff support, then its actual Riesz gradient.
  let H : Set SphereChart.E4 := K1 ∪ tsupport chi
  have hH : IsCompact H := hK1.union hchiSupport
  have hHV : H ⊆ (V : Set SphereChart.E4) := by
    intro x hx
    rcases hx with hx | hx
    · exact hK1V hx
    · exact hDV (hchiD hx)
  obtain ⟨_chiPrime, g, W, hW, hHW, _hWV, _hchiPrime,
      _hchiPrimeSupport, _hchiPrimeV, _hchiPrimeRange, _hchiPrimeOne,
      hg, hgSupport, _hgProduct, _hgOutside, hgf⟩ :=
    exists_compact_scalar_extension V H hH hHV f hf
  obtain ⟨hGradient, hGradientSupport, hGradientIff⟩ :=
    actualGradient_properties g hg hgSupport
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M496_PROGRESS CORE_GRADIENT_SUPPLIED {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M496_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  have hfAt : ∀ x ∈ K1, ContDiffAt ℝ ∞ f x := by
    intro x hx
    exact hf.contDiffAt (V.isOpen.mem_nhds (hK1V hx))
  have hDgf : ∀ x ∈ K1, fderiv ℝ g x = fderiv ℝ f x := by
    intro x hx
    have hxW : x ∈ W := hHW (Or.inl hx)
    have hEq : g =ᶠ[𝓝 x] f := by
      filter_upwards [hW.mem_nhds hxW] with y hy
      exact hgf hy
    exact Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hEq
  -- 3. Empty-safe transition lower and cutoff upper derivative bounds.
  have hOutsideCritical : ∀ x ∈ K1 \ U0, fderiv ℝ f x ≠ 0 := by
    intro x hx hzero
    exact hx.2 (hCriticalU0 ⟨hx.1, hzero⟩)
  obtain ⟨m, hm, hLower⟩ :=
    compact_derivative_lower_bound_empty_safe K1 U0 hK1 hU0 f hfAt hOutsideCritical
  obtain ⟨M, hM, hUpper⟩ :=
    compact_derivative_upper_bound_empty_safe K1 hK1 chi (fun _ _ => hchi.contDiffAt)
  -- 4. The actual numerical eta, before alpha and beta are selected.
  let eta : ℝ := min (1 / 768 : ℝ) (m / (4 * (1 + M)))
  have heta : 0 < eta := by
    dsimp only [eta]
    apply lt_min
    · norm_num
    · exact div_pos hm (mul_pos (by norm_num) (by linarith))
  -- 5. CALL the existing actual-gradient Sard/IFT/finite-fibre chain.
  obtain ⟨alpha, _hAlphaNonzero, hAlphaSmall, _hAlphaRegular, hQFinite⟩ :=
    actual_compact_support_small_regular_finite_fibre
      (actualGradient g) hGradient hGradientSupport eta heta
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M496_PROGRESS CORE_SARD_SUPPLIED {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M496_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  let Q : Set SphereChart.E4 := actualGradient g ⁻¹' ({alpha} : Set SphereChart.E4)
  have hQ : Q.Finite := hQFinite
  let gAlpha : SphereChart.E4 → ℝ := fun x => g x - inner ℝ alpha x
  obtain ⟨beta, hBetaSmall, hBetaAvoid⟩ :=
    exists_small_beta_avoiding_finite_image Q hQ gAlpha eta heta
  obtain ⟨_hetaAgain, hC0Small, hC1Small⟩ :=
    quantitativeEtaArithmetic (m := m) (M := M) (η := eta)
      (a := ‖alpha‖) (b := |beta|) hm hM rfl
      (norm_nonneg alpha) (abs_nonneg beta) hAlphaSmall hBetaSmall
  let kappa : SphereChart.E4 → ℝ := parameterGauge chi alpha beta
  have hInner : ContDiff ℝ ∞ (fun x : SphereChart.E4 => inner ℝ alpha x) := by
    exact (show ContDiff ℝ ∞ (fun _ : SphereChart.E4 => alpha) from
      contDiff_const).inner ℝ
      (show ContDiff ℝ ∞ (fun x : SphereChart.E4 => x) from contDiff_id)
  have hAffine : ContDiff ℝ ∞ (fun x : SphereChart.E4 => inner ℝ alpha x + beta) := by
    exact hInner.add
      (show ContDiff ℝ ∞ (fun _ : SphereChart.E4 => beta) from contDiff_const)
  have hB : IsBoundedBilinearMap ℝ (fun p : ℝ × ℝ => p.1 * p.2) :=
    { add_left := fun x₁ x₂ y => add_mul x₁ x₂ y
      smul_left := fun c x y => by
        simpa only [smul_eq_mul] using (mul_assoc c x y)
      add_right := fun x y₁ y₂ => mul_add x y₁ y₂
      smul_right := fun c x y => by
        simpa only [smul_eq_mul] using (mul_left_comm x c y)
      bound := ⟨1, zero_lt_one, fun x y => by
        simpa only [one_mul] using (norm_mul_le x y)⟩ }
  have hMulSmooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * p.2) :=
    hB.contDiff
  have hKappaMul : kappa =
      (fun x : SphereChart.E4 => chi x * (inner ℝ alpha x + beta)) := by
    funext x
    rfl
  have hKappaSmul : kappa =
      (fun x : SphereChart.E4 => chi x • (inner ℝ alpha x + beta)) := by
    funext x
    rfl
  have hkappa : ContDiff ℝ ∞ kappa := by
    rw [hKappaMul]
    exact hMulSmooth.comp₂ hchi hAffine
  have hkappaSupport : HasCompactSupport kappa := by
    rw [hKappaMul]
    exact hchiSupport.mul_right
  have hKappaChi : tsupport kappa ⊆ tsupport chi := by
    rw [hKappaSmul]
    exact tsupport_smul_subset_left chi
      (fun x : SphereChart.E4 => inner ℝ alpha x + beta)
  have hKappaD : tsupport kappa ⊆ D := hKappaChi.trans hchiD
  have hChiBall : Function.support chi ⊆ Metric.ball (0 : SphereChart.E4) 1 :=
    (subset_tsupport chi).trans (hchiD.trans hDball)
  have hKappaC0 : ∀ x : SphereChart.E4, |kappa x| < (1 / 384 : ℝ) := by
    intro x
    exact lt_of_le_of_lt
      (kappa_global_C0_bound chi hchiRange hChiBall alpha beta x) hC0Small
  have hSubDerivative : ∀ x ∈ K1,
      fderiv ℝ (fun y => f y - kappa y) x =
        fderiv ℝ f x - fderiv ℝ kappa x := by
    intro x hx
    have hdf : HasFDerivAt f (fderiv ℝ f x) x :=
      ((hfAt x hx).differentiableAt (by simp)).hasFDerivAt
    have hdk : HasFDerivAt kappa (fderiv ℝ kappa x) x :=
      (hkappa.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    exact (hdf.sub hdk).fderiv
  refine ⟨kappa, hkappa, hkappaSupport, hKappaD, hKappaC0, ?_⟩
  intro x hx hLevel hzero
  have hDerivsEqual : fderiv ℝ f x = fderiv ℝ kappa x :=
    sub_eq_zero.mp ((hSubDerivative x hx).symm.trans hzero)
  by_cases hxU0 : x ∈ U0
  · -- Plateau: df=innerSL alpha forces x into the ACTUAL finite fibre Q;
    -- beta was chosen to exclude the corresponding scalar level value.
    have hChiOneX : chi x = 1 := hchiOne hxU0
    have hChiEq : chi =ᶠ[𝓝 x] (fun _ : SphereChart.E4 => (1 : ℝ)) := by
      filter_upwards [hU0.mem_nhds hxU0] with y hy
      exact hchiOne hy
    have hDchi : fderiv ℝ chi x = 0 := by
      have hEqD : fderiv ℝ chi x =
          fderiv ℝ (fun _ : SphereChart.E4 => (1 : ℝ)) x :=
        Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hChiEq
      exact hEqD.trans (fderiv_const_apply (𝕜 := ℝ) (1 : ℝ))
    have hDkappa : fderiv ℝ kappa x = innerSL ℝ alpha := by
      simpa only [kappa, hChiOneX, hDchi, one_smul, smul_zero, add_zero] using
        kappa_fderiv_explicit chi hchi alpha beta x
    have hDfAlpha : fderiv ℝ f x = innerSL ℝ alpha := hDerivsEqual.trans hDkappa
    have hGradientX : actualGradient g x = alpha :=
      (hGradientIff x alpha).2 ((hDgf x hx).trans hDfAlpha)
    have hxQ : x ∈ Q := hGradientX
    have hKappaX : kappa x = inner ℝ alpha x + beta := by
      simp only [kappa, parameterGauge, hChiOneX, one_mul]
    have hValue : gAlpha x = beta := by
      dsimp only [gAlpha]
      linarith [hLevel, hKappaX, hgf (hHW (Or.inl hx))]
    exact hBetaAvoid ⟨x, hxQ, hValue⟩
  · -- Transition: the original derivative lower bound dominates Dkappa.
    have hxUnit : ‖x‖ ≤ 1 := le_of_lt (by
      simpa only [Metric.mem_ball, dist_zero_right] using hK1ball hx)
    have hDKappaBound : ‖fderiv ℝ kappa x‖ ≤
        (1 + M) * ‖alpha‖ + M * |beta| :=
      kappa_C1_bound_on_unitball chi hchi hchiRange alpha beta M x hxUnit (hUpper x hx)
    have hDFLower : m ≤ ‖fderiv ℝ f x‖ := hLower x ⟨hx, hxU0⟩
    have hNormEqual : ‖fderiv ℝ f x‖ = ‖fderiv ℝ kappa x‖ :=
      congrArg norm hDerivsEqual
    linarith
theorem ball_safe_packet_actual_regular_boundary_safe_circle :
∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
          (c : Plane ≃L[ℝ] ℂ)
          (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
          (w : ClassicalSliceWitness.{u} (targetKnot m))
          (P : BallSafeChosenPacket m hm h2 w),
          ∃ cSigma : ChartedSpace Plane P.Sigma,
            letI : ChartedSpace Plane P.Sigma := cSigma
            ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
              letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
              ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
              (∀ p : P.Sigma, Injective
                (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
              ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
                (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
                (∀ d1 ∈ C, ∀ d2 ∈ C,
                  ∀ y ∈ (d1.symm.trans d2).source,
                    0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
                ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
                  ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                      y ∈ P.K ↔ ((A p).E y).2 = 0,
                    (∀ p q : P.Sigma,
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                        (hZero q) (fun _ hx => hx.2) =
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                        (hZero p) (fun _ hx => hx.1)) ∧
                    ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                      ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
(
(
(((∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                                              (gamma : Path x x) (Gamma : C(I, ℝ)),
                                              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                                              Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) ∧
                                            ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                                              mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                                                  (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                                                (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                                              let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                                                (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                                              ∀ (r : ℝ) (hr : F (gamma 0) = (r : AddCircle (1 : ℝ))),
                                                let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
                                                  (F.comp gamma.toContinuousMap) r hr
                                                Gamma 0 = r ∧
                                                  (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) ∧
                                                  Gamma 1 - r = 1) ∧
                        ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                          let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
                            (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
                              ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
                                (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
                          ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
                            ∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
                              (h y : AddCircle (1 : ℝ)) =
                                F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
(∀ p : P.Sigma, Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2) ∧
(∀ p : P.Sigma, (normalProjector P.Sigma P.iSigma p).range =
  normalPlane P.Sigma P.iSigma p) ∧
Continuous (fun p : P.Sigma => normalProjector P.Sigma P.iSigma p) ∧
∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
  let T : Type := ↥(Metric.ball a D.ρ)
  let R : Type := BoundedRadius D.η
  let r0 : R := ⟨D.η / 2, by constructor <;> linarith [D.normal_positive]⟩
  let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
      ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
        (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
  ∃ J : ((T × R) × AddCircle (1 : ℝ)) ≃ₜ
      ULift.{u} (PuncturedPatch c (A p).E P.K a D),
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)),
      J (b,z) = ULift.up
        ((puncturedPatchHomeomorph c (A p).E P.K (hZero p) a D).symm
          (b.1,(puncturedDiskPolar D.η).symm
            ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) z,b.2)))) ∧
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)), theta (J (b,z)) = z) ∧
    ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
      (∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
        (h y : AddCircle (1 : ℝ)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
      ∃ k : C(T, ℝ),
        (∀ v : T, k v = h (J ((v,r0),0))) ∧
      (∀ v : T, (k v : AddCircle (1 : ℝ)) =
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
      (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
          (F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) =
            ((h (J ((v,r),z)) - k v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∃ H : C(I × ((T × R) × AddCircle (1 : ℝ)), AddCircle (1 : ℝ)),
        (∀ (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (t,((v,r),z)) =
            F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
              (((t : ℝ) * (h (J ((v,r),z)) - k v) : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ (b : T × R) (z : AddCircle (1 : ℝ)), H (0,(b,z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J (b,z)))) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)), H (1,((v,r),z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ))) ∧
        (∀ (t : I) (v : T), H (t,((v,r0),0)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
        (∀ (v : T) (r : R) (z w : AddCircle (1 : ℝ)),
          H (1,((v,r),z+w)) = H (1,((v,r),z)) + w) ∧
        (∀ (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r1),z)) = H (1,((v,r2),z)))
) ∧
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph P.Sigma Plane → P.Sigma →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => P.iSigma (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : P.Sigma) → Orientation ℝ (normalPlane P.Sigma P.iSigma p) (Fin 2))
    (quarterTurn : P.Sigma → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (R : C(Circle × normalTotalSpace P.Sigma P.iSigma, normalTotalSpace P.Sigma P.iSigma))
    (Ru : C(Circle × unitNormalTotalSpace P.Sigma P.iSigma, unitNormalTotalSpace P.Sigma P.iSigma)),
(Continuous quarterTurn ∧
  (∀ (p : P.Sigma) (d : OpenPartialHomeomorph P.Sigma Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : P.Sigma) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
    b.toBasis.orientation = oN p →
      quarterTurn p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : P.Sigma, (quarterTurn p).comp (quarterTurn p) = -(normalProjector P.Sigma P.iSigma p) ∧
    (quarterTurn p).range = normalPlane P.Sigma P.iSigma p ∧
    (∀ v ∈ tangentPlane P.Sigma P.iSigma p, quarterTurn p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪quarterTurn p v,w⟫_ℝ = -⟪v,quarterTurn p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane P.Sigma P.iSigma p, ‖quarterTurn p v‖ = ‖v‖)) ∧
  (∀ (z : Circle) (v : normalTotalSpace P.Sigma P.iSigma),
    normalProjection P.Sigma P.iSigma (R (z,v)) = normalProjection P.Sigma P.iSigma v ∧
    (R (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    ‖(R (z,v)).val.2‖ = ‖v.val.2‖) ∧
  (∀ v : normalTotalSpace P.Sigma P.iSigma, R (1,v) = v) ∧
  (∀ (z w : Circle) (v : normalTotalSpace P.Sigma P.iSigma), R (z*w,v) = R (z,R (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : normalTotalSpace P.Sigma P.iSigma => R (z,v))) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma (Ru (z,v)) = unitNormalProjection P.Sigma P.iSigma v ∧
    (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    R (z,⟨v.val,v.property.1⟩) = ⟨(Ru (z,v)).val,(Ru (z,v)).property.1⟩) ∧
  (∀ v : unitNormalTotalSpace P.Sigma P.iSigma, Ru (1,v) = v) ∧
  (∀ (z w : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z*w,v) = Ru (z,Ru (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : unitNormalTotalSpace P.Sigma P.iSigma => Ru (z,v))) ∧
  (∀ (v w : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma v = unitNormalProjection P.Sigma P.iSigma w →
      ∃! z : Circle, Ru (z,v) = w) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z,v) = v ↔ z = 1)) ∧
let cMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    Complex.basisOneI c.toLinearEquiv.toLinearMap
let δc : ℝ := cMatrix.det
let «σ» : ℤ := if 0 < δc then 1 else -1
δc ≠ 0 ∧ («σ» = 1 ∨ «σ» = -1) ∧
∃ (muG : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ)
  (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ))),
  (∀ y, G y = «σ» • F y) ∧
  (∀ z, muG z = «σ» * mu z) ∧
  LinearMap.ker muG = LinearMap.ker mu ∧
  (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
    (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
      Gamma 1 - Gamma 0 = (muG (loopClassZ gamma) : ℝ)) ∧
  (
  ∀ (p : P.Sigma) (D : ProductBallData c (A p).E (0 : Plane)),
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
        b.toBasis.orientation = oN p →
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ nu : C(Circle, PuncturedPatch c (A p).E P.K (0 : Plane) D),
            (∀ z : Circle, (nu z).val = P.iSigma p + ε •
              ((z : ℂ).re • (b 0 : SphereChart.E4) +
                (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
            quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) ∧
            ∃ v0 : unitNormalTotalSpace P.Sigma P.iSigma,
              v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
              (∀ z : Circle,
                (nu z).val = P.iSigma p + ε • (Ru (z,v0)).val.2 ∧
                (nu z).val = P.iSigma p + ε •
                  (R (z,⟨v0.val,v0.property.1⟩)).val.2) ∧
            let localGamma := (positiveLoop.map nu.continuous).map
              (continuous_uliftUp (X := PuncturedPatch c (A p).E P.K (0 : Plane) D))
            let gamma := localGamma.map
              (globalPuncturedPatchInclusion.{u} c (A p).E P.K (0 : Plane) D).continuous
            loopClassZ localGamma = «σ» • loopClassZ
              (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) (0 : Plane) D) ∧
            mu (loopClassZ gamma) = «σ» ∧ muG (loopClassZ gamma) = 1 ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = («σ» : ℝ)) ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
                Gamma 1 - Gamma 0 = 1)
  ) ∧
let N := normalTotalSpace P.Sigma P.iSigma
let T : N → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
∃ (epsilonTube : ℝ) (hEpsilonTube : 0 < epsilonTube),
  let D : Set N := {z | ‖z.val.2‖ < epsilonTube}
  ∃ hU : IsOpen (T '' D),
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    ∃ H : D ≃ₜ U,
      (∀ z : D, (H z).val = T z.val) ∧
      let piTube : U → P.Sigma := fun y => (H.symm y).val.val.1
      let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
      ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ piTube ∧
      ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ nuTube ∧
      (∀ y : U, nuTube y ∈ normalPlane P.Sigma P.iSigma (piTube y) ∧
        ‖nuTube y‖ < epsilonTube ∧ P.iSigma (piTube y) + nuTube y = y.val) ∧
      (∀ p : P.Sigma, ∃ hp : ‖(0 : SphereChart.E4)‖ < epsilonTube,
        let zp : D := ⟨⟨(p,0),(normalPlane P.Sigma P.iSigma p).zero_mem⟩,hp⟩
        (H zp).val = P.iSigma p ∧ piTube (H zp) = p ∧ nuTube (H zp) = 0) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ Set.range P.iSigma) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ P.K) ∧
      let Y := unitNormalTotalSpace P.Sigma P.iSigma
      let circleTime : ℝ → Circle := fun t =>
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (t : AddCircle (1 : ℝ))
      let rho : ℝ → Y → Y := fun t v => Ru (circleTime t,v)
      Continuous (fun tv : ℝ × Y => rho tv.1 tv.2) ∧
      (∀ v : Y, rho 0 v = v) ∧
      (∀ s t : ℝ, ∀ v : Y, rho (s+t) v = rho s (rho t v)) ∧
      (∀ v : Y, rho 1 v = v) ∧
      (
      ∀ (r : ℝ), 0 < r → r < epsilonTube →
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + r • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
      ) ∧
      let rAnchor : Set.Ioo (0 : ℝ) epsilonTube :=
        ⟨epsilonTube / 2, by constructor <;> linarith⟩
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + (rAnchor : ℝ) • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  (
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
                  ) ∧
          ∃ unitNu : C(P.Sigma,Y),
            (∀ p : P.Sigma, (unitNu p).val = (p,sInfinity p)) ∧
          ∃ b : C(P.Sigma,ℝ),
            (∀ p : P.Sigma, (b p : AddCircle (1 : ℝ)) = g (unitNu p)) ∧
          ∃ psi : C(Y,Circle),
            (∀ v : Y, (psi v : ℂ) =
              Complex.mk ⟪sInfinity v.val.1,v.val.2⟫_ℝ
                ⟪tInfinity v.val.1,v.val.2⟫_ℝ) ∧
          ∃ phi : C(Y,AddCircle (1 : ℝ)),
            (∀ v : Y, phi v =
              (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm (psi v)) ∧
            (∀ p : P.Sigma, phi (unitNu p) = 0) ∧
            (∀ (t : ℝ) (v : Y), phi (rho t v) = (t : AddCircle (1 : ℝ)) + phi v) ∧
            (∀ v : Y, phi v = g v - (b v.val.1 : AddCircle (1 : ℝ))) ∧
          ∃ Ejoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,
              ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (Ejoint rv).down.val = P.iSigma rv.2.val.1 + rv.1.val • rv.2.val.2) ∧
            (∀ v : Y, Ejoint (rAnchor,v) = E v) ∧
          ∃ Djoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,ℝ),
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              phi rv.2 = G (Ejoint rv) + (Djoint rv : AddCircle (1 : ℝ))
            ) ∧
          let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
          let Cinner : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 2}
          IsCompact Cinner ∧ IsClosed Cinner ∧ Cinner ⊆ (T '' D) ∧
          ∃ B : C(Z,ℝ),
            (∀ x : Z, x.down.val ∉ Cinner → B x = 0) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              B (Ejoint rv) =
                max 0 (min 1 ((epsilonTube / 2 - (rv.1 : ℝ)) / (epsilonTube / 4))) *
                  Djoint rv) ∧
          ∃ Gpolar : C(Z,AddCircle (1 : ℝ)),
            (∀ x : Z, Gpolar x = G x + (B x : AddCircle (1 : ℝ))) ∧
            (∀ x : Z, x.down.val ∉ Cinner → Gpolar x = G x) ∧
          ∃ hom : ContinuousMap.Homotopy G Gpolar,
            (∀ sx : I × Z, hom sx = G sx.2 +
              (((sx.1 : ℝ) * B sx.2 : ℝ) : AddCircle (1 : ℝ))) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → Gpolar (Ejoint rv) = phi rv.2) ∧
          ∃ PsiPolar : C(Z,Circle),
            (∀ x : Z, PsiPolar x =
              AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (Gpolar x)) ∧
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → PsiPolar (Ejoint rv) = psi rv.2
            ) ∧
          ∃ hClosedK : IsClosed P.K,
          let O : TopologicalSpace.Opens SphereChart.E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
          let Csmall : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 8}
          let S : Set O := {x | x.val ∈ Csmall}
          let N : Set O := {x | ∃ hx : x.val ∈ (T '' D),
            ‖nuTube ⟨x.val,hx⟩‖ < epsilonTube / 4}
          IsCompact Csmall ∧ IsClosed Csmall ∧ Csmall ⊆ (T '' D) ∧
          IsClosed S ∧ IsOpen N ∧ S ⊆ N ∧ N ∈ 𝓝ˢ S ∧
          ContMDiffOn 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞
            (fun x : O => (PsiPolar (ULift.up x) : ℂ)) N ∧
          ∃ a : C(O,ℂ),
            ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞ a ∧
            (∀ x : O, dist (a x) (PsiPolar (ULift.up x) : ℂ) < (1/4 : ℝ)) ∧
            EqOn a (fun x : O => (PsiPolar (ULift.up x) : ℂ)) S ∧
            (∀ x : O, a x ≠ 0) ∧
          ∃ PsiSmooth : C(Z,Circle),
            ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
              (fun x : O => PsiSmooth (ULift.up x)) ∧
            (∀ x : O, (PsiSmooth (ULift.up x) : ℂ) = (‖a x‖⁻¹ : ℝ) • a x) ∧
            (∀ x : O, x ∈ S → PsiSmooth (ULift.up x) = PsiPolar (ULift.up x)) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 8 → PsiSmooth (Ejoint rv) = psi rv.2) ∧
          ∃ homSmooth : ContinuousMap.Homotopy PsiPolar PsiSmooth,
            (∀ sx : I × Z, (homSmooth sx : ℂ) =
              (‖(PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ))‖⁻¹ : ℝ) •
                ((PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ)))) ∧
            (∀ (t : I) (x : Z), x.down ∈ S → homSmooth (t,x) = PsiPolar x) ∧
           let Contact : Set P.Sigma := {p | ‖P.iSigma p‖ = 1}
           let Outside : Type u := ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}
           ∃ outIncl : C(Outside,Z),
             (∀ x : Outside, (outIncl x).down.val = x.down.val) ∧
           ∃ L : C(Outside,ℝ),
             (∀ x : Outside, (L x : AddCircle (1 : ℝ)) = Gpolar (outIncl x)) ∧
           ∃ push : C(Contact,Outside),
             (∀ p : Contact,
               (push p).down.val = (1 + epsilonTube / 8) • P.iSigma p.val) ∧
           ∃ angleInfinity : P.Sigma → ℝ,
             ContMDiff (𝓡 2) 𝓘(ℝ) ∞ angleInfinity ∧
             (∀ p : Contact,
               |angleInfinity p.val - (L (push p) + (1 / 2 : ℝ))| < (1 / 8 : ℝ)) ∧
             let nuInward : P.Sigma → SphereChart.E4 := fun p =>
               Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                 Real.sin (2 * Real.pi * angleInfinity p) • tInfinity p
             ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ nuInward ∧
             (∀ p : P.Sigma,
               nuInward p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖nuInward p‖ = 1) ∧
             (∀ p : P.Sigma, ‖P.iSigma p‖ = 1 → ⟪P.iSigma p,nuInward p⟫_ℝ < 0) ∧
             ∃ delta : ℝ, 0 < delta ∧ delta < epsilonTube / 4 ∧
               (∀ p : P.Sigma, ∀ t : ℝ, 0 < t → t < delta →
                 ‖P.iSigma p + t • nuInward p‖ < 1) ∧
             let ExteriorClosed : Type := {x : O // 1 ≤ ‖x.val‖}
             ∃ Lbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed, (Lbar x : AddCircle (1 : ℝ)) =
                 Gpolar (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, ∀ y : Outside,
                 (outIncl y).down = x.val → Lbar x = L y) ∧
             ∃ Mbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Mbar x : AddCircle (1 : ℝ)) = PsiSmooth (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, x.val ∈ S → Mbar x = Lbar x) ∧
             ∃ rho : ℝ, 0 < rho ∧ rho < delta / 2 ∧ rho < epsilonTube / 32 ∧
             let Cprotect : Set SphereChart.E4 :=
               (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                 {z : P.Sigma × SphereChart.E4 |
                   z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ rho}
             ∃ gauge : SphereChart.E4 → ℝ,
               ContDiff ℝ ∞ gauge ∧
               (∀ p : P.Sigma, ∀ v : SphereChart.E4,
                 v ∈ normalPlane P.Sigma P.iSigma p → ‖v‖ ≤ epsilonTube / 16 →
                   gauge (P.iSigma p + v) = angleInfinity p) ∧
               (∀ x : SphereChart.E4, x ∉ Csmall → gauge x = 0) ∧
             ∃ dSmooth : O → ℝ,
               ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ) ∞ dSmooth ∧
               (∀ x : O, x.val ∈ Cprotect → dSmooth x = 0) ∧
             ∃ PsiRot : C(Z,Circle),
               (∀ x : Z, PsiRot x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) * PsiSmooth x) ∧
             ∃ PsiSafe : C(Z,Circle),
               ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
                 (fun x : O => PsiSafe (ULift.up x)) ∧
               (∀ x : Z, PsiSafe x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((dSmooth x.down - gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth x) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho → PsiSafe (Ejoint rv) =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ)) * psi rv.2) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho →
                   (PsiSafe (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1)) ∧
               (∀ x : O, 1 ≤ ‖x.val‖ → PsiSafe (ULift.up x) ≠ 1) ∧
             ∃ Lsafe : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Lsafe x : AddCircle (1 : ℝ)) = PsiSafe (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed,
                 -(63 / 64 : ℝ) < Lsafe x ∧ Lsafe x < -(1 / 64 : ℝ)) ∧
             ∃ homRotate : ContinuousMap.Homotopy PsiSmooth PsiRot,
               (∀ tx : I × Z, homRotate tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-(tx.1 : ℝ) * gauge tx.2.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth tx.2) ∧
             ∃ homSafe : ContinuousMap.Homotopy PsiRot PsiSafe,
               (∀ tx : I × Z, homSafe tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (((tx.1 : ℝ) * dSmooth tx.2.down : ℝ) : AddCircle (1 : ℝ)) *
                     PsiRot tx.2) ∧
               (∀ (t : I) (x : Z), x.down.val ∈ Cprotect → homSafe (t,x) = PsiRot x) ∧
               ∃ sigmaProtect : ℝ, 0 < sigmaProtect ∧ 2 * sigmaProtect < rho ∧
               let Csigma : Set SphereChart.E4 :=
                 (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                   {z : P.Sigma × SphereChart.E4 |
                     z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ sigmaProtect}
               let Usigma : Set SphereChart.E4 :=
                 (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                   {z : P.Sigma × SphereChart.E4 |
                     z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ < sigmaProtect}
               IsCompact Csigma ∧ IsClosed Csigma ∧ IsOpen Usigma ∧
               ∃ kappa : SphereChart.E4 → ℝ,
                 ContDiff ℝ ∞ kappa ∧ HasCompactSupport kappa ∧
                 tsupport kappa ⊆ {x : SphereChart.E4 | ‖x‖ < 1 ∧ x ∉ Csigma} ∧
                 (∀ x : SphereChart.E4, 1 ≤ ‖x‖ → kappa x = 0) ∧
                 (∀ x : SphereChart.E4, x ∈ Usigma → kappa x = 0) ∧
               ∃ PsiReg : C(Z,Circle),
                 ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
                   (fun x : O => PsiReg (ULift.up x)) ∧
                 (∀ x : Z, PsiReg x =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-kappa x.down.val : ℝ) : AddCircle (1 : ℝ)) * PsiSafe x) ∧
                 (∀ x : Z, (1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) →
                   PsiReg x = PsiSafe x) ∧
                 (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                   (rv.1 : ℝ) < sigmaProtect → PsiReg (Ejoint rv) =
                     AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                       ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ)) * psi rv.2) ∧
                 (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                   (rv.1 : ℝ) < sigmaProtect →
                     (PsiReg (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1)) ∧
                 (∀ x : O, 1 ≤ ‖x.val‖ → PsiReg (ULift.up x) ≠ 1) ∧
               ∃ homReg : ContinuousMap.Homotopy PsiSafe PsiReg,
                 (∀ tx : I × Z, homReg tx =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-(tx.1 : ℝ) * kappa tx.2.down.val : ℝ) : AddCircle (1 : ℝ)) *
                       PsiSafe tx.2) ∧
                 (∀ (t : I) (x : Z), (1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) →
                   homReg (t,x) = PsiSafe x) ∧
               ∃ (V : Set SphereChart.E4) (hV : IsOpen V) (hVO : V ⊆ P.Kᶜ),
                 (∀ x : O, PsiReg (ULift.up x) = 1 → x.val ∈ V) ∧
               ∃ fReg : SphereChart.E4 → ℝ,
                 ContDiffOn ℝ ∞ fReg V ∧
                 (∀ (x : SphereChart.E4) (hx : x ∈ V),
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     (fReg x : AddCircle (1 : ℝ)) =
                       PsiReg (ULift.up (⟨x,hVO hx⟩ : O))) ∧
                 (∀ x : SphereChart.E4, x ∈ V → |fReg x| < (1/4 : ℝ)) ∧
                 (∀ (x : SphereChart.E4) (hx : x ∈ V),
                   fReg x = 0 ↔ PsiReg (ULift.up (⟨x,hVO hx⟩ : O)) = 1) ∧
                 ∀ x : SphereChart.E4, x ∈ V → fReg x = 0 →
                   fderiv ℝ fReg x ≠ 0
) := by
  classical
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M496_PROGRESS PUBLIC_BODY_ENTRY {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M496_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  intro e c m hm h2 w P
  have hParent :=
    Task0304ActualPacketBoundarySafeCircle.ball_safe_packet_actual_boundary_safe_circle
      e c m hm h2 w P
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M496_PROGRESS CALL_CACHED {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M496_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  rcases hParent with ⟨cSigma,hParent⟩
  letI : ChartedSpace Plane P.Sigma := cSigma
  refine ⟨cSigma,?_⟩
  rcases hParent with ⟨hM,hParent⟩
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  refine ⟨hM,?_⟩
  rcases hParent with ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hParent⟩
  refine ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,?_⟩
  refine ⟨hAgree,mu,F,?_⟩
  rcases hParent with ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,hParent⟩
  refine ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,?_⟩
  refine ⟨muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,?_⟩
  rcases hParent with ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,hParent⟩
  refine ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,?_⟩
  refine ⟨hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,?_⟩
  rcases hParent with ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,hParent⟩
  refine ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,?_⟩
  refine ⟨hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,?_⟩
  rcases hParent with ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,hParent⟩
  refine ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,?_⟩
  refine ⟨hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,?_⟩
  rcases hParent with ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,hParent⟩
  refine ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,?_⟩
  refine ⟨hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,?_⟩
  rcases hParent with ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,hParent⟩
  refine ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,?_⟩
  refine ⟨aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,?_⟩
  rcases hParent with ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,hParent⟩
  refine ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,?_⟩
  refine ⟨hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,?_⟩
  rcases hParent with ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,hParent⟩
  refine ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,?_⟩
  refine ⟨Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,?_⟩
  rcases hParent with ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,hParent⟩
  refine ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,?_⟩
  refine ⟨PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,?_⟩
  rcases hParent with ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed⟩
  refine ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,?_⟩
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M496_PROGRESS PARENT163_RETURNED_NEW_TAIL_ONLY {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M496_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  as_aux_lemma =>
    let Y := unitNormalTotalSpace P.Sigma P.iSigma
    let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
    let Nt := normalTotalSpace P.Sigma P.iSigma
    let T : Nt → SphereChart.E4 := fun z => P.iSigma z.val.1+z.val.2
    let D : Set Nt := {z | ‖z.val.2‖ < epsilonTube}
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    let piTube : U → P.Sigma := fun y => (H.symm y).val.val.1
    let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
    let O : TopologicalSpace.Opens SphereChart.E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
    let Cinner : Set SphereChart.E4 :=
      (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1+z.2) ''
        {z | z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube/2}
    let Csmall : Set SphereChart.E4 :=
      (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1+z.2) ''
        {z | z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube/8}
    let S : Set O := {x | x.val ∈ Csmall}
    let Cprotect : Set SphereChart.E4 :=
      (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1+z.2) ''
        {z | z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ rho}
    let nuInward : P.Sigma → SphereChart.E4 := fun p =>
      Real.cos (2*Real.pi*angleInfinity p) • sInfinity p +
        Real.sin (2*Real.pi*angleInfinity p) • quarterTurn p (sInfinity p)
    let sigmaProtect : ℝ := rho/4
    have hSigma : 0 < sigmaProtect := by dsimp [sigmaProtect]; positivity
    have hTwoSigma : 2*sigmaProtect < rho := by dsimp [sigmaProtect]; linarith
    have hSigmaRho : sigmaProtect < rho := by linarith
    have hRhoEpsilon : rho < epsilonTube := by linarith
    have hSigmaEpsilon : sigmaProtect < epsilonTube := hSigmaRho.trans hRhoEpsilon
    let Csigma : Set SphereChart.E4 :=
      (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1+z.2) ''
        {z | z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ sigmaProtect}
    let Usigma : Set SphereChart.E4 :=
      (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1+z.2) ''
        {z | z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ < sigmaProtect}
    have hCsigmaEq : Csigma = coordinateCarrier U nuTube sigmaProtect :=
      actual_geometric_coordinate_carrier_eq P.Sigma P.iSigma epsilonTube U H
        hForward sigmaProtect hSigmaEpsilon
    have hUsigmaEq : Usigma = coordinateNeighborhood U nuTube sigmaProtect :=
      actual_geometric_coordinate_neighborhood_eq P.Sigma P.iSigma epsilonTube U H
        hForward sigmaProtect hSigmaEpsilon.le
    have hInnerEq : Cinner = coordinateCarrier U nuTube (epsilonTube/2) :=
      actual_geometric_coordinate_carrier_eq P.Sigma P.iSigma epsilonTube U H
        hForward (epsilonTube/2) (by linarith)
    have hInnerChar (y : U) : y.val ∈ Cinner ↔ ‖nuTube y‖ ≤ epsilonTube/2 := by
      rw [hInnerEq]
      exact coordinateCarrier_mem U nuTube _ y
    obtain ⟨hCsigma0,hCsigmaClosed0,hCsigmaU0⟩ :=
      coordinateCarrier_compact U nuTube hNu.continuous Cinner hCarrierCompact
        hCarrierSubset (epsilonTube/2) hInnerChar sigmaProtect (by linarith)
    have hCsigma : IsCompact Csigma := hCsigmaEq.symm ▸ hCsigma0
    have hCsigmaClosed : IsClosed Csigma := hCsigma.isClosed
    have hUsigma : IsOpen Usigma := by
      rw [hUsigmaEq]
      exact coordinateNeighborhood_open U nuTube hNu.continuous sigmaProtect
    have hUsigmaC : Usigma ⊆ Csigma := by
      rintro x ⟨z,⟨hz,hzn⟩,rfl⟩
      exact ⟨z,⟨hz,hzn.le⟩,rfl⟩
    have hRange : Set.range P.iSigma = P.K := by
      ext x
      constructor
      · rintro ⟨p,rfl⟩
        exact p.down.property
      · intro hx
        exact ⟨ULift.up (⟨x,hx⟩ : ↥P.K),rfl⟩
    have hKUsigma : P.K ⊆ Usigma := by
      intro x hx
      let p : P.Sigma := ULift.up (⟨x,hx⟩ : ↥P.K)
      refine ⟨(p,0),⟨(normalPlane P.Sigma P.iSigma p).zero_mem,?_⟩,?_⟩
      · simpa using hSigma
      · change x+0=x
        simp
    let Fsafe : C(O,Circle) := ⟨fun x => PsiSafe (ULift.up x),hSafeSmooth.continuous⟩
    let V0 := m442_actual_rightarc_domain O Fsafe
    let f := m442_actual_rightarc_scalar O Fsafe
    obtain ⟨hV0,hV0O,hf,hfFacts,hOldFibre⟩ :=
      m442_actual_rightarc_domain_facts O Fsafe hSafeSmooth
    have hRuFormula := hActions.2.2.2.2.2.2.2.2.1
    have hRuBase (z : Circle) (v : Y) : (Ru (z,v)).val.1=v.val.1 :=
      (hRuFormula z v).1
    have hRuVector (z : Circle) (v : Y) : (Ru (z,v)).val.2 =
        (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 :=
      (hRuFormula z v).2.1
    have hPsiRot : ∀ t v, psi (Ru (periodOneCircle t,v))=periodOneCircle t*psi v := by
      apply circle_equivariance_of_add_phase (fun t v => Ru (periodOneCircle t,v)) psi phi hPhi
      intro t v
      simpa only [circleTime_eq_periodOneCircle] using hPhiEquiv t v
    have hPolar (x : SphereChart.E4) (hxC : x ∈ Csigma) (hxO : x ∉ P.K)
        (hxV : x ∈ V0) : fderiv ℝ f x ≠ 0 := by
      exact actual_polar_phase_regular_on_carrier P.Sigma P.iSigma P.K hRange hClosedK
        epsilonTube rho sigmaProtect hRhoEpsilon hSigmaRho quarterTurn Ru hRuBase hRuVector
        psi hPsiRot angleInfinity Ejoint hJointFormula Fsafe hSafeSmooth
        (by
          intro rv hr
          change PsiSafe (ULift.up (Ejoint rv).down) = _
          simpa only [ULift.up_down, circleTime_eq_periodOneCircle] using hSafeGerm rv hr)
        x hxC hxO hxV.2
    let Aarc : Set Circle := periodOneCircle '' Set.Icc (-(1/96 : ℝ)) (1/96 : ℝ)
    have hAarc : IsCompact Aarc := isCompact_Icc.image periodOneCircle_contMDiff.continuous
    have hAarcClosed : IsClosed Aarc := hAarc.isClosed
    have hOutsideArc (x : O) (hx : 1 ≤ ‖x.val‖) : Fsafe x ∉ Aarc := by
      rintro ⟨s,hs,hEq⟩
      let xe : {x : O // 1 ≤ ‖x.val‖} := ⟨x,hx⟩
      have hLphase : periodOneCircle (Lsafe xe)=Fsafe x := by
        change periodOneCircle (Lsafe xe) = PsiSafe (ULift.up x)
        simpa only [circleTime_eq_periodOneCircle] using hLsafePhase xe
      exact exterior_sheet_avoids_small_arc (Lsafe xe) s (hSafeSheet xe) (abs_le.mpr hs)
        (hLphase.trans hEq.symm)
    let K1 := m442_arc_middle P.K Usigma hKUsigma Fsafe Aarc
    have hArcV : K1 ⊆ V0 := by
      rintro x ⟨hxB,s,hs,hEq⟩
      have hxO : x ∈ P.Kᶜ := fun hxK => hxB.2 (hKUsigma hxK)
      have hsSmall : |s| < (1/4 : ℝ) := lt_of_le_of_lt (abs_le.mpr hs) (by norm_num)
      refine ⟨hxO,?_⟩
      have hAmbient : ambientCircle O Fsafe x = periodOneCircle s :=
        (ambientCircle_apply O Fsafe (⟨x,hxO⟩ : O)).trans hEq.symm
      exact (congrArg (fun z : Circle => 0 < (z : ℂ).re) hAmbient).mpr
        (gauge_periodOneCircle_re_pos s hsSmall)
    have hArcPhase : ∀ x ∈ K1, |f x| ≤ (1/96 : ℝ) := by
      rintro x ⟨hxB,s,hs,hEq⟩
      have hxO : x ∈ P.Kᶜ := fun hxK => hxB.2 (hKUsigma hxK)
      have hsSmall : |s| < (1/4 : ℝ) := lt_of_le_of_lt (abs_le.mpr hs) (by norm_num)
      change |rightArcPhase (ambientCircle O Fsafe x)| ≤ _
      have hAmbient : ambientCircle O Fsafe x = periodOneCircle s :=
        (ambientCircle_apply O Fsafe (⟨x,hxO⟩ : O)).trans hEq.symm
      calc
        |rightArcPhase (ambientCircle O Fsafe x)| = |s| :=
          congrArg abs ((congrArg rightArcPhase hAmbient).trans
            (rightArcPhase_periodOneCircle s hsSmall))
        _ ≤ (1/96 : ℝ) := abs_le.mpr hs
    obtain ⟨hK1,hK1Ball,hCritical,hCriticalDisjoint,hDOpen,hCriticalD⟩ :=
      m442_actual_arc_critical_topology P.K Usigma Csigma V0 hClosedK hUsigma hKUsigma
        Fsafe Aarc hAarcClosed hOutsideArc hCsigma hV0 hArcV f hf hArcPhase hPolar
    let Dpert := m442_critical_support_domain V0 Csigma f
    have hDBall : Dpert ⊆ Metric.ball (0 : SphereChart.E4) 1 := fun _ hx => hx.1.1.1
    have hDV : Dpert ⊆ V0 := fun _ hx => hx.1.1.2
    obtain ⟨kappa,hKappa,hKappaCompact,hKappaD,hKappaSmall,hKappaRegular⟩ :=
      m442_exists_regular_perturbation_core K1 Dpert ⟨V0,hV0⟩ hK1 hK1Ball hArcV
        hDOpen hDBall hDV f hf hCritical hCriticalD
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M496_PROGRESS NEW_REGULAR_SUPPLIED {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M496_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    have hKappaSupport : tsupport kappa ⊆
        {x : SphereChart.E4 | ‖x‖ < 1 ∧ x ∉ Csigma} := by
      intro x hx
      have hd := hKappaD hx
      exact ⟨by simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hd.1.1.1,hd.2⟩
    have hKappaExterior (x : SphereChart.E4) (hx : 1 ≤ ‖x‖) : kappa x=0 := by
      by_contra hk
      have hs : x ∈ tsupport kappa := subset_closure hk
      exact (not_lt_of_ge hx) (hKappaSupport hs).1
    have hKappaProtected (x : SphereChart.E4) (hx : x ∈ Usigma) : kappa x=0 := by
      by_contra hk
      have hs : x ∈ tsupport kappa := subset_closure hk
      exact (hKappaSupport hs).2 (hUsigmaC hx)
    let PsiReg : C(Z,Circle) :=
      { toFun := fun x => periodOneCircle (-kappa x.down.val)*PsiSafe x
        continuous_toFun :=
          (periodOneCircle_contMDiff.continuous.comp
            ((hKappa.continuous.comp
              (continuous_subtype_val.comp continuous_uliftDown)).neg)).mul PsiSafe.continuous }
    have hRegSmooth : ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
        (fun x : O => PsiReg (ULift.up x)) := by
      change ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
        (fun x : O => periodOneCircle (-kappa x.val)*PsiSafe (ULift.up x))
      exact (periodOneCircle_contMDiff.comp
        (hKappa.contMDiff.comp contMDiff_subtype_val).neg).mul hSafeSmooth
    have hRegLiteral (x : Z) : PsiReg x =
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          ((-kappa x.down.val : ℝ) : AddCircle (1 : ℝ))*PsiSafe x := by
      rw [circleTime_eq_periodOneCircle]
      rfl
    have hRegFixed (x : Z) (hx : 1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) :
        PsiReg x=PsiSafe x := by
      have hk : kappa x.down.val=0 := hx.elim (hKappaExterior _) (hKappaProtected _)
      change periodOneCircle (-kappa x.down.val)*PsiSafe x=PsiSafe x
      rw [hk,neg_zero,periodOneCircle_zero,one_mul]
    have hJointProtected (rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y)
        (hr : (rv.1 : ℝ) < sigmaProtect) : (Ejoint rv).down.val ∈ Usigma := by
      refine ⟨(rv.2.val.1,(rv.1 : ℝ) • rv.2.val.2),⟨?_,?_⟩,(hJointFormula rv).symm⟩
      · exact (normalPlane P.Sigma P.iSigma rv.2.val.1).smul_mem _ rv.2.property.1
      · simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos rv.1.property.1,
          rv.2.property.2,mul_one] using hr
    have hRegGerm (rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y)
        (hr : (rv.1 : ℝ) < sigmaProtect) : PsiReg (Ejoint rv)=
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ))*psi rv.2 := by
      rw [hRegFixed (Ejoint rv) (Or.inr (hJointProtected rv hr))]
      exact hSafeGerm rv (hr.trans hSigmaRho)
    have hRegRay (rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y)
        (hr : (rv.1 : ℝ) < sigmaProtect) :
        (PsiReg (Ejoint rv)=1 ↔ rv.2.val.2=nuInward rv.2.val.1) := by
      rw [hRegFixed (Ejoint rv) (Or.inr (hJointProtected rv hr))]
      exact hSafeRay rv (hr.trans hSigmaRho)
    have hRegAvoid (x : O) (hx : 1 ≤ ‖x.val‖) : PsiReg (ULift.up x) ≠ 1 := by
      rw [hRegFixed (ULift.up x) (Or.inl hx)]
      exact hAvoid x hx
    let homReg : ContinuousMap.Homotopy PsiSafe PsiReg :=
      { toContinuousMap :=
          { toFun := fun tx => periodOneCircle (-(tx.1 : ℝ)*kappa tx.2.down.val)*PsiSafe tx.2
            continuous_toFun :=
              (periodOneCircle_contMDiff.continuous.comp
                (((continuous_subtype_val.comp continuous_fst).neg).mul
                  (hKappa.continuous.comp
                    (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))))).mul
                      (PsiSafe.continuous.comp continuous_snd) }
        map_zero_left := by
          intro x
          change periodOneCircle (-(0 : ℝ)*kappa x.down.val)*PsiSafe x=PsiSafe x
          rw [neg_zero,zero_mul,periodOneCircle_zero,one_mul]
        map_one_left := by
          intro x
          change periodOneCircle (-(1 : ℝ)*kappa x.down.val)*PsiSafe x=
            periodOneCircle (-kappa x.down.val)*PsiSafe x
          rw [neg_one_mul] }
    have hHomRegLiteral (tx : I × Z) : homReg tx =
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          ((-(tx.1 : ℝ)*kappa tx.2.down.val : ℝ) : AddCircle (1 : ℝ))*PsiSafe tx.2 := by
      rw [circleTime_eq_periodOneCircle]
      rfl
    have hHomRegFixed (t : I) (x : Z)
        (hx : 1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) : homReg (t,x)=PsiSafe x := by
      have hk : kappa x.down.val=0 := hx.elim (hKappaExterior _) (hKappaProtected _)
      change periodOneCircle (-(t : ℝ)*kappa x.down.val)*PsiSafe x=PsiSafe x
      rw [hk,mul_zero,periodOneCircle_zero,one_mul]
    let Freg : C(O,Circle) := ⟨fun x => PsiReg (ULift.up x),hRegSmooth.continuous⟩
    let Vreg := m442_actual_rightarc_domain O Freg
    let fReg := m442_actual_rightarc_scalar O Freg
    obtain ⟨hVreg,hVregO,hFreg,hFregFacts,hRegFibre⟩ :=
      m442_actual_rightarc_domain_facts O Freg hRegSmooth
    have hOldAtNewOne (x : O) (hx : Freg x=1) : Fsafe x=periodOneCircle (kappa x.val) := by
      change periodOneCircle (-kappa x.val)*Fsafe x=1 at hx
      calc
        Fsafe x = periodOneCircle (kappa x.val)*
            (periodOneCircle (-kappa x.val)*Fsafe x) := by
          rw [← mul_assoc,← periodOneCircle_add,add_neg_cancel,periodOneCircle_zero,one_mul]
        _ = periodOneCircle (kappa x.val) := by rw [hx,mul_one]
    have hOldRightArcAtNewOne (x : O) (hx : Freg x=1) : x.val ∈ V0 := by
      refine ⟨x.property,?_⟩
      rw [ambientCircle_apply O Fsafe x,hOldAtNewOne x hx]
      exact gauge_periodOneCircle_re_pos _ ((hKappaSmall _).trans (by norm_num))
    have hLocalScalar (x : O) (hx : Freg x=1) :
        fReg =ᶠ[𝓝 x.val] (fun y => f y-kappa y) := by
      have hAmbient : fReg =ᶠ[𝓝 x.val]
          (fun y => rightArcPhase (periodOneCircle (-kappa y)*ambientCircle O Fsafe y)) := by
        filter_upwards [O.isOpen.mem_nhds x.property] with y hy
        change rightArcPhase (ambientCircle O Freg y)=_
        rw [ambientCircle_apply O Freg (⟨y,hy⟩ : O),ambientCircle_apply O Fsafe (⟨y,hy⟩ : O)]
        rfl
      have hz : periodOneCircle (-kappa x.val)*ambientCircle O Fsafe x.val=1 := by
        rw [ambientCircle_apply O Fsafe x]
        exact hx
      have hSmooth := ambientCircle_coe_contDiffAt O Fsafe hSafeSmooth x
      exact hAmbient.trans
        (local_phase_gauge_eventually (F := ambientCircle O Fsafe) (k := kappa) (x := x.val) hSmooth
          hKappa.continuous.continuousAt hz ((hKappaSmall _).trans (by norm_num)))
    have hRegDf (x : SphereChart.E4) (hxV : x ∈ Vreg) (hx0 : fReg x=0) :
        fderiv ℝ fReg x ≠ 0 := by
      let xo : O := ⟨x,hVregO hxV⟩
      have hxOne : Freg xo=1 := (hFregFacts x hxV).2.2.2.mp hx0
      have hxOld : x ∈ V0 := hOldRightArcAtNewOne xo hxOne
      have hDfeq : fderiv ℝ fReg x=fderiv ℝ (fun y => f y-kappa y) x :=
        (hLocalScalar xo hxOne).fderiv_eq
      rw [hDfeq]
      by_cases hxU : x ∈ Usigma
      · have hEq : (fun y => f y-kappa y) =ᶠ[𝓝 x] f := by
          filter_upwards [hUsigma.mem_nhds hxU] with y hy
          rw [hKappaProtected y hy,sub_zero]
        rw [hEq.fderiv_eq]
        exact hPolar x (hUsigmaC hxU) xo.property hxOld
      · have hxNorm : ‖x‖ < 1 := by
          by_contra hn
          exact hRegAvoid xo (le_of_not_gt hn) hxOne
        have hxK1 : x ∈ K1 := by
          refine ⟨⟨?_,hxU⟩,kappa x,?_,?_⟩
          · simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hxNorm.le
          · exact abs_le.mp ((hKappaSmall x).trans (by norm_num)).le
          · exact (hOldAtNewOne xo hxOne).symm
        have hfk : f x=kappa x := by
          change rightArcPhase (ambientCircle O Fsafe x)=kappa x
          rw [ambientCircle_apply O Fsafe xo,hOldAtNewOne xo hxOne]
          exact rightArcPhase_periodOneCircle _ ((hKappaSmall x).trans (by norm_num))
        exact hKappaRegular x hxK1 hfk
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M496_PROGRESS CONSTRUCTION_DONE_NEW32_TAIL {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M496_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨sigmaProtect,hSigma,hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,?_⟩
    refine ⟨hKappaCompact,hKappaSupport,hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,?_⟩
    refine ⟨hRegGerm,hRegRay,hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,Vreg,hVreg,?_⟩
    exact ⟨hVregO,hRegFibre,fReg,hFreg,(fun x hx => (hFregFacts x hx).2.1),(fun x hx => (hFregFacts x hx).2.2.1),(fun x hx => (hFregFacts x hx).2.2.2),hRegDf⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M496_PROGRESS NEW32_TAIL_TACTICS_DONE {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M496_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M496_PROGRESS NEW32_TAIL_AUX_RETURNED {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M496_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketRegularBoundarySafeCircle

run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M496_PROGRESS SOURCE_DONE {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M496_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)
