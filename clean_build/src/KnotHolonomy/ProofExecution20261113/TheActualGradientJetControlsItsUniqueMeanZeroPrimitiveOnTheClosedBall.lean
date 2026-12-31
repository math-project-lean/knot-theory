import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheActualGradientJetControlsItsUniqueMeanZeroPrimitiveOnTheClosedBall

universe u


private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Slot := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev unitBall := Metric.ball (0 : Space) 1
private abbrev closedUnitBall := Metric.closedBall (0 : Space) 1
private abbrev ballMeasure := (volume : Measure Space).restrict unitBall
private abbrev ballLp := Lp Slot 2 ballMeasure

private def axis (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)

private def gradient (f : Space → ℝ) (p : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f p (axis i))

private def firstJet (b : Space → Space) (p : Space) : Slot :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (b p) (fun i => fderiv ℝ b p (axis i)))

private def derivativeEnergy (f : Space → ℝ) : ℝ :=
  ∫ p in unitBall, ‖fderiv ℝ f p‖ ^ 2 + ∑ i, ‖fderiv ℝ (fderiv ℝ f) p (axis i)‖ ^ 2

private def normalized (f : Space → ℝ) (x : Space) : ℝ :=
  f x - (ballMeasure.real Set.univ)⁻¹ * ∫ y, f y ∂ballMeasure

private theorem gradient_energy_density {f : Space → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) ∧ ∀ p,
      ‖firstJet (gradient f) p‖ ^ 2 =
        ‖fderiv ℝ f p‖ ^ 2 + ∑ i, ‖fderiv ℝ (fderiv ℝ f) p (axis i)‖ ^ 2 := by
  let R := (InnerProductSpace.toDual ℝ Space).symm
  let L := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hRiesz : gradient f = L ∘ fderiv ℝ f := by
    funext p
    apply PiLp.ext
    intro i
    change fderiv ℝ f p (axis i) = (R (fderiv ℝ f p)) i
    have h := congrArg (fun D : Space →L[ℝ] ℝ => D (axis i))
      ((InnerProductSpace.toDual ℝ Space).apply_symm_apply (fderiv ℝ f p))
    change inner ℝ (R (fderiv ℝ f p)) (axis i) = fderiv ℝ f p (axis i) at h
    simpa [axis, EuclideanSpace.inner_single_right] using h.symm
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hGrad : ContDiff ℝ 1 (gradient f) := hRiesz ▸ L.contDiff.comp hDf
  refine ⟨hGrad, fun p => ?_⟩
  have hDifferential :
      fderiv ℝ (gradient f) p = L.comp (fderiv ℝ (fderiv ℝ f) p) := by
    rw [hRiesz]
    exact (L.hasFDerivAt.comp p ((hDf.differentiable one_ne_zero p).hasFDerivAt)).fderiv
  have hValue : ‖gradient f p‖ = ‖fderiv ℝ f p‖ := by
    rw [hRiesz]
    exact R.norm_map _
  have hSlot (i : Fin 3) :
      ‖fderiv ℝ (gradient f) p (axis i)‖ = ‖fderiv ℝ (fderiv ℝ f) p (axis i)‖ := by
    rw [hDifferential]
    exact R.norm_map _
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  change ‖gradient f p‖ ^ 2 + ∑ i, ‖fderiv ℝ (gradient f) p (axis i)‖ ^ 2 = _
  simp only [hValue, hSlot]

private theorem represented_energy {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (z : ballLp)
    (hz : ⇑z =ᵐ[ballMeasure] firstJet (gradient f)) : derivativeEnergy f = ‖z‖ ^ 2 := by
  let integralSq : ℝ := ∫ p, ‖z p‖ ^ 2 ∂ballMeasure
  have hI : 0 ≤ integralSq := integral_nonneg (fun p => sq_nonneg ‖z p‖)
  have hExponent : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hNorm : ‖z‖ = Real.sqrt integralSq := by
    have hRpowIntegral : 0 ≤ ∫ p, ‖z p‖ ^ (2 : ℝ) ∂ballMeasure :=
      integral_nonneg (fun p => Real.rpow_nonneg (norm_nonneg (z p)) _)
    rw [Lp.norm_def, (Lp.memLp z).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      hExponent, ENNReal.toReal_ofReal (Real.rpow_nonneg hRpowIntegral _), Real.sqrt_eq_rpow,
      one_div]
    exact congrArg (fun s : ℝ => s ^ (2 : ℝ)⁻¹)
      (integral_congr_ae (Eventually.of_forall fun p => Real.rpow_two ‖z p‖))
  calc
    derivativeEnergy f = integralSq := by
      apply integral_congr_ae
      filter_upwards [hz] with p hp
      rw [hp]
      exact ((gradient_energy_density hf).2 p).symm
    _ = (Real.sqrt integralSq) ^ 2 := (Real.sq_sqrt hI).symm
    _ = ‖z‖ ^ 2 := congrArg (fun s : ℝ => s ^ 2) hNorm.symm

private instance : IsFiniteMeasure ballMeasure :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : Space) 1).measure_lt_top⟩

private theorem ball_measure_real_pos : 0 < ballMeasure.real Set.univ := by
  rw [measureReal_def, Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos
    (ne_of_gt (Metric.isOpen_ball.measure_pos volume
      ⟨(0 : Space), Metric.mem_ball_self zero_lt_one⟩))
    (measure_ball_lt_top (μ := (volume : Measure Space))).ne

private theorem integral_normalization {f : Space → ℝ} (hf : Continuous f) :
    (∫ x, normalized f x ∂ballMeasure) = 0 ∧
    ∀ x, normalized f x =
      (ballMeasure.real Set.univ)⁻¹ * ∫ y, (f x - f y) ∂ballMeasure := by
  have hm := ball_measure_real_pos
  have hInt : Integrable f ballMeasure :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
      Metric.ball_subset_closedBall
  refine ⟨?_, fun x => ?_⟩
  · unfold normalized
    rw [integral_sub hInt (integrable_const _), integral_const, smul_eq_mul]
    field_simp
    ring
  · unfold normalized
    rw [integral_sub (integrable_const _) hInt, integral_const, smul_eq_mul]
    field_simp

private theorem normalized_bounds {f : Space → ℝ} (hf : Continuous f)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hMorrey : ∀ x ∈ closedUnitBall, ∀ y ∈ closedUnitBall,
      ‖f x - f y‖ ≤ C * Real.sqrt ‖x - y‖ * A) :
    (∀ x ∈ closedUnitBall, ‖normalized f x‖ ≤ 2 * C * A) ∧
    (∀ x ∈ closedUnitBall, ∀ y ∈ closedUnitBall,
      ‖normalized f x - normalized f y‖ ≤ C * Real.sqrt ‖x - y‖ * A) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have hAe : ∀ᵐ y ∂ballMeasure, ‖f x - f y‖ ≤ 2 * C * A := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Space)) measurableSet_ball] with y hy
      have hyK := Metric.ball_subset_closedBall hy
      have hx₁ : ‖x‖ ≤ 1 := by simpa [closedUnitBall, dist_zero_right] using hx
      have hy₁ : ‖y‖ ≤ 1 := by simpa [closedUnitBall, dist_zero_right] using hyK
      have hDist : ‖x - y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have hRoot : Real.sqrt ‖x - y‖ ≤ 2 := by
        calc
          Real.sqrt ‖x - y‖ ≤ Real.sqrt (2 : ℝ) := Real.sqrt_le_sqrt hDist
          _ ≤ Real.sqrt (2 ^ 2 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq (by norm_num)
      calc
        ‖f x - f y‖ ≤ C * Real.sqrt ‖x - y‖ * A := hMorrey x hx y hyK
        _ ≤ C * 2 * A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRoot hC) hA
        _ = 2 * C * A := by ring
    have hInt := norm_integral_le_of_norm_le_const hAe
    let m := ballMeasure.real Set.univ
    have hm : 0 < m := ball_measure_real_pos
    rw [(integral_normalization hf).2 x, norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm.le)]
    calc
      m⁻¹ * ‖∫ y, (f x - f y) ∂ballMeasure‖ ≤ m⁻¹ * (2 * C * A * m) :=
        mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hm.le)
      _ = 2 * C * A := by field_simp
  · intro x hx y hy
    have hCancel : normalized f x - normalized f y = f x - f y := by
      unfold normalized
      ring
    rw [hCancel]
    exact hMorrey x hx y hy


theorem the_scalar_derivative_energy_is_the_exact_gradient_jet_energy_and_controls_the_mean_zero_primitive :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let P := fun (u : E → ℝ) (x : E) =>
      u x - (μ.real Set.univ)⁻¹ * ∫ y, u y ∂μ
    let J := fun (u : E → ℝ) =>
      ∫ p in B, ‖fderiv ℝ u p‖ ^ 2 + ∑ i, ‖fderiv ℝ (fderiv ℝ u) p (e i)‖ ^ 2
    ∀ C : ℝ, 0 < C →
      (∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ x ∈ K, ∀ y ∈ K,
        ‖u x - u y‖ ≤ C * Real.sqrt ‖x - y‖ * Real.sqrt (J u)) →
      ∀ u : E → ℝ, ContDiff ℝ 2 u →
        ContDiff ℝ 1 (grad u) ∧
        (∫ x, P u x ∂μ) = 0 ∧
        ∀ z : H, (⇑z =ᵐ[μ] jet (grad u)) →
          J u = ‖z‖ ^ 2 ∧ (∀ x ∈ K, ‖P u x‖ ≤ 2 * C * ‖z‖) ∧
          (∀ x ∈ K, ∀ y ∈ K, ‖P u x - P u y‖ ≤ C * Real.sqrt ‖x - y‖ * ‖z‖) := by
  change ∀ C : ℝ, 0 < C →
    (∀ f : Space → ℝ, ContDiff ℝ 2 f → ∀ x ∈ closedUnitBall, ∀ y ∈ closedUnitBall,
      ‖f x - f y‖ ≤ C * Real.sqrt ‖x - y‖ * Real.sqrt (derivativeEnergy f)) →
    ∀ f : Space → ℝ, ContDiff ℝ 2 f →
      ContDiff ℝ 1 (gradient f) ∧
      (∫ x, normalized f x ∂ballMeasure) = 0 ∧
      ∀ z : ballLp, (⇑z =ᵐ[ballMeasure] firstJet (gradient f)) →
        derivativeEnergy f = ‖z‖ ^ 2 ∧
        (∀ x ∈ closedUnitBall, ‖normalized f x‖ ≤ 2 * C * ‖z‖) ∧
        (∀ x ∈ closedUnitBall, ∀ y ∈ closedUnitBall,
          ‖normalized f x - normalized f y‖ ≤ C * Real.sqrt ‖x - y‖ * ‖z‖)
  intro C hC hMorrey f hf
  refine ⟨(gradient_energy_density hf).1, (integral_normalization hf.continuous).1, ?_⟩
  intro z hz
  have hEnergy := represented_energy hf z hz
  refine ⟨hEnergy, normalized_bounds hf.continuous hC.le (norm_nonneg z) ?_⟩
  intro x hx y hy
  simpa only [hEnergy, Real.sqrt_sq (norm_nonneg z)] using hMorrey f hf x hx y hy

end KnotHolonomy.ProofExecution20261113.TheActualGradientJetControlsItsUniqueMeanZeroPrimitiveOnTheClosedBall

