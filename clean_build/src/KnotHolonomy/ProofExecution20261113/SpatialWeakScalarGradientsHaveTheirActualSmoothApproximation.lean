import KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualConvolutionDerivatives
import KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualMollifierLimit
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal BigOperators Topology
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialWeakScalarGradientsHaveTheirActualSmoothApproximation

def ExpectedWholeB2426 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  ∀ (O : Set E), IsOpen O → IsCompact (closure O) →
    let ν := μ.restrict O
    ∀ (f : E → ℝ) (u : Lp E 2 ν), ContinuousOn f O →
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∀ i : Fin 3,
          Integrable (fun x => f x * D i φ x) ν ∧
          Integrable (fun x => u x i * φ x) ν ∧
          (∫ x, f x * D i φ x ∂ν) = -(∫ x, u x i * φ x ∂ν)) →
      ∀ (a : E) (r : ℝ), 0 < r → Metric.closedBall a (2 * r) ⊆ O →
        let B := Metric.ball a r
        let ν₀ := μ.restrict B
        ∃ (f₀ : Lp ℝ 2 ν₀) (u₀ : Fin 3 → Lp ℝ 2 ν₀)
          (F : ℕ → E → ℝ) (s : ℕ → Lp ℝ 2 ν₀) (j : ℕ → Fin 3 → Lp ℝ 2 ν₀),
          (f =ᵐ[ν₀] ⇑f₀) ∧
          (∀ i, (fun x => u x i) =ᵐ[ν₀] ⇑(u₀ i)) ∧
          (∀ n, ContDiff ℝ ∞ (F n)) ∧
          (∀ n, (F n) =ᵐ[ν₀] ⇑(s n)) ∧
          (∀ n i, (D i (F n)) =ᵐ[ν₀] ⇑(j n i)) ∧
          Tendsto s atTop (𝓝 f₀) ∧
          ∀ i, Tendsto (fun n => j n i) atTop (𝓝 (u₀ i))


open Function
open SpatialRestrictedLpHasItsActualConvolutionDerivatives
  (the_spatial_restricted_lp_has_its_actual_convolution_derivatives)
open SpatialRestrictedLpHasItsActualMollifierLimit
  (the_same_spatial_restricted_lp_has_its_actual_mollifier_limit)

set_option Elab.async false
set_option maxHeartbeats 3200000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev volume3 : Measure E3 := volume
private abbrev partialRead (i : Fin 3) (φ : E3 → ℝ) (x : E3) :=
  fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i)

private def radius (r : ℝ) (n : ℕ) : ℝ := (r / 4) / (n + 1 : ℝ)

private theorem radius_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < radius r n :=
  div_pos (by positivity) (by positivity)

private theorem radius_le {r : ℝ} (hr : 0 < r) (n : ℕ) : radius r n ≤ r / 4 :=
  div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg n))

private theorem radius_tendsto (r : ℝ) : Tendsto (radius r) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (r / 4) / ((n : ℝ) + 1)) atTop (𝓝 0)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat (r / 4)).comp (tendsto_add_atTop_nat 1)

private def bump (r : ℝ) (hr : 0 < r) (n : ℕ) : ContDiffBump (0 : E3) where
  rIn := radius r n / 2
  rOut := radius r n
  rIn_pos := half_pos (radius_pos hr n)
  rIn_lt_rOut := half_lt_self (radius_pos hr n)

private theorem reflected_bump_support {a x : E3} {r : ℝ} (hr : 0 < r)
    (n : ℕ) (hx : x ∈ Metric.ball a r) :
    tsupport (fun y => (bump r hr n).normed volume3 (x - y)) ⊆ Metric.ball a (3 * r / 2) := by
  let κ := (bump r hr n).normed volume3
  have hReflect : Continuous (fun y : E3 => x - y) := continuous_const.sub continuous_id
  have hSupp : tsupport (fun y => κ (x - y)) ⊆ (fun y => x - y) ⁻¹' tsupport κ :=
    closure_minimal (fun _ hy => subset_closure hy) ((isClosed_tsupport κ).preimage hReflect)
  intro y hy
  have hyκ := hSupp hy
  change x - y ∈ tsupport κ at hyκ
  rw [show tsupport κ = Metric.closedBall (0 : E3) (radius r n) from
    (bump r hr n).tsupport_normed_eq] at hyκ
  have hDist : dist y x ≤ radius r n := calc
    dist y x = dist x y := dist_comm _ _
    _ = ‖x - y‖ := dist_eq_norm _ _
    _ ≤ radius r n := by simpa only [Metric.mem_closedBall, dist_zero_right] using hyκ
  have hxDist : dist x a < r := hx
  have hTriangle := dist_triangle y x a
  have hRadius := radius_le hr n
  change dist y a < 3 * r / 2
  linarith

private theorem continuous_on_closedBall_memLp {a : E3} {ρ : ℝ} {f : E3 → ℝ}
    (hf : ContinuousOn f (Metric.closedBall a ρ)) :
    MemLp f 2 (volume3.restrict (Metric.ball a ρ)) := by
  let S := Metric.ball a ρ
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hSub : S ⊆ Metric.closedBall a ρ := Metric.ball_subset_closedBall
  have hCompact : IsCompact (Metric.closedBall a ρ) := isCompact_closedBall a ρ
  let : IsFiniteMeasure (volume3.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hSub).trans_lt hCompact.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hCompact.exists_bound_of_continuousOn hf
  have hMeas : AEStronglyMeasurable f (volume3.restrict S) := (hf.mono hSub).aestronglyMeasurable hS
  apply MemLp.of_bound hMeas M
  filter_upwards [ae_restrict_mem hS] with x hx using hM x (hSub hx)

private theorem integral_restrict_eq_of_zero_off {S : Set E3} (hS : MeasurableSet S)
    (ν : Measure E3) (g : E3 → ℝ) (hg : ∀ x ∉ S, g x = 0) :
    (∫ x, g x ∂ν.restrict S) = ∫ x, g x ∂ν := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hg x hx]

private theorem weak_pair_restrict {S : Set E3} (hS : MeasurableSet S) (ν : Measure E3)
    (f g : E3 → ℝ) (i : Fin 3) (φ : E3 → ℝ) (hφS : tsupport φ ⊆ S)
    (hPair : (∫ x, f x * partialRead i φ x ∂ν) = -(∫ x, g x * φ x ∂ν)) :
    (∫ x, f x * partialRead i φ x ∂ν.restrict S) = -(∫ x, g x * φ x ∂ν.restrict S) := by
  have hf (x : E3) (hx : x ∉ S) : f x * partialRead i φ x = 0 := by
    have hOutside : x ∉ tsupport φ := fun ht => hx (hφS ht)
    simp [partialRead, fderiv_of_notMem_tsupport ℝ hOutside]
  have hg (x : E3) (hx : x ∉ S) : g x * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hφS ht)), mul_zero]
  rw [integral_restrict_eq_of_zero_off hS ν _ hf, integral_restrict_eq_of_zero_off hS ν _ hg]
  exact hPair

/-- The original scalar primitive and its original weak gradient have matching smooth approximations. -/
theorem the_spatial_weak_scalar_gradients_have_their_actual_smooth_approximation :
    ExpectedWholeB2426 := by
  classical
  intro O _hOpen _hCompact ν f u hf hWeak a r hr hBuffer B ν₀
  let S := Metric.ball a (3 * r / 2)
  let μS := volume3.restrict S
  have hSOpen : IsOpen S := Metric.isOpen_ball
  have hBMeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBS : B ⊆ S := Metric.ball_subset_ball (by linarith)
  have hClosedSub : Metric.closedBall a (3 * r / 2) ⊆ O :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hBuffer
  have hSO : S ⊆ O := Metric.ball_subset_closedBall.trans hClosedSub
  have hSCompact : IsCompact (closure S) :=
    (isCompact_closedBall a (3 * r / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hRestrict : ν.restrict S = μS := Measure.restrict_restrict_of_subset hSO
  have hMeasure : μS ≤ ν := Measure.restrict_mono_set volume3 hSO
  have hfMem : MemLp f 2 μS := continuous_on_closedBall_memLp (hf.mono hClosedSub)
  let fS : Lp ℝ 2 μS := hfMem.toLp f
  have hfS : f =ᵐ[μS] ⇑fS := hfMem.coeFn_toLp.symm
  have huMem (i : Fin 3) : MemLp (fun x => u x i) 2 μS := by
    let coordinate : E3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
    exact (coordinate.comp_memLp u).mono_measure hMeasure
  let uS (i : Fin 3) : Lp ℝ 2 μS := (huMem i).toLp (fun x => u x i)
  have huS (i : Fin 3) : (fun x => u x i) =ᵐ[μS] ⇑(uS i) := (huMem i).coeFn_toLp.symm
  have hWeakS (i : Fin 3) (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφS : tsupport φ ⊆ S) :
      (∫ x, fS x * partialRead i φ x ∂μS) = -(∫ x, uS i x * φ x ∂μS) := by
    calc
      (∫ x, fS x * partialRead i φ x ∂μS) = ∫ x, f x * partialRead i φ x ∂μS :=
        integral_congr_ae (hfS.symm.mono fun x hx => congrArg (· * partialRead i φ x) hx)
      _ = -(∫ x, u x i * φ x ∂μS) := by
        rw [← hRestrict]
        exact weak_pair_restrict hSOpen.measurableSet ν f (fun x => u x i) i φ hφS
          (hWeak φ hφ hφc (hφS.trans hSO) i).2.2
      _ = -(∫ x, uS i x * φ x ∂μS) :=
        congrArg Neg.neg (integral_congr_ae ((huS i).mono fun x hx => congrArg (· * φ x) hx))
  let κ (n : ℕ) : E3 → ℝ := (bump r hr n).normed volume3
  have hκ (n : ℕ) : ContDiff ℝ ∞ (κ n) := (bump r hr n).contDiff_normed
  have hκc (n : ℕ) : HasCompactSupport (κ n) := (bump r hr n).hasCompactSupport_normed
  have hκPos (n : ℕ) (y : E3) : 0 ≤ κ n y := (bump r hr n).nonneg_normed y
  have hκSupp (n : ℕ) : tsupport (κ n) ⊆ Metric.closedBall (0 : E3) (radius r n) :=
    ((bump r hr n).tsupport_normed_eq (μ := volume3)).le
  have hκIntegral (n : ℕ) : (∫ y, κ n y ∂volume3) = 1 := (bump r hr n).integral_normed
  let F (n : ℕ) (x : E3) : ℝ := ∫ y, fS y * κ n (x - y) ∂μS
  have hConvolution (n : ℕ) := the_spatial_restricted_lp_has_its_actual_convolution_derivatives
    S hSOpen hSCompact fS (κ n) (hκ n) (hκc n)
  have hSmooth (n : ℕ) : ContDiff ℝ ∞ (F n) := (hConvolution n).1
  have hDerivative (n : ℕ) (i : Fin 3) (x : E3) (hx : x ∈ B) :
      partialRead i (F n) x = ∫ y, uS i y * κ n (x - y) ∂μS :=
    (hConvolution n).2.2 i (uS i) (hWeakS i) x (reflected_bump_support hr n hx)
  have hMollifier (w : Lp ℝ 2 μS) := the_same_spatial_restricted_lp_has_its_actual_mollifier_limit
    S hSOpen hSCompact w (radius r) κ (radius_pos hr) (radius_tendsto r) hκ hκPos hκSupp hκIntegral
  obtain ⟨zf, sf, hzf, _hnormF, hsf, _hboundF, _herrorF, hlimF⟩ := hMollifier fS
  choose zu su hzu _hnormU hsu _hboundU _herrorU hlimU using fun i : Fin 3 => hMollifier (uS i)
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let restrict₀ := LpToLpRestrictCLM E3 ℝ ℝ volume3 2 B
  have hReadback (w : Lp ℝ 2 volume3) : ⇑(restrict₀ w) =ᵐ[ν₀] ⇑w :=
    LpToLpRestrictCLM_coeFn ℝ B w
  have hRepresentation {g : E3 → ℝ} {gS : Lp ℝ 2 μS} {z : Lp ℝ 2 volume3}
      (hgS : g =ᵐ[μS] ⇑gS) (hz : ⇑z =ᵐ[volume3] S.indicator (fun x => gS x)) :
      g =ᵐ[ν₀] ⇑(restrict₀ z) := by
    have hgB := hgS.filter_mono (ae_mono (Measure.restrict_mono_set volume3 hBS))
    filter_upwards [hgB, ae_restrict_of_ae (s := B) hz, ae_restrict_mem hBMeas, hReadback z]
      with x hx hz' hxB hR
    rw [hR, hz', indicator_of_mem (hBS hxB)]
    exact hx
  refine ⟨restrict₀ zf, fun i => restrict₀ (zu i), F, fun n => restrict₀ (sf n),
    fun n i => restrict₀ (su i n), hRepresentation hfS hzf,
    fun i => hRepresentation (huS i) (hzu i), hSmooth, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ((hReadback (sf n)).trans (ae_restrict_of_ae (hsf n))).symm
  · intro n i
    filter_upwards [ae_restrict_mem hBMeas, hReadback (su i n), ae_restrict_of_ae (s := B) (hsu i n)]
      with x hx hR hConv
    exact (hDerivative n i x hx).trans ((hR.trans hConv).symm)
  · exact restrict₀.continuous.continuousAt.tendsto.comp hlimF
  · intro i
    exact restrict₀.continuous.continuousAt.tendsto.comp (hlimU i)

end KnotHolonomy.ProofExecution20261113.SpatialWeakScalarGradientsHaveTheirActualSmoothApproximation
