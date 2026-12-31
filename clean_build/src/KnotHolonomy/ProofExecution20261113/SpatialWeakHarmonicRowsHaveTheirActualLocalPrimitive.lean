import KnotHolonomy.ProofExecution20261113.SpatialWeakChartCentersHaveTheirActualNestedCubeCutoffs
import KnotHolonomy.ProofExecution20261113.SpatialWeakJetsKeepTheirActualCenteredChart
import KnotHolonomy.ProofExecution20261113.SpatialWeakAxisRowsHaveTheirActualMollifiedHarmonicLimits
import KnotHolonomy.ProofExecution20261113.SpatialClosedMollifierLimitsHaveTheirActualContinuousPrimitive
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal BigOperators Topology
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialWeakHarmonicRowsHaveTheirActualLocalPrimitive

def ExpectedWholeB2422 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  ∀ (O : Set E), IsOpen O → IsCompact (closure O) →
    let ν := μ.restrict O
    ∀ u : Lp E 2 ν,
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        (∀ i j : Fin 3, (∫ x, (u x j * D i φ x - u x i * D j φ x) ∂ν) = 0) ∧
        (∫ x, ∑ i : Fin 3, u x i * D i φ x ∂ν) = 0) →
      ∀ a ∈ O, ∃ (r : ℝ) (f : E → ℝ),
        0 < r ∧ Metric.closedBall a r ⊆ O ∧ ContinuousOn f (Metric.ball a r) ∧
        (∀ x ∉ Metric.ball a r, f x = 0) ∧
        ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball a r →
          ∀ i : Fin 3,
            Integrable (fun x => f x * D i φ x) ν ∧
            Integrable (fun x => u x i * φ x) ν ∧
            (∫ x, f x * D i φ x ∂ν) = -(∫ x, u x i * φ x ∂ν)

open Filter

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev vol : Measure Space := volume
private abbrev basis := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev direction (i : Fin 3) (f : Space → ℝ) (x : Space) := fderiv ℝ f x (basis i)
private abbrev cube (r : ℝ) : Set Space := {x | ∀ i : Fin 3, x i ∈ Icc (-r) r}
private abbrev openCube (r : ℝ) : Set Space := {x | ∀ i : Fin 3, x i ∈ Ioo (-r) r}

private theorem closed_cube (r : ℝ) : IsClosed (cube r) := by
  have h : cube r = ⋂ i : Fin 3, (fun x : Space => x i) ⁻¹' Icc (-r) r := by
    ext x
    simp only [cube, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [h]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

private theorem open_openCube (r : ℝ) : IsOpen (openCube r) := by
  have h : openCube r = ⋂ i : Fin 3, (fun x : Space => x i) ⁻¹' Ioo (-r) r := by
    ext x
    simp only [openCube, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

private theorem half_cube_in_openCube {r : ℝ} (hr : 0 < r) : cube (r/2) ⊆ openCube r := by
  intro x hx i
  exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

private theorem openCube_in_cube (r : ℝ) : openCube r ⊆ cube r :=
  fun _ hx i => ⟨(hx i).1.le, (hx i).2.le⟩

private theorem quarter_ball_in_half_cube {r : ℝ} (hr : 0 < r) :
    Metric.ball (0 : Space) (r/4) ⊆ cube (r/2) := by
  intro x hx i
  have hNorm : ‖x‖ < r/4 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hCoord : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hh : |x i| ≤ r/2 := hCoord.trans (by linarith)
  exact abs_le.mp hh

private theorem scaled_cutoff {r : ℝ} (hr : 0 < r) (hQ : IsCompact (cube r))
    {ξ : Space → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hξQ : tsupport ξ ⊆ cube r)
    (hξOne : ∀ x ∈ Metric.ball (0 : Space) (r/2), ξ x = 1) :
    let ξ' := fun x : Space => ξ ((2 : ℝ) • x)
    ContDiff ℝ ∞ ξ' ∧ HasCompactSupport ξ' ∧ tsupport ξ' ⊆ cube (r/2) ∧
      ∀ x ∈ Metric.ball (0 : Space) (r/4), ξ' x = 1 := by
  intro ξ'
  have hScale : ContDiff ℝ ∞ (fun x : Space => (2 : ℝ) • x) := contDiff_const_smul (2 : ℝ)
  have hSmallQ : IsCompact (cube (r/2)) :=
    hQ.of_isClosed_subset (closed_cube (r/2)) ((half_cube_in_openCube hr).trans (openCube_in_cube r))
  have hSupport : tsupport ξ' ⊆ cube (r/2) := by
    have hh : tsupport ξ' ⊆ (fun x : Space => (2 : ℝ) • x) ⁻¹' tsupport ξ :=
      tsupport_comp_subset_preimage ξ hScale.continuous
    intro x hx i
    have hi := hξQ (hh hx) i
    change 2 * x i ∈ Icc (-r) r at hi
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  refine ⟨hξ.comp hScale, hSmallQ.of_isClosed_subset (isClosed_tsupport _) hSupport, hSupport, ?_⟩
  intro x hx
  apply hξOne
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  linarith

private def kernelRadius (r : ℝ) (n : ℕ) : ℝ := r / ((n : ℝ) + 1)

private theorem kernelRadius_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < kernelRadius r n :=
  div_pos hr (by positivity)

private theorem kernelRadius_le {r : ℝ} (hr : 0 < r) (n : ℕ) : kernelRadius r n ≤ r := by
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
  nlinarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) n)]

private theorem kernelRadius_tendsto (r : ℝ) : Tendsto (kernelRadius r) atTop (𝓝 0) := by
  have hfun : kernelRadius r = fun n : ℕ => r * (1 / ((n : ℝ) + 1)) := by
    funext n
    simp [kernelRadius, div_eq_mul_inv]
  rw [hfun]
  simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r

private def kernelBump (r : ℝ) (hr : 0 < r) (n : ℕ) : ContDiffBump (0 : Space) where
  rIn := kernelRadius r n / 2
  rOut := kernelRadius r n
  rIn_pos := half_pos (kernelRadius_pos hr n)
  rIn_lt_rOut := half_lt_self (kernelRadius_pos hr n)

private def kernel (r : ℝ) (hr : 0 < r) (n : ℕ) : Space → ℝ := (kernelBump r hr n).normed vol

private theorem normalized_kernel (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ContDiff ℝ ∞ (kernel r hr n) ∧ (∀ x, 0 ≤ kernel r hr n x) ∧
    tsupport (kernel r hr n) ⊆ Metric.closedBall (0 : Space) (kernelRadius r n) ∧
      (∫ x, kernel r hr n x ∂vol) = 1 := by
  let bump := kernelBump r hr n
  refine ⟨bump.contDiff_normed, bump.nonneg_normed, ?_, bump.integral_normed⟩
  change tsupport (bump.normed vol) ⊆ _
  rw [bump.tsupport_normed_eq]
  exact subset_rfl

private theorem add_mem_ball (a y : Space) (r : ℝ) :
    a+y ∈ Metric.ball a r ↔ y ∈ Metric.ball (0 : Space) r := by
  simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]

private theorem sub_mem_ball (a x : Space) (r : ℝ) :
    x-a ∈ Metric.ball (0 : Space) r ↔ x ∈ Metric.ball a r := by
  simp only [Metric.mem_ball, dist_eq_norm, sub_zero]

private theorem direction_add (a : Space) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin 3) (x : Space) :
    direction i (fun z => φ (a+z)) x = direction i φ (a+x) := by
  have hP : HasFDerivAt (fun z : Space => a+z) (ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).const_add a
  have hAt : DifferentiableAt ℝ φ (a+x) := hφ.differentiable (by simp) (a+x)
  have h := DFunLike.congr_fun (hAt.hasFDerivAt.comp x hP).fderiv (basis i)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h

private theorem support_extension {ν : Measure Space} {s : Set Space} (hs : MeasurableSet s)
    {G : Space → ℝ} (hG : IntegrableOn G s ν) (hOff : ∀ x ∉ s, G x = 0) :
    Integrable G ν ∧ (∫ x, G x ∂ν) = ∫ x in s, G x ∂ν := by
  have hIndicator : s.indicator G = G := by
    funext x
    by_cases hx : x ∈ s
    · exact indicator_of_mem hx G
    · rw [indicator_of_notMem hx, hOff x hx]
  refine ⟨?_, (setIntegral_eq_integral_of_forall_compl_eq_zero hOff).symm⟩
  rw [← hIndicator]
  exact (integrable_indicator_iff hs).2 hG

/-- At each actual center the same filled weak field has a continuous local
primitive with the two functions paired against the original restricted measure. -/
theorem the_same_spatial_weak_harmonic_rows_have_their_actual_local_primitive :
    ExpectedWholeB2422 := by
  classical
  intro O hO hCO ν u hWeak a ha
  obtain ⟨r,hr,hQ,_,hQW,hLarge,hBuffer,hCuts⟩ :=
    SpatialWeakChartCentersHaveTheirActualNestedCubeCutoffs.the_spatial_weak_chart_centers_have_their_actual_nested_cube_cutoffs
      O hO a ha
  obtain ⟨_χ,ξ,η,_,_,_,_,hξ,_,hξQ,hξOne,hη,hηK,hηW,hηOne⟩ := hCuts
  let P (z : Space) := a+z
  let Oa := P ⁻¹' O
  let νa := vol.restrict Oa
  let Qs := cube (r/2)
  let W := Metric.ball (0 : Space) (3*r)
  let wide := openCube r
  let A := Metric.ball (0 : Space) (r/4)
  let νQ := vol.restrict Qs
  have hQsMeas : MeasurableSet Qs := (closed_cube (r/2)).measurableSet
  have hQsWide : Qs ⊆ wide := half_cube_in_openCube hr
  have hWideQ : wide ⊆ cube r := openCube_in_cube r
  have hWideW : wide ⊆ W := hWideQ.trans hQW
  have hQsW : Qs ⊆ W := hQsWide.trans hWideW
  have hAQs : A ⊆ Qs := quarter_ball_in_half_cube hr
  have hWOa : W ⊆ Oa := by
    intro x hx
    apply hLarge
    have hi : dist x (0 : Space) < 3*r := hx
    change dist x (0 : Space) ≤ 4*r
    linarith
  have hQsOa : Qs ⊆ Oa := hQsW.trans hWOa
  obtain ⟨hPres0,hOa0,hCOa0,hCenter⟩ :=
    SpatialWeakJetsKeepTheirActualCenteredChart.the_spatial_weak_jets_keep_their_actual_centered_chart O hO a
  have hPres : MeasurePreserving P νa ν := hPres0
  have hEmb : MeasurableEmbedding P := (Homeomorph.addLeft a).toMeasurableEquiv.measurableEmbedding
  have hOa : IsOpen Oa := hOa0
  have hCOa : IsCompact (closure Oa) := hCOa0 hCO
  obtain ⟨ua,hUa,_,hCenteredWeak,_⟩ := hCenter u
  have hWeakA := hCenteredWeak hWeak
  let U (n : ℕ) (x : Space) : Space :=
    WithLp.toLp 2 (fun j : Fin 3 => ∫ y, ua y j * kernel r hr n (x-y) ∂νa)
  obtain ⟨hUSmooth,hURows,uQ,sU,d,hUq,hsU,hLim,hD,hDCauchy⟩ :=
    SpatialWeakAxisRowsHaveTheirActualMollifiedHarmonicLimits.the_same_spatial_weak_axis_rows_have_their_actual_mollified_harmonic_limits
      Oa W Qs hOa hCOa Metric.isOpen_ball hWOa hQsMeas hQsW r hr hBuffer
      η hη hηK hηW (fun x hx => hηOne x (hWideQ (hQsWide hx)))
      ua hWeakA (kernelRadius r) (kernel r hr)
      (fun n => ⟨kernelRadius_pos hr n, kernelRadius_le hr n⟩) (kernelRadius_tendsto r)
      (normalized_kernel r hr)
  let ξ' (x : Space) := ξ ((2 : ℝ) • x)
  obtain ⟨hξ',hξ'K,hξ'Qs,hξ'One⟩ := scaled_cutoff hr hQ hξ hξQ hξOne
  have hZeroW : (0 : Space) ∈ W := Metric.mem_ball_self (by positivity)
  obtain ⟨f0,hFcont,_,hFOff,hFWeak⟩ :=
    SpatialClosedMollifierLimitsHaveTheirActualContinuousPrimitive.spatial_closed_mollifier_limits_have_their_actual_continuous_primitive
      (r/2) (half_pos hr) W wide A Metric.isOpen_ball (convex_ball _ _) hZeroW
      (open_openCube r) hWideW hQsWide Metric.isOpen_ball hAQs
      η ξ' hη hηK hηW (fun x hx => hηOne x (hWideQ hx))
      hξ' hξ'K hξ'Qs hξ'One
      uQ U sU (fun n i => d n i i) hUSmooth (fun n x hx => (hURows n x hx).1)
      hsU hLim (fun n i => hD n i i) (fun i => hDCauchy i i)
  have hνQ : νa.restrict Qs = νQ := Measure.restrict_restrict_of_subset hQsOa
  let f (x : Space) := f0 (x-a)
  refine ⟨r/4, f, by positivity, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx₄ : x-a ∈ Metric.closedBall (0 : Space) (4*r) := by
      have hdist : ‖x-a‖ ≤ r/4 := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hIn := hLarge hx₄
    change a+(x-a) ∈ O at hIn
    rwa [add_comm a, sub_add_cancel] at hIn
  · exact hFcont.comp (continuous_id.sub continuous_const).continuousOn
      (fun x hx => (sub_mem_ball a x (r/4)).2 hx)
  · intro x hx
    exact hFOff (x-a) (fun hz => hx ((sub_mem_ball a x (r/4)).1 hz))
  · intro φ hφ hφK hφBall i
    let ψ (z : Space) := φ (P z)
    have hContP : Continuous P := continuous_const.add continuous_id
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.add contDiff_id)
    have hψK : HasCompactSupport ψ := hφK.comp_homeomorph (Homeomorph.addLeft a)
    have hψA : tsupport ψ ⊆ A := by
      have hSub : tsupport ψ ⊆ P ⁻¹' tsupport φ := tsupport_comp_subset_preimage φ hContP
      intro z hz
      exact (add_mem_ball a z (r/4)).1 (hφBall (hSub hz))
    have hDψ (z : Space) : direction i ψ z = direction i φ (P z) := direction_add a hφ i z
    have hψOff (z : Space) (hz : z ∉ Qs) : ψ z = 0 :=
      image_eq_zero_of_notMem_tsupport (f := ψ) (fun hp => hz (hAQs (hψA hp)))
    obtain ⟨hLQ,hRQ,hEqQ⟩ := hFWeak ψ hψ hψK hψA i
    have hUaQ : (fun z => uQ z i * ψ z) =ᵐ[νQ] (fun z => ua z i * ψ z) :=
      hUq.mono fun z hz => congrArg (fun v : Space => v i * ψ z) hz
    have hLOn : IntegrableOn (fun z => f0 z * direction i ψ z) Qs νa := by
      change Integrable _ (νa.restrict Qs)
      rw [hνQ]
      exact hLQ
    have hROn : IntegrableOn (fun z => ua z i * ψ z) Qs νa := by
      change Integrable _ (νa.restrict Qs)
      rw [hνQ]
      exact hRQ.congr hUaQ
    have hLeftOff (z : Space) (hz : z ∉ Qs) : f0 z * direction i ψ z = 0 :=
      mul_eq_zero.mpr (Or.inl (hFOff z (fun h => hz (hAQs h))))
    have hRightOff (z : Space) (hz : z ∉ Qs) : ua z i * ψ z = 0 :=
      mul_eq_zero.mpr (Or.inr (hψOff z hz))
    obtain ⟨hLAll,hLInt⟩ := support_extension hQsMeas hLOn hLeftOff
    obtain ⟨hRAll,hRInt⟩ := support_extension hQsMeas hROn hRightOff
    have hEqA : (∫ z, f0 z * direction i ψ z ∂νa) = -(∫ z, ua z i * ψ z ∂νa) := by
      rw [hLInt, hRInt]
      change (∫ z, f0 z * direction i ψ z ∂νa.restrict Qs) =
        -(∫ z, ua z i * ψ z ∂νa.restrict Qs)
      rw [hνQ, ← integral_congr_ae hUaQ]
      exact hEqQ
    have hOrigLeft : (fun z => f (P z) * direction i φ (P z)) =ᵐ[νa]
        fun z => f0 z * direction i ψ z := by
      refine Eventually.of_forall fun z => ?_
      change f0 (a+z-a) * direction i φ (P z) = f0 z * direction i ψ z
      rw [add_sub_cancel_left, hDψ z]
    have hOrigRight : (fun z => u (P z) i * φ (P z)) =ᵐ[νa] fun z => ua z i * ψ z :=
      hUa.symm.mono fun z hz => congrArg (fun v : Space => v i * φ (P z)) hz
    refine ⟨(hPres.integrable_comp_emb hEmb).1 (hLAll.congr hOrigLeft.symm),
      (hPres.integrable_comp_emb hEmb).1 (hRAll.congr hOrigRight.symm), ?_⟩
    calc
      (∫ x, f x * direction i φ x ∂ν) = ∫ z, f (P z) * direction i φ (P z) ∂νa :=
        (hPres.integral_comp hEmb (fun x => f x * direction i φ x)).symm
      _ = ∫ z, f0 z * direction i ψ z ∂νa := integral_congr_ae hOrigLeft
      _ = -(∫ z, ua z i * ψ z ∂νa) := hEqA
      _ = -(∫ z, u (P z) i * φ (P z) ∂νa) := congrArg Neg.neg (integral_congr_ae hOrigRight.symm)
      _ = -(∫ x, u x i * φ x ∂ν) :=
        congrArg Neg.neg (hPres.integral_comp hEmb (fun x => u x i * φ x))


end KnotHolonomy.ProofExecution20261113.SpatialWeakHarmonicRowsHaveTheirActualLocalPrimitive
