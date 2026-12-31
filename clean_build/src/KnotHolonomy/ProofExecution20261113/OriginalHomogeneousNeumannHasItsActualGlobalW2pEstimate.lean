import KnotHolonomy.ProofExecution20261113.OriginalNeumannPhysicalCollarHasItsActualLocalHessianLpEstimate
import KnotHolonomy.ProofExecution20261113.OriginalBallInteriorHasItsActualLocalHessianLpEstimate
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasAFiniteInteriorAndNormalCollarCover
import KnotHolonomy.ProofExecution20261113.OriginalClosedBallHasItsActualLpFirstJetInterpolation

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalHomogeneousNeumannHasItsActualGlobalW2pEstimate

open scoped BigOperators InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1044:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B1034_B1037_B973_B1033"

private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev ball := Metric.ball (0 : E) 1
private abbrev closed := Metric.closedBall (0 : E) 1
private abbrev volB := (volume : Measure E).restrict ball
private abbrev timeSet := Icc (0 : ℝ) 1
private abbrev timeVol := (volume : Measure ℝ).restrict timeSet
private abbrev diff (f : E → ℝ) (i : Fin 4) (x : E) := fderivWithin ℝ f closed x (b i)
private abbrev N (p : ℝ) (f : E → ℝ) := (eLpNorm f (ENNReal.ofReal p) volB).toReal

private theorem finite_ball_measure : IsFiniteMeasure volB := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hc : IsCompact closed := isCompact_closedBall _ _
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt (hc.measure_lt_top (μ := volume))

private theorem time_probability : IsProbabilityMeasure timeVol := by
  refine ⟨?_⟩
  simp only [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private theorem closed_unique : UniqueDiffOn ℝ closed := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : E) 1)
  exact ⟨0, Metric.ball_subset_interior_closedBall (by simp)⟩

private theorem first_on_closed (u : E → ℝ) (hu : ContDiffOn ℝ 2 u closed) (i : Fin 4) :
    ContDiffOn ℝ 1 (diff u i) closed :=
  (hu.fderivWithin closed_unique (by norm_num)).clm_apply contDiffOn_const

private theorem second_on_closed (u : E → ℝ) (hu : ContDiffOn ℝ 2 u closed) (i j : Fin 4) :
    ContinuousOn (diff (diff u i) j) closed :=
  ((first_on_closed u hu i).continuousOn_fderivWithin closed_unique (by norm_num)).clm_apply continuousOn_const

private theorem closed_extension (f : E → ℝ) (hf : ContinuousOn f closed) :
    Measurable (closed.indicator f) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |closed.indicator f x| ≤ M := by
  classical
  have hm : Measurable (closed.indicator f) :=
    hf.measurable_piecewise continuousOn_const Metric.isClosed_closedBall.measurableSet
  have hc : IsCompact closed := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := hc.bddAbove_image hf.abs
  refine ⟨hm, max M 0,le_max_right _ _,?_⟩
  intro x
  by_cases hx : x ∈ closed
  · rw [Set.indicator_of_mem hx]
    exact (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx,abs_zero]
    exact le_max_right _ _

private theorem memLp_on_closed (f : E → ℝ) (hf : ContinuousOn f closed) (p : ℝ≥0∞) :
    MemLp f p volB := by
  let := finite_ball_measure
  obtain ⟨hm,M,_,hM⟩ := closed_extension f hf
  have hExt : MemLp (closed.indicator f) p volB := MemLp.of_bound hm.aestronglyMeasurable M
    (Eventually.of_forall hM)
  have hEq : closed.indicator f =ᵐ[volB] f := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact Set.indicator_of_mem (Metric.ball_subset_closedBall hx) _
  exact (memLp_congr_ae hEq).mp hExt

private abbrev ray (h : ℝ) (c x : E) (s : ℝ) := x + s • (h • (c-x))

private theorem ray_affine (h : ℝ) (c x : E) (s : ℝ) :
    ray h c x s = (s*h) • c + (1-s*h) • x := by
  simp only [ray, smul_sub, smul_smul, sub_smul, one_smul]
  abel

private theorem ray_scale (h s : ℝ) (hh : 0 < h) (hhalf : h ≤ 1/2) (hs : s ∈ timeSet) :
    (1/2 : ℝ) ≤ 1-s*h := by
  have hsh := mul_le_mul_of_nonneg_right hs.2 hh.le
  linarith

private theorem ray_mem_ball (h : ℝ) (c x : E) (s : ℝ) (hh : 0 < h) (hhalf : h ≤ 1/2)
    (hc : c ∈ ball) (hx : x ∈ ball) (hs : s ∈ timeSet) : ray h c x s ∈ ball := by
  rw [ray_affine]
  apply (convex_ball (0 : E) 1) hc hx (mul_nonneg hs.1 hh.le)
    (le_trans (by norm_num) (ray_scale h s hh hhalf hs))
  ring

private theorem physical_basis_sum (w : E) : ∑ i : Fin 4, w i • b i = w := by
  classical
  simpa only [S4StereographicMetric.basis, ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w

private theorem physical_basis_norm (i : Fin 4) : ‖b i‖ = 1 := by
  classical
  simpa only [S4StereographicMetric.basis, ← EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one i

private theorem along_ray_deriv (f : E → ℝ) (h : ℝ) (c x : E) (s : ℝ)
    (hf : DifferentiableAt ℝ f (ray h c x s)) (hs : ray h c x s ∈ ball) :
    HasDerivAt (fun t => f (ray h c x t))
      (∑ i : Fin 4, (h • (c-x)) i * diff f i (ray h c x s)) s := by
  let v : E := h • (c-x)
  have hd : HasDerivAt (fun t => ray h c x t) v s := by
    simpa only [ray,v,one_smul,id_eq] using ((hasDerivAt_id s).smul_const v).const_add x
  have hdf := hf.hasFDerivAt.comp_hasDerivAt s hd
  have hBallN : ball ∈ 𝓝 (ray h c x s) := Metric.isOpen_ball.mem_nhds hs
  have he : fderivWithin ℝ f closed (ray h c x s) = fderiv ℝ f (ray h c x s) :=
    fderivWithin_of_mem_nhds (Filter.mem_of_superset hBallN Metric.ball_subset_closedBall)
  have hv : fderiv ℝ f (ray h c x s) v =
      ∑ i : Fin 4, v i * diff f i (ray h c x s) := by
    rw [← he]
    conv_lhs => rw [← physical_basis_sum v]
    simp only [map_sum,map_smul,smul_eq_mul,diff]
  rw [hv] at hdf
  exact hdf

private theorem norm_power_integral (p : ℝ) (hp : 0 < p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volB) :
    N p f ^ p = ∫ x, |f x| ^ p ∂volB := by
  have hI : 0 ≤ ∫ x, |f x| ^ p ∂volB := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  unfold N
  rw [hf.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), ← Real.rpow_mul hI, inv_mul_cancel₀ hp.ne', Real.rpow_one]

private theorem affine_moment (p : ℝ) (hp : 0 < p) (f : E → ℝ)
    (hf : Measurable f) (M : ℝ) (hfM : ∀ x, |f x| ≤ M)
    {r : ℝ} (y : E) (hr : 0 < r)
    (hImage : (fun x : E => y + r • x) '' ball ⊆ ball) :
    (∫ x, |f (y + r • x)| ^ p ∂volB) ≤ (r ^ 4)⁻¹ * (∫ x, |f x| ^ p ∂volB) := by
  let ψ := fun x : E => y + r • x
  let F := fun x : E => |f x| ^ p
  let := finite_ball_measure
  obtain ⟨_,_,_,_,_,hMap,_,_⟩ :=
    OriginalWeakAffineRescalingPreservesItsActualCurvatureMass.the_original_weak_derivatives_and_physical_energy_follow_the_same_rescaling
      (∅ : Set E) ∅ isCompact_empty isOpen_empty (Subset.refl _) 0
      (fun _ _ _ => 0) 0 (fun _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ => 0)
      (fun a => Fin.elim0 a) y r hr
  have hPush : Measure.map ψ volB = ENNReal.ofReal ((r^4)⁻¹) • (volume : Measure E).restrict (ψ '' ball) :=
    hMap ball Metric.isOpen_ball.measurableSet
  have hEmb : MeasurableEmbedding ψ := ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft y)).measurableEmbedding
  have hFM : Measurable F := (continuous_abs.measurable.comp hf).pow_const p
  have hInt : Integrable F volB := Integrable.of_bound hFM.aestronglyMeasurable (M^p)
    (Eventually.of_forall fun x => by
      change ‖|f x| ^ p‖ ≤ M^p
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hfM x) hp.le)
  have hNonneg (x : E) : 0 ≤ F x := Real.rpow_nonneg (abs_nonneg _) _
  calc
    _ = ∫ x, F x ∂Measure.map ψ volB := by
      exact (hEmb.integral_map F).symm
    _ = (r^4)⁻¹ * (∫ x, F x ∂((volume : Measure E).restrict (ψ '' ball))) := by
      rw [hPush,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]
    _ ≤ (r^4)⁻¹ * (∫ x, F x ∂volB) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact integral_mono_measure (Measure.restrict_mono hImage (le_refl _)) (Eventually.of_forall hNonneg) hInt

private theorem power_factor (p : ℝ) (hp : 0 < p) {a z K : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hK : 0 ≤ K)
    (h : a^p ≤ K * z^p) : a ≤ K^p⁻¹ * z := by
  apply (Real.rpow_le_rpow_iff ha (by positivity) hp).mp
  rw [Real.mul_rpow (Real.rpow_nonneg hK _) hz, ← Real.rpow_mul hK,
    inv_mul_cancel₀ hp.ne', Real.rpow_one]
  exact h

private theorem measurable_probability_average {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (p : ℝ) (hp : 1 ≤ p)
    (G : X → Y → ℝ) (hm : Measurable (Function.uncurry G))
    (M : ℝ) (h₀ : ∀ x s, 0 ≤ G x s) (hM : ∀ x s, G x s ≤ M) :
    let F := fun x => ∫ s, G x s ∂ν
    (∀ x, 0 ≤ F x) ∧ (∀ e : ℝ≥0∞, MemLp F e μ) ∧
    (∀ x, |F x| ^ p ≤ ∫ s, G x s ^ p ∂ν) ∧
    Integrable (Function.uncurry fun x s => G x s ^ p) (μ.prod ν) ∧
    (∫ x, |F x| ^ p ∂μ) ≤ ∫ s, ∫ x, G x s ^ p ∂μ ∂ν := by
  intro F
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hC : Continuous (fun a : ℝ => a ^ p) :=
    continuous_id.rpow_const (fun _ => Or.inr hp0)
  have hPowBound (x : X) (s : Y) : ‖G x s ^ p‖ ≤ M^p := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h₀ x s) _)]
    exact Real.rpow_le_rpow (h₀ x s) (hM x s) hp0
  have hPow : Measurable (Function.uncurry fun x s => G x s ^ p) := hC.measurable.comp hm
  have hJoint : Integrable (Function.uncurry fun x s => G x s ^ p) (μ.prod ν) :=
    Integrable.of_bound hPow.aestronglyMeasurable (M^p)
      (Eventually.of_forall fun z => hPowBound z.1 z.2)
  have hFM : StronglyMeasurable F := hm.stronglyMeasurable.integral_prod_right'
  have hF0 (x : X) : 0 ≤ F x := integral_nonneg (h₀ x)
  have hGM (x : X) : Measurable (G x) := by
    have hGraph : Measurable (fun s : Y => (x,s)) := measurable_const.prodMk measurable_id
    exact hm.comp hGraph
  have hGI (x : X) : Integrable (G x) ν :=
    Integrable.of_bound (hGM x).aestronglyMeasurable M
      (Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (h₀ x s)]; exact hM x s)
  have hFB (x : X) : F x ≤ M := by
    change (∫ s, G x s ∂ν) ≤ M
    have hi : Integrable (fun _ : Y => M) ν := integrable_const M
    have hh := integral_mono (hGI x) hi (hM x)
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using hh
  have hMF (e : ℝ≥0∞) : MemLp F e μ := MemLp.of_bound hFM.aestronglyMeasurable M
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hF0 x)]; exact hFB x)
  have hFInt : Integrable (fun x => |F x| ^ p) μ := by
    have hMeas : Measurable (fun x => |F x| ^ p) :=
      hC.measurable.comp (continuous_abs.measurable.comp hFM.measurable)
    apply Integrable.of_bound hMeas.aestronglyMeasurable (M^p)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (hF0 x)]
    exact Real.rpow_le_rpow (hF0 x) (hFB x) hp0
  have hJensen (x : X) : |F x| ^ p ≤ ∫ s, G x s ^ p ∂ν := by
    rw [abs_of_nonneg (hF0 x)]
    have hi : Integrable (fun s => G x s ^ p) ν :=
      Integrable.of_bound (hC.measurable.comp (hGM x)).aestronglyMeasurable (M^p)
        (Eventually.of_forall (hPowBound x))
    exact (convexOn_rpow hp).map_integral_le hC.continuousOn
      isClosed_Ici (Eventually.of_forall (h₀ x)) (hGI x) hi
  refine ⟨hF0,hMF,hJensen,hJoint,?_⟩
  calc
    _ ≤ ∫ x, ∫ s, G x s ^ p ∂ν ∂μ := integral_mono hFInt hJoint.integral_prod_left hJensen
    _ = _ := integral_integral_swap hJoint

private theorem size_mono (p : ℝ) {f g : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volB) (hg : MemLp g (ENNReal.ofReal p) volB)
    (h : ∀ᵐ x ∂volB, ‖f x‖ ≤ g x) : N p f ≤ N p g :=
  (ENNReal.toReal_le_toReal hf.eLpNorm_ne_top hg.eLpNorm_ne_top).2
    (eLpNorm_mono_ae_real hf.aestronglyMeasurable h)

private theorem size_add (p : ℝ) (hp : 1 ≤ ENNReal.ofReal p) {f g : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volB) (hg : MemLp g (ENNReal.ofReal p) volB) :
    N p (f+g) ≤ N p f + N p g := by
  unfold N
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact (ENNReal.toReal_le_toReal (hf.add hg).eLpNorm_ne_top
    (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩)).2 (eLpNorm_add_le hp)

private theorem size_smul (p a : ℝ) (ha : 0 ≤ a) (f : E → ℝ) :
    N p (a • f) = a * N p f := by
  unfold N
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg ha]

private theorem size_sum (p : ℝ) (hp : 1 ≤ ENNReal.ofReal p) {I : Type*} [Fintype I]
    (f : I → E → ℝ) (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) volB) :
    N p (∑ i, f i) ≤ ∑ i, N p (f i) := by
  unfold N
  rw [← ENNReal.toReal_sum (fun i _ => (hf i).eLpNorm_ne_top)]
  apply (ENNReal.toReal_le_toReal (memLp_finsetSum' _ (fun i _ => hf i)).eLpNorm_ne_top
    (ENNReal.sum_ne_top.2 (fun i _ => (hf i).eLpNorm_ne_top))).2
  exact eLpNorm_sum_le hp

private abbrev ballProb : Measure E := (volB univ)⁻¹ • volB
private abbrev averageSizeMeasure : Measure (E × ℝ) := ballProb.prod timeVol

private theorem ball_mass_pos : 0 < volB univ := by
  rw [Measure.restrict_apply_univ]
  exact Metric.measure_ball_pos (volume : Measure E) (0 : E) (by norm_num)

private theorem ball_probability : IsProbabilityMeasure ballProb := by
  let := finite_ball_measure
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel ball_mass_pos.ne' (measure_ne_top volB univ)]

private theorem average_probability : IsProbabilityMeasure averageSizeMeasure := by
  let := ball_probability
  let := time_probability
  infer_instance

private theorem ballProb_ae : ∀ᵐ c ∂ballProb, c ∈ ball :=
  (ae_restrict_mem Metric.isOpen_ball.measurableSet).filter_mono
    (Measure.ae_smul_measure_le (volB univ)⁻¹)

private theorem average_ae :
    ∀ᵐ z ∂averageSizeMeasure, z.1 ∈ ball ∧ z.2 ∈ timeSet := by
  let := ball_probability
  let := time_probability
  exact (Measure.ae_prod_mem_iff_ae_ae_mem (Metric.isOpen_ball.measurableSet.prod measurableSet_Icc)).mpr
    (ballProb_ae.mono fun _ hx => (ae_restrict_mem measurableSet_Icc).mono fun _ hs => ⟨hx, hs⟩)

private abbrev endpointMean (h : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ c, |closed.indicator f (ray h c x 1)| ∂ballProb

private abbrev rayMean (h : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ z, |closed.indicator f (ray h z.1 x z.2)| ∂averageSizeMeasure

private theorem ray_endpoint_affine (h : ℝ) (c x : E) :
    ray h c x 1 = (1 - h) • x + h • c := by
  rw [ray_affine, one_mul, add_comm]

private theorem moment_along_ray (p : ℝ) (hp : 0 < p) (f : E → ℝ)
    (hf : Measurable f) (M : ℝ) (hfM : ∀ x, |f x| ≤ M)
    (h : ℝ) (c : E) (s : ℝ) (hh : 0 < h) (hhalf : h ≤ 1 / 2)
    (hc : c ∈ ball) (hs : s ∈ timeSet) :
    (∫ x, |f (ray h c x s)| ^ p ∂volB) ≤ 16 * (∫ x, |f x| ^ p ∂volB) := by
  let r := 1 - s * h
  have hhalf' : (1 / 2 : ℝ) ≤ r := ray_scale h s hh hhalf hs
  have hPos : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hhalf'
  have hImage : (fun x : E => (s * h) • c + r • x) '' ball ⊆ ball := by
    rintro z ⟨x, hx, rfl⟩
    change (s * h) • c + (1 - s * h) • x ∈ ball
    rw [← ray_affine h c x s]
    exact ray_mem_ball h c x s hh hhalf hc hx hs
  have hF : (r ^ 4)⁻¹ ≤ 16 := by
    have hPow : (1 / 2 : ℝ) ^ 4 ≤ r ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hhalf' 4
    have hInv := (inv_le_inv₀ (by positivity : 0 < r ^ 4)
      (by norm_num : 0 < (1 / 2 : ℝ) ^ 4)).2 hPow
    norm_num at hInv ⊢
    exact hInv
  calc
    _ ≤ (r ^ 4)⁻¹ * (∫ x, |f x| ^ p ∂volB) := by
      simp only [ray_affine]
      exact affine_moment p hp f hf M hfM ((s * h) • c) hPos hImage
    _ ≤ _ := mul_le_mul_of_nonneg_right hF (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)

private theorem rayMean_size (p : ℝ) (hp : 1 ≤ p) (f : E → ℝ)
    (h : ℝ) (hh : 0 < h) (hhalf : h ≤ 1 / 2) (hf : ContinuousOn f closed) :
    (∀ x, 0 ≤ rayMean h f x) ∧ MemLp (rayMean h f) (ENNReal.ofReal p) volB ∧
      N p (rayMean h f) ≤ (16 : ℝ) ^ p⁻¹ * N p f := by
  let := finite_ball_measure
  let := average_probability
  let f₀ := closed.indicator f
  let G (x : E) (z : E × ℝ) := |f₀ (ray h z.1 x z.2)|
  obtain ⟨hm, M, _, hMbound⟩ := closed_extension f hf
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hRay : Continuous (fun z : E × (E × ℝ) => ray h z.2.1 z.1 z.2.2) := by
    unfold ray
    fun_prop
  have hGM : Measurable (Function.uncurry G) := continuous_abs.measurable.comp (hm.comp hRay.measurable)
  obtain ⟨hF0, hMFAll, _, hJInt, hJF⟩ :=
    measurable_probability_average volB averageSizeMeasure p hp G hGM M
      (fun _ _ => abs_nonneg _) (fun x z => hMbound (ray h z.1 x z.2))
  have hMF := hMFAll (ENNReal.ofReal p)
  have hMExt : MemLp f₀ (ENNReal.ofReal p) volB :=
    MemLp.of_bound hm.aestronglyMeasurable M (Eventually.of_forall hMbound)
  have heNorm : N p f₀ = N p f := by
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact Set.indicator_of_mem (Metric.ball_subset_closedBall hx) _
  have hMoment : (∫ x, |rayMean h f x| ^ p ∂volB) ≤ 16 * (∫ x, |f₀ x| ^ p ∂volB) := by
    calc
      _ ≤ ∫ z, ∫ x, G x z ^ p ∂volB ∂averageSizeMeasure := hJF
      _ ≤ ∫ _z : E × ℝ, 16 * (∫ x, |f₀ x| ^ p ∂volB) ∂averageSizeMeasure := by
        apply integral_mono_ae hJInt.integral_prod_right (integrable_const _)
        filter_upwards [average_ae] with z hz
        exact moment_along_ray p hp0 f₀ hm M hMbound h z.1 z.2 hh hhalf hz.1 hz.2
      _ = _ := by simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  refine ⟨hF0, hMF, power_factor p hp0 ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by norm_num) ?_⟩
  rw [norm_power_integral p hp0 hMF, ← heNorm, norm_power_integral p hp0 hMExt]
  exact hMoment

private abbrev massFactor (h : ℝ) :=
  ((volB univ).toReal⁻¹ * (h ^ 4)⁻¹) ^ (2 : ℝ)⁻¹

private theorem endpointMean_bound (f : E → ℝ) (hf : ContinuousOn f closed)
    (h : ℝ) (hh : 0 < h) (hhalf : h ≤ 1 / 2) :
    (∀ x, 0 ≤ endpointMean h f x) ∧
    (∀ p : ℝ≥0∞, MemLp (endpointMean h f) p volB) ∧
    ∀ x ∈ ball, endpointMean h f x ≤ massFactor h * N 2 f := by
  let := finite_ball_measure
  let := ball_probability
  let f₀ := closed.indicator f
  let G (x c : E) := |f₀ (ray h c x 1)|
  obtain ⟨hm, M, _, hMbound⟩ := closed_extension f hf
  have hRay : Continuous (fun z : E × E => ray h z.2 z.1 1) := by
    unfold ray
    fun_prop
  have hGM : Measurable (Function.uncurry G) := continuous_abs.measurable.comp (hm.comp hRay.measurable)
  obtain ⟨hF0, hFMem, hJensen, _, _⟩ :=
    measurable_probability_average volB ballProb 2 (by norm_num) G hGM M
      (fun _ _ => abs_nonneg _) (fun x c => hMbound (ray h c x 1))
  refine ⟨hF0, hFMem, ?_⟩
  intro x hx
  have hImage : (fun c : E => (1 - h) • x + h • c) '' ball ⊆ ball := by
    rintro y ⟨c, hc, rfl⟩
    change (1 - h) • x + h • c ∈ ball
    rw [← ray_endpoint_affine h c x]
    exact ray_mem_ball h c x 1 hh hhalf hc hx (by simp [timeSet])
  let K := (volB univ).toReal⁻¹ * (h ^ 4)⁻¹
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have he : f₀ =ᵐ[volB] f := (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
    fun x hx => indicator_of_mem (Metric.ball_subset_closedBall hx) _
  have hmNorm : N 2 f₀ = N 2 f := congrArg ENNReal.toReal (eLpNorm_congr_ae he)
  have hF0Mem : MemLp f₀ (ENNReal.ofReal (2 : ℝ)) volB :=
    MemLp.of_bound hm.aestronglyMeasurable M (Eventually.of_forall hMbound)
  have hBound : (∫ c, G x c ^ (2 : ℝ) ∂ballProb) ≤ K * N 2 f ^ (2 : ℝ) := by
    change (∫ c, |f₀ (ray h c x 1)| ^ (2 : ℝ) ∂ballProb) ≤ _
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← hmNorm, norm_power_integral 2 (by norm_num) hF0Mem]
    have hfMom := affine_moment 2 (by norm_num) f₀ hm M hMbound ((1 - h) • x) hh hImage
    simp only [ray_endpoint_affine] 
    exact (mul_le_mul_of_nonneg_left hfMom (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq
      (mul_assoc _ _ _).symm
  apply power_factor 2 (by norm_num) (hF0 x) ENNReal.toReal_nonneg hK
  exact (by simpa only [abs_of_nonneg (hF0 x)] using hJensen x :
    endpointMean h f x ^ (2 : ℝ) ≤ ∫ c, G x c ^ (2 : ℝ) ∂ballProb).trans hBound

private theorem absolute_extension_integrable {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {m : Y → E} (hm : Measurable m)
    {f : E → ℝ} (hf : ContinuousOn f closed) :
    Integrable (fun x => |closed.indicator f (m x)|) ν := by
  obtain ⟨hM, K, _, hK⟩ := closed_extension f hf
  exact Integrable.of_bound (continuous_abs.measurable.comp (hM.comp hm)).aestronglyMeasurable K
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_abs]
      exact hK (m x))

private theorem rayMean_integrability (h : ℝ) {f : E → ℝ} (hf : ContinuousOn f closed)
    (x : E) : Integrable (fun z : E × ℝ => |closed.indicator f (ray h z.1 x z.2)|)
      (ballProb.prod timeVol) := by
  let := average_probability
  apply absolute_extension_integrable _ hf
  have hc : Continuous (fun z : E × ℝ => ray h z.1 x z.2) := by
    unfold ray
    fun_prop
  exact hc.measurable

private theorem along_segment_bound {u : E → ℝ} (hu : ContDiffOn ℝ 2 u closed)
    (h : ℝ) (hh : 0 < h) (hhalf : h ≤ 1 / 2) {c x : E} (hc : c ∈ ball) (hx : x ∈ ball) :
    ‖u x‖ ≤ |closed.indicator u (ray h c x 1)| +
      (2 * h) * ∑ i : Fin 4, ∫ s, |closed.indicator (diff u i) (ray h c x s)| ∂timeVol := by
  let := time_probability
  let v : E := h • (c - x)
  let path := ray h c x
  let f₁ (s : ℝ) : ℝ := ∑ i : Fin 4, v i * diff u i (path s)
  let g (i : Fin 4) (s : ℝ) := |closed.indicator (diff u i) (path s)|
  have hPB (s : ℝ) (hs : s ∈ timeSet) : path s ∈ ball :=
    ray_mem_ball h c x s hh hhalf hc hx hs
  have hPC : MapsTo path timeSet closed := fun s hs => Metric.ball_subset_closedBall (hPB s hs)
  have hP : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hD (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun t => u (path t)) (f₁ s) s := by
    have hs' : s ∈ timeSet := by simpa only [uIcc_of_le zero_le_one] using hs
    have hAt : ContDiffAt ℝ 2 u (path s) :=
      (hu.mono Metric.ball_subset_closedBall).contDiffAt (Metric.isOpen_ball.mem_nhds (hPB s hs'))
    exact along_ray_deriv u h c x s (hAt.differentiableAt (by norm_num)) (hPB s hs')
  have hcF (i : Fin 4) : ContinuousOn (fun s => diff u i (path s)) timeSet :=
    (first_on_closed u hu i).continuousOn.comp hP.continuousOn hPC
  have hF : ContinuousOn f₁ timeSet :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hcF i)
  have hInt : IntervalIntegrable f₁ volume 0 1 :=
    (show ContinuousOn f₁ (uIcc (0 : ℝ) 1) from by
      simpa only [uIcc_of_le zero_le_one] using hF).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hInt
  rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc] at hFTC
  have hZero : path 0 = x := by simp [path, ray]
  have hEndpoint : closed.indicator u (path 1) = u (path 1) :=
    indicator_of_mem (hPC (by simp [timeSet])) _
  have huEq : u x = u (path 1) - ∫ s, f₁ s ∂timeVol := by
    change (∫ s, f₁ s ∂timeVol) = u (path 1) - u (path 0) at hFTC
    rw [hFTC, hZero]
    ring
  have hv (i : Fin 4) : |v i| ≤ 2 * h := by
    have hcn : ‖c‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hc
    have hxn : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hW : ‖c - x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    calc
      |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le v i)
      _ = h * ‖c - x‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hW hh.le]
  have hGi (i : Fin 4) : Integrable (g i) timeVol :=
    absolute_extension_integrable hP.measurable (first_on_closed u hu i).continuousOn
  have hDom : |∫ s, f₁ s ∂timeVol| ≤ (2 * h) * ∑ i : Fin 4, ∫ s, g i s ∂timeVol := by
    have hBound : (∫ s, |f₁ s| ∂timeVol) ≤ ∫ s, (2 * h) * ∑ i : Fin 4, g i s ∂timeVol := by
      apply integral_mono_ae (hF.abs.integrableOn_compact isCompact_Icc)
        ((integrable_finsetSum _ fun i _ => hGi i).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have he (i) : g i s = |diff u i (path s)| := by
        change |closed.indicator (diff u i) (path s)| = _
        rw [indicator_of_mem (hPC hs)]
      change |∑ i : Fin 4, v i * diff u i (path s)| ≤ _
      rw [Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [abs_mul, he]
        exact mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _))
    calc
      _ ≤ ∫ s, |f₁ s| ∂timeVol := by
        simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := timeVol) f₁)
      _ ≤ _ := hBound
      _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun i _ => hGi i)]
  rw [Real.norm_eq_abs, huEq, ← hEndpoint]
  exact (abs_sub _ _).trans (add_le_add le_rfl hDom)

private theorem pointwise_average {u : E → ℝ} (hu : ContDiffOn ℝ 2 u closed)
    (h : ℝ) (hh : 0 < h) (hhalf : h ≤ 1 / 2) {x : E} (hx : x ∈ ball) :
    ‖u x‖ ≤ endpointMean h u x + (2 * h) * ∑ i : Fin 4, rayMean h (diff u i) x := by
  let := ball_probability
  let := time_probability
  let endpoint (c : E) := |closed.indicator u (ray h c x 1)|
  let timePart (i : Fin 4) (c : E) :=
    ∫ s, |closed.indicator (diff u i) (ray h c x s)| ∂timeVol
  have heCont : Continuous (fun c => ray h c x 1) := by unfold ray; fun_prop
  have he : Integrable endpoint ballProb :=
    absolute_extension_integrable heCont.measurable hu.continuousOn
  have hiProd (i : Fin 4) := rayMean_integrability h (first_on_closed u hu i).continuousOn x
  have hi (i : Fin 4) : Integrable (timePart i) ballProb := (hiProd i).integral_prod_left
  have hs : Integrable (fun c => (2 * h) * ∑ i : Fin 4, timePart i c) ballProb :=
    (integrable_finsetSum _ fun i _ => hi i).const_mul _
  have hle := integral_mono_ae (integrable_const (‖u x‖ : ℝ)) (he.add hs)
    (ballProb_ae.mono fun c hc => along_segment_bound hu h hh hhalf hc hx)
  change (∫ _ : E, ‖u x‖ ∂ballProb) ≤
    ∫ c, endpoint c + (2 * h) * ∑ i : Fin 4, timePart i c ∂ballProb at hle
  rw [integral_add he hs, integral_const_mul, integral_finsetSum _ (fun i _ => hi i)] at hle
  have hR (i : Fin 4) : (∫ c, timePart i c ∂ballProb) = rayMean h (diff u i) x :=
    (integral_prod _ (hiProd i)).symm
  simp only [hR, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hle
  exact hle

private theorem lower_order {p : ℝ} (hp : 2 < p) (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε > (0 : ℝ), ∀ u : E → ℝ, ContDiffOn ℝ 2 u closed →
      N p u ≤ ε * (∑ i : Fin 4, N p (diff u i)) + Cε * N 2 u := by
  let := finite_ball_measure
  let q : ℝ := (16 : ℝ) ^ p⁻¹
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  let h : ℝ := min (1 / 2) (ε / (2 * q))
  have hh : 0 < h := lt_min (by norm_num) (div_pos hε (by positivity))
  have hhalf : h ≤ 1 / 2 := min_le_left _ _
  have hqε : 2 * h * q ≤ ε := by
    have he : h ≤ ε / (2 * q) := min_le_right _ _
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * q)).mp he
    nlinarith only [ht]
  let unit : E → ℝ := fun _ => 1
  let Cε := 1 + massFactor h * N p unit
  have hVol : 0 ≤ N p unit := ENNReal.toReal_nonneg
  have hMass : 0 ≤ massFactor h := by positivity
  refine ⟨Cε, by dsimp only [Cε]; positivity, ?_⟩
  intro u hu
  have hp₁ : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p from by linarith))
  have hp' : 1 ≤ p := by linarith
  have huLp := memLp_on_closed u hu.continuousOn (ENNReal.ofReal p)
  obtain ⟨hEpos, hELpAll, hEbound⟩ := endpointMean_bound u hu.continuousOn h hh hhalf
  have hELp := hELpAll (ENNReal.ofReal p)
  have hR (i : Fin 4) := rayMean_size p hp' (diff u i) h hh hhalf (first_on_closed u hu i).continuousOn
  let G (i : Fin 4) := rayMean h (diff u i)
  let Gsum : E → ℝ := ∑ i : Fin 4, G i
  have hGLp : MemLp Gsum (ENNReal.ofReal p) volB := memLp_finsetSum' _ fun i _ => (hR i).2.1
  have hBound : N p u ≤ N p (endpointMean h u + (2 * h) • Gsum) := by
    apply size_mono p huLp (hELp.add (hGLp.const_smul _))
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    change ‖u x‖ ≤ endpointMean h u x + (2 * h) * (∑ i : Fin 4, G i) x
    simpa only [Finset.sum_apply] using pointwise_average hu h hh hhalf hx
  have hE : N p (endpointMean h u) ≤ Cε * N 2 u := by
    have hn : 0 ≤ massFactor h * N 2 u := mul_nonneg hMass ENNReal.toReal_nonneg
    have hunit : MemLp unit (ENNReal.ofReal p) volB := memLp_const 1
    calc
      _ ≤ N p ((massFactor h * N 2 u) • unit) := by
        apply size_mono p hELp (hunit.const_smul _)
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
        rw [Real.norm_of_nonneg (hEpos x)]
        simpa only [Pi.smul_apply, unit, smul_eq_mul, mul_one] using hEbound x hx
      _ = (massFactor h * N p unit) * N 2 u := by rw [size_smul _ _ hn]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [Cε]; linarith) ENNReal.toReal_nonneg
  have hG : N p Gsum ≤ q * ∑ i : Fin 4, N p (diff u i) := by
    have hn := size_sum p hp₁ G (fun i => (hR i).2.1)
    have hs : (∑ i : Fin 4, q * N p (diff u i)) = q * ∑ i : Fin 4, N p (diff u i) := by
      rw [Finset.mul_sum]
    exact hn.trans ((Finset.sum_le_sum (s := Finset.univ) fun i _ => (hR i).2.2).trans_eq hs)
  have hN : 0 ≤ ∑ i : Fin 4, N p (diff u i) := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hh₂ : 0 ≤ 2 * h := by positivity
  calc
    _ ≤ N p (endpointMean h u) + N p ((2 * h) • Gsum) :=
      hBound.trans (size_add p hp₁ hELp (hGLp.const_smul _))
    _ ≤ Cε * N 2 u + (2 * h) * (q * ∑ i : Fin 4, N p (diff u i)) := by
      rw [size_smul _ _ hh₂]
      exact add_le_add hE (mul_le_mul_of_nonneg_left hG hh₂)
    _ ≤ _ := by
      rw [← mul_assoc, add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_right hqε hN) le_rfl

run_cmd recordBoundary "ACTUAL_HAAR_AFFINE_MEANS_AND_FTC"

private abbrev Iso := E ≃ₗᵢ[ℝ] E
private abbrev cn : Fin 4 := 3
private abbrev height (z : E) := inner ℝ z (b cn)
private abbrev tangent (z : E) := z - height z • b cn
private abbrev collarDomain : Set E := {z | ‖tangent z‖ < 1 ∧ height z < 1}
private abbrev sphere := ↥(Metric.sphere (0 : E) 1)
private abbrev collarMap (O : Iso) (z : E) :=
  (1 - height z) • O (tangent z + Real.sqrt (1 - ‖tangent z‖ ^ 2) • b cn)
private abbrev positiveCollar (r : ℝ) : Set E :=
  Metric.ball (0 : E) (r / 4) ∩ {z | 0 < height z}
private abbrev Lap (u : E → ℝ) (x : E) := ∑ i : Fin 4, diff (diff u i) i x
private abbrev Grad (p : ℝ) (u : E → ℝ) := ∑ i : Fin 4, N p (diff u i)
private abbrev Hess (p : ℝ) (u : E → ℝ) :=
  ∑ i : Fin 4, ∑ j : Fin 4, N p (diff (diff u i) j)
private abbrev patchN (p : ℝ) (S : Set E) (f : E → ℝ) :=
  (eLpNorm f (ENNReal.ofReal p) ((volume : Measure E).restrict S)).toReal

private theorem interior_radius {δ : ℝ} (hδ : 0 < δ) (centers : Finset E)
    (hcenters : ∀ y ∈ centers, Metric.ball y δ ⊆ ball) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧
      (⋃ y ∈ centers, Metric.ball y (δ / 4)) ⊆ Metric.ball (0 : E) R := by
  let K := ⋃ y ∈ centers, Metric.closedBall y (δ / 4)
  have hc : IsCompact K := centers.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have hKB : K ⊆ ball := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨y, hy⟩
    rcases mem_iUnion.mp hy with ⟨hyc, hx'⟩
    exact hcenters y hyc (Metric.closedBall_subset_ball (by linarith : δ / 4 < δ) hx')
  have hIn : (⋃ y ∈ centers, Metric.ball y (δ / 4)) ⊆ K := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨y, hy⟩
    rcases mem_iUnion.mp hy with ⟨hyc, hx'⟩
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hyc, Metric.ball_subset_closedBall hx'⟩⟩
  by_cases hn : K.Nonempty
  · obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn hn continuous_norm.continuousOn
    let R := (‖x‖ + 1) / 2
    have hx1 : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hKB hx
    have h₁ : R < 1 := by dsimp only [R]; linarith
    refine ⟨R, by dsimp only [R]; positivity, h₁, ?_⟩
    intro y hy
    change dist y 0 < R
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hm (hIn hy)) (by dsimp only [R]; linarith)
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    intro y hy
    exact (hn ⟨y, hIn hy⟩).elim

private theorem size_finset (p : ℝ) (hp : 1 ≤ ENNReal.ofReal p) {I : Type*}
    (s : Finset I) (f : I → E → ℝ) (hf : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal p) volB) :
    N p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N p (f i) := by
  unfold N
  rw [← ENNReal.toReal_sum (fun i hi => (hf i hi).eLpNorm_ne_top)]
  apply (ENNReal.toReal_le_toReal (memLp_finsetSum' _ hf).eLpNorm_ne_top
    (ENNReal.sum_ne_top.2 (fun i hi => (hf i hi).eLpNorm_ne_top))).2
  exact eLpNorm_sum_le hp

private theorem indicator_norm (p : ℝ) {A : Set E} (hA : MeasurableSet A) (hAB : A ⊆ ball)
    {f : E → ℝ} (hf : MemLp f (ENNReal.ofReal p) volB) :
    N p (A.indicator (fun x => ‖f x‖)) = patchN p A f := by
  have hν : (volume : Measure E).restrict A ≤ volB := Measure.restrict_mono hAB le_rfl
  change (eLpNorm (A.indicator (fun x => ‖f x‖)) (ENNReal.ofReal p) volB).toReal =
    (eLpNorm f (ENNReal.ofReal p) ((volume : Measure E).restrict A)).toReal
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hA, Measure.restrict_restrict hA,
    inter_eq_left.mpr hAB, eLpNorm_norm _ (hf.mono_measure hν).aestronglyMeasurable]

private theorem cover_norm (p : ℝ) (hp : 1 ≤ ENNReal.ofReal p) {I : Type*} (s : Finset I)
    {Q : Set E} (hQ : MeasurableSet Q) (hQB : Q ⊆ ball) {O : I → Set E}
    (hOM : ∀ i ∈ s, MeasurableSet (O i)) (hOB : ∀ i ∈ s, O i ⊆ ball)
    (hCov : ball ⊆ Q ∪ ⋃ i ∈ s, O i)
    {f : E → ℝ} (hf : MemLp f (ENNReal.ofReal p) volB) :
    N p f ≤ patchN p Q f + ∑ i ∈ s, patchN p (O i) f := by
  let a := Q.indicator (fun x => ‖f x‖)
  let q (i : I) := (O i).indicator (fun x => ‖f x‖)
  let Qsum : E → ℝ := ∑ i ∈ s, q i
  have hA : MemLp a (ENNReal.ofReal p) volB := hf.norm.indicator hQ
  have hq (i : I) (hi : i ∈ s) : MemLp (q i) (ENNReal.ofReal p) volB :=
    hf.norm.indicator (hOM i hi)
  have hqSum : MemLp Qsum (ENNReal.ofReal p) volB := memLp_finsetSum' _ hq
  have hQsum (x : E) : 0 ≤ Qsum x := by
    change 0 ≤ (∑ i ∈ s, q i) x
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => norm_nonneg _) _
  have hDom : ∀ᵐ x ∂volB, ‖f x‖ ≤ (a + Qsum) x := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    change ‖f x‖ ≤ a x + Qsum x
    rcases hCov hx with h | h
    · have he : a x = ‖f x‖ := indicator_of_mem h _
      rw [he]
      exact le_add_of_nonneg_right (hQsum x)
    · rcases mem_iUnion.mp h with ⟨i, hi⟩
      rcases mem_iUnion.mp hi with ⟨his, hix⟩
      have hle : ‖f x‖ ≤ Qsum x := by
        change ‖f x‖ ≤ (∑ j ∈ s, q j) x
        rw [Finset.sum_apply, ← show q i x = ‖f x‖ from indicator_of_mem hix _]
        exact Finset.single_le_sum (fun j _ => indicator_nonneg (fun _ _ => norm_nonneg _) _) his
      exact hle.trans (le_add_of_nonneg_left (indicator_nonneg (fun _ _ => norm_nonneg _) _))
  calc
    _ ≤ N p (a + Qsum) := size_mono p hf (hA.add hqSum) hDom
    _ ≤ N p a + N p Qsum := size_add p hp hA hqSum
    _ ≤ N p a + ∑ i ∈ s, N p (q i) := add_le_add le_rfl (size_finset p hp s q hq)
    _ = _ := congrArg₂ (· + ·) (indicator_norm p hQ hQB hf)
      (Finset.sum_congr rfl fun i hi => indicator_norm p (hOM i hi) (hOB i hi) hf)

private theorem glue_hessian {p : ℝ} (hp : 1 ≤ ENNReal.ofReal p) {I : Type*} (s : Finset I)
    {Q : Set E} (hQ : MeasurableSet Q) (hQB : Q ⊆ ball) {O : I → Set E}
    (hOM : ∀ i ∈ s, MeasurableSet (O i)) (hOB : ∀ i ∈ s, O i ⊆ ball)
    (hCov : ball ⊆ Q ∪ ⋃ i ∈ s, O i) {u : E → ℝ}
    (hMem : ∀ i j : Fin 4, MemLp (diff (diff u i) j) (ENNReal.ofReal p) volB)
    {a rhs : ℝ} {c : I → ℝ}
    (hI : (∑ i : Fin 4, ∑ j : Fin 4, patchN p Q (diff (diff u i) j)) ≤ a * rhs)
    (hB : ∀ k ∈ s, (∑ i : Fin 4, ∑ j : Fin 4, patchN p (O k) (diff (diff u i) j)) ≤ c k * rhs) :
    Hess p u ≤ (a + ∑ k ∈ s, c k) * rhs := by
  let f (k : I) (i j : Fin 4) := patchN p (O k) (diff (diff u i) j)
  have hSwap :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k ∈ s, f k i j) =
        ∑ k ∈ s, ∑ i : Fin 4, ∑ j : Fin 4, f k i j := by
    calc
      _ = ∑ i : Fin 4, ∑ k ∈ s, ∑ j : Fin 4, f k i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  calc
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4,
        (patchN p Q (diff (diff u i) j) + ∑ k ∈ s, f k i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        cover_norm p hp s hQ hQB hOM hOB hCov (hMem i j)
    _ = (∑ i : Fin 4, ∑ j : Fin 4, patchN p Q (diff (diff u i) j)) +
        ∑ k ∈ s, ∑ i : Fin 4, ∑ j : Fin 4, f k i j := by
      simp only [Finset.sum_add_distrib, hSwap]
    _ ≤ a * rhs + ∑ k ∈ s, c k * rhs := add_le_add hI (Finset.sum_le_sum hB)
    _ = _ := by rw [add_mul, Finset.sum_mul]

private theorem lap_mem {u : E → ℝ} {p : ℝ}
    (hH : ∀ i j : Fin 4, MemLp (diff (diff u i) j) (ENNReal.ofReal p) volB) :
    MemLp (Lap u) (ENNReal.ofReal p) volB :=
  memLp_finsetSum _ fun i _ => hH i i

theorem the_same_original_homogeneous_neumann_value_satisfies_the_global_W2p_bound :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let B := Metric.ball (0 : E4) 1;
  let C := Metric.closedBall (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, d (d u i) i x;
  let sph := ↥(Metric.sphere (0 : E4) 1);
  ∀ p : ℝ, 2 < p →
    let ep := ENNReal.ofReal p;
    let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
    let N₂ := fun f : E4 → ℝ => (eLpNorm f 2 μ).toReal;
    let grad := fun u => ∑ i : Fin 4, N (d u i);
    let hess := fun u => ∑ i : Fin 4, ∑ j : Fin 4, N (d (d u i) j);
    ∃ A > (0 : ℝ), ∀ u : E4 → ℝ, ContDiffOn ℝ ∞ u C →
      (∀ θ : sph, fderivWithin ℝ u C (θ : E4) (θ : E4) = 0) →
      MemLp u ep μ ∧ (∀ i : Fin 4, MemLp (d u i) ep μ) ∧
      (∀ i j : Fin 4, MemLp (d (d u i) j) ep μ) ∧
      MemLp (lap u) ep μ ∧ MemLp u 2 μ ∧
      N u + grad u + hess u ≤ A * (N (lap u) + N₂ u) := by
  dsimp only
  intro p hp
  classical
  have hPhysical :=
    OriginalNeumannPhysicalCollarHasItsActualLocalHessianLpEstimate.same_original_neumann_value_has_its_lp_hessian_on_the_actual_normal_collar
  dsimp only at hPhysical
  obtain ⟨r, hr, hrU, hCollars⟩ := hPhysical p hp
  have hCoverParent :=
    OriginalUnitBallHasAFiniteInteriorAndNormalCollarCover.the_original_ball_is_covered_by_the_actual_quarter_radius_collars_and_interior_balls
      r hr hrU
  obtain ⟨δ, rotations, centers, hδ, _, hCenters, _, hCover⟩ := hCoverParent
  obtain ⟨R, hR, hR₁, hCentered⟩ := interior_radius hδ centers hCenters
  let Ω (O : Iso) : Set E := collarMap O '' positiveCollar r
  have hΩOpen (O : Iso) : IsOpen (Ω O) := (hCollars O).1
  have hΩIn (O : Iso) : Ω O ⊆ ball := (hCollars O).2.1
  have hExist (O : Iso) := (hCollars O).2.2
  choose c hc hC using hExist
  have hIn :=
    OriginalBallInteriorHasItsActualLocalHessianLpEstimate.same_original_neumann_value_has_its_lp_hessian_on_each_true_interior_ball
      p R hp hR hR₁
  obtain ⟨_, a, _, _, ha, hInterior⟩ := hIn
  have hCover' : ball ⊆ Metric.ball (0 : E) R ∪ ⋃ O ∈ rotations, Ω O := by
    intro x hx
    have hx' : x ∈ (⋃ O ∈ rotations, Ω O) ∪ (⋃ y ∈ centers, Metric.ball y (δ / 4)) :=
      hCover ▸ hx
    rcases hx' with h | h
    · exact Or.inr h
    · exact Or.inl (hCentered h)
  let D := a + ∑ O ∈ rotations, c O
  have hD : 0 < D := add_pos_of_pos_of_nonneg ha (Finset.sum_nonneg fun O _ => (hc O).le)
  let e₁ : ℝ := 1 / (2 * D)
  have he₁ : 0 < e₁ := by dsimp only [e₁]; positivity
  have hHalf₁ : D * e₁ = 1 / 2 := by dsimp only [e₁]; field_simp [hD.ne']
  obtain ⟨K, hK, hInterp⟩ :=
    OriginalClosedBallHasItsActualLpFirstJetInterpolation.same_original_closed_ball_smooth_jets_have_the_lp_interpolation_bound
      p hp e₁ he₁
  let C₀ := (1 + K) + (1 + e₁) * (2 * D * (1 + K))
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  let e₂ : ℝ := 1 / (2 * C₀)
  have he₂ : 0 < e₂ := by dsimp only [e₂]; positivity
  have hHalf₂ : C₀ * e₂ = 1 / 2 := by dsimp only [e₂]; field_simp [hC₀.ne']
  obtain ⟨M, hM, hLower⟩ := lower_order hp e₂ he₂
  let A := 2 * C₀ * (1 + M)
  refine ⟨A, by dsimp only [A]; positivity, ?_⟩
  intro u hu huN
  have hu₂ : ContDiffOn ℝ 2 u closed := hu.of_le (by simp)
  obtain ⟨hMu, hMg, hMh, hG⟩ := hInterp u hu₂
  have hMp : MemLp (Lap u) (ENNReal.ofReal p) volB := lap_mem hMh
  have hM₂ : MemLp u 2 volB := memLp_on_closed u hu.continuousOn 2
  have hp₁ : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p from by linarith))
  let L := N p (Lap u)
  let X := N p u
  let G := Grad p u
  let H := Hess p u
  let Y := N 2 u
  have hI : (∑ i : Fin 4, ∑ j : Fin 4, patchN p (Metric.ball (0 : E) R)
      (diff (diff u i) j)) ≤ a * (L + X + G) := (hInterior u hu).2.2.2.2.2
  have hCol (O : Iso) (_ : O ∈ rotations) :
      (∑ i : Fin 4, ∑ j : Fin 4, patchN p (Ω O) (diff (diff u i) j)) ≤ c O * (L + X + G) :=
    (hC O u hu₂ huN).2
  have hH : H ≤ D * (L + X + G) := glue_hessian hp₁ rotations Metric.isOpen_ball.measurableSet
    (Metric.ball_subset_ball hR₁.le) (fun O _ => (hΩOpen O).measurableSet)
    (fun O _ => hΩIn O) hCover' hMh hI hCol
  have hG' : G ≤ e₁ * H + K * X := hG
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  have hY : 0 ≤ Y := ENNReal.toReal_nonneg
  have hH₀ : 0 ≤ H := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hAbsorb₁ : H ≤ (2 * D * (1 + K)) * (L + X) := by
    have h1 : H ≤ D * (L + X + (e₁ * H + K * X)) :=
      hH.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hG') hD.le)
    have hSplit : D * (L + X + (e₁ * H + K * X)) =
        D * (L + (1 + K) * X) + (1 / 2) * H := by
      calc
        _ = D * (L + (1 + K) * X) + (D * e₁) * H := by ring
        _ = _ := by rw [hHalf₁]
    rw [hSplit] at h1
    have hb : H ≤ (2 * D) * (L + (1 + K) * X) := by linarith
    refine hb.trans ?_
    rw [mul_assoc (2 * D) (1 + K) (L + X)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [mul_nonneg hK.le hL]
  have hAll : X + G + H ≤ C₀ * (L + X) := by
    have hStep : X + G + H ≤ (1 + K) * X + (1 + e₁) * H := by
      nlinarith only [hG']
    refine hStep.trans ?_
    have hLX : X ≤ L + X := le_add_of_nonneg_left hL
    have hS := add_le_add (mul_le_mul_of_nonneg_left hLX
      (by positivity : 0 ≤ 1 + K)) (mul_le_mul_of_nonneg_left hAbsorb₁ (by positivity : 0 ≤ 1 + e₁))
    refine hS.trans_eq ?_
    dsimp only [C₀]
    ring
  have hX' : X ≤ e₂ * G + M * Y := hLower u hu₂
  have hAbsorb₂ : X + G + H ≤ (2 * C₀) * (L + M * Y) := by
    have h1 : X + G + H ≤ C₀ * (L + (e₂ * G + M * Y)) :=
      hAll.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hX') hC₀.le)
    have hh : C₀ * (L + (e₂ * G + M * Y)) = C₀ * (L + M * Y) + (1 / 2) * G := by
      calc
        _ = C₀ * (L + M * Y) + (C₀ * e₂) * G := by ring
        _ = _ := by rw [hHalf₂]
    rw [hh] at h1
    linarith
  have hEnd : X + G + H ≤ A * (L + Y) := by
    refine hAbsorb₂.trans ?_
    change (2 * C₀) * (L + M * Y) ≤ ((2 * C₀) * (1 + M)) * (L + Y)
    rw [mul_assoc (2 * C₀) (1 + M)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [mul_nonneg hM.le hL, hY]
  refine ⟨hMu, hMg, hMh, hMp, hM₂, ?_⟩
  change X + G + H ≤ A * (L + (eLpNorm u (2 : ℝ≥0∞) volB).toReal)
  have hTwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hYeq : Y = (eLpNorm u (2 : ℝ≥0∞) volB).toReal := by
    change (eLpNorm u (ENNReal.ofReal (2 : ℝ)) volB).toReal = _
    rw [hTwo]
  rw [← hYeq]
  exact hEnd

run_cmd recordBoundary "SAME_UNIT_BALL_GLOBAL_W2P_AND_L2_REMAINDER"

end KnotHolonomy.ProofExecution20261113.OriginalHomogeneousNeumannHasItsActualGlobalW2pEstimate
