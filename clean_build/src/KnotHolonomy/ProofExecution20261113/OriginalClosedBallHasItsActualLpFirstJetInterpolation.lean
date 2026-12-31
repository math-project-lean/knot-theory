import KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationAndHessianUseTheSameAffineScale
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakJetsHaveTheirActualInteriorDilations

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedBallHasItsActualLpFirstJetInterpolation

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1033:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b473e5fa2b48_B1033_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false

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
    (hc : ‖c‖ ≤ 1/2) (hx : x ∈ ball) (hs : s ∈ timeSet) : ray h c x s ∈ ball := by
  have hcB : c ∈ ball := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  rw [ray_affine]
  apply (convex_ball (0 : E) 1) hcB hx (mul_nonneg hs.1 hh.le)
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

run_cmd recordBoundary "ACTUAL_CLOSED_BALL_JETS_AND_INWARD_RAYS_DECL_DONE"

private abbrev averageRay (h : ℝ) (c : E) (f : E → ℝ) (x : E) : ℝ :=
  ∫ s, |closed.indicator f (ray h c x s)| ∂timeVol

private theorem ray_taylor_bound (u : E → ℝ) (hu : ContDiffOn ℝ 2 u closed)
    (h : ℝ) (c x : E) (hh : 0 < h) (hhalf : h ≤ 1/2)
    (hc : ‖c‖ ≤ 1/2) (hx : x ∈ ball) :
    |u (ray h c x 1) - u x - fderivWithin ℝ u closed x (h • (c-x))| ≤
      (4*h^2) * ∑ i : Fin 4, ∑ j : Fin 4, averageRay h c (diff (diff u i) j) x := by
  let v : E := h • (c-x)
  let P := ray h c x
  let f := fun s => u (P s)
  let f₁ := fun s => ∑ i : Fin 4, v i * diff u i (P s)
  let f₂ := fun s => ∑ i : Fin 4, ∑ j : Fin 4, (v i*v j) * diff (diff u i) j (P s)
  have hPB (s : ℝ) (hs : s ∈ timeSet) : P s ∈ ball := ray_mem_ball h c x s hh hhalf hc hx hs
  have hPC : MapsTo P timeSet closed := fun s hs => Metric.ball_subset_closedBall (hPB s hs)
  have hP : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
  have hN (s : ℝ) (hs : s ∈ timeSet) : closed ∈ 𝓝 (P s) := by
    have hB : ball ∈ 𝓝 (P s) := Metric.isOpen_ball.mem_nhds (hPB s hs)
    exact Filter.mem_of_superset hB Metric.ball_subset_closedBall
  have hD₁ (s : ℝ) (hs : s ∈ timeSet) : HasDerivAt f (f₁ s) s := by
    have hAt := (hu (P s) (hPC hs)).contDiffAt (hN s hs)
    exact along_ray_deriv u h c x s (hAt.differentiableAt (by norm_num)) (hPB s hs)
  have hD₂ (s : ℝ) (hs : s ∈ timeSet) : HasDerivAt f₁ (f₂ s) s := by
    have h (i : Fin 4) : HasDerivAt (fun t => v i * diff u i (P t))
        (∑ j : Fin 4, (v i*v j) * diff (diff u i) j (P s)) s := by
      have ht := ((first_on_closed u hu i) (P s) (hPC hs)).contDiffAt (hN s hs)
      have hd := (along_ray_deriv (diff u i) _ c x s (ht.differentiableAt (by norm_num))
        (hPB s hs)).const_mul (v i)
      simpa only [Finset.mul_sum,mul_assoc,v] using hd
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  have hF₂ : ContinuousOn f₂ timeSet := by
    refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ fun j _ => ?_)
    exact continuousOn_const.mul ((second_on_closed u hu i j).comp hP.continuousOn hPC)
  let rem := fun s : ℝ => (1-s)*f₂ s
  have hRem : ContinuousOn rem timeSet := (continuousOn_const.sub continuousOn_id).mul hF₂
  have hG (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => (1-t)*f₁ t+f t) (rem s) s := by
    have hs' : s ∈ timeSet := by simpa only [uIcc_of_le zero_le_one] using hs
    have hd := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul (hD₂ s hs')).add (hD₁ s hs')
    have hfun : (fun t => (1-t)*f₁ t+f t) = (((fun _ : ℝ => 1) - id) * f₁ + f) := rfl
    rw [hfun]
    convert hd using 1
    simp only [rem,Pi.sub_apply,id_eq]
    ring
  have hInt : IntervalIntegrable rem volume 0 1 :=
    (show ContinuousOn rem (uIcc (0 : ℝ) 1) from by simpa only [uIcc_of_le zero_le_one] using hRem).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hInt
  rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc] at hFTC
  have hStart : f₁ 0 = fderivWithin ℝ u closed x v := by
    have hp0 : P 0 = x := by simp [P,ray]
    change (∑ i : Fin 4, v i * diff u i (P 0)) = _
    rw [hp0]
    conv_rhs => rw [← physical_basis_sum v]
    simp only [map_sum,map_smul,smul_eq_mul,diff]
  have hEq : u (ray h c x 1) - u x - fderivWithin ℝ u closed x v = ∫ s, rem s ∂timeVol := by
    rw [hFTC]
    simp only [sub_self,zero_mul,zero_add,sub_zero,one_mul,hStart]
    have h0 : f 0 = u x := by simp [f,P,ray]
    rw [h0]
    ring
  have hVBound (i : Fin 4) : |v i| ≤ 2*h := by
    have hB : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hW : ‖c-x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    calc
      |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le v i)
      _ = h * ‖c-x‖ := by simp [v, norm_smul,Real.norm_of_nonneg hh.le]
      _ ≤ 2*h := by nlinarith [mul_le_mul_of_nonneg_left hW hh.le]
  let A (i j : Fin 4) := fun s => |diff (diff u i) j (P s)|
  have hA (i j : Fin 4) : ContinuousOn (A i j) timeSet :=
    ((second_on_closed u hu i j).comp hP.continuousOn hPC).abs
  have hIA (i j : Fin 4) : Integrable (A i j) timeVol := (hA i j).integrableOn_compact isCompact_Icc
  have hPoint (s : ℝ) (hs : s ∈ timeSet) : |rem s| ≤ 4*h^2 * ∑ i : Fin 4, ∑ j : Fin 4, A i j s := by
    have hz : 0 ≤ 1-s := sub_nonneg.mpr hs.2
    have hle : 1-s ≤ 1 := by linarith [hs.1]
    change |(1-s)*f₂ s| ≤ _
    rw [abs_mul,abs_of_nonneg hz]
    apply (mul_le_of_le_one_left (abs_nonneg _) hle).trans
    change |∑ i : Fin 4, ∑ j : Fin 4, (v i*v j)*diff (diff u i) j (P s)| ≤ _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hv := mul_le_mul (hVBound i) (hVBound j) (abs_nonneg _) (by positivity : 0 ≤ 2*h)
    nlinarith
  have hI : Integrable (fun s => 4*h^2 * ∑ i : Fin 4, ∑ j : Fin 4, A i j s) timeVol :=
    (continuousOn_const.mul (continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ fun j _ => hA i j))).integrableOn_compact isCompact_Icc
  have hAbsI : Integrable (fun s => |rem s|) timeVol := hRem.abs.integrableOn_compact isCompact_Icc
  have hIAverage (i j : Fin 4) : (∫ s, A i j s ∂timeVol) = averageRay h c (diff (diff u i) j) x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change |diff (diff u i) j (P s)| = |closed.indicator (diff (diff u i) j) (P s)|
    rw [Set.indicator_of_mem (hPC hs)]
  rw [hEq]
  calc
    _ ≤ ∫ s, |rem s| ∂timeVol := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := timeVol) rem)
    _ ≤ ∫ s, 4*h^2 * ∑ i : Fin 4, ∑ j : Fin 4, A i j s ∂timeVol :=
      integral_mono_ae hAbsI hI ((ae_restrict_mem measurableSet_Icc).mono hPoint)
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum]
      · congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum]
        · exact Finset.sum_congr rfl (fun j _ => hIAverage i j)
        · exact fun j _ => hIA i j
      · intro i _
        exact (continuousOn_finsetSum _ fun j _ => hA i j).integrableOn_compact isCompact_Icc

run_cmd recordBoundary "SAME_WITHIN_JETS_TAYLOR_REMAINDER_DECL_DONE"

private theorem norm_power_integral (p : ℝ) (hp : 0 < p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volB) :
    N p f ^ p = ∫ x, |f x| ^ p ∂volB := by
  have hI : 0 ≤ ∫ x, |f x| ^ p ∂volB := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  unfold N
  rw [hf.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), ← Real.rpow_mul hI, inv_mul_cancel₀ hp.ne', Real.rpow_one]

private theorem inward_affine_moment (p : ℝ) (hp : 0 < p) (f : E → ℝ)
    (hf : Measurable f) (M : ℝ) (hfM : ∀ x, |f x| ≤ M)
    (h : ℝ) (c : E) (s : ℝ) (hh : 0 < h) (hhalf : h ≤ 1/2)
    (hc : ‖c‖ ≤ 1/2) (hs : s ∈ timeSet) :
    (∫ x, |f (ray h c x s)| ^ p ∂volB) ≤ 16 * (∫ x, |f x| ^ p ∂volB) := by
  let r := 1-s*h
  let y := (s*h) • c
  let ψ := fun x : E => y + r • x
  let F := fun x : E => |f x| ^ p
  let := finite_ball_measure
  have hr : 0 < r := (by norm_num : (0:ℝ) < 1/2).trans_le (ray_scale h s hh hhalf hs)
  obtain ⟨_,_,_,_,_,hMap,_,_⟩ :=
    OriginalWeakAffineRescalingPreservesItsActualCurvatureMass.the_original_weak_derivatives_and_physical_energy_follow_the_same_rescaling
      (∅ : Set E) ∅ isCompact_empty isOpen_empty (Subset.refl _) 0
      (fun _ _ _ => 0) 0 (fun _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ => 0)
      (fun a => Fin.elim0 a) y r hr
  have hPush : Measure.map ψ volB = ENNReal.ofReal ((r^4)⁻¹) • (volume : Measure E).restrict (ψ '' ball) :=
    hMap ball Metric.isOpen_ball.measurableSet
  have hImage : ψ '' ball ⊆ ball := by
    rintro z ⟨x,hx,rfl⟩
    rw [show ψ x = ray h c x s from (ray_affine h c x s).symm]
    exact ray_mem_ball h c x s hh hhalf hc hx hs
  have hEmb : MeasurableEmbedding ψ := ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft y)).measurableEmbedding
  have hFM : Measurable F := (continuous_abs.measurable.comp hf).pow_const p
  have hInt : Integrable F volB := Integrable.of_bound hFM.aestronglyMeasurable (M^p)
    (Eventually.of_forall fun x => by
      change ‖|f x| ^ p‖ ≤ M^p
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hfM x) hp.le)
  have hFactor : (r^4)⁻¹ ≤ 16 := by
    have hpow : (1/2 : ℝ)^4 ≤ r^4 := pow_le_pow_left₀ (by norm_num) (ray_scale h s hh hhalf hs) 4
    have hInv := (inv_le_inv₀ (by positivity : 0 < r^4) (by norm_num : 0 < (1/2 : ℝ)^4)).2 hpow
    norm_num at hInv ⊢
    exact hInv
  have hNonneg (x : E) : 0 ≤ F x := Real.rpow_nonneg (abs_nonneg _) _
  calc
    _ = ∫ x, F x ∂Measure.map ψ volB := by
      simp only [ray_affine h c]
      exact (hEmb.integral_map F).symm
    _ = (r^4)⁻¹ * (∫ x, F x ∂((volume : Measure E).restrict (ψ '' ball))) := by
      rw [hPush,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]
    _ ≤ (r^4)⁻¹ * (∫ x, F x ∂volB) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact integral_mono_measure (Measure.restrict_mono hImage (le_refl _)) (Eventually.of_forall hNonneg) hInt
    _ ≤ _ := mul_le_mul_of_nonneg_right hFactor (integral_nonneg hNonneg)

private theorem power_factor (p : ℝ) (hp : 0 < p) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (h : a^p ≤ 16 * z^p) : a ≤ (16 : ℝ)^p⁻¹ * z := by
  apply (Real.rpow_le_rpow_iff ha (by positivity) hp).mp
  rw [Real.mul_rpow (by positivity : 0 ≤ (16 : ℝ)^p⁻¹) hz, ← Real.rpow_mul (by norm_num : 0 ≤ (16:ℝ)),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]
  exact h

private theorem endpoint_size (p : ℝ) (hp : 0 < p) (f : E → ℝ)
    (h : ℝ) (c : E) (hh : 0 < h) (hhalf : h ≤ 1/2) (hc : ‖c‖ ≤ 1/2)
    (hf : ContinuousOn f closed) :
    let F := fun x => |closed.indicator f (ray h c x 1)|
    MemLp F (ENNReal.ofReal p) volB ∧ N p F ≤ (16:ℝ)^p⁻¹ * N p f := by
  intro F
  let := finite_ball_measure
  obtain ⟨hm,M,_,hMbound⟩ := closed_extension f hf
  have hR : Continuous (fun x => ray h c x 1) := by
    unfold ray
    fun_prop
  have hmF : Measurable F := continuous_abs.measurable.comp (hm.comp hR.measurable)
  have hMF : MemLp F (ENNReal.ofReal p) volB :=
    MemLp.of_bound hmF.aestronglyMeasurable M (Eventually.of_forall fun x => by
      change ‖|closed.indicator f (ray h c x 1)|‖ ≤ M
      simpa only [Real.norm_eq_abs,abs_abs] using hMbound (ray h c x 1))
  have hMExt : MemLp (closed.indicator f) (ENNReal.ofReal p) volB :=
    MemLp.of_bound hm.aestronglyMeasurable M (Eventually.of_forall hMbound)
  have hmNorm : N p (closed.indicator f) = N p f := by
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact Set.indicator_of_mem (Metric.ball_subset_closedBall hx) _
  refine ⟨hMF, power_factor p hp ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_⟩
  rw [norm_power_integral p hp hMF, ← hmNorm, norm_power_integral p hp hMExt]
  simpa only [F,abs_abs] using inward_affine_moment p hp _ hm M hMbound h c 1 hh hhalf hc (by simp [timeSet])

run_cmd recordBoundary "LITERAL_HAAR_INWARD_AFFINE_MOMENT_AND_ENDPOINT_DECL_DONE"

set_option maxHeartbeats 1200000 in
set_option linter.unusedTactic false in
private theorem measurable_probability_average {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (p : ℝ) (hp : 1 ≤ p)
    (G : X → ℝ → ℝ) (hm : Measurable (Function.uncurry G))
    (M : ℝ) (h₀ : ∀ x s, 0 ≤ G x s) (hM : ∀ x s, G x s ≤ M) :
    let F := fun x => ∫ s, G x s ∂timeVol
    (∀ x, 0 ≤ F x) ∧ MemLp F (ENNReal.ofReal p) μ ∧
    Integrable (Function.uncurry fun x s => G x s ^ p) (μ.prod timeVol) ∧
    (∫ x, |F x| ^ p ∂μ) ≤ ∫ s, ∫ x, G x s ^ p ∂μ ∂timeVol := by
  intro F
  let := time_probability
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hC : Continuous (fun a : ℝ => a ^ p) :=
    continuous_id.rpow_const (fun _ => Or.inr hp0)
  have hPowBound (x : X) (s : ℝ) : ‖G x s ^ p‖ ≤ M^p := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h₀ x s) _)]
    exact Real.rpow_le_rpow (h₀ x s) (hM x s) hp0
  have hPow : Measurable (Function.uncurry fun x s => G x s ^ p) := hC.measurable.comp hm
  have hJoint : Integrable (Function.uncurry fun x s => G x s ^ p) (μ.prod timeVol) :=
    Integrable.of_bound hPow.aestronglyMeasurable (M^p)
      (Eventually.of_forall fun z => hPowBound z.1 z.2)
  run_tac liftM (recordBoundary "JOINT_REAL_POWER_INTEGRABLE")
  have hFM : StronglyMeasurable F := hm.stronglyMeasurable.integral_prod_right'
  have hF0 (x : X) : 0 ≤ F x := integral_nonneg (h₀ x)
  have hGM (x : X) : Measurable (G x) := by
    have hGraph : Measurable (fun s : ℝ => (x,s)) := measurable_const.prodMk measurable_id
    exact hm.comp hGraph
  have hGI (x : X) : Integrable (G x) timeVol :=
    Integrable.of_bound (hGM x).aestronglyMeasurable M
      (Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (h₀ x s)]; exact hM x s)
  run_tac liftM (recordBoundary "LITERAL_AVERAGE_AND_SLICES_MEASURABLE")
  have hFB (x : X) : F x ≤ M := by
    change (∫ s, G x s ∂timeVol) ≤ M
    have hi : Integrable (fun _ : ℝ => M) timeVol := integrable_const M
    have hh := integral_mono (hGI x) hi (hM x)
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using hh
  have hMF : MemLp F (ENNReal.ofReal p) μ := MemLp.of_bound hFM.aestronglyMeasurable M
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hF0 x)]; exact hFB x)
  have hFInt : Integrable (fun x => |F x| ^ p) μ := by
    have hMeas : Measurable (fun x => |F x| ^ p) :=
      hC.measurable.comp (continuous_abs.measurable.comp hFM.measurable)
    apply Integrable.of_bound hMeas.aestronglyMeasurable (M^p)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (hF0 x)]
    exact Real.rpow_le_rpow (hF0 x) (hFB x) hp0
  run_tac liftM (recordBoundary "LITERAL_AVERAGE_REAL_POWER_INTEGRABLE")
  have hJensen (x : X) : |F x| ^ p ≤ ∫ s, G x s ^ p ∂timeVol := by
    rw [abs_of_nonneg (hF0 x)]
    have hi : Integrable (fun s => G x s ^ p) timeVol :=
      Integrable.of_bound (hC.measurable.comp (hGM x)).aestronglyMeasurable (M^p)
        (Eventually.of_forall (hPowBound x))
    exact (convexOn_rpow hp).map_integral_le hC.continuousOn
      isClosed_Ici (Eventually.of_forall (h₀ x)) (hGI x) hi
  refine ⟨hF0,hMF,hJoint,?_⟩
  calc
    _ ≤ ∫ x, ∫ s, G x s ^ p ∂timeVol ∂μ := integral_mono hFInt hJoint.integral_prod_left hJensen
    _ = _ := integral_integral_swap hJoint

private theorem averaged_size (p : ℝ) (hp : 1 ≤ p) (f : E → ℝ)
    (h : ℝ) (c : E) (hh : 0 < h) (hhalf : h ≤ 1/2) (hc : ‖c‖ ≤ 1/2)
    (hf : ContinuousOn f closed) :
    let F := averageRay h c f
    (∀ x, 0 ≤ F x) ∧ MemLp F (ENNReal.ofReal p) volB ∧ N p F ≤ (16:ℝ)^p⁻¹ * N p f := by
  intro F
  let := finite_ball_measure
  let := time_probability
  let f₀ := closed.indicator f
  let G (x : E) (s : ℝ) := |f₀ (ray h c x s)|
  obtain ⟨hm,M,_,hMbound⟩ := closed_extension f hf
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hRay : Continuous (fun z : E × ℝ => ray h c z.1 z.2) := by
    have hd : Continuous (fun z : E × ℝ => c-z.1) := continuous_const.sub continuous_fst
    have hv : Continuous (fun z : E × ℝ => h • (c-z.1)) := hd.const_smul h
    exact continuous_fst.add (continuous_snd.smul hv)
  have hGM : Measurable (Function.uncurry G) := continuous_abs.measurable.comp (hm.comp hRay.measurable)
  obtain ⟨hF0,hMF,hJInt,hJF⟩ := measurable_probability_average volB p hp G hGM M
    (fun _ _ => abs_nonneg _) (fun x s => hMbound (ray h c x s))
  have hMExt : MemLp f₀ (ENNReal.ofReal p) volB :=
    MemLp.of_bound hm.aestronglyMeasurable M (Eventually.of_forall hMbound)
  have heNorm : N p f₀ = N p f := by
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact Set.indicator_of_mem (Metric.ball_subset_closedBall hx) _
  have hMoment : (∫ x, |F x| ^ p ∂volB) ≤ 16 * (∫ x, |f₀ x| ^ p ∂volB) := by
    calc
      _ ≤ ∫ s, ∫ x, G x s ^ p ∂volB ∂timeVol := hJF
      _ ≤ ∫ _s : ℝ, 16 * (∫ x, |f₀ x| ^ p ∂volB) ∂timeVol := by
        apply integral_mono_ae hJInt.integral_prod_right (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact inward_affine_moment p hp0 f₀ hm M hMbound h c s hh hhalf hc hs
      _ = _ := by simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  refine ⟨hF0,hMF,power_factor p hp0 ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_⟩
  rw [norm_power_integral p hp0 hMF, ← heNorm, norm_power_integral p hp0 hMExt]
  exact hMoment

run_cmd recordBoundary "FULL_FIXED_TIME_JENSEN_FUBINI_SIZE_DECL_DONE"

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

private abbrev halfBasis (i : Fin 4) : E := (1/2 : ℝ) • b i

private theorem half_basis_norm (i : Fin 4) : ‖halfBasis i‖ ≤ 1/2 := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num),physical_basis_norm,mul_one]

private theorem two_rays_pointwise (u : E → ℝ) (hu : ContDiffOn ℝ 2 u closed)
    (h : ℝ) (hh : 0 < h) (hhalf : h ≤ 1/2) (i : Fin 4) (x : E) (hx : x ∈ ball) :
    |h*diff u i x| ≤ |closed.indicator u (ray h (halfBasis i) x 1)| +
      |closed.indicator u (ray h (-halfBasis i) x 1)| +
        (4*h^2) * ((∑ j : Fin 4, ∑ k : Fin 4, averageRay h (halfBasis i) (diff (diff u j) k) x) +
          (∑ j : Fin 4, ∑ k : Fin 4, averageRay h (-halfBasis i) (diff (diff u j) k) x)) := by
  let c := halfBasis i
  let L := fderivWithin ℝ u closed x
  let fPlus := u (ray h c x 1)
  let fMinus := u (ray h (-c) x 1)
  let TPlus := fPlus - u x - L (h • (c-x))
  let TMinus := fMinus - u x - L (h • (-c-x))
  have hc : ‖c‖ ≤ 1/2 := half_basis_norm i
  have hnc : ‖-c‖ ≤ 1/2 := by simpa only [norm_neg] using hc
  have hSplit : c - -c = b i := by
    rw [sub_neg_eq_add,← two_smul ℝ c]
    change (2:ℝ) • ((1/2:ℝ) • b i) = _
    rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
  have hDir : L (h • (c-x)) - L (h • (-c-x)) = h * diff u i x := by
    rw [← map_sub, ← smul_sub, show c-x-(-c-x) = c - -c by abel, hSplit,map_smul]
    rfl
  have hEq : h * diff u i x = (fPlus-fMinus) - (TPlus-TMinus) := by
    dsimp only [TPlus,TMinus]
    linarith only [hDir]
  have h23 : ∀ k : E, ‖k‖ ≤ 1/2 → ray h k x 1 ∈ closed := fun k hk =>
    Metric.ball_subset_closedBall (ray_mem_ball h k x 1 hh hhalf hk hx (by simp [timeSet]))
  rw [Set.indicator_of_mem (h23 c hc),Set.indicator_of_mem (h23 (-c) hnc), hEq]
  have hTPlus := ray_taylor_bound u hu h c x hh hhalf hc hx
  have hTMinus := ray_taylor_bound u hu h (-c) x hh hhalf hnc hx
  have hAbsSub (a b : ℝ) : |a-b| ≤ |a|+|b| := by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le a 0 b
  change |(fPlus-fMinus) - (TPlus-TMinus)| ≤ _
  refine (hAbsSub _ _).trans (add_le_add (hAbsSub _ _) ((hAbsSub _ _).trans ?_))
  rw [mul_add]
  exact add_le_add hTPlus hTMinus

private theorem uniform_interpolation_step (p : ℝ) (hp : 2 < p) (h : ℝ) (hh : 0 < h) (hhalf : h ≤ 1/2)
    (u : E → ℝ) (hu : ContDiffOn ℝ 2 u closed) :
    let K := (16:ℝ)^p⁻¹
    (∑ i : Fin 4, N p (diff u i)) ≤
      (32*K*h) * (∑ i : Fin 4, ∑ j : Fin 4, N p (diff (diff u i) j)) + (32*K/h) * N p u := by
  intro K
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1
  let NH := ∑ i : Fin 4, ∑ j : Fin 4, N p (diff (diff u i) j)
  have hNH : 0 ≤ NH := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ENNReal.toReal_nonneg))
  have hK : 0 ≤ K := by unfold K; positivity
  have hNu : 0 ≤ N p u := ENNReal.toReal_nonneg
  let avgSum (c : E) : E → ℝ := ∑ j : Fin 4, ∑ k : Fin 4, averageRay h c (diff (diff u j) k)
  have hAvg (c : E) (hc : ‖c‖ ≤ 1/2) :
      MemLp (avgSum c) (ENNReal.ofReal p) volB ∧ N p (avgSum c) ≤ K*NH := by
    let F (j k : Fin 4) := averageRay h c (diff (diff u j) k)
    have hF (j k : Fin 4) := (averaged_size p hp1 (diff (diff u j) k) h c hh hhalf hc
      (second_on_closed u hu j k))
    have hInner (j : Fin 4) : MemLp (∑ k, F j k) (ENNReal.ofReal p) volB :=
      memLp_finsetSum' _ (fun k _ => (hF j k).2.1)
    refine ⟨memLp_finsetSum' _ (fun j _ => hInner j),?_⟩
    calc
      N p (avgSum c) ≤ ∑ j, N p (∑ k, F j k) := size_sum p hq _ hInner
      _ ≤ ∑ j, ∑ k, N p (F j k) := Finset.sum_le_sum fun j _ => size_sum p hq _ (fun k => (hF j k).2.1)
      _ ≤ ∑ j : Fin 4, ∑ k : Fin 4, K * N p (diff (diff u j) k) :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum fun k _ => (hF j k).2.2)
      _ = _ := by simp only [NH,Finset.mul_sum]
  have hSingle (i : Fin 4) : h * N p (diff u i) ≤ 2*K*N p u + 8*h^2*K*NH := by
    let c := halfBasis i
    have hc : ‖c‖ ≤ 1/2 := half_basis_norm i
    have hnc : ‖-c‖ ≤ 1/2 := by simpa only [norm_neg] using hc
    let fPlus := fun x => |closed.indicator u (ray h c x 1)|
    let fMinus := fun x => |closed.indicator u (ray h (-c) x 1)|
    have ⟨hmPlus,hPlus⟩ := endpoint_size p hp0 u h c hh hhalf hc hu.continuousOn
    have ⟨hmMinus,hMinus⟩ := endpoint_size p hp0 u h (-c) hh hhalf hnc hu.continuousOn
    have hmSum : MemLp (fPlus + fMinus) (ENNReal.ofReal p) volB := hmPlus.add hmMinus
    have hSum := size_add p hq hmPlus hmMinus
    obtain ⟨hgPlus,hqPlus⟩ := hAvg c hc
    obtain ⟨hgMinus,hqMinus⟩ := hAvg (-c) hnc
    let gr := avgSum c + avgSum (-c)
    let err := (4*h^2) • gr
    have hmg : MemLp gr (ENNReal.ofReal p) volB := hgPlus.add hgMinus
    have hmErr : MemLp err (ENNReal.ofReal p) volB := hmg.const_smul _
    have hmD := (memLp_on_closed (diff u i) (first_on_closed u hu i).continuousOn (ENNReal.ofReal p)).const_smul h
    have hPoint : ∀ᵐ x ∂volB, ‖(h • diff u i) x‖ ≤ ((fPlus+fMinus)+err) x := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      simpa only [Real.norm_eq_abs,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Finset.sum_apply,err,gr,avgSum,fPlus,fMinus]
        using two_rays_pointwise u hu h hh hhalf i x hx
    have hErr : N p err ≤ 8*h^2*K*NH := by
      rw [size_smul p _ (by positivity)]
      have hG := (size_add p hq hgPlus hgMinus).trans (add_le_add hqPlus hqMinus)
      have he := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 4*h^2)
      convert he using 1 <;> ring
    have hhI := (size_mono p hmD (hmSum.add hmErr) hPoint).trans (size_add p hq hmSum hmErr)
    rw [size_smul p h hh.le] at hhI
    have huI : N p (fPlus+fMinus) ≤ 2*K*N p u := hSum.trans ((add_le_add hPlus hMinus).trans_eq (by ring))
    exact hhI.trans (add_le_add huI hErr)
  have hS := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => hSingle i)
  rw [← Finset.mul_sum] at hS
  have hSum : h * (∑ i : Fin 4, N p (diff u i)) ≤ 8*K*N p u + 32*h^2*K*NH := by
    convert hS using 1
    simp
    ring
  apply le_of_mul_le_mul_left _ hh
  change h * (∑ i : Fin 4, N p (diff u i)) ≤ h * ((32*K*h)*NH+(32*K/h)*N p u)
  have h₁ : 8*K*N p u ≤ 32*K*N p u := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 32) hK) hNu
  calc
    _ ≤ _ := hSum
    _ ≤ 32*K*N p u + 32*h^2*K*NH := add_le_add h₁ (le_refl _)
    _ = _ := by field_simp; ring

run_cmd recordBoundary "TWO_RAYS_AND_ACTUAL_LP_INTERPOLATION_STEP_DECL_DONE"

theorem same_original_closed_ball_smooth_jets_have_the_lp_interpolation_bound :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let B := Metric.ball (0 : E4) 1;
  let C := Metric.closedBall (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  ∀ (p : ℝ), 2 < p →
    let ep := ENNReal.ofReal p;
    let N := fun u : E4 → ℝ => (eLpNorm u ep μ).toReal;
    ∀ ε > (0 : ℝ), ∃ Cε > (0 : ℝ), ∀ u : E4 → ℝ, ContDiffOn ℝ 2 u C →
      MemLp u ep μ ∧
      (∀ i : Fin 4, MemLp (d u i) ep μ) ∧
      (∀ i j : Fin 4, MemLp (d (d u i) j) ep μ) ∧
      (∑ i : Fin 4, N (d u i)) ≤
        ε * (∑ i : Fin 4, ∑ j : Fin 4, N (d (d u i) j)) + Cε * N u := by
  intro E4 b₀ B C μ d p hp ep size ε hε
  let K := (16:ℝ)^p⁻¹
  let A := 32*K
  have hA : 0 < A := by unfold A K; positivity
  let h := min (1/2 : ℝ) (ε/A)
  have hh : 0 < h := lt_min (by norm_num) (div_pos hε hA)
  have hhalf : h ≤ 1/2 := min_le_left _ _
  have hAbsorb : A*h ≤ ε := by
    have hp := (le_div_iff₀ hA).mp (min_le_right (1/2:ℝ) (ε/A))
    rwa [mul_comm] at hp
  refine ⟨A/h,div_pos hA hh,?_⟩
  intro u hu
  have hu₀ := memLp_on_closed u hu.continuousOn ep
  have hu₁ (i : Fin 4) := memLp_on_closed (diff u i) (first_on_closed u hu i).continuousOn ep
  have hu₂ (i j : Fin 4) := memLp_on_closed (diff (diff u i) j) (second_on_closed u hu i j) ep
  refine ⟨hu₀,hu₁,hu₂,?_⟩
  have hStep := uniform_interpolation_step p hp h hh hhalf u hu
  change (∑ i : Fin 4, N p (diff u i)) ≤ ε*(∑ i : Fin 4,∑ j : Fin 4, N p (diff (diff u i) j)) + (A/h)*N p u
  refine hStep.trans (add_le_add (mul_le_mul_of_nonneg_right hAbsorb ?_) (le_refl _))
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ENNReal.toReal_nonneg))

run_cmd recordBoundary "ORIGINAL_EXACT_WITHIN_FIRST_JET_INTERPOLATION_DECL_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalClosedBallHasItsActualLpFirstJetInterpolation
