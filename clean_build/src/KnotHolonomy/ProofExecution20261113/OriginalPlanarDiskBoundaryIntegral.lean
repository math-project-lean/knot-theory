import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set Filter MeasureTheory
open scoped Interval _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalPlanarDiskBoundaryIntegral

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B775:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "FIXED_MATHLIB_IMPORTS"

private theorem hasDerivAt_pair
    {f g : ℝ → ℝ} {x f' g' : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => (f t, g t)) (f',g') x :=
  HasFDerivAtFilter.prodMk hf hg

private theorem polar_radius_sq (s t : ℝ) :
    (s * Real.cos t)^2 + (s * Real.sin t)^2 = s^2 := by
  calc
    _ = s^2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]

private theorem polar_curl_value {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] G) (s a b : ℝ) (hUnit : a^2 + b^2 = 1) :
    D (a,b) (-s*b,s*a) - D (-s*b,s*a) (a,b) =
      s • (D (1,0) (0,1) - D (0,1) (1,0)) := by
  let e₁ : ℝ × ℝ := (1,0)
  let e₂ : ℝ × ℝ := (0,1)
  have coord (x y : ℝ) : (x,y) = x • e₁ + y • e₂ := by
    ext <;> simp [e₁, e₂]
  have expand (x y z w : ℝ) : D (x,y) (z,w) =
      (x*z) • D e₁ e₁ + (x*w) • D e₁ e₂ + (y*z) • D e₂ e₁ + (y*w) • D e₂ e₂ := by
    conv_lhs =>
      rw [coord x y, coord z w]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_add, smul_smul]
    rw [mul_comm z x, mul_comm z y, mul_comm w x, mul_comm w y]
    abel
  have hCoeff₁ : a*(s*a) - (-s*b)*b = s := by
    calc
      _ = s*(a^2+b^2) := by ring
      _ = s := by rw [hUnit, mul_one]
  have hCoeff₂ : b*(-s*b) - (s*a)*a = -s := by
    calc
      _ = -(s*(a^2+b^2)) := by ring
      _ = -s := by rw [hUnit, mul_one]
  rw [expand a b (-s*b) (s*a), expand (-s*b) (s*a) a b]
  calc
    _ = (a*(s*a) - (-s*b)*b) • D e₁ e₂ + (b*(-s*b) - (s*a)*a) • D e₂ e₁ := by
      rw [mul_comm a (-s*b), mul_comm b (s*a), sub_smul, sub_smul]
      abel
    _ = _ := by rw [hCoeff₁, hCoeff₂, neg_smul, ← sub_eq_add_neg, ← smul_sub]

private theorem integrate_polar_partials {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (R a b : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (B C : ℝ → ℝ → G)
    (Dr Dt : ℝ × ℝ → G)
    (hDr : ∀ s ∈ Icc (0 : ℝ) R, ∀ t ∈ Icc a b,
      HasDerivAt (fun r => B r t) (Dr (s,t)) s)
    (hDt : ∀ s ∈ Icc (0 : ℝ) R, ∀ t ∈ Icc a b, HasDerivAt (C s) (Dt (s,t)) t)
    (hcDr : ContinuousOn Dr (Icc (0 : ℝ) R ×ˢ Icc a b))
    (hcDt : ContinuousOn Dt (Icc (0 : ℝ) R ×ˢ Icc a b))
    (hCenter : ∀ t, B 0 t = 0) (hSeam : ∀ s, C s b = C s a) :
    (∫ z in Icc (0 : ℝ) R ×ˢ Icc a b, Dr z - Dt z) = ∫ t in a..b, B R t := by
  let μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) R)
  let ν := (volume : Measure ℝ).restrict (Icc a b)
  have hProd : μ.prod ν = (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) R ×ˢ Icc a b) :=
    Measure.prod_restrict _ _
  have hiDr : Integrable Dr (μ.prod ν) := by
    rw [hProd]
    exact hcDr.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hiDt : Integrable Dt (μ.prod ν) := by
    rw [hProd]
    exact hcDt.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hIntDr (t : ℝ) (ht : t ∈ Icc a b) : (∫ s in Icc (0 : ℝ) R, Dr (s,t)) = B R t := by
    have hc : ContinuousOn (fun s : ℝ => Dr (s,t)) (Icc (0 : ℝ) R) :=
      hcDr.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, ht⟩)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hDr s (by rwa [uIcc_of_le hR] at hs) t ht) (hc.intervalIntegrable_of_Icc hR)]
    rw [hCenter, sub_zero]
  have hIntDt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) R) : (∫ t in Icc a b, Dt (s,t)) = 0 := by
    have hc : ContinuousOn (fun t : ℝ => Dt (s,t)) (Icc a b) :=
      hcDt.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hs, ht⟩)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hDt s hs t (by rwa [uIcc_of_le hab] at ht)) (hc.intervalIntegrable_of_Icc hab)]
    rw [hSeam, sub_self]
  rw [← hProd, integral_sub hiDr hiDt, integral_prod_symm _ hiDr, integral_prod _ hiDt]
  change (∫ t in Icc a b, ∫ s in Icc (0 : ℝ) R, Dr (s,t)) -
    (∫ s in Icc (0 : ℝ) R, ∫ t in Icc a b, Dt (s,t)) = _
  rw [setIntegral_congr_fun measurableSet_Icc hIntDr,
    setIntegral_congr_fun measurableSet_Icc hIntDt, integral_zero, sub_zero,
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

set_option linter.unusedTactic false in
set_option maxHeartbeats 1200000 in
theorem original_planar_disk_curl_is_its_positive_boundary_integral :
∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
  let Point := ℝ × ℝ;
  ∀ (R : ℝ), 0 < R →
  let disk := {z : Point | z.1^2 + z.2^2 ≤ R^2};
  ∀ (O : Set Point) (A : Point → Point →L[ℝ] G),
    IsOpen O → disk ⊆ O →
    (∀ z ∈ O, DifferentiableAt ℝ A z) →
    ContinuousOn (fderiv ℝ A) O →
  let polar := fun (s t : ℝ) => (s * Real.cos t, s * Real.sin t);
  let ds := fun (t : ℝ) => (Real.cos t, Real.sin t);
  let dt := fun (s t : ℝ) => (-s * Real.sin t, s * Real.cos t);
  let B := fun (s t : ℝ) => A (polar s t) (dt s t);
  let C := fun (s t : ℝ) => A (polar s t) (ds t);
  let curl := fun z : Point =>
    fderiv ℝ A z (1,0) (0,1) - fderiv ℝ A z (0,1) (1,0);
  IntegrableOn curl disk (volume : Measure Point) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) R, ∀ t : ℝ,
    deriv (fun r => B r t) s - deriv (fun φ => C s φ) t = s • curl (polar s t)) ∧
  (∫ z in disk, curl z ∂(volume : Measure Point)) =
    ∫ t in (-Real.pi)..Real.pi, B R t := by
  intro G _ _ _ Point R hR disk O A _hO hDiskO hA hACont polar ds dt B C curl
  have hDiskClosed : IsClosed disk :=
    isClosed_le (by change Continuous (fun z : ℝ × ℝ => z.1^2 + z.2^2); fun_prop) continuous_const
  have hDiskCompact : IsCompact disk := by
    have hSquare : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
    refine hSquare.of_isClosed_subset hDiskClosed ?_
    intro z hz
    change z.1^2 + z.2^2 ≤ R^2 at hz
    exact ⟨abs_le_of_sq_le_sq' (by linarith [sq_nonneg z.2]) hR.le,
      abs_le_of_sq_le_sq' (by linarith [sq_nonneg z.1]) hR.le⟩
  have hCurlContinuous : ContinuousOn curl O := by
    change ContinuousOn (fun z : Point =>
      fderiv ℝ A z (1,0) (0,1) - fderiv ℝ A z (0,1) (1,0)) O
    exact ((hACont.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((hACont.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hInt : IntegrableOn curl disk (volume : Measure Point) :=
    (hCurlContinuous.mono hDiskO).integrableOn_compact hDiskCompact
  have hPolarDisk (s : ℝ) (hs : s ∈ Icc (0 : ℝ) R) (t : ℝ) : polar s t ∈ disk := by
    change (s * Real.cos t)^2 + (s * Real.sin t)^2 ≤ R^2
    rw [polar_radius_sq]
    exact (sq_le_sq₀ hs.1 hR.le).2 hs.2
  have hRadial (s t : ℝ) : HasDerivAt (fun r => polar r t) (ds t) s := by
    simpa only [polar, ds, one_mul] using
      hasDerivAt_pair ((hasDerivAt_id' (x := s)).mul_const (Real.cos t))
        ((hasDerivAt_id' (x := s)).mul_const (Real.sin t))
  have hAngular (s t : ℝ) : HasDerivAt (polar s) (dt s t) t := by
    simpa only [polar, dt, mul_neg, neg_mul] using
      hasDerivAt_pair ((Real.hasDerivAt_cos t).const_mul s) ((Real.hasDerivAt_sin t).const_mul s)
  have hMixedR (s t : ℝ) : HasDerivAt (fun r => dt r t) (-Real.sin t, Real.cos t) s := by
    simpa only [dt, mul_neg, neg_mul, one_mul] using
      hasDerivAt_pair ((hasDerivAt_id' (x := s)).mul_const (-Real.sin t))
        ((hasDerivAt_id' (x := s)).mul_const (Real.cos t))
  have hMixedT (t : ℝ) : HasDerivAt ds (-Real.sin t, Real.cos t) t :=
    hasDerivAt_pair (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
  let Dr (z : Point) := fderiv ℝ A (polar z.1 z.2) (ds z.2) (dt z.1 z.2) +
    A (polar z.1 z.2) (-Real.sin z.2, Real.cos z.2)
  let Dt (z : Point) := fderiv ℝ A (polar z.1 z.2) (dt z.1 z.2) (ds z.2) +
    A (polar z.1 z.2) (-Real.sin z.2, Real.cos z.2)
  have hDr (s : ℝ) (hs : s ∈ Icc (0 : ℝ) R) (t : ℝ) :
      HasDerivAt (fun r => B r t) (Dr (s,t)) s :=
    ((hA _ (hDiskO (hPolarDisk s hs t))).hasFDerivAt.comp_hasDerivAt s (hRadial s t)).clm_apply
      (hMixedR s t)
  have hDt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) R) (t : ℝ) :
      HasDerivAt (C s) (Dt (s,t)) t :=
    ((hA _ (hDiskO (hPolarDisk s hs t))).hasFDerivAt.comp_hasDerivAt t (hAngular s t)).clm_apply
      (hMixedT t)
  have hPointwise (s t : ℝ) : Dr (s,t) - Dt (s,t) = s • curl (polar s t) := by
    calc
      _ = fderiv ℝ A (polar s t) (ds t) (dt s t) -
          fderiv ℝ A (polar s t) (dt s t) (ds t) := by
        dsimp only [Dr, Dt]
        abel
      _ = _ := polar_curl_value (fderiv ℝ A (polar s t)) s (Real.cos t) (Real.sin t)
        (Real.cos_sq_add_sin_sq t)
  refine ⟨hInt, ?_, ?_⟩
  · intro s hs t
    rw [(hDr s hs t).deriv, (hDt s hs t).deriv]
    exact hPointwise s t
  run_tac do liftM (recordBoundary "ACTUAL_POLAR_PARTIALS_AND_CURL")
  let rect := Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi
  let P : Point → G := fun z => z.1 • curl (polar z.1 z.2)
  let small := Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi
  have hSmall : polarCoord.target ∩ (polarCoord.symm ⁻¹' disk) = small := by
    ext z
    rcases z with ⟨s,t⟩
    constructor
    · rintro ⟨⟨hs,ht⟩, hd⟩
      change (s * Real.cos t)^2 + (s * Real.sin t)^2 ≤ R^2 at hd
      rw [polar_radius_sq] at hd
      exact ⟨⟨hs, (sq_le_sq₀ hs.le hR.le).1 hd⟩, ht⟩
    · rintro ⟨hs,ht⟩
      refine ⟨⟨hs.1, ht⟩, ?_⟩
      change (s * Real.cos t)^2 + (s * Real.sin t)^2 ≤ R^2
      rw [polar_radius_sq]
      exact (sq_le_sq₀ hs.1.le hR.le).2 hs.2
  have hIndicator : (fun z : Point => z.1 • disk.indicator curl (polarCoord.symm z)) =
      (polarCoord.symm ⁻¹' disk).indicator P := by
    funext z
    by_cases hz : polarCoord.symm z ∈ disk
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ polarCoord.symm ⁻¹' disk from hz)]
      rfl
    · rw [indicator_of_notMem hz,
        indicator_of_notMem (show z ∉ polarCoord.symm ⁻¹' disk from hz), smul_zero]
  have hIntegral : (∫ z in disk, curl z ∂(volume : Measure Point)) =
      ∫ z in rect, P z := by
    rw [← integral_indicator hDiskClosed.measurableSet,
      ← integral_comp_polarCoord_symm (disk.indicator curl), hIndicator,
      setIntegral_indicator (continuous_polarCoord_symm.measurable hDiskClosed.measurableSet),
      hSmall]
    exact setIntegral_congr_set (Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioo_ae_eq_Icc)
  run_tac do liftM (recordBoundary "DISK_INDICATOR_AND_POLAR_RECTANGLE")
  have hMap : MapsTo (fun z : Point => polar z.1 z.2) rect O :=
    fun z hz => hDiskO (hPolarDisk z.1 hz.1 z.2)
  have hPolarCont : Continuous (fun z : Point => polar z.1 z.2) := continuous_polarCoord_symm
  have hAContinuous : ContinuousOn A O := fun z hz => (hA z hz).continuousAt.continuousWithinAt
  have hPolarA : ContinuousOn (fun z : Point => A (polar z.1 z.2)) rect :=
    hAContinuous.comp hPolarCont.continuousOn hMap
  have hPolarDA : ContinuousOn (fun z : Point => fderiv ℝ A (polar z.1 z.2)) rect :=
    hACont.comp hPolarCont.continuousOn hMap
  have hcDs : Continuous (fun z : ℝ × ℝ => ds z.2) := by dsimp only [ds]; fun_prop
  have hcDt : Continuous (fun z : ℝ × ℝ => dt z.1 z.2) := by dsimp only [dt]; fun_prop
  have hcMixed : Continuous (fun z : ℝ × ℝ => (-Real.sin z.2, Real.cos z.2)) := by fun_prop
  have hcDr : ContinuousOn Dr rect :=
    ((hPolarDA.clm_apply hcDs.continuousOn).clm_apply hcDt.continuousOn).add
      (hPolarA.clm_apply hcMixed.continuousOn)
  have hcDt' : ContinuousOn Dt rect :=
    ((hPolarDA.clm_apply hcDt.continuousOn).clm_apply hcDs.continuousOn).add
      (hPolarA.clm_apply hcMixed.continuousOn)
  have hCenter (t : ℝ) : B 0 t = 0 := by
    have hZero : dt 0 t = (0 : Point) := by ext <;> simp [dt]
    change A (polar 0 t) (dt 0 t) = 0
    rw [hZero, map_zero]
  have hSeam (s : ℝ) : C s Real.pi = C s (-Real.pi) := by
    simp [C, polar, ds, Real.cos_neg, Real.sin_neg]
  calc
    (∫ z in disk, curl z ∂(volume : Measure Point)) = ∫ z in rect, P z := hIntegral
    _ = ∫ z in rect, Dr z - Dt z :=
      setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
        (fun z _ => (hPointwise z.1 z.2).symm)
    _ = ∫ t in (-Real.pi)..Real.pi, B R t :=
      integrate_polar_partials R (-Real.pi) Real.pi hR.le
        (by linarith [Real.pi_pos]) B C Dr Dt
        (fun s hs t _ => hDr s hs t) (fun s hs t _ => hDt s hs t)
        hcDr hcDt' hCenter hSeam

run_cmd recordBoundary "COMPACT_FUBINI_FTC_AND_POSITIVE_BOUNDARY"

end KnotHolonomy.ProofExecution20261113.OriginalPlanarDiskBoundaryIntegral
