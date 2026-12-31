import KnotHolonomy.ProofExecution20261113.OriginalSphereCollarCoefficientsSeparateTheirNormalPowers
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian
import KnotHolonomy.ProofExecution20261113.OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereCollarPullsBackTheSameWeakH1Jet
import KnotHolonomy.ProofExecution20261113.OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalReflectedNeumannForcingHasItsActualTangentialWeakJets

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B984:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_FIVE_REFLECTED_FORCING_PARENTS"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev N : X := b n
private abbrev OMap := X ≃ₗᵢ[ℝ] X
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev t (z : X) := inner ℝ z N
private abbrev tang (z : X) := z - t z • N
private abbrev U : Set X := {z | ‖tang z‖ < 1 ∧ t z < 1}
private abbrev U₀ : Set X := {z | ‖tang z‖ < 1}
private abbrev B := Metric.ball (0 : X) 1
private abbrev K (r : ℝ) := Metric.closedBall (0 : X) r
private abbrev Q (r : ℝ) := Metric.ball (0 : X) r
private abbrev P (r : ℝ) := Q r ∩ {z : X | 0 < t z}
private abbrev m : Measure X := volume
private abbrev μ := m.restrict B
private abbrev ν (r : ℝ) := m.restrict (Q r)
private abbrev F (O : OMap) (z : X) :=
  (1 - t z) • O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • N)
private abbrev G (O : OMap) (z : X) : Mat :=
  fun i j => inner ℝ (fderiv ℝ (F O) z (b i)) (fderiv ℝ (F O) z (b j))
private abbrev density (O : OMap) (z : X) := Real.sqrt (Matrix.det (G O z))
private abbrev Rf (z : X) := z - (2 * t z) • N
private abbrev fold (z : X) := z - (t z - |t z|) • N
private abbrev even (f : X → ℝ) (z : X) := if 0 ≤ t z then f z else f (Rf z)
private abbrev d (f : X → ℝ) (i : Fin 4) (z : X) := fderiv ℝ f z (b i)
private abbrev Dword (w : List (Fin 4)) (f : X → ℝ) := w.foldl d f

private theorem U_open : IsOpen U :=
  OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume.1

private theorem t_smooth : ContDiff ℝ ∞ t := contDiff_id.inner ℝ contDiff_const

private theorem P_open (r : ℝ) : IsOpen (P r) :=
  Metric.isOpen_ball.inter (isOpen_lt continuous_const t_smooth.continuous)

private theorem F_global (O : OMap) : Continuous (F O) := by
  have ht := t_smooth.continuous
  have hτ : Continuous tang := continuous_id.sub (ht.smul continuous_const)
  have hh : Continuous (fun z => Real.sqrt (1 - ‖tang z‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hτ.norm.pow 2))
  exact (continuous_const.sub ht).smul
    (O.continuous.comp (hτ.add (hh.smul continuous_const)))

private theorem forcing_smooth (O : OMap) {h : X → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiffOn ℝ ∞ (fun z => density O z * h (F O z)) U := by
  have hF : ContDiffOn ℝ ∞ (F O) U :=
    (OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume.2.2.1 O).2.1
  have htang : ContDiffOn ℝ ∞ (fun z => density O (tang z)) U₀ := by
    have hc := OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients.the_original_reflected_collar_has_its_smooth_tangential_coefficient_fields_of_every_order.2.2.1 O n n
    simpa only [eq_self, and_self, ite_true] using hc.1
  have hVol : ContDiffOn ℝ ∞ (density O) U := by
    apply (((contDiffOn_const.sub t_smooth.contDiffOn).pow 3).mul
      (htang.mono (fun _ hz => hz.1))).congr
    intro z hz
    exact ((OriginalSphereCollarCoefficientsSeparateTheirNormalPowers.the_same_original_sphere_collar_metric_inverse_and_reflection_separate_their_exact_normal_powers O).1 z hz).2.2.2
  exact hVol.mul (hh.comp_contDiffOn hF)

private theorem reflect_meas : MeasurePreserving Rf m m :=
  OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.1

private theorem reflect_t (z : X) : t (Rf z) = -t z :=
  (OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.2.1 z).2

private theorem plane_ae : ∀ᵐ z ∂m, t z ≠ 0 := by
  rw [ae_iff]
  push Not
  exact OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.2.2.1

private theorem normal_norm : ‖N‖ = 1 := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one n
  simpa only [EuclideanSpace.basisFun_apply, N, b, S4StereographicMetric.basis] using h

private theorem reflect_norm (z : X) : ‖Rf z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Rf, norm_sub_sq_real, norm_smul, normal_norm, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right]
  change ‖z‖ ^ 2 - 2 * (2 * t z * t z) + (2 * t z) ^ 2 = ‖z‖ ^ 2
  ring

private theorem fold_pos (z : X) (hz : 0 ≤ t z) : fold z = z := by
  rw [fold, abs_of_nonneg hz, sub_self, zero_smul, sub_zero]

private theorem fold_neg (z : X) (hz : t z ≤ 0) : fold z = Rf z := by
  rw [fold, Rf, abs_of_nonpos hz, show t z - -t z = 2 * t z by ring]

private theorem fold_norm (z : X) : ‖fold z‖ = ‖z‖ := by
  by_cases hz : 0 ≤ t z
  · rw [fold_pos z hz]
  · rw [fold_neg z (le_of_not_ge hz), reflect_norm]

private theorem fold_cont : Continuous fold := by
  have ht := t_smooth.continuous
  exact continuous_id.sub ((ht.sub ht.abs).smul continuous_const)

private theorem even_fold (f : X → ℝ) (z : X) : even f z = f (fold z) := by
  by_cases hz : 0 ≤ t z
  · rw [even, ite_eq_left hz, fold_pos z hz]
  · rw [even, ite_eq_right hz, fold_neg z (le_of_not_ge hz)]

private theorem pull_ae_on_positive (r : ℝ) (hr : 0 < r) (hK : K r ⊆ U) (O : OMap)
    (f : Lp ℝ 2 μ) (h : X → ℝ) (hEq : (fun x => f x) =ᵐ[μ] h) :
    (fun z => f (F O z)) =ᵐ[m.restrict (P r)] (fun z => h (F O z)) := by
  obtain ⟨C,hC,hAll⟩ :=
    OriginalUnitSphereCollarPullsBackTheSameWeakH1Jet.the_actual_normal_collar_pulls_back_the_same_unit_ball_weak_jet
      r hr hK
  have H := hAll O
  have hImage : F O '' P r ⊆ B := H.2.1
  have hLow (z : X) (hz : z ∈ K r) : C⁻¹ ≤ density O z := (H.2.2.1 z hz).1
  let νp := m.restrict (P r)
  let ρ : X → ℝ≥0∞ := fun z => ENNReal.ofReal (density O z)
  let w := νp.withDensity ρ
  have hMap : Measure.map (F O) w = m.restrict (F O '' P r) := H.2.2.2.1
  have hRestr : m.restrict (F O '' P r) ≤ μ := Measure.restrict_mono hImage le_rfl
  have hMapEq : (fun x => f x) =ᵐ[Measure.map (F O) w] h := by
    rw [hMap]
    exact hEq.filter_mono (ae_mono hRestr)
  have hw : (fun z => f (F O z)) =ᵐ[w] (fun z => h (F O z)) :=
    (Measure.tendsto_ae_map ((F_global O).measurable.aemeasurable (μ := w))).eventually hMapEq
  let c := ENNReal.ofReal C
  have hC0 := zero_lt_one.trans_le hC
  have hDom' : νp.withDensity (fun _ => 1) ≤ νp.withDensity (c • ρ) := by
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (P_open r).measurableSet] with z hz
    change 1 ≤ c * ENNReal.ofReal (density O z)
    have hzK : z ∈ K r := Metric.ball_subset_closedBall hz.1
    calc
      _ = ENNReal.ofReal (C*C⁻¹) := by rw [mul_inv_cancel₀ hC0.ne', ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (C * density O z) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hLow z hzK) hC0.le)
      _ = _ := ENNReal.ofReal_mul hC0.le
  rw [withDensity_const, one_smul, withDensity_smul' c ρ ENNReal.ofReal_ne_top] at hDom'
  exact hw.filter_mono (Measure.absolutelyContinuous_of_le_smul hDom').ae_le

private theorem forcing_even_ae (r : ℝ) (hr : 0 < r) (hK : K r ⊆ U) (O : OMap)
    (f : Lp ℝ 2 μ) (h : X → ℝ) (hEq : (fun x => f x) =ᵐ[μ] h) :
    even (fun z => density O z * f (F O z)) =ᵐ[ν r]
      (fun z => density O (fold z) * h (F O (fold z))) := by
  have hp : ∀ᵐ z ∂m, z ∈ P r → f (F O z) = h (F O z) :=
    (ae_restrict_iff' (P_open r).measurableSet).mp (pull_ae_on_positive r hr hK O f h hEq)
  have hn : ∀ᵐ z ∂m, Rf z ∈ P r → f (F O (Rf z)) = h (F O (Rf z)) :=
    reflect_meas.quasiMeasurePreserving.tendsto_ae.eventually hp
  have hm : ae (ν r) ≤ ae m := ae_mono Measure.restrict_le_self
  filter_upwards [hp.filter_mono hm, hn.filter_mono hm, plane_ae.filter_mono hm,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hPos hNeg h0 hz
  rw [even_fold]
  by_cases htz : 0 ≤ t z
  · rw [fold_pos z htz, hPos ⟨hz, lt_of_le_of_ne htz (Ne.symm h0)⟩]
  · have hzr : Rf z ∈ Q r := by
      change dist (Rf z) 0 < r
      rwa [dist_zero_right, reflect_norm, ← dist_zero_right]
    have hrt : 0 < t (Rf z) := by rw [reflect_t]; exact neg_pos.mpr (lt_of_not_ge htz)
    rw [fold_neg z (le_of_not_ge htz), hNeg ⟨hzr,hrt⟩]

run_cmd recordBoundary "SAME_COLLAR_VOLUME_AND_AE_REFLECTION"

private theorem fold_maps_ball (r : ℝ) : MapsTo fold (Q r) (Q r) := by
  intro z hz
  simpa only [Q, Metric.mem_ball, dist_zero_right, fold_norm] using hz

private theorem fold_maps_closed (r : ℝ) : MapsTo fold (K r) (K r) := by
  intro z hz
  simpa only [K, Metric.mem_closedBall, dist_zero_right, fold_norm] using hz

private theorem word_smooth (w : List (Fin 4)) {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (Dword w f) U := by
  induction w generalizing f with
  | nil => exact hf
  | cons i w ih =>
    exact ih ((hf.fderiv_of_isOpen U_open (by simp)).clm_apply contDiffOn_const)

private theorem compact_memLp {r : ℝ} {f : X → ℝ} (hf : ContinuousOn f (K r)) :
    MemLp f 2 (ν r) := by
  let _ : IsFiniteMeasure (ν r) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : X) r).exists_bound_of_continuousOn hf
  apply (memLp_const C).mono'
    ((hf.mono Metric.ball_subset_closedBall).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  exact hC z (Metric.ball_subset_closedBall hz)

private theorem cutoff_jets {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hK : K R ⊆ U)
    {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ q : X → ℝ, ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧
      ∀ z ∈ Q r, q z = f z ∧ ∀ i : Fin 4, d q i z = d f i z := by
  let χ : ContDiffBump (0 : X) := ⟨(2*r+R)/3, (r+2*R)/3, by linarith, by linarith⟩
  let q (z : X) := χ z * f z
  have hOut : χ.rOut < R := by change (r+2*R)/3 < R; linarith
  have hDom : tsupport (χ : X → ℝ) ⊆ U := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_closedBall hOut.le).trans hK
  have hSupport : Function.support q ⊆ tsupport (χ : X → ℝ) := by
    intro z hz
    by_contra hn
    have hχ₀ : χ z = 0 := Function.notMem_support.mp (fun hx => hn (subset_closure hx))
    exact hz (show χ z * f z = 0 by rw [hχ₀, zero_mul])
  have hSmooth : ContDiff ℝ ∞ q := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact χ.contDiff.contDiffAt.mul ((hf z hz).contDiffAt (U_open.mem_nhds hz))
    · have hz' : z ∈ (tsupport (χ : X → ℝ))ᶜ := fun he => hz (hDom he)
      have he : q =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport (χ : X → ℝ)).isOpen_compl.mem_nhds hz'] with y hy
        exact Function.notMem_support.mp (fun h => hy (hSupport h))
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨q, hSmooth, χ.hasCompactSupport.mono' hSupport, ?_⟩
  intro z hz
  have hLow : r ≤ χ.rIn := by change r ≤ (2*r+R)/3; linarith
  have hχ := χ.eventuallyEq_one_of_mem_ball (Metric.ball_subset_ball hLow hz)
  have he : q =ᶠ[𝓝 z] f := by
    filter_upwards [hχ] with y hy
    change χ y * f y = f y
    rw [show χ y = (1 : ℝ) from hy, one_mul]
  exact ⟨he.eq_of_nhds, fun i => congrArg (fun L : X →L[ℝ] ℝ => L (b i))
    (he.fderiv_eq (𝕜 := ℝ))⟩

private theorem even_test (q : X → ℝ) (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    (i : Fin 4) (hi : i ≠ n) (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ z, even (d q i) z * φ z ∂m) = -(∫ z, even q z * d φ i z ∂m) := by
  let ext (η : ℝ) (f : X → ℝ) (x : X) := if 0 ≤ t x then f x else η * f (Rf x)
  let s (j : Fin 4) := if j = n then (-1 : ℝ) else 1
  have he : (∫ z, ext (1 * s i) (d q i) z * φ z ∂m) =
      -(∫ z, ext 1 q z * d φ i z ∂m) :=
    (((OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.2.2.2.2.1)
      1 (Or.inl rfl) q (hq.of_le (by simp)) hc (fun _ _ => one_mul _)).2 i φ hφ hφc).2.2
  simpa only [ext, even, s, ite_eq_right hi, one_mul] using he

private theorem restrict_test (r : ℝ) (g : X → ℝ) {φ : X → ℝ} (hs : tsupport φ ⊆ Q r) :
    (∫ x, g x * φ x ∂(ν r)) = ∫ x, g x * φ x ∂m := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hφ : φ x = 0 := by
    by_contra h
    exact hx (hs (subset_closure h))
  rw [hφ, mul_zero]

private theorem word_weak {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hK : K R ⊆ U)
    {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f U) (w : List (Fin 4)) :
    MemLp (fun z => Dword w f (fold z)) 2 (ν r) ∧
    ∀ i : Fin 4, i ≠ n → ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q r →
      (∫ z, Dword (w ++ [i]) f (fold z) * φ z ∂(ν r)) =
        -(∫ z, Dword w f (fold z) * d φ i z ∂(ν r)) := by
  have hKr : K r ⊆ U := (Metric.closedBall_subset_closedBall hrR.le).trans hK
  have hw := word_smooth w hf
  refine ⟨compact_memLp ((hw.continuousOn.mono hKr).comp fold_cont.continuousOn (fold_maps_closed r)), ?_⟩
  intro i hi φ hφ hComp hSupp
  obtain ⟨q,hq,hqc,hSame⟩ := cutoff_jets hr hrR hK hw
  have hFold : even q =ᵐ[ν r] (fun z => Dword w f (fold z)) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rw [even_fold]
    exact (hSame (fold z) (fold_maps_ball r hz)).1
  have hNext : even (d q i) =ᵐ[ν r] (fun z => Dword (w ++ [i]) f (fold z)) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rw [even_fold]
    have he : Dword (w ++ [i]) f = d (Dword w f) i := by simp [Dword, List.foldl_append]
    rw [he]
    exact (hSame (fold z) (fold_maps_ball r hz)).2 i
  have hL : (∫ z, even (d q i) z * φ z ∂(ν r)) =
      ∫ z, Dword (w ++ [i]) f (fold z) * φ z ∂(ν r) :=
    integral_congr_ae (hNext.mul (EventuallyEq.rfl : φ =ᵐ[ν r] φ))
  have hR : (∫ z, even q z * d φ i z ∂(ν r)) = ∫ z, Dword w f (fold z) * d φ i z ∂(ν r) :=
    integral_congr_ae (hFold.mul (EventuallyEq.rfl : d φ i =ᵐ[ν r] d φ i))
  have hSD : tsupport (d φ i) ⊆ Q r := (tsupport_fderiv_apply_subset ℝ (b i)).trans hSupp
  rw [← hL, ← hR, restrict_test r (even (d q i)) hSupp, restrict_test r (even q) hSD]
  exact even_test q hq hqc i hi φ hφ hComp

theorem the_original_even_reflected_forcing_has_all_actual_tangential_weak_derivatives :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let U : Set E4 := {z | ‖tang z‖ < 1 ∧ t z < 1};
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let vol := fun O z => Real.sqrt (Matrix.det (G O z));
  let m : Measure E4 := volume;
  let B := Metric.ball (0 : E4) 1;
  let μ := m.restrict B;
  let Rf := fun x : E4 => x - (2*t x) • b n;
  let fold := fun x : E4 => x - (t x - |t x|) • b n;
  let E := fun (g : E4 → ℝ) (x : E4) => if 0 ≤ t x then g x else g (Rf x);
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let Dword := fun (w : List (Fin 4)) (u : E4 → ℝ) =>
    w.foldl (fun g i => d g i) u;
  ∀ (r R : ℝ), 0 < r → r < R → Metric.closedBall (0 : E4) R ⊆ U →
    let Q := Metric.ball (0 : E4) r;
    let ν := m.restrict Q;
    ∀ (O : E4 ≃ₗᵢ[ℝ] E4) (f : Lp ℝ 2 μ) (h : E4 → ℝ),
      ContDiff ℝ ∞ h → (fun x => f x) =ᵐ[μ] h →
      let fe := E (fun z => vol O z * f (F O z));
      let fp := fun z => vol O z * h (F O z);
      let g := fun (w : List (Fin 4)) (z : E4) => Dword w fp (fold z);
      fe =ᵐ[ν] g [] ∧
      ∀ w : List (Fin 4), (∀ i ∈ w, i ≠ n) →
        MemLp (g w) 2 ν ∧
        ∀ ℓ : Fin 4, ℓ ≠ n →
          ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
            (∫ z : E4, g (w ++ [ℓ]) z * φ z ∂ν) =
              -(∫ z : E4, g w z * d φ ℓ z ∂ν) := by
  intro E4 b₀ n₀ t₀ tang₀ U₁ B₀ θ₀ F₀ D₀ G₀ vol₀ m₀ μ₀ Rf₀ fold₀ E₀ d₀ Dword₀
    r R hr hrR hK Q₀ ν₀ O f h hh hEq fe fp g
  have hKr : K r ⊆ U := (Metric.closedBall_subset_closedBall hrR.le).trans hK
  exact ⟨forcing_even_ae r hr hKr O f h hEq,
    fun w _ => word_weak hr hrR hK (forcing_smooth O hh) w⟩

run_cmd recordBoundary "SAME_ALL_TANGENTIAL_FORCING_JETS"

end KnotHolonomy.ProofExecution20261113.OriginalReflectedNeumannForcingHasItsActualTangentialWeakJets
