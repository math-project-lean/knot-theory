import KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff
open KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- The original affine comparison of two positive native rank-four dilations. -/
def actualNativeMatchingAffine (z : E4) (r : ℝ) (hr : 0 < r) : E4 ≃ₜ E4 where
  toFun := fun x => z + r • x
  invFun := fun y => r⁻¹ • (y - z)
  left_inv := by
    intro x
    change r⁻¹ • (z + r • x - z) = x
    have hh : z + r • x - z = r • x := by abel
    rw [hh,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  right_inv := by
    intro y
    change z + r • (r⁻¹ • (y-z)) = y
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    abel
  continuous_toFun := by
    have h : Continuous (fun x : E4 => r • x) :=
      (continuous_id : Continuous (fun x : E4 => x)).const_smul r
    exact (continuous_const : Continuous (fun _ : E4 => z)).add h
  continuous_invFun := by
    have h : Continuous (fun y : E4 => y-z) := continuous_id.sub continuous_const
    exact h.const_smul r⁻¹


private theorem native_rank_four_affine_linear_data
    (z : E4) (r : ℝ) (hr : 0 < r) (D : Set E4) :
    let T := fun x : E4 => z + r • x
    let L : E4 →L[ℝ] E4 := r • ContinuousLinearMap.id ℝ E4
    Function.Bijective T ∧
      (∀ x ∈ D, HasFDerivWithinAt T L D x) ∧
      |LinearMap.det L.toLinearMap| = r ^ 4 := by
  dsimp only
  let T := actualNativeMatchingAffine z r hr
  let L : E4 →L[ℝ] E4 := r • ContinuousLinearMap.id ℝ E4
  have eT : (T : E4 → E4) = (fun x => z+r • x) := rfl
  refine ⟨eT ▸ T.bijective, ?_, ?_⟩
  · intro x _
    change HasFDerivWithinAt (fun y : E4 => z + L y) L D x
    exact (L.hasFDerivAt.const_add z).hasFDerivWithinAt
  · have hDim : Module.finrank ℝ E4 = 4 := by simp
    change |LinearMap.det (r • (LinearMap.id : E4 →ₗ[ℝ] E4))| = _
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,hDim,abs_of_nonneg (pow_nonneg hr.le _)]

theorem actual_closed_native_rank_four_affine_volume_identity (z : E4) (r : ℝ) (hr : 0 < r)
    (D : Set E4) (hD : MeasurableSet D) (f : E4 → ℝ) :
    (∫ y in (fun x : E4 => z + r • x) '' D, f y) = ∫ x in D, r^4 * f (z+r • x) := by
  have ⟨hT,hDiff,hDet⟩ := native_rank_four_affine_linear_data z r hr D
  simpa only [hDet,smul_eq_mul] using
    (integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E4) hD hDiff hT.1.injOn f)

theorem actual_native_positive_affine_quartic_density_is_integrable (z : E4) (r : ℝ) (hr : 0 < r)
    (f : E4 → ℝ) (hf : Integrable f (volume : Measure E4)) :
    Integrable (fun x : E4 => r^4 * f (z + r • x)) (volume : Measure E4) := by
  let T : E4 → E4 := fun x => z + r • x
  have ⟨hT,hDiff,hDet⟩ := native_rank_four_affine_linear_data z r hr (Set.univ : Set E4)
  have hEq := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure E4) (s := Set.univ) MeasurableSet.univ hDiff hT.1.injOn f
  simpa only [hDet,smul_eq_mul,IntegrableOn,Measure.restrict_univ] using
    (hEq.mp (hf.integrableOn : IntegrableOn f (T '' univ) (volume : Measure E4)))

/-- The same closed error neighborhood expressed by compact Minkowski
addition in the physical E4 norm, with no moving integration sets hidden. -/
def actualClosedNativeAffineBuffer (K : Set E4) (δ : ℝ) : Set E4 :=
  (fun p : E4 × E4 => p.1 + p.2) '' (K ×ˢ Metric.closedBall (0 : E4) δ)

theorem native_closed_affine_buffer_is_compact (K : Set E4) (hK : IsCompact K) (δ : ℝ) :
    IsCompact (actualClosedNativeAffineBuffer K δ) :=
  (hK.prod (isCompact_closedBall (0 : E4) δ)).image (continuous_fst.add continuous_snd)

private theorem native_closed_affine_buffer_mono_radius (K : Set E4) {δ ε : ℝ} (hle : δ ≤ ε) :
    actualClosedNativeAffineBuffer K δ ⊆ actualClosedNativeAffineBuffer K ε := by
  rintro x ⟨⟨k,u⟩,⟨hk,hu⟩,he⟩
  exact ⟨(k,u),⟨hk,Metric.closedBall_subset_closedBall hle hu⟩,he⟩

private theorem native_closed_affine_buffer_contains_center (K : Set E4) {δ : ℝ} (hδ : 0 ≤ δ) :
    K ⊆ actualClosedNativeAffineBuffer K δ := by
  intro x hx
  exact ⟨(x,0),⟨hx,Metric.mem_closedBall_self hδ⟩,add_zero x⟩

/-- At each point outside the closed original set, a fixed *strictly
positive* error radius is already excluded. This needs no δ-boundary mass. -/
private theorem native_closed_affine_buffer_excludes_a_point
    (K : Set E4) (hK : IsClosed K) (b : E4) (hb : b ∉ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, δ ≤ ε → b ∉ actualClosedNativeAffineBuffer K δ := by
  obtain ⟨r,hr,hOutside⟩ := (Metric.isOpen_iff.mp hK.isOpen_compl) b hb
  refine ⟨r/2, by positivity,?_⟩
  intro δ hδ hin
  obtain ⟨⟨x,w⟩,⟨hx,hw⟩,he⟩ := hin
  have hw' : ‖w‖ ≤ δ := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
  have hxt : dist x b = ‖w‖ := by
    change x + w = b at he
    rw [← he,dist_comm,dist_eq_norm]
    have ee : x + w - x = w := by abel
    rw [ee]
  exact hOutside (show x ∈ Metric.ball b r from by
    rw [Metric.mem_ball,hxt]
    linarith) hx

theorem native_closed_affine_buffer_avoids_all_original_finite_points
    (K : Set E4) (hK : IsCompact K) (P : Finset E4)
    (hSep : Disjoint K (P : Set E4)) :
    ∃ δ : ℝ, 0 < δ ∧ Disjoint (actualClosedNativeAffineBuffer K δ) (P : Set E4) := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a P _ ih =>
    have ha : a ∉ K := fun h => Set.disjoint_left.1 hSep h (Finset.mem_insert_self a P)
    have hP : Disjoint K (P : Set E4) :=
      hSep.mono_right (fun _ hx => Finset.mem_insert_of_mem hx)
    obtain ⟨δ,hδ,hAway⟩ := ih hP
    obtain ⟨ε,hε,haAway⟩ := native_closed_affine_buffer_excludes_a_point K hK.isClosed a ha
    refine ⟨min δ ε,lt_min hδ hε,Set.disjoint_left.2 ?_⟩
    intro x hx hxp
    rw [Finset.mem_coe,Finset.mem_insert] at hxp
    rcases hxp with rfl | hxp
    · exact haAway (min δ ε) (min_le_right _ _) hx
    · exact Set.disjoint_left.1 hAway
        (native_closed_affine_buffer_mono_radius K (min_le_left _ _) hx) hxp

/-- Genuine uniform error in the common native coordinates supplies the
inclusion needed for the fixed old compact convergence, rather than
assuming convergence of integrals over moving sets. -/
private theorem actual_native_affine_error_places_the_image_in_its_fixed_buffer
    (K : Set E4) (T T₀ : E4 → E4) (δ : ℝ)
    (h : ∀ x ∈ K, dist (T x) (T₀ x) ≤ δ) :
    T '' K ⊆ actualClosedNativeAffineBuffer (T₀ '' K) δ := by
  rintro y ⟨x,hx,rfl⟩
  refine ⟨(T₀ x,T x-T₀ x),⟨mem_image_of_mem T₀ hx,?_⟩,?_⟩
  · simpa only [Metric.mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using h x hx
  · change T₀ x + (T x - T₀ x) = T x
    abel

private theorem native_affine_uniform_on_each_original_closed_ball
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (hz : Tendsto z atTop (𝓝 z₀)) (hr : Tendsto r atTop (𝓝 r₀)) :
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
      dist (z n + r n • x) (z₀ + r₀ • x) < ε := by
  intro R ε hε
  let M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hz' := Metric.tendsto_nhds.1 hz (ε/2) (by positivity)
  have hr' := Metric.tendsto_nhds.1 hr (ε/(2*M)) (by positivity)
  filter_upwards [hz',hr'] with n hnZ hnR
  intro x hx
  have hxM : ‖x‖ ≤ M := (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx : ‖x‖ ≤ R).trans (le_max_left _ _)
  have hHalf : (ε / (2 * M)) * M = ε / 2 := by field_simp [hM.ne']
  have hd : ‖(r n-r₀) • x‖ < ε/2 := by
    rw [norm_smul,Real.norm_eq_abs,← Real.dist_eq]
    exact (mul_le_mul_of_nonneg_left hxM dist_nonneg).trans_lt
      (hHalf ▸ mul_lt_mul_of_pos_right hnR hM)
  have he : z n + r n • x - (z₀ + r₀ • x) = (z n-z₀) + (r n-r₀) • x := by
    rw [sub_smul]
    abel
  rw [dist_eq_norm,he]
  calc
    _ ≤ ‖z n-z₀‖ + ‖(r n-r₀) • x‖ := norm_add_le _ _
    _ < ε := by rw [← dist_eq_norm]; linarith

private def nativeErrorRadius (δ : ℝ) (n : ℕ) : ℝ := δ / ((n : ℝ) + 1)

private theorem native_error_radius_tendsto_zero (δ : ℝ) :
    Tendsto (nativeErrorRadius δ) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro x
    obtain ⟨N,hN⟩ := exists_nat_gt x
    filter_upwards [eventually_ge_atTop N] with n hh
    have hm : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh
    linarith
  have hi := tendsto_inv_atTop_zero.comp hn
  change Tendsto (fun n : ℕ => δ / ((n : ℝ)+1)) atTop (𝓝 0)
  simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
    (tendsto_const_nhds.mul hi : Tendsto (fun n : ℕ => δ * ((n : ℝ)+1)⁻¹) atTop (𝓝 (δ*0)))

private theorem native_error_radius_positive_bounded {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    0 < nativeErrorRadius δ n ∧ nativeErrorRadius δ n ≤ δ := by
  unfold nativeErrorRadius
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨by positivity,div_le_self hδ.le (by linarith)⟩

theorem original_compact_buffer_integrals_tendsto_same_unthickened_limit
    (K : Set E4) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ)
    (f : E4 → ℝ) (hf : Integrable f (volume : Measure E4)) :
    Tendsto (fun n => ∫ x in actualClosedNativeAffineBuffer K (nativeErrorRadius δ n), f x) atTop
      (𝓝 (∫ x in K, f x)) := by
  let B := fun n => actualClosedNativeAffineBuffer K (nativeErrorRadius δ n)
  have hMeas (n : ℕ) : MeasurableSet (B n) := (native_closed_affine_buffer_is_compact K hK _).measurableSet
  have hAnti : Antitone B := by
    intro n m hnm
    apply native_closed_affine_buffer_mono_radius
    unfold nativeErrorRadius
    apply div_le_div_of_nonneg_left hδ.le (by positivity)
    gcongr
  have hInter : ⋂ n, B n = K := by
    apply Subset.antisymm
    · intro x hx
      by_contra hxK
      obtain ⟨ε,hε,hAway⟩ := native_closed_affine_buffer_excludes_a_point K hK.isClosed x hxK
      have he := Filter.Tendsto.eventually_le_const hε (native_error_radius_tendsto_zero δ)
      obtain ⟨n,hn⟩ := eventually_atTop.1 he
      exact hAway (nativeErrorRadius δ n) (hn n le_rfl) (mem_iInter.1 hx n)
    · intro x hx
      exact mem_iInter.2 (fun n =>
        native_closed_affine_buffer_contains_center K (native_error_radius_positive_bounded hδ n).1.le hx)
  have h := tendsto_setIntegral_of_antitone hMeas hAnti ⟨0,hf.integrableOn⟩
  simpa only [hInter, B] using h

private theorem actual_native_one_sided_compact_mass_comparison
    (K : Set E4) (hK : IsCompact K) (T : ℕ → E4 → E4) (T₀ : E4 → E4)
    (hT₀ : Continuous T₀) (bad : Finset E4)
    (hAway : Disjoint (T₀ '' K) (bad : Set E4))
    (u : ℕ → E4 → ℝ) (f : E4 → ℝ)
    (hu : ∀ n, Integrable (u n) (volume : Measure E4))
    (hpos : ∀ n, ∀ᵐ x ∂(volume : Measure E4), 0 ≤ u n x)
    (hf : Integrable f (volume : Measure E4))
    (hLocal : OffFiniteNativeMassConvergence bad u f)
    (hUniform : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ K, dist (T n x) (T₀ x) < ε)
    (m : ℕ → ℝ) (m₀ : ℝ) (hm : Tendsto m atTop (𝓝 m₀))
    (hRead : ∀ n, m n = ∫ y in T n '' K, u n y) :
    m₀ ≤ ∫ y in T₀ '' K, f y := by
  let C := T₀ '' K
  have hC : IsCompact C := hK.image hT₀
  obtain ⟨δ,hδ,hSep⟩ := native_closed_affine_buffer_avoids_all_original_finite_points C hC bad hAway
  let W := fun l : ℕ => actualClosedNativeAffineBuffer C (nativeErrorRadius δ l)
  have hCompared (l : ℕ) : m₀ ≤ ∫ y in W l, f y := by
    have hSmall := native_error_radius_positive_bounded hδ l
    have hW : IsCompact (W l) := native_closed_affine_buffer_is_compact C hC _
    have hS : Disjoint (W l) (bad : Set E4) :=
      hSep.mono_left (native_closed_affine_buffer_mono_radius C hSmall.2)
    apply le_of_tendsto_of_tendsto hm (hLocal (W l) hW hS)
    filter_upwards [hUniform (nativeErrorRadius δ l) hSmall.1] with n hn
    have hin : T n '' K ⊆ W l :=
      actual_native_affine_error_places_the_image_in_its_fixed_buffer K (T n) T₀ _
        (fun x hx => (hn x hx).le)
    rw [hRead n]
    apply setIntegral_mono_set (hu n).integrableOn
    · exact ae_mono Measure.restrict_le_self (hpos n)
    · exact Filter.Eventually.of_forall hin
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (original_compact_buffer_integrals_tendsto_same_unthickened_limit C hC δ hδ f hf) hCompared


private theorem native_homeo_symm_image_image (T : E4 ≃ₜ E4) (K : Set E4) :
    T.symm '' (T '' K) = K := by
  ext x
  constructor
  · rintro ⟨y,⟨p,hp,rfl⟩,rfl⟩
    simpa only [Homeomorph.symm_apply_apply] using hp
  · intro hx
    exact ⟨T x,⟨x,hx,rfl⟩,T.symm_apply_apply x⟩

/-- The reciprocal motion is derived from the true positive native scale
and the original convergent affine coordinates, not a second capture. -/
private theorem inverse_actual_matching_affines_move_uniformly_on_closed_balls
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (hr : ∀ n, 0 < r n) (hr₀ : 0 < r₀)
    (hz : Tendsto z atTop (𝓝 z₀)) (hlim : Tendsto r atTop (𝓝 r₀)) :
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
      dist ((actualNativeMatchingAffine (z n) (r n) (hr n)).symm x)
        ((actualNativeMatchingAffine z₀ r₀ hr₀).symm x) < ε := by
  have hInv := hlim.inv₀ hr₀.ne'
  have hShift : Tendsto (fun n => -((r n)⁻¹ • z n)) atTop (𝓝 (-(r₀⁻¹ • z₀))) :=
    (hInv.smul hz).neg
  intro R ε hε
  have hU := native_affine_uniform_on_each_original_closed_ball
      (fun n => -((r n)⁻¹ • z n)) (fun n => (r n)⁻¹) (-(r₀⁻¹ • z₀)) r₀⁻¹ hShift hInv R ε hε
  filter_upwards [hU] with n hn
  intro x hx
  have hInvRead (b : E4) (t : ℝ) (ht : 0 < t) :
      (actualNativeMatchingAffine b t ht).symm x = -(t⁻¹ • b) + t⁻¹ • x := by
    change t⁻¹ • (x - b) = -(t⁻¹ • b) + t⁻¹ • x
    rw [smul_sub]
    abel
  rw [hInvRead, hInvRead]
  exact hn x hx

/-- Both genuine prelimit integrals originate from the one original volume
and the actual affine rechart. Only compact tests away from the respective
finite bad sets are used to identify their limit measures. -/
theorem native_punctured_captured_affine_limits_match_on_each_common_compact
    (oldBad newBad : Finset E4) (u v : ℕ → E4 → ℝ) (f g : E4 → ℝ)
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (hr : ∀ n, 0 < r n) (hr₀ : 0 < r₀)
    (hz : Tendsto z atTop (𝓝 z₀)) (hlim : Tendsto r atTop (𝓝 r₀))
    (hUniform : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
      dist (z n+r n • x) (z₀+r₀ • x) < ε)
    (hu : ∀ n, Integrable (u n) (volume : Measure E4))
    (hv : ∀ n, Integrable (v n) (volume : Measure E4))
    (hpu : ∀ n, ∀ᵐ x ∂(volume : Measure E4), 0 ≤ u n x)
    (hpv : ∀ n, ∀ᵐ x ∂(volume : Measure E4), 0 ≤ v n x)
    (hf : Integrable f (volume : Measure E4)) (hg : Integrable g (volume : Measure E4))
    (hOld : OffFiniteNativeMassConvergence oldBad u f) (hNew : OffFiniteNativeMassConvergence newBad v g)
    (hActual : ∀ n x, v n x = (r n)^4 * u n (z n + r n • x))
    (K : Set E4) (hK : IsCompact K)
    (hSep : Disjoint K ((newBad : Set E4) ∪ (fun x : E4 => z₀ + r₀ • x) ⁻¹' (oldBad : Set E4))) :
    (∫ x in K,g x) = ∫ y in (fun x : E4 => z₀ + r₀ • x) '' K, f y := by
  let T := fun n => actualNativeMatchingAffine (z n) (r n) (hr n)
  let T₀ := actualNativeMatchingAffine z₀ r₀ hr₀
  let C := T₀ '' K
  have hC : IsCompact C := hK.image T₀.continuous
  have hCInv : T₀.symm '' C = K := native_homeo_symm_image_image T₀ K
  have hKnew : Disjoint K (newBad : Set E4) :=
    hSep.mono_right (fun _ hx => Or.inl hx)
  have hCold : Disjoint C (oldBad : Set E4) := by
    refine Set.disjoint_left.2 ?_
    rintro y ⟨x,hx,rfl⟩ hOldx
    exact Set.disjoint_left.1 hSep hx (Or.inr hOldx)
  have hChange (n : ℕ) (D : Set E4) (hD : MeasurableSet D) :
      (∫ y in T n '' D, u n y) = ∫ x in D, v n x := by
    calc
      _ = ∫ x in D, (r n)^4 * u n (z n + r n • x) :=
        actual_closed_native_rank_four_affine_volume_identity (z n) (r n) (hr n) D hD (u n)
      _ = _ := setIntegral_congr_fun hD (fun x _ => (hActual n x).symm)
  have hForward : (∫ x in K, g x) ≤ ∫ y in C, f y := by
    refine actual_native_one_sided_compact_mass_comparison K hK (fun n => T n) T₀ T₀.continuous
        oldBad hCold u f hu hpu hf hOld ?_ (fun n => ∫ x in K, v n x) (∫ x in K, g x) (hNew K hK hKnew) ?_
    · obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : E4)
      intro ε hε
      exact (hUniform R ε hε).mono (fun _ hn x hx => hn x (hR hx))
    · exact fun n => (hChange n K hK.measurableSet).symm
  have hBackward : (∫ y in C, f y) ≤ ∫ x in K,g x := by
    rw [←hCInv]
    refine actual_native_one_sided_compact_mass_comparison C hC (fun n => (T n).symm) T₀.symm
        T₀.symm.continuous newBad (by rw [hCInv];exact hKnew) v g hv hpv hg hNew ?_
        (fun n => ∫ y in C,u n y) (∫ y in C,f y) (hOld C hC hCold) ?_
    · obtain ⟨R,hR⟩ := hC.isBounded.subset_closedBall (0 : E4)
      intro ε hε
      exact (inverse_actual_matching_affines_move_uniformly_on_closed_balls
        z r z₀ r₀ hr hr₀ hz hlim R ε hε).mono (fun _ hn x hx => hn x (hR hx))
    · intro n
      have hCn : IsCompact ((T n).symm '' C) := hC.image (T n).symm.continuous
      have hh := hChange n ((T n).symm '' C) hCn.measurableSet
      have hi : T n '' ((T n).symm '' C) = C := by
        simpa only [Homeomorph.symm_symm] using native_homeo_symm_image_image (T n).symm C
      simpa only [hi] using hh
  exact le_antisymm hForward hBackward

private theorem native_positive_volume_has_a_compact_inner_core
    (S : Set E4) (hS : MeasurableSet S) (hpos : 0 < (volume : Measure E4) S) :
    ∃ C : Set E4, C ⊆ S ∧ IsCompact C ∧ 0 < (volume : Measure E4) C := by
  let μ : Measure E4 := volume
  let A := fun n : ℕ => S ∩ Metric.closedBall (0 : E4) (n : ℝ)
  have hCover : S = ⋃ n : ℕ, A n := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
      refine mem_iUnion.2 ⟨n,hx,?_⟩
      simpa only [Metric.mem_closedBall,dist_zero_right] using hn.le
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.1 hx
      exact hn.1
  obtain ⟨n,hn⟩ : ∃ n, 0 < μ (A n) := by
    by_contra hNone
    push Not at hNone
    have hNull (n : ℕ) : μ (A n) = 0 := le_antisymm (hNone n) bot_le
    apply hpos.ne'
    rw [hCover]
    exact measure_iUnion_null hNull
  let B := Metric.closedBall (0 : E4) (n : ℝ)
  have hB : IsCompact B := isCompact_closedBall (0 : E4) n
  let μB := μ.restrict B
  have : IsFiniteMeasure μB := ⟨by
    change μ.restrict B univ < (⊤ : ℝ≥0∞)
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact IsFiniteMeasureOnCompacts.lt_top_of_isCompact hB⟩
  have hA : MeasurableSet (A n) := hS.inter hB.measurableSet
  have hμA : 0 < μB (A n) := by
    have h : (A n) ∩ B = A n := by simp [A,B,inter_assoc]
    change 0 < μ.restrict B (A n)
    rw [Measure.restrict_apply hA,h]
    exact hn
  have hReg := innerRegular_isCompact_isClosed_measurableSet_of_finite μB
  obtain ⟨C,hCA,hC,hμC⟩ := hReg hA 0 hμA
  have hpos' : 0 < μ (C ∩ B) := by
    simpa only [μB,Measure.restrict_apply hC.1.measurableSet] using hμC
  exact ⟨C, fun x hx => (hCA hx).1, hC.1, hpos'.trans_le (measure_mono inter_subset_left)⟩

private theorem native_positive_set_has_no_volume_when_each_compact_integral_vanishes
    (U : Set E4) (hU : MeasurableSet U) (w : E4 → ℝ) (hw : Measurable w)
    (hwInt : Integrable w (volume : Measure E4))
    (hTest : ∀ C : Set E4, IsCompact C → C ⊆ U → (∫ x in C,w x) = 0) :
    (volume : Measure E4) (U ∩ {x | 0 < w x}) = 0 := by
  let μ : Measure E4 := volume
  by_contra hNonzero
  have hMeas : MeasurableSet (U ∩ {x | 0 < w x}) := hU.inter (measurableSet_lt measurable_const hw)
  obtain ⟨C,hCU,hC,hCpos⟩ := native_positive_volume_has_a_compact_inner_core _ hMeas
    (pos_iff_ne_zero.mpr hNonzero)
  have hCmeas := hC.measurableSet
  have hwPos : 0 ≤ᵐ[μ.restrict C] w :=
    (ae_restrict_mem hCmeas).mono fun _ hx => (show 0 < w _ from (hCU hx).2).le
  have hSupp : C ⊆ Function.support w := fun x hx =>
    Function.mem_support.2 (show 0 < w x from (hCU hx).2).ne'
  have hVol : 0 < μ.restrict C C := by
    rwa [Measure.restrict_apply hCmeas,inter_self]
  have hInt : 0 < ∫ x in C,w x :=
    (integral_pos_iff_support_of_nonneg_ae hwPos hwInt.integrableOn).2
      (hVol.trans_le (measure_mono hSupp))
  exact hInt.ne' (hTest C hC (hCU.trans inter_subset_left))

private theorem native_compact_tests_off_finite_exceptions_identify_the_same_density
    (P : Set E4) (hP : P.Finite) (f g : E4 → ℝ) (hf : Integrable f (volume : Measure E4))
    (hg : Integrable g (volume : Measure E4))
    (hTest : ∀ K : Set E4, IsCompact K → Disjoint K P → (∫ x in K,g x) = ∫ x in K,f x) :
    g =ᵐ[(volume : Measure E4)] f := by
  let μ : Measure E4 := volume
  have hDiff : Integrable (fun x => g x-f x) μ := hg.sub hf
  let w := hDiff.aestronglyMeasurable.mk (fun x => g x-f x)
  have hw : Measurable w := hDiff.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hAE : (fun x => g x-f x) =ᵐ[μ] w := hDiff.aestronglyMeasurable.ae_eq_mk
  have hWI : Integrable w μ := hDiff.congr hAE
  have hMeasU : MeasurableSet Pᶜ := hP.measurableSet.compl
  have hwK (K : Set E4) (hK : IsCompact K) (hKP : K ⊆ Pᶜ) :
      (∫ x in K,w x) = 0 := by
    have h0 : Disjoint K P := Set.disjoint_left.2 fun _ hx hp0 => (hKP hx) hp0
    calc
      _ = ∫ x in K,g x-f x := integral_congr_ae (ae_mono Measure.restrict_le_self hAE.symm)
      _ = (∫ x in K,g x) - ∫ x in K,f x :=
        integral_sub hg.integrableOn hf.integrableOn
      _ = 0 := sub_eq_zero.mpr (hTest K hK h0)
  have hPos := native_positive_set_has_no_volume_when_each_compact_integral_vanishes
    Pᶜ hMeasU w hw hWI hwK
  have hNeg := native_positive_set_has_no_volume_when_each_compact_integral_vanishes
    Pᶜ hMeasU (fun x => -w x) hw.neg hWI.neg (fun K hK hKP => by rw [integral_neg,hwK K hK hKP,neg_zero])
  have hBad : μ P = 0 := hP.measure_zero μ
  have hNull : μ {x | ¬ w x = 0} = 0 := by
    apply measure_mono_null _ (measure_union_null hBad (measure_union_null hPos hNeg))
    intro x hx
    by_cases hpx : x ∈ P
    · exact Or.inl hpx
    · rcases lt_or_gt_of_ne hx with h | h
      · exact Or.inr (Or.inr ⟨hpx,neg_pos.mpr h⟩)
      · exact Or.inr (Or.inl ⟨hpx,h⟩)
  have hw0 : ∀ᵐ x ∂μ, w x = 0 := ae_iff.2 hNull
  filter_upwards [hAE,hw0] with x hx h0
  exact sub_eq_zero.mp (hx.trans h0)
def ExpectedB2804SameCompactPuncturedActualAffineLimit : Prop :=
  ∀ (oldBad newBad : Finset E4) (u v : ℕ → E4 → ℝ) (f g : E4 → ℝ)
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ),
    let T := fun n (x : E4) => z n + r n • x
    let T₀ := fun (x : E4) => z₀ + r₀ • x
    let bad := (newBad : Set E4) ∪ T₀ ⁻¹' (oldBad : Set E4)
    (∀ n, 0 < r n) → 0 < r₀ →
    Tendsto z atTop (𝓝 z₀) → Tendsto r atTop (𝓝 r₀) →
    (∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
      dist (T n x) (T₀ x) < ε) →
    (∀ n, Integrable (u n) (volume : Measure E4) ∧
      Integrable (v n) (volume : Measure E4)) →
    (∀ n, (∀ᵐ x ∂(volume : Measure E4), 0 ≤ u n x) ∧
      (∀ᵐ x ∂(volume : Measure E4), 0 ≤ v n x)) →
    Integrable f (volume : Measure E4) → Integrable g (volume : Measure E4) →
    OffFiniteNativeMassConvergence oldBad u f → OffFiniteNativeMassConvergence newBad v g →
    (∀ n x, v n x = (r n)^4 * u n (T n x)) →
    (∀ K : Set E4, IsCompact K → Disjoint K bad →
       (∫ x in K, g x) = ∫ y in T₀ '' K, f y) ∧
    g =ᵐ[(volume : Measure E4)] (fun x => r₀^4 * f (T₀ x)) ∧
    (∫ x, g x ∂(volume : Measure E4)) = ∫ x, f x ∂(volume : Measure E4)

theorem the_actual_native_punctured_affine_limits_keep_their_same_full_density :
    ExpectedB2804SameCompactPuncturedActualAffineLimit := by
  intro oldBad newBad u v f g z r z₀ r₀ T T₀ bad hr hr₀ hz hlim hUniform hi hp hf hg
    hOld hNew hActual
  have hComp (K : Set E4) (hK : IsCompact K) (hKP : Disjoint K bad) :
      (∫ x in K,g x) = ∫ y in T₀ '' K,f y :=
    native_punctured_captured_affine_limits_match_on_each_common_compact oldBad newBad u v f g
      z r z₀ r₀ hr hr₀ hz hlim hUniform (fun n => (hi n).1) (fun n => (hi n).2)
      (fun n => (hp n).1) (fun n => (hp n).2) hf hg hOld hNew hActual K hK hKP
  let f₀ : E4 → ℝ := fun x => r₀^4 * f (T₀ x)
  have hf₀ : Integrable f₀ (volume : Measure E4) :=
    actual_native_positive_affine_quartic_density_is_integrable z₀ r₀ hr₀ f hf
  have hT : Function.Bijective T₀ := (actualNativeMatchingAffine z₀ r₀ hr₀).bijective
  have hBadF : bad.Finite :=
    newBad.finite_toSet.union (Set.Finite.preimage hT.1.injOn oldBad.finite_toSet)
  have hTest (K : Set E4) (hK : IsCompact K) (hKP : Disjoint K bad) :
      (∫ x in K,g x) = ∫ x in K,f₀ x :=
    (hComp K hK hKP).trans
      (actual_closed_native_rank_four_affine_volume_identity z₀ r₀ hr₀ K hK.measurableSet f)
  have hAE := native_compact_tests_off_finite_exceptions_identify_the_same_density bad hBadF f₀ g
    hf₀ hg hTest
  have hAll : T₀ '' (univ : Set E4) = univ := image_univ.trans hT.2.range_eq
  have hFull : (∫ x, f x ∂(volume : Measure E4)) = ∫ x, f₀ x ∂(volume : Measure E4) := by
    have hx := actual_closed_native_rank_four_affine_volume_identity z₀ r₀ hr₀ univ MeasurableSet.univ f
    change (∫ x in T₀ '' univ, f x) = ∫ x in univ,f₀ x at hx
    simpa only [hAll,Measure.restrict_univ] using hx
  exact ⟨hComp,hAE,(integral_congr_ae hAE).trans hFull.symm⟩

end KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
