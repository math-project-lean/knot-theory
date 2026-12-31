import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport
import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Topology ENNReal NNReal BigOperators KnotHolonomy.ProofExecution20261113.S4RoundVolume
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 19000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport
open KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry (E4 S4 chartZero)
open KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport (OffFiniteNativeMassConvergence)
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
open private inverse_actual_matching_affines_move_uniformly_on_closed_balls from KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport

theorem nativeFiniteDensity_volume_affine_measure
    (q Q : E4 → ℝ)
    (hq : Integrable q (volume : Measure E4)) (hQ : Integrable Q (volume : Measure E4))
    (hp : 0 ≤ᵐ[(volume : Measure E4)] q) (hP : 0 ≤ᵐ[(volume : Measure E4)] Q)
    (z : E4) (r : ℝ) (hr : 0 < r)
    (h : ∀ x, Q x = r^4 * q (z + r • x))
    (W : Set E4) (hW : MeasurableSet W) :
    (nativeFiniteDensity Q hQ hP : Measure E4) W =
      (nativeFiniteDensity q hq hp : Measure E4)
        (actualNativeMatchingAffine z r hr '' W) := by
  rw [nativeFiniteDensity_measure _ _ _ _ hW,
    nativeFiniteDensity_measure _ _ _ _
      ((actualNativeMatchingAffine z r hr).measurableEmbedding.measurableSet_image.mpr hW)]
  congr 1
  rw [show (fun x => Q x) = (fun x => r^4 * q (z+r • x)) from funext h]
  exact (actual_closed_native_rank_four_affine_volume_identity z r hr W hW q).symm



/-- E4-native output for any finite set of genuinely positive atoms of the new read.
The sequence is a further subsequence of the same capture, not an independent choice
of old and new stages. The raw physical balls live in the original cutoff plateau. -/
def NativePhysicalAtomWindows
    (raw : ℕ → E4 → ℝ) (U : Set E4)
    (c₀ c₁ : ℕ → E4) (s₀ s₁ : ℕ → ℝ)
    (T : ℕ → E4 → E4) (T₀ : E4 → E4)
    (m₀ m₁ : ℕ → FiniteMeasure E4) (L₀ L₁ : FiniteMeasure E4)
    (κ : ℕ → ℕ) : Prop :=
  ∀ (P : Finset E4), (∀ p ∈ P, 0 < (L₁ : Measure E4) {p}) →
    ∃ (ι : ℕ → ℕ) (d : ℕ → ℝ),
      let atStage := κ ∘ ι
      let W := fun n (p : E4) => Metric.closedBall p (d n)
      let phys := fun n (p : E4) =>
        Metric.closedBall
          (c₁ (atStage n) + s₁ (atStage n) • p) (s₁ (atStage n) * d n)
      StrictMono ι ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun n => s₁ (atStage n) * d n) atTop (𝓝 0) ∧
      (∀ n, 0 < d n ∧ d n ≤ 1) ∧
      (∀ n, (P : Set E4).Pairwise (fun p q => Disjoint (phys n p) (phys n q))) ∧
      (∀ n p, p ∈ P → phys n p ⊆ U ∧
        (fun x : E4 => c₁ (atStage n) + s₁ (atStage n) • x) '' W n p = phys n p ∧
        (fun x : E4 => c₀ (atStage n) + s₀ (atStage n) • x) ''
          (T (atStage n) '' W n p) = phys n p ∧
        (m₀ (atStage n) : Measure E4) (T (atStage n) '' W n p) =
          (m₁ (atStage n) : Measure E4) (W n p) ∧
        (m₁ (atStage n) : Measure E4) (W n p) =
          ENNReal.ofReal (∫ x in phys n p, raw (atStage n) x)) ∧
      (∀ p ∈ P, Tendsto (fun n => ENNReal.ofReal (∫ x in phys n p, raw (atStage n) x))
        atTop (𝓝 ((L₁ : Measure E4) {p}))) ∧
      (∀ p ∈ P, Tendsto
        (fun n => (m₀ (atStage n) : Measure E4) (T (atStage n) '' W n p))
        atTop (𝓝 ((L₀ : Measure E4) {T₀ p})))

def ActualOriginalCapturedAtomicDefect
    (E : ℝ) (raw : ℕ → E4 → ℝ) (U : Set E4)
    (c₀ c₁ : ℕ → E4) (s₀ s₁ : ℕ → ℝ)
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (u w : ℕ → E4 → ℝ) (fOld fNew : E4 → ℝ)
    (oldHoles newHoles : Finset E4) : Prop :=
  let T := fun n (x : E4) => z n + r n • x
  let T₀ := fun x : E4 => z₀ + r₀ • x
  let diffuse := fun (f : E4 → ℝ) => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (f x))
  ∃ (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (S₀ S₁ : FiniteMeasure S4)
    (L₀ L₁ : FiniteMeasure E4),
    StrictMono κ ∧
    (∀ n, (m₀ n : Measure E4) = diffuse (u n) ∧ (m₁ n : Measure E4) = diffuse (w n)) ∧
    (∀ n, (m₀ n).mass = (m₁ n).mass ∧ (m₁ n).mass ≤ Real.toNNReal E) ∧
    Tendsto (fun n => (m₀ (κ n)).map chartZero) atTop (𝓝 S₀) ∧
    Tendsto (fun n => (m₁ (κ n)).map chartZero) atTop (𝓝 S₁) ∧
    S₀.mass = S₁.mass ∧ S₀.mass ≤ Real.toNNReal E ∧
    L₀ = nativeFiniteRead S₀ ∧ L₁ = nativeFiniteRead S₁ ∧
    ((S₀ : Measure S4) univ = (L₀ : Measure E4) univ + (S₀ : Measure S4) {omittedRoundPoint}) ∧
    ((S₁ : Measure S4) univ = (L₁ : Measure E4) univ + (S₁ : Measure S4) {omittedRoundPoint}) ∧
    NativeLocalMassBounds (m₀ ∘ κ) L₀ ∧ NativeLocalMassBounds (m₁ ∘ κ) L₁ ∧
    (L₀ : Measure E4) = diffuse fOld + Measure.sum
      (fun p : (oldHoles : Set E4) => ((L₀ : Measure E4) {p.1}) • Measure.dirac p.1) ∧
    (L₁ : Measure E4) = diffuse fNew + Measure.sum
      (fun p : (newHoles : Set E4) => ((L₁ : Measure E4) {p.1}) • Measure.dirac p.1) ∧
    (∀ p : E4, (0 < (L₁ : Measure E4) {p} ↔ 0 < (L₀ : Measure E4) {T₀ p}) ∧
      (L₁ : Measure E4) {p} = (L₀ : Measure E4) {T₀ p} ∧
      (0 < (L₁ : Measure E4) {p} → p ∈ newHoles ∧ T₀ p ∈ oldHoles)) ∧
    (L₁ : Measure E4) = (L₀ : Measure E4).map (fun x => r₀⁻¹ • (x-z₀)) ∧
    NativePhysicalAtomWindows raw U c₀ c₁ s₀ s₁ T T₀ m₀ m₁ L₀ L₁ κ

private theorem affine_actual_closedBall_image (z p : E4) {r d : ℝ} (hr : 0 < r) :
    (fun x : E4 => z + r • x) '' Metric.closedBall p d =
      Metric.closedBall (z+r • p) (r*d) := by
  let T := actualNativeMatchingAffine z r hr
  have hDist (x y : E4) : dist (T x) (T y) = r * dist x y := by
    change dist (z+r • x) (z+r • y) = _
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, dist_eq_norm]
  change T '' Metric.closedBall p d = _
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change dist (T y) (T p) ≤ r*d
    exact (hDist y p).trans_le (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) hr.le)
  · intro hx
    refine ⟨T.symm x, ?_, T.apply_symm_apply x⟩
    apply Metric.mem_closedBall.mpr
    have h := Metric.mem_closedBall.mp hx
    have hScaled : r * dist (T.symm x) p ≤ r*d := by
      rw [← hDist, T.apply_symm_apply]
      exact h
    by_contra! hgt
    exact (not_lt_of_ge hScaled) (mul_lt_mul_of_pos_left hgt hr)


/-- The original B2804 field identities and open plateau on the same physical sheets
drive the finite atoms. Inputs do not assume either weak limit or any atomic decomposition. -/
theorem actual_native_stage_field_supplies_its_own_affine_atomic_defect
    (E : ℝ) (q raw : ℕ → E4 → ℝ) (U : Set E4)
    (c₀ c₁ : ℕ → E4) (s₀ s₁ : ℕ → ℝ)
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (fOld fNew : E4 → ℝ) (oldHoles newHoles : Finset E4)
    (hUBounded : Bornology.IsBounded U)
    (h₀ : ∀ n, 0 < s₀ n) (h₁ : ∀ n, 0 < s₁ n)
    (hR : ∀ n, 0 < r n) (hR₀ : 0 < r₀)
    (hz : Tendsto z atTop (𝓝 z₀)) (hr : Tendsto r atTop (𝓝 r₀))
    (hq : ∀ n, Integrable (q n) (volume : Measure E4))
    (hqp : ∀ n x, 0 ≤ q n x)
    (hqb : ∀ n, (∫ x, q n x) ≤ E)
    (hqu : ∀ n, EqOn (q n) (raw n) U)
    (hFi : Integrable fOld (volume : Measure E4) ∧ Integrable fNew (volume : Measure E4))
    (hFp : (∀ x, 0 ≤ fOld x) ∧ (∀ x, 0 ≤ fNew x)) :
    let ψ₀ := fun n (x : E4) => c₀ n + s₀ n • x
    let ψ₁ := fun n (x : E4) => c₁ n + s₁ n • x
    let T := fun n (x : E4) => z n + r n • x
    let T₀ := fun x : E4 => z₀ + r₀ • x
    let u := fun n x => (s₀ n)^4 * q n (ψ₀ n x)
    let w := fun n x => (s₁ n)^4 * q n (ψ₁ n x)
    (∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
      dist (T n x) (T₀ x) < ε) →
    (∀ n x, ψ₁ n x = ψ₀ n (T n x) ∧ w n x = (r n)^4 * u n (T n x)) →
    (∀ R : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R, ψ₁ n x ∈ U) →
    OffFiniteNativeMassConvergence oldHoles u fOld →
    OffFiniteNativeMassConvergence newHoles w fNew →
    ActualOriginalCapturedAtomicDefect E raw U c₀ c₁ s₀ s₁ z r z₀ r₀
      u w fOld fNew oldHoles newHoles := by
  classical
  intro ψ₀ ψ₁ F F₀ u w hT hAgree hPl hOff₀ hOff₁
  let μ : Measure E4 := volume
  let T := fun n => actualNativeMatchingAffine (z n) (r n) (hR n)
  let T₀ := actualNativeMatchingAffine z₀ r₀ hR₀
  let Φ₀ := fun n => actualNativeMatchingAffine (c₀ n) (s₀ n) (h₀ n)
  let Φ₁ := fun n => actualNativeMatchingAffine (c₁ n) (s₁ n) (h₁ n)
  have hUi (n : ℕ) : Integrable (u n) μ :=
    actual_native_positive_affine_quartic_density_is_integrable (c₀ n) (s₀ n) (h₀ n) _ (hq n)
  have hWi (n : ℕ) : Integrable (w n) μ :=
    actual_native_positive_affine_quartic_density_is_integrable (c₁ n) (s₁ n) (h₁ n) _ (hq n)
  have hUp (n : ℕ) : 0 ≤ᵐ[μ] u n :=
    Eventually.of_forall fun x => mul_nonneg (pow_nonneg (h₀ n).le _) (hqp n _)
  have hWp (n : ℕ) : 0 ≤ᵐ[μ] w n :=
    Eventually.of_forall fun x => mul_nonneg (pow_nonneg (h₁ n).le _) (hqp n _)
  let m₀ := fun n => nativeFiniteDensity (u n) (hUi n) (hUp n)
  let m₁ := fun n => nativeFiniteDensity (w n) (hWi n) (hWp n)
  have hStage (n : ℕ) (W : Set E4) (hW : MeasurableSet W) :
      (m₁ n : Measure E4) W = (m₀ n : Measure E4) (T n '' W) :=
    nativeFiniteDensity_volume_affine_measure _ _ (hUi n) (hWi n) (hUp n) (hWp n)
      (z n) (r n) (hR n) (fun x => (hAgree n x).2) W hW
  have hEq (n : ℕ) : (m₁ n).mass = (m₀ n).mass := by
    apply ENNReal.coe_inj.mp
    rw [FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass,hStage n _ MeasurableSet.univ,
      image_univ, (T n).surjective.range_eq]
  have h₀b (n : ℕ) : (m₀ n).mass ≤ Real.toNNReal E := by
    have h := actual_closed_native_rank_four_affine_volume_identity (c₀ n) (s₀ n) (h₀ n)
      univ MeasurableSet.univ (q n)
    change (∫ y in Φ₀ n '' univ, q n y) = ∫ x in univ, u n x at h
    rw [image_univ, (Φ₀ n).surjective.range_eq,Measure.restrict_univ] at h
    have hm : (m₀ n : Measure E4) univ = ENNReal.ofReal (∫ x, u n x) := by
      simpa only [Measure.restrict_univ] using
        nativeFiniteDensity_measure (u n) (hUi n) (hUp n) univ MeasurableSet.univ
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_mass, ENNReal.ofNNReal_toNNReal, hm, ← h]
    exact ENNReal.ofReal_le_ofReal (hqb n)
  obtain ⟨κ,S₀,S₁,hκ,hL₀,hL₁,hS,hSb,hLoc₀,hLoc₁,hInfty⟩ :=
    actual_joint_round_finite_mass_subsequence m₀ m₁ (Real.toNNReal E) h₀b hEq
  let L₀ := nativeFiniteRead S₀
  let L₁ := nativeFiniteRead S₁
  have hNear (R ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0:E4) R,
      dist (T (κ n) x) (T₀ x) < ε :=
    hκ.tendsto_atTop.eventually (hT R ε he)
  have hInv (R ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0:E4) R,
      dist ((T (κ n)).symm x) (T₀.symm x) < ε :=
    hκ.tendsto_atTop.eventually
      (inverse_actual_matching_affines_move_uniformly_on_closed_balls z r z₀ r₀ hR hR₀ hz hr R ε he)
  obtain ⟨hMap,hAtoms⟩ :=
    actual_native_affines_transport_the_full_local_defect_measure (m₀ ∘ κ) (m₁ ∘ κ)
      L₀ L₁ (T ∘ κ) T₀ hLoc₀ hLoc₁ hNear hInv (fun n => hStage (κ n))
  have convertRead (a : ℕ → E4 → ℝ) (aI : ∀ n, Integrable (a n) μ)
      (aP : ∀ n, 0 ≤ᵐ[μ] a n) (H : Finset E4) (f : E4 → ℝ)
      (h : OffFiniteNativeMassConvergence H a f) :
      ∀ W : Set E4, IsCompact W → Disjoint W (H : Set E4) →
        Tendsto (fun n => (nativeFiniteDensity (a (κ n)) (aI (κ n)) (aP (κ n)) : Measure E4) W)
          atTop (𝓝 (ENNReal.ofReal (∫ x in W, f x ∂μ))) := by
    intro W hW hH
    have ht := (ENNReal.continuous_ofReal.tendsto _).comp ((h W hW hH).comp hκ.tendsto_atTop)
    simpa only [Function.comp_def, nativeFiniteDensity_measure _ _ _ _ hW.measurableSet] using ht
  obtain ⟨hD₀,hZero₀⟩ := original_finite_punctures_account_for_the_entire_local_measure
    (m₀ ∘ κ) L₀ oldHoles fOld hFi.1 (Eventually.of_forall hFp.1) hLoc₀
    (convertRead u hUi hUp oldHoles fOld hOff₀)
  obtain ⟨hD₁,hZero₁⟩ := original_finite_punctures_account_for_the_entire_local_measure
    (m₁ ∘ κ) L₁ newHoles fNew hFi.2 (Eventually.of_forall hFp.2) hLoc₁
    (convertRead w hWi hWp newHoles fNew hOff₁)
  refine ⟨m₀,m₁,κ,S₀,S₁,L₀,L₁,hκ,fun _ => ⟨rfl,rfl⟩,
    fun n => ⟨(hEq n).symm, (hEq n).trans_le (h₀b n)⟩,
    hL₀,hL₁,hS,hSb,rfl,rfl,hInfty S₀ (by simp),hInfty S₁ (by simp),
    hLoc₀,hLoc₁,hD₀,hD₁,?_,hMap,?_⟩
  · intro p
    refine ⟨?_,hAtoms p,?_⟩
    · change (0 < (L₁ : Measure E4) {p} ↔ 0 < (L₀ : Measure E4) {T₀ p})
      rw [hAtoms p]
    intro hp
    constructor
    · by_contra hn
      exact hp.ne' (hZero₁ p hn)
    · by_contra hn
      exact hp.ne' ((hAtoms p).trans (hZero₀ (T₀ p) hn))
  intro P hPositive
  have hPcompact : IsCompact (P : Set E4) := P.finite_toSet.isCompact
  obtain ⟨R,hRBall⟩ := (hPcompact.cthickening (r := 1)).isBounded.subset_closedBall (0 : E4)
  let good := fun n => ∀ x ∈ Metric.closedBall (0 : E4) R, ψ₁ (κ n) x ∈ U
  have hG : ∀ᶠ n in atTop, good n := hκ.tendsto_atTop.eventually (hPl R)
  obtain ⟨ι,d,hι,hd0,hD,hDis,hTail⟩ :=
    every_finite_true_atom_set_retains_its_full_masses_in_shrinking_windows (m₁ ∘ κ) L₁
      hLoc₁ P hPositive good hG
  let k := κ ∘ ι
  let W := fun n (p : E4) => Metric.closedBall p (d n)
  let phys := fun n (p : E4) =>
    Metric.closedBall (c₁ (k n) + s₁ (k n) • p) (s₁ (k n) * d n)

  have hPhysRad : Tendsto (fun n => s₁ (k n) * d n) atTop (𝓝 0) := by
    obtain ⟨B,hB⟩ := hUBounded.subset_closedBall (0 : E4)
    let e : E4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
    have heNorm : ‖e‖ = 1 := by simp [e]
    have he : e ∈ Metric.closedBall (0 : E4) 1 := by
      simp [Metric.mem_closedBall,dist_zero_right,heNorm]
    have hSample : ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) 1, ψ₁ (k n) x ∈ U :=
      (hκ.comp hι).tendsto_atTop.eventually (hPl 1)
    have hBound : ∀ᶠ n in atTop, s₁ (k n) ≤ 2*B := by
      filter_upwards [hSample] with n hn
      have hE := Metric.mem_closedBall.mp (hB (hn e he))
      have h0 := Metric.mem_closedBall.mp (hB (hn 0 (by simp)))
      have hDist : dist (ψ₁ (k n) e) (ψ₁ (k n) 0) = s₁ (k n) := by
        change dist (c₁ (k n) + s₁ (k n) • e) (c₁ (k n) + s₁ (k n) • 0) = _
        simp [dist_eq_norm, norm_smul, heNorm, Real.norm_eq_abs, abs_of_pos (h₁ (k n))]
      calc
        _ = dist (ψ₁ (k n) e) (ψ₁ (k n) 0) := hDist.symm
        _ ≤ dist (ψ₁ (k n) e) 0 + dist 0 (ψ₁ (k n) 0) := dist_triangle _ _ _
        _ ≤ 2*B := by rw [dist_comm 0 (ψ₁ (k n) 0)]; linarith
    have hUpper : Tendsto (fun n => (2*B)*d n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds.mul hd0 :
        Tendsto (fun n => (2*B)*d n) atTop (𝓝 ((2*B)*0)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall (fun n => mul_nonneg (h₁ (k n)).le (hD n).1.le))
      (hBound.mono (fun n hn => mul_le_mul_of_nonneg_right hn (hD n).1.le))
  have hPhys (n : ℕ) (p : E4) : Φ₁ (k n) '' W n p = phys n p :=
    affine_actual_closedBall_image (c₁ (k n)) p (h₁ (k n))
  have hpU (n : ℕ) (p : E4) (hp : p ∈ P) : phys n p ⊆ U := by
    rw [← hPhys]
    rintro y ⟨x,hx,rfl⟩
    apply (hD n).2.2
    apply hRBall
    exact Metric.cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hp)
      (Metric.closedBall_subset_cthickening_singleton p 1
        (Metric.closedBall_subset_closedBall (hD n).2.1 hx))
  have hRaw (n : ℕ) (p : E4) (hp : p ∈ P) :
      (m₁ (k n) : Measure E4) (W n p) = ENNReal.ofReal (∫ x in phys n p, raw (k n) x) := by
    rw [nativeFiniteDensity_measure _ _ _ _ Metric.isClosed_closedBall.measurableSet]
    have hChange := actual_closed_native_rank_four_affine_volume_identity (c₁ (k n)) (s₁ (k n))
      (h₁ (k n)) (W n p) Metric.isClosed_closedBall.measurableSet (q (k n))
    change (∫ x in Φ₁ (k n) '' W n p, q (k n) x) = ∫ x in W n p, w (k n) x at hChange
    rw [← hChange,hPhys]
    exact congrArg ENNReal.ofReal
      (setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
        (fun x hx => hqu (k n) (hpU n p hp hx)))
  refine ⟨ι,d,hι,hd0,hPhysRad,fun n => ⟨(hD n).1,(hD n).2.1⟩,?_,?_,?_,?_⟩
  · intro n p hp y hy hpy
    change Disjoint (phys n p) (phys n y)
    rw [← hPhys n p, ← hPhys n y]
    exact Set.disjoint_image_of_injective (Φ₁ (k n)).injective (hDis n hp hy hpy)
  · intro n p hp
    refine ⟨hpU n p hp,hPhys n p,?_,(hStage (k n) _ Metric.isClosed_closedBall.measurableSet).symm,
      hRaw n p hp⟩
    rw [Set.image_image]
    change (ψ₀ (k n) ∘ F (k n)) '' W n p = _
    rw [show ψ₀ (k n) ∘ F (k n) = ψ₁ (k n) from funext (fun x => (hAgree (k n) x).1.symm)]
    exact hPhys n p
  · intro p hp
    change Tendsto (fun n => ENNReal.ofReal (∫ x in phys n p, raw (k n) x))
      atTop (𝓝 ((L₁ : Measure E4) {p}))
    exact (hTail p hp).congr (fun n => hRaw n p hp)
  · intro p hp
    change Tendsto (fun n => (m₀ (k n) : Measure E4) (T (k n) '' W n p))
      atTop (𝓝 ((L₀ : Measure E4) {T₀ p}))
    rw [← hAtoms p]
    exact (hTail p hp).congr (fun n =>
      hStage (k n) (W n p) Metric.isClosed_closedBall.measurableSet)

end KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport
