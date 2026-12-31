import KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalLogAnnulusHasItsActualSignedChernSimonsStokes
import KnotHolonomy.ProofExecution20261113.OriginalSelectedAnnularSpheresHaveTheirActualSmallDegreeError
import KnotHolonomy.ProofExecution20261113.OriginalInvertedBubbleHasItsActualVanishingOuterChernPeriod
import KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeGluesItsActualFullTrace

noncomputable section
open Set Filter Metric MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Dots.Development.SphereIntegration (E4)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
open OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod
open OriginalSelectedAnnularSpheresHaveTheirActualSmallDegreeError
open OriginalSamePhysicalLogAnnulusHasItsActualSignedChernSimonsStokes
open OriginalInvertedBubbleHasItsActualVanishingOuterChernPeriod
open scoped ContDiff ENNReal NNReal BigOperators Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

namespace KnotHolonomy.ProofExecution20261113.OriginalInvertedBubbleHasItsActualQuantizedSignedCharge

open private matrixRows dilationRows from
  KnotHolonomy.ProofExecution20261113.OriginalSelectedAnnularSpheresHaveTheirActualSmallDegreeError
open private same_ordinary_physical_cut_limit from
  KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeGluesItsActualFullTrace

private def actualPuncturedBall (s : ℝ) : Set E4 :=
  {x | x ≠ 0 ∧ ‖x‖ < Real.exp s}

private theorem actualPuncturedBall_measurable (s : ℝ) : MeasurableSet (actualPuncturedBall s) :=
  (isOpen_ne : IsOpen {x : E4 | x ≠ 0}).measurableSet.inter
    (measurableSet_lt continuous_norm.measurable measurable_const)

private theorem actual_punctured_ball_is_original_band_ae (l u : ℝ) :
    actualPuncturedBall u \ actualPuncturedBall l =ᵐ[(volume : Measure E4)] sameLogAnnulus 0 l u := by
  have hzero : (volume : Measure E4) (sphere (0 : E4) (Real.exp l)) = 0 :=
    Measure.addHaar_sphere volume 0 (Real.exp l)
  have hne : ∀ᵐ x ∂(volume : Measure E4), x ∉ sphere (0 : E4) (Real.exp l) := by
    apply ae_iff.mpr
    rw [show {x : E4 | ¬ x ∉ sphere (0 : E4) (Real.exp l)} =
      sphere (0 : E4) (Real.exp l) from by
        ext x
        simp only [Set.mem_ofPred_eq, not_not]]
    exact hzero
  filter_upwards [hne] with x hx
  apply propext
  have hs : ‖x‖ ≠ Real.exp l := by
    intro h
    exact hx (mem_sphere_zero_iff_norm.mpr h)
  change ((x ≠ 0 ∧ ‖x‖ < Real.exp u) ∧ ¬(x ≠ 0 ∧ ‖x‖ < Real.exp l)) ↔
    ‖x - 0‖ ∈ Ioo (Real.exp l) (Real.exp u)
  rw [sub_zero]
  constructor
  · rintro ⟨⟨hx0,hu⟩,hl⟩
    refine ⟨lt_of_le_of_ne (le_of_not_gt fun h => hl ⟨hx0,h⟩) hs.symm,hu⟩
  · rintro ⟨hl,hu⟩
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp ((Real.exp_pos _).trans hl).ne'
    exact ⟨⟨hx0,hu⟩,fun h => not_lt_of_ge hl.le h.2⟩

private theorem ballMass_sub_is_original_band {E : E4 → ℝ} {l u : ℝ} (hlu : l < u)
    (hi : IntegrableOn E (actualPuncturedBall u)) :
    (∫ x in actualPuncturedBall u, E x) - (∫ x in actualPuncturedBall l, E x) =
      ∫ x in sameLogAnnulus 0 l u, E x := by
  rw [← setIntegral_congr_set (actual_punctured_ball_is_original_band_ae l u)]
  symm
  exact setIntegral_sdiff (actualPuncturedBall_measurable l) hi fun _ hx =>
    ⟨hx.1,hx.2.trans (Real.exp_lt_exp.mpr hlu)⟩

private theorem actual_same_profile_mass_supplies_every_annular_jump
    (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V)
    (fEnergy : E4 → ℝ) (h : OriginalGlobalRows Av Fglobal)
    (he : ∀ y, coordinateTwoSquare (Fglobal y) = fEnergy y)
    (hf : Integrable fEnergy (volume : Measure E4)) :
    ∀ l u : ℝ, l < u →
      sameLogRead 0 (actualInvertedMatrix Av) u - sameLogRead 0 (actualInvertedMatrix Av) l =
        ((∫ x in actualPuncturedBall u, actualInvertedEnergy Fglobal x) -
          (∫ x in actualPuncturedBall l, actualInvertedEnergy Fglobal x)) / (4 * Real.pi^2) := by
  intro l u hlu
  obtain ⟨hA,hPoint,hMass,_,_,_⟩ :=
    the_same_original_inverted_bubble_has_its_actual_vanishing_outer_chern_period Av Fglobal fEnergy h he hf
  let O : Set E4 := {x | x ≠ 0}
  have hO : IsOpen O := isClosed_singleton.isOpen_compl
  have hSub : sameLogAnnulus 0 (l - 1) (u + 1) ⊆ O := by
    intro x hx
    have hx' : Real.exp (l - 1) < ‖x - 0‖ := hx.1
    rw [sub_zero] at hx'
    exact norm_ne_zero_iff.mp ((Real.exp_pos _).trans hx').ne'
  obtain ⟨_,hRead⟩ := the_same_log_annulus_between_actual_interior_spheres_has_its_signed_stokes
    0 O (actualInvertedMatrix Av) (l - 1) (u + 1) l u hO hA hSub (by linarith) hlu (by linarith)
  have hM := (hMass (Real.exp u)⁻¹ (inv_pos.mpr (Real.exp_pos u))).1
  have hI : IntegrableOn (actualInvertedEnergy Fglobal) (actualPuncturedBall u) := by
    simpa only [actualPuncturedBall, inv_inv] using hM
  rw [hRead, ballMass_sub_is_original_band hlu hI, ← integral_div]
  apply setIntegral_congr_fun
    ((measurableSet_Ioo).preimage (continuous_id.sub continuous_const).norm.measurable)
  intro x hx
  have hx' : Real.exp l < ‖x - 0‖ := hx.1
  rw [sub_zero] at hx'
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp ((Real.exp_pos _).trans hx').ne'
  exact (hPoint x hx0).2


private def actualExterior (r : ℝ) : Set E4 := {x | r < ‖x‖}

private theorem exterior_measurable (r : ℝ) : MeasurableSet (actualExterior r) :=
  measurableSet_lt measurable_const continuous_norm.measurable

private theorem volume_away_from_center : ∀ᵐ x ∂(volume : Measure E4), x ≠ 0 := by
  apply ae_iff.mpr
  rw [show {x : E4 | ¬ x ≠ 0} = ({0} : Set E4) from by ext x; simp]
  exact measure_singleton _

private theorem exterior_integrals_to_whole_volume {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) {f : E4 → ℝ} (hf : Integrable f (volume : Measure E4)) :
    Tendsto (fun n => ∫ x in actualExterior (r n), f x) atTop (𝓝 (∫ x, f x)) := by
  let G (n : ℕ) := (actualExterior (r n)).indicator f
  have hm (n : ℕ) : AEStronglyMeasurable (G n) (volume : Measure E4) :=
    hf.aestronglyMeasurable.indicator (exterior_measurable _)
  have hb (n : ℕ) : ∀ᵐ x ∂(volume : Measure E4), ‖G n x‖ ≤ ‖f x‖ := by
    filter_upwards with x
    by_cases hx : x ∈ actualExterior (r n)
    · rw [show G n x = f x from Set.indicator_of_mem hx f]
    · rw [show G n x = 0 from Set.indicator_of_notMem hx f, norm_zero]
      exact norm_nonneg _
  have ht : ∀ᵐ x ∂(volume : Measure E4), Tendsto (fun n => G n x) atTop (𝓝 (f x)) := by
    filter_upwards [volume_away_from_center] with x hx
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hr.eventually (Iio_mem_nhds (norm_pos_iff.mpr hx))] with n hn
    have hx' : x ∈ actualExterior (r n) := hn
    exact Set.indicator_of_mem hx' f
  have tl := tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) hm hf.norm hb ht
  have eq (n : ℕ) : (∫ x, G n x) = ∫ x in actualExterior (r n), f x :=
    integral_indicator (exterior_measurable _)
  simpa only [eq] using tl

private theorem exterior_integrals_to_zero_volume {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {f : E4 → ℝ} (hf : Integrable f (volume : Measure E4)) :
    Tendsto (fun n => ∫ x in actualExterior (r n), f x) atTop (𝓝 0) := by
  let G (n : ℕ) := (actualExterior (r n)).indicator f
  have hm (n : ℕ) : AEStronglyMeasurable (G n) (volume : Measure E4) :=
    hf.aestronglyMeasurable.indicator (exterior_measurable _)
  have hb (n : ℕ) : ∀ᵐ x ∂(volume : Measure E4), ‖G n x‖ ≤ ‖f x‖ := by
    filter_upwards with x
    by_cases hx : x ∈ actualExterior (r n)
    · rw [show G n x = f x from Set.indicator_of_mem hx f]
    · rw [show G n x = 0 from Set.indicator_of_notMem hx f, norm_zero]
      exact norm_nonneg _
  have ht : ∀ᵐ x ∂(volume : Measure E4), Tendsto (fun n => G n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards with x
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [tendsto_atTop.1 hr ‖x‖] with n hn
    have hx : x ∉ actualExterior (r n) := not_lt_of_ge hn
    exact Set.indicator_of_notMem hx f
  have tl := tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) hm hf.norm hb ht
  have eq (n : ℕ) : (∫ x, G n x) = ∫ x in actualExterior (r n), f x :=
    integral_indicator (exterior_measurable _)
  simpa only [eq, integral_zero] using tl

private theorem eventual_integer_constant_of_real_limit {z : ℕ → ℤ} {c : ℝ}
    (hz : Tendsto (fun n => (z n : ℝ)) atTop (𝓝 c)) :
    ∃ k : ℤ, (k : ℝ) = c ∧ ∀ᶠ n in atTop, z n = k := by
  have hn : ∀ᶠ n in atTop, (z n : ℝ) ∈ ball c (1/3) :=
    hz.eventually (ball_mem_nhds c (by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hn
  have hseparate (a b : ℤ) (hab : |(a : ℝ) - (b : ℝ)| < 1) : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have hi : a + 1 ≤ b := by omega
      have hh : (a : ℝ) + 1 ≤ b := by exact_mod_cast hi
      rw [abs_of_nonpos (by linarith)] at hab
      linarith
    · have hi : b + 1 ≤ a := by omega
      have hh : (b : ℝ) + 1 ≤ a := by exact_mod_cast hi
      rw [abs_of_nonneg (by linarith)] at hab
      linarith
  have he : ∀ᶠ n in atTop, z n = z N := by
    apply eventually_atTop.2
    refine ⟨N,?_⟩
    intro n hn
    apply hseparate
    have hd := dist_triangle (z n : ℝ) c (z N : ℝ)
    rw [dist_comm c (z N : ℝ)] at hd
    have h1 := mem_ball.mp (hN n hn)
    have h2 := mem_ball.mp (hN N le_rfl)
    rw [← Real.dist_eq]
    linarith
  have e (n : ℕ) (h : z n = z N) : (z n : ℝ) = (z N : ℝ) := by exact_mod_cast h
  have hEq : (fun n => (z n : ℝ)) =ᶠ[atTop] (fun _ : ℕ => (z N : ℝ)) := he.mono e
  have hconst : Tendsto (fun n => (z n : ℝ)) atTop (𝓝 (z N : ℝ)) :=
    tendsto_const_nhds.congr' hEq.symm
  exact ⟨z N, tendsto_nhds_unique hconst hz, he⟩
private theorem actual_fixed_profile_normalization_and_charge_formula
    (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V)
    (fEnergy : E4 → ℝ) (h : OriginalGlobalRows Av Fglobal)
    (he : ∀ y, coordinateTwoSquare (Fglobal y) = fEnergy y)
    (hf : Integrable fEnergy (volume : Measure E4)) :
    ∀ s : ℝ, sameLogRead 0 (actualInvertedMatrix Av) s =
      ((∫ x in actualPuncturedBall s, actualInvertedEnergy Fglobal x) - ∫ x, fEnergy x) /
        (4 * Real.pi^2) := by
  obtain ⟨_,_,hMass,_,_,hOuter⟩ :=
    the_same_original_inverted_bubble_has_its_actual_vanishing_outer_chern_period Av Fglobal fEnergy h he hf
  let C : ℝ → ℝ := sameLogRead 0 (actualInvertedMatrix Av)
  let M (s : ℝ) : ℝ := ∫ x in actualPuncturedBall s, actualInvertedEnergy Fglobal x
  let D : ℝ := 4 * Real.pi^2
  let total : ℝ := ∫ x, fEnergy x
  let cst : ℝ := C 0 - M 0 / D
  have hJ (a b : ℝ) (hab : a < b) : C b - C a = M b / D - M a / D := by
    rw [← sub_div]
    exact actual_same_profile_mass_supplies_every_annular_jump Av Fglobal fEnergy h he hf a b hab
  have hC (s : ℝ) : C s = cst + M s / D := by
    let u := max s 0 + 1
    have h1 : s < u := (le_max_left s 0).trans_lt (lt_add_one _)
    have h2 : 0 < u := (le_max_right s 0).trans_lt (lt_add_one _)
    dsimp only [cst]
    linarith only [hJ s u h1,hJ 0 u h2]
  have hExt (s : ℝ) : M s = ∫ x in actualExterior (Real.exp s)⁻¹, fEnergy x := by
    have p := (hMass (Real.exp s)⁻¹ (inv_pos.mpr (Real.exp_pos s))).2
    simpa only [M,actualPuncturedBall,actualExterior,inv_inv] using p
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRadius : Tendsto (fun n : ℕ => (Real.exp (n : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop).comp hn
  have hMlim : Tendsto (fun n : ℕ => M n) atTop (𝓝 total) :=
    (exterior_integrals_to_whole_volume hRadius hf).congr'
      (Filter.Eventually.of_forall fun n => (hExt n).symm)
  have hClim : Tendsto (fun n : ℕ => C n) atTop (𝓝 0) := hOuter.comp hn
  have hOther : Tendsto (fun n : ℕ => C n) atTop (𝓝 (cst + total / D)) :=
    (tendsto_const_nhds.add (hMlim.div_const D)).congr'
      (Filter.Eventually.of_forall fun n => (hC n).symm)
  have hz : cst + total / D = 0 := tendsto_nhds_unique hOther hClim
  intro s
  change C s = (M s - total) / D
  rw [hC, sub_div]
  linarith only [hz]

private theorem original_degree_error_tends_to_zero {read : ℕ → ℝ} {k : ℕ → ℤ} {K : ℝ}
    (hsmall : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N : ℕ, ∀ l, N ≤ l →
      |read l - (k l : ℝ)| ≤ K * ε ^ 2) :
    Tendsto (fun l => read l - (k l : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro δ hδ
  let M : ℝ := |K| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hKM : K ≤ M := (le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)
  let ε : ℝ := min 1 (δ / (M + 1))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεD : ε ≤ δ / (M + 1) := min_le_right _ _
  have hD : (M + 1) * ε ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < M + 1)).mp hεD
  have hp : ε ^ 2 ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
  have hεK : K * ε ^ 2 < δ := calc
    _ ≤ M * ε ^ 2 := mul_le_mul_of_nonneg_right hKM (sq_nonneg _)
    _ ≤ M * ε := mul_le_mul_of_nonneg_left hp hM.le
    _ < (M + 1) * ε := by nlinarith
    _ ≤ δ := hD
  obtain ⟨N,hN⟩ := hsmall ε hε hε₁
  filter_upwards [eventually_ge_atTop N] with l hl
  rw [Real.dist_eq,sub_zero]
  exact (hN l hl).trans_lt hεK

private theorem reciprocal_actual_log_cuts_tends_to_infinity {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 0)) (he : ∀ᶠ n in atTop, 0 < ρ n) :
    Tendsto (fun n => (Real.exp (Real.log (ρ n)))⁻¹) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro q
  let δ : ℝ := (max q 0 + 1)⁻¹
  have hd : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hρ.eventually (Iio_mem_nhds hd), he] with n hn hp
  have h' : max q 0 + 1 < (ρ n)⁻¹ := by
    simpa only [δ,inv_inv] using (inv_lt_inv₀ hd hp).mpr hn
  rw [Real.exp_log hp]
  exact (le_max_left q 0).trans ((le_add_of_nonneg_right zero_le_one).trans h'.le)

def ExpectedWholeB2776 : Prop :=
  ∀ (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V) (fEnergy : E4 → ℝ)
    (R : ℝ) (N₀ NGlue : ℕ) (idx : ℕ → ℕ) (rcut : ℕ → ℝ)
    (aAnn : ℕ → Fin 4 → E4 → V) (gauge : ℕ → E4 → SU2),
    let B := actualInvertedPotential Av
    let baseRadius := fun l : ℕ => R / (2 : ℝ) ^ (N₀ + idx l + 2)
    let total : ℝ := ∫ x, fEnergy x
    OriginalGlobalRows Av Fglobal →
    (∀ y, coordinateTwoSquare (Fglobal y) = fEnergy y) →
    Integrable fEnergy (volume : Measure E4) → 0 < R → StrictMono idx →
    (∀ l, NGlue ≤ l → (5/8 : ℝ) < rcut l ∧ rcut l < (7/8 : ℝ)) →
    B2764SelectedSequenceClause NGlue rcut baseRadius B aAnn gauge →
    ∃ (degree : ℕ → ℤ) (k : ℤ),
      (∀ l, NGlue ≤ l → ActualSignedSelectedDegree (dilationRows B (baseRadius l))
        (aAnn l) (gauge l) (rcut l) (degree l)) ∧
      (∃ N : ℕ, NGlue ≤ N ∧ ∀ l, N ≤ l → degree l = k) ∧
      (∀ s : ℝ, sameLogRead 0 (actualInvertedMatrix Av) s - (k : ℝ) =
        (∫ x in actualPuncturedBall s, actualInvertedEnergy Fglobal x) / (4 * Real.pi^2)) ∧
      total / (4 * Real.pi^2) = -(k : ℝ) ∧
      (0 < total → 4 * Real.pi^2 ≤ total ∧ k < 0)

theorem the_same_original_profile_has_its_stable_selected_degree_and_quantized_signed_charge :
    ExpectedWholeB2776 := by
  intro Av Fglobal fEnergy R N₀ NGlue idx rcut aAnn gauge B baseRadius total h he hf hR ht hcut hselected
  let ρ : ℕ → ℝ := fun l => baseRadius l * rcut l
  let CS : ℕ → ℝ := fun l => ambientConnNativeRead 0 (ρ l) (matrixRows B)
  let D : ℝ := 4 * Real.pi^2
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨degree,hDegree,hNear⟩ := hselected
  have hT : StrictMono (fun l : ℕ => N₀ + idx l + 2) := by
    intro i j hij
    change N₀ + idx i + 2 < N₀ + idx j + 2
    have hij' := ht hij
    omega
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    exact same_ordinary_physical_cut_limit R (fun l => N₀ + idx l + 2) hT rcut NGlue hR
      (fun l hl => ⟨(by norm_num : (0 : ℝ) < 5/8).trans (hcut l hl).1,
        ((hcut l hl).2.trans (by norm_num : (7/8 : ℝ) < 5/4)).le⟩)
  have hρp : ∀ᶠ l in atTop, 0 < ρ l :=
    (eventually_ge_atTop NGlue).mono fun l hl => (hDegree l hl).1
  have hInfty := reciprocal_actual_log_cuts_tends_to_infinity hρ hρp
  obtain ⟨_,_,hMass,_,_,_⟩ :=
    the_same_original_inverted_bubble_has_its_actual_vanishing_outer_chern_period Av Fglobal fEnergy h he hf
  let M (l : ℕ) : ℝ := ∫ x in actualPuncturedBall (Real.log (ρ l)), actualInvertedEnergy Fglobal x
  have hm (l : ℕ) :
      M l = ∫ x in actualExterior ((Real.exp (Real.log (ρ l)))⁻¹), fEnergy x := by
    have hh := (hMass (Real.exp (Real.log (ρ l)))⁻¹ (inv_pos.mpr (Real.exp_pos _))).2
    simpa only [M,actualPuncturedBall,actualExterior,inv_inv] using hh
  have hMLim : Tendsto M atTop (𝓝 0) :=
    (exterior_integrals_to_zero_volume hInfty hf).congr' (Filter.Eventually.of_forall fun l => (hm l).symm)
  have hfml := actual_fixed_profile_normalization_and_charge_formula Av Fglobal fEnergy h he hf
  have hActual : ∀ᶠ l in atTop, (M l - total) / D = CS l := by
    filter_upwards [hρp] with l hl
    have eq := hfml (Real.log (ρ l))
    rw [sameLogRead,Real.exp_log hl] at eq
    exact eq.symm
  have hCS : Tendsto CS atTop (𝓝 (-total / D)) := by
    have a : Tendsto (fun l => (M l - total) / D) atTop (𝓝 ((0-total)/D)) :=
      (hMLim.sub_const total).div_const D
    simpa only [zero_sub] using a.congr' hActual
  have hSmall := original_degree_error_tends_to_zero (read := CS) (k := degree)
    (fun ε hε h1 => by
      obtain ⟨N,_,hN⟩ := hNear ε hε h1
      exact ⟨N,hN⟩)
  have hEq : (fun l => CS l - (CS l - (degree l : ℝ))) =ᶠ[atTop] (fun l => (degree l : ℝ)) :=
    Filter.Eventually.of_forall fun l => by ring
  have hd : Tendsto (fun l => (degree l : ℝ)) atTop (𝓝 (-total/D)) := by
    simpa only [sub_zero] using (hCS.sub hSmall).congr' hEq
  obtain ⟨k,hk,hStable⟩ := eventual_integer_constant_of_real_limit hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 hStable
  have hq : total / D = -(k : ℝ) := by
    rw [hk,neg_div,neg_neg]
  refine ⟨degree,k,fun l hl => (hDegree l hl).2.1,
    ⟨max NGlue N,le_max_left _ _,fun l hl => hN l ((le_max_right _ _).trans hl)⟩,?_,hq,?_⟩
  · intro s
    rw [hfml s,sub_div]
    change _ - total / D - (k : ℝ) = _
    rw [hq]
    ring
  · intro htotal
    have hKreal : (k : ℝ) < 0 := by
      rw [hk,neg_div]
      exact neg_neg_of_pos (div_pos htotal hD)
    have hKint : k < 0 := by exact_mod_cast hKreal
    have hstep : (1 : ℤ) ≤ -k := by omega
    have hstepR : (1 : ℝ) ≤ -(k : ℝ) := by exact_mod_cast hstep
    have hdd : D ≤ total := by
      have hn : 1 ≤ total / D := hq.symm ▸ hstepR
      simpa only [one_mul] using (le_div_iff₀ hD).mp hn
    exact ⟨hdd,hKint⟩


open Lean in
run_cmd do
  let env ← getEnv
  let root := ``the_same_original_profile_has_its_stable_selected_degree_and_quantized_signed_charge
  let std := #[``Classical.choice, ``Quot.sound, ``propext]
  let some d := env.find? root | throwError "missing B2776 whole kernel type"
  let some v := d.value? (allowOpaque := true) | throwError "missing B2776 whole kernel proof"
  let ax ← collectAxioms root
  unless d.isTheorem && d.levelParams.isEmpty && d.type == .const ``ExpectedWholeB2776 [] &&
      !d.type.hasSorry && !v.hasSorry && !v.hasMVar &&
      std.all ax.contains && ax.all std.contains && !(← getOptions).getBool `debug.skipKernelTC false do
    throwError "bad B2776 whole source or recursive axioms: {ax}"
  for (role,consumer,parent,origin) in #[
      ("SAME_PHYSICAL_SIGNED_STOKES", ``actual_same_profile_mass_supplies_every_annular_jump,
       ``the_same_log_annulus_between_actual_interior_spheres_has_its_signed_stokes,
       `KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalLogAnnulusHasItsActualSignedChernSimonsStokes),
      ("SAME_INVERTED_CURVATURE_NORMALIZATION_AND_MASS", ``actual_same_profile_mass_supplies_every_annular_jump,
       ``the_same_original_inverted_bubble_has_its_actual_vanishing_outer_chern_period,
       `KnotHolonomy.ProofExecution20261113.OriginalInvertedBubbleHasItsActualVanishingOuterChernPeriod),
      ("SAME_OUTER_ZERO", ``actual_fixed_profile_normalization_and_charge_formula,
       ``the_same_original_inverted_bubble_has_its_actual_vanishing_outer_chern_period,
       `KnotHolonomy.ProofExecution20261113.OriginalInvertedBubbleHasItsActualVanishingOuterChernPeriod),
      ("ORIGINAL_DYADIC_PHYSICAL_SELECTED_RADII", root,
       ``same_ordinary_physical_cut_limit,
       `KnotHolonomy.ProofExecution20261113.OriginalSmallAnnularGaugeGluesItsActualFullTrace),
      ("EXACT_SELECTED_SOURCE_TYPE_REUSE", ``ExpectedWholeB2776,
       ``B2764SelectedSequenceClause,
       `KnotHolonomy.ProofExecution20261113.OriginalSelectedAnnularSpheresHaveTheirActualSmallDegreeError)] do
    unless (env.getModuleIdxFor? parent).map (fun i => env.header.moduleNames[i]!) == some origin do
      throwError "B2776 mismatched original provider {role} ({parent})"
    let some c := env.find? consumer | throwError "missing actual B2776 consumer"
    let some w := c.value? (allowOpaque := true) | throwError "missing actual B2776 consumer value"
    let p ← IO.mkRef (#[] : Array Nat)
    let scan : BaseIO Unit := w.forEach fun e => do
      if e.isApp && e.getAppFn.isConstOf parent then p.modify (·.push e.getAppNumArgs)
    liftM scan
    let occ ← p.get
    let argc := occ.foldl max 0
    unless argc > 0 do throwError "missing B2776 original applied head {role}"
    logInfo m!"B2776_ACTUAL_CALL {parent} origin={origin} role={role} max_argc={argc} count_at_max={(occ.filter (· == argc)).size}"
  logInfo "B2776_ORIGINAL_SAME_PROFILE_SIGNED_QUANTIZATION_STD3"

end KnotHolonomy.ProofExecution20261113.OriginalInvertedBubbleHasItsActualQuantizedSignedCharge
