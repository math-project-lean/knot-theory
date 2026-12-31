import KnotHolonomy.ProofExecution20261113.OriginalUnitBallDensityPreservesItsActualCriticalLpSlots
import KnotHolonomy.ProofExecution20261113.OriginalFormLpReadsHaveTheirActualMetricSizes
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalFixedConnectionDilationKeepsItsSmallEnergy

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V Gram)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (originalCurvature dilatedConnection weightedBallVolume curvatureSize originalBallCurvatureEnergy)

abbrev Radius := ↥(Icc (0 : ℝ) 1)
abbrev ClosedBall := Metric.closedBall (0 : E4) 1
abbrev μ : Measure E4 := (volume : Measure E4).restrict (Metric.ball (0 : E4) 1)
abbrev Curvature (p : ℝ≥0∞) := Fin 4 → Fin 4 → Lp V p μ

def radiusZero : Radius := ⟨0, by norm_num⟩

def curvatureAt (A : Fin 4 → E4 → V) (t : Radius) (i j : Fin 4) (x : E4) : V :=
  originalCurvature (dilatedConnection t.val A) i j x

def originalMeasureAt (ρ : E4 → ℝ) (t : Radius) : Measure E4 :=
  weightedBallVolume (fun x : E4 => ρ (t.val • x)) 1

def physicalSizeAt (g : E4 → Gram) (A : Fin 4 → E4 → V) (t : Radius) (x : E4) : ℝ :=
  curvatureSize (fun y : E4 => g (t.val • y)) (dilatedConnection t.val A) x

def readsCurvature {p : ℝ≥0∞} (A : Fin 4 → E4 → V) (t : Radius) (F : Curvature p) : Prop :=
  ∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] curvatureAt A t i j

def ExpectedActualCurvatureDilationContinuousLp : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (U : Set E4) (A : Fin 4 → E4 → V),
    IsOpen U → ClosedBall ⊆ U → (∀ i, ContDiffOn ℝ ∞ (A i) U) →
    ∃ (F₂ : Radius → Curvature 2) (F₃ : Radius → Curvature 3),
      Continuous F₂ ∧ Continuous F₃ ∧ F₂ radiusZero = 0 ∧ F₃ radiusZero = 0 ∧
      ∀ t, readsCurvature A t (F₂ t) ∧ readsCurvature A t (F₃ t)

def ExpectedActualFixedDilationCurvatureCriticalBounds : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (U : Set E4) (A : Fin 4 → E4 → V) (g : E4 → Gram) (ρ : E4 → ℝ),
    IsOpen U → ClosedBall ⊆ U → (∀ i, ContDiffOn ℝ ∞ (A i) U) →
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → ContDiff ℝ ∞ ρ →
    (∀ x ∈ ClosedBall, (g x).PosDef ∧ 0 < ρ x ∧ ρ x = Real.sqrt (g x).det) →
    (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
    ∃ (m M : ℝ) (F₂ : Radius → Curvature 2) (F₃ : Radius → Curvature 3),
      0 < m ∧ 0 ≤ M ∧ (∀ x ∈ ClosedBall, m ≤ ρ x) ∧
      Continuous F₂ ∧ Continuous F₃ ∧ F₂ radiusZero = 0 ∧ F₃ radiusZero = 0 ∧
      ∀ t : Radius,
        readsCurvature A t (F₂ t) ∧ readsCurvature A t (F₃ t) ∧
        (∀ i j, (fun x : E4 => F₂ t i j x) =ᵐ[μ] fun x => F₃ t i j x) ∧
        ∃ (s₂ : Lp ℝ 2 (originalMeasureAt ρ t)) (s₃ : Lp ℝ 3 (originalMeasureAt ρ t)),
          (fun x : E4 => s₂ x) =ᵐ[originalMeasureAt ρ t] physicalSizeAt g A t ∧
          (fun x : E4 => s₃ x) =ᵐ[originalMeasureAt ρ t] physicalSizeAt g A t ∧
          ENNReal.ofReal (‖s₂‖ ^ 2) = originalBallCurvatureEnergy g ρ A t.val ∧
          ‖s₃‖ ≤ M ∧
          ‖F₂ t‖ ≤ 2 * m⁻¹ ^ ((1 / 2 : ℝ)) * ‖s₂‖ ∧
          ‖F₃ t‖ ≤ 2 * m⁻¹ ^ ((1 / 3 : ℝ)) * M ∧
          ∀ ε : ℝ, 0 < ε →
            originalBallCurvatureEnergy g ρ A 1 < ENNReal.ofReal (ε ^ 2) →
            ‖s₂‖ < ε ∧ ‖F₂ t‖ < 2 * m⁻¹ ^ ((1 / 2 : ℝ)) * ε


open private dilation_maps_unitClosed continuousOn_curvature_expression from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000

private theorem compact_closed_ball : IsCompact ClosedBall := isCompact_closedBall _ _

private theorem ae_on_actual_closed_ball : ∀ᵐ x ∂μ, x ∈ ClosedBall :=
  (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx => Metric.ball_subset_closedBall hx

private theorem finite_actual_volume : IsFiniteMeasure μ := by
  constructor
  rw [μ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt compact_closed_ball.measure_lt_top

private theorem curvature_dilation_row
    {U : Set E4} {A : Fin 4 → E4 → V} (hU : IsOpen U)
    (hCU : ClosedBall ⊆ U) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    (t : Radius) {x : E4} (hx : x ∈ ClosedBall) (i j : Fin 4) :
    curvatureAt A t i j x = t.val ^ 2 • originalCurvature A i j (t.val • x) :=
  OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy.the_same_connection_dilation_has_its_actual_curvature_rows
    U A hU hA t.val x (hCU (dilation_maps_unitClosed t.property hx)) i j

private theorem curvature_path_coordinate {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Set E4} {A : Fin 4 → E4 → V} (hU : IsOpen U) (hCU : ClosedBall ⊆ U)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U) (i j : Fin 4) :
    ∃ f : Radius → Lp V p μ, Continuous f ∧ f radiusZero = 0 ∧
      ∀ t, (fun x : E4 => f t x) =ᵐ[μ] curvatureAt A t i j := by
  let _ : IsFiniteMeasure μ := finite_actual_volume
  let K : Set (ℝ × E4) := Icc (0 : ℝ) 1 ×ˢ ClosedBall
  let h (z : ℝ × E4) : V := z.1 ^ 2 • originalCurvature A i j (z.1 • z.2)
  have hK : IsCompact K := isCompact_Icc.prod compact_closed_ball
  have hRow : ContinuousOn (originalCurvature A i j) U :=
    continuousOn_curvature_expression
      OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy.OriginalPairing
      hU hA S4StereographicMetric.basis i j
  have hArg : Continuous (fun z : ℝ × E4 => z.1 • z.2) :=
    continuous_fst.smul continuous_snd
  have hCont : ContinuousOn h K :=
    (continuous_fst.pow 2).continuousOn.smul
      (hRow.comp hArg.continuousOn fun z hz =>
        hCU (dilation_maps_unitClosed hz.1 hz.2))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hCont
  have hMem (t : Radius) : MemLp (curvatureAt A t i j) p μ := by
    have hC : ContinuousOn (fun x : E4 => (t.val, x)) ClosedBall :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hCt : ContinuousOn (curvatureAt A t i j) ClosedBall :=
      (hCont.comp hC (fun _ hx => ⟨t.property, hx⟩)).congr
        (fun _ hx => curvature_dilation_row hU hCU hA t hx i j)
    apply MemLp.of_bound
      (hCt.aestronglyMeasurable_of_subset_isCompact compact_closed_ball
        Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall) B
    filter_upwards [ae_on_actual_closed_ball] with x hx
    rw [curvature_dilation_row hU hCU hA t hx i j]
    exact hB (t.val, x) ⟨t.property, hx⟩
  let f (t : Radius) : Lp V p μ := (hMem t).toLp (curvatureAt A t i j)
  have hRead (t : Radius) : (fun x : E4 => f t x) =ᵐ[μ] curvatureAt A t i j :=
    (hMem t).coeFn_toLp
  refine ⟨f, ?_, ?_, hRead⟩
  · let mass : ℝ≥0∞ := μ univ ^ p.toReal⁻¹
    have hMass : mass ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (measure_ne_top _ _)
    apply Metric.continuous_iff.2
    intro t ε hε
    let δ : ℝ := ε / (mass.toReal + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨r, hr, hNear⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hCont) δ hδ
    refine ⟨r, hr, ?_⟩
    intro s hs
    have hD : ∀ᵐ x ∂μ, ‖curvatureAt A s i j x - curvatureAt A t i j x‖ ≤ δ := by
      filter_upwards [ae_on_actual_closed_ball] with x hx
      have hNear' := hNear (s.val, x) ⟨s.property, hx⟩ (t.val, x) ⟨t.property, hx⟩
        (by simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, ← Subtype.dist_eq] using hs)
      rw [curvature_dilation_row hU hCU hA s hx i j, curvature_dilation_row hU hCU hA t hx i j]
      have hDist : ‖h (s.val, x) - h (t.val, x)‖ < δ := by
        simpa only [dist_eq_norm] using hNear'
      exact hDist.le
    have hLp : eLpNorm (curvatureAt A s i j - curvatureAt A t i j) p μ ≤
        mass * ENNReal.ofReal δ :=
      eLpNorm_le_of_ae_bound ((hMem s).sub (hMem t)).aestronglyMeasurable hD
    calc
      dist (f s) (f t) = (eLpNorm (curvatureAt A s i j - curvatureAt A t i j) p μ).toReal := by
        rw [Lp.dist_edist]
        exact congrArg ENNReal.toReal (Lp.edist_toLp_toLp _ _ (hMem s) (hMem t))
      _ ≤ mass.toReal * δ := by
        simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] using
          ENNReal.toReal_mono (ENNReal.mul_ne_top hMass ENNReal.ofReal_ne_top) hLp
      _ < ε := by
        calc
          mass.toReal * δ < (mass.toReal + 1) * δ :=
            mul_lt_mul_of_pos_right (lt_add_one _) hδ
          _ = ε := by
            dsimp only [δ]
            exact mul_div_cancel₀ _ (by positivity)
  · apply Lp.ext
    filter_upwards [hRead radiusZero, ae_on_actual_closed_ball, Lp.coeFn_zero V p μ] with x hr hx hz
    rw [hr, hz, curvature_dilation_row hU hCU hA radiusZero hx i j]
    simp [radiusZero]

private theorem curvature_path_at_exponent (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {U : Set E4} {A : Fin 4 → E4 → V} (hU : IsOpen U) (hCU : ClosedBall ⊆ U)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U) :
    ∃ F : Radius → Curvature p, Continuous F ∧ F radiusZero = 0 ∧
      ∀ t, readsCurvature A t (F t) := by
  choose f hCont hZero hRead using fun i j : Fin 4 =>
    curvature_path_coordinate (p := p) hU hCU hA i j
  let F (t : Radius) (i j : Fin 4) := f i j t
  refine ⟨F, continuous_pi fun i => continuous_pi fun j => hCont i j, ?_, ?_⟩
  · funext i j
    exact hZero i j
  · intro t i j
    exact hRead i j t

theorem the_same_dilation_curvature_has_its_actual_continuous_lp_path :
    ExpectedActualCurvatureDilationContinuousLp := by
  intro U A hU hCU hA
  obtain ⟨F₂, h₂, hz₂, hr₂⟩ := curvature_path_at_exponent 2 hU hCU hA
  obtain ⟨F₃, h₃, hz₃, hr₃⟩ := curvature_path_at_exponent 3 hU hCU hA
  exact ⟨F₂, F₃, h₂, h₃, hz₂, hz₃, fun t => ⟨hr₂ t, hr₃ t⟩⟩

private theorem inverse_entries_continuous_on_closed_ball
    (g : E4 → Gram) (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef) :
    ContinuousOn (fun x => (g x)⁻¹) ClosedBall := by
  have hG : Continuous g := continuous_pi fun i => continuous_pi fun j => (hg i j).continuous
  intro x hx
  have hDet : (g x).det ≠ 0 := (hPos x hx).det_pos.ne'
  have hReal : ContinuousAt (Ring.inverse : ℝ → ℝ) (g x).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hDet
  exact (continuousAt_matrix_inv (g x) hReal).comp_continuousWithinAt
    hG.continuousAt.continuousWithinAt

private theorem compare_actual_dilation_measure (ρ : E4 → ℝ) (m : ℝ) (hm : 0 < m)
    (hMin : ∀ x ∈ ClosedBall, m ≤ ρ x) (t : Radius) :
    μ ≤ ENNReal.ofReal m⁻¹ • originalMeasureAt ρ t := by
  have hLower : ENNReal.ofReal m • μ ≤ originalMeasureAt ρ t := by
    change ENNReal.ofReal m • μ ≤ μ.withDensity (fun x => ENNReal.ofReal (ρ (t.val • x)))
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_on_actual_closed_ball] with x hx
    exact ENNReal.ofReal_le_ofReal (hMin _ (dilation_maps_unitClosed t.property hx))
  have hinv : ENNReal.ofReal m⁻¹ * ENNReal.ofReal m = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]
  calc
    μ = ENNReal.ofReal m⁻¹ • (ENNReal.ofReal m • μ) := by rw [smul_smul, hinv, one_smul]
    _ ≤ _ := by
      apply Measure.le_iff.2
      intro s hs
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr
      exact Measure.le_iff.mp hLower s hs

private theorem curvature_size_with_original_weight {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 2 ∨ p = 3) (A : Fin 4 → E4 → V) (g : E4 → Gram) (ρ : E4 → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (m : ℝ) (hm : 0 < m) (hMin : ∀ x ∈ ClosedBall, m ≤ ρ x)
    (hInv : ContinuousOn (fun x => (g x)⁻¹) ClosedBall)
    (hClose : ∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ))
    (t : Radius) (F : Curvature p) (hRead : readsCurvature A t F) :
    ∃ s : Lp ℝ p (originalMeasureAt ρ t),
      (fun x : E4 => s x) =ᵐ[originalMeasureAt ρ t] physicalSizeAt g A t ∧
      ‖F‖ ≤ 2 * m⁻¹ ^ (p.toReal)⁻¹ * ‖s‖ := by
  let ν := originalMeasureAt ρ t
  let ρₜ (x : E4) := ρ (t.val • x)
  let H (x : E4) := (g (t.val • x))⁻¹
  have hAC : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hDilation : ContDiff ℝ ∞ (fun x : E4 => t.val • x) :=
    ContDiff.const_smul t.val contDiff_id
  have hρₜ : ContDiff ℝ ∞ ρₜ := hρ.comp hDilation
  have hρPos (x : E4) (hx : x ∈ ClosedBall) : 0 < ρₜ x :=
    hm.trans_le (hMin _ (dilation_maps_unitClosed t.property hx))
  obtain ⟨_, _, _, _, _, hTransport⟩ :=
    OriginalUnitBallDensityPreservesItsActualCriticalLpSlots.the_same_unit_ball_density_preserves_its_actual_critical_lp_slots
      ρₜ hρₜ hρPos
  obtain ⟨T, hTRead, hTInverseRead, _, _⟩ :=
    hTransport V p (hp.imp id (fun h => Or.inl h))
  let w (i j : Fin 4) : Lp V p ν := T.symm (F i j)
  have hWeightedRead : ∀ᵐ x ∂ν, ∀ i j : Fin 4, w i j x = curvatureAt A t i j x :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (hTInverseRead (F i j)).trans (hAC.ae_eq (hRead i j))
  have hContH : ContinuousOn H ClosedBall :=
    hInv.comp (continuous_const_smul t.val).continuousOn (dilation_maps_unitClosed t.property)
  have hH (i j : Fin 4) : AEMeasurable (fun x => H x i j) ν := by
    have hEntry := (continuous_id.matrix_elem i j).comp_continuousOn' hContH
    exact ((hEntry.mono Metric.ball_subset_closedBall).aemeasurable
      Metric.isOpen_ball.measurableSet).mono_ac hAC
  have hNear : ∀ᵐ x ∂ν, ∀ i j : Fin 4, |(H x - 1) i j| ≤ (1 / 128 : ℝ) :=
    hAC.ae_le <| ae_on_actual_closed_ball.mono fun x hx =>
      hClose _ (dilation_maps_unitClosed t.property hx)
  obtain ⟨s, hsRead, hsNorm, _⟩ :=
    OriginalFormLpReadsHaveTheirActualMetricSizes.the_same_actual_metric_two_form_has_its_lp_size
      ν H p hH hNear w
  have hsSame : (fun x : E4 => s x) =ᵐ[ν] physicalSizeAt g A t := by
    filter_upwards [hsRead, hWeightedRead] with x hsr hwr
    rw [hsr]
    have hArray : (fun i j => w i j x) = fun i j => curvatureAt A t i j x := by
      funext i j
      exact hwr i j
    rw [hArray]
    rfl
  have hLower : μ ≤ ENNReal.ofReal m⁻¹ • ν := compare_actual_dilation_measure ρ m hm hMin t
  have hExp : (1 / p).toReal = p.toReal⁻¹ := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, one_div]
  have hScalar (i j : Fin 4) : ‖F i j‖ ≤ m⁻¹ ^ (p.toReal)⁻¹ * ‖w i j‖ := by
    have hReadT := hTRead (T.symm (F i j))
    rw [T.apply_symm_apply] at hReadT
    have hReadW : (fun x : E4 => F i j x) =ᵐ[μ] fun x => w i j x := hReadT
    have hMeasure : eLpNorm (fun x : E4 => w i j x) p μ ≤
        ENNReal.ofReal m⁻¹ ^ p.toReal⁻¹ * eLpNorm (w i j) p ν := by
      simpa only [hExp, ENNReal.smul_def, smul_eq_mul] using
        (eLpNorm_le_of_measure_le_smul hLower (f := fun x : E4 => w i j x) (p := p))
    have hFinite : ENNReal.ofReal m⁻¹ ^ p.toReal⁻¹ * eLpNorm (w i j) p ν ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ENNReal.ofReal_ne_top)
        (Lp.eLpNorm_ne_top (w i j))
    have hLe := ENNReal.toReal_mono hFinite hMeasure
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hm.le)] at hLe
    rw [Lp.norm_def, eLpNorm_congr_ae hReadW]
    exact hLe
  refine ⟨s, hsSame, ?_⟩
  have hTransfer : ‖F‖ ≤ m⁻¹ ^ (p.toReal)⁻¹ * ‖w‖ := by
    have hc : 0 ≤ m⁻¹ ^ (p.toReal)⁻¹ := Real.rpow_nonneg (inv_nonneg.mpr hm.le) _
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).2
    intro i
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).2
    intro j
    exact (hScalar i j).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (w i) j).trans (norm_le_pi_norm w i)) hc)
  calc
    _ ≤ m⁻¹ ^ (p.toReal)⁻¹ * (2 * ‖s‖) :=
      hTransfer.trans (mul_le_mul_of_nonneg_left hsNorm (Real.rpow_nonneg (inv_nonneg.mpr hm.le) _))
    _ = _ := by ring

private theorem two_norm_sq_on_same_measure {ν : Measure E4} (s : Lp ℝ 2 ν)
    {q : E4 → ℝ} (hRead : (fun x : E4 => s x) =ᵐ[ν] q) :
    ENNReal.ofReal (‖s‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (q x ^ 2) ∂ν := by
  calc
    _ = (eLpNorm s 2 ν) ^ 2 := by
      rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top s)]
    _ = ∫⁻ x, ‖s x‖ₑ ^ (2 : ℝ) ∂ν := by
      rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable s)]
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
        (lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := ν) (f := fun x => s x) (by norm_num : (0 : ℝ) < 2)).symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hRead] with x hx
      rw [hx, ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.norm_eq_abs, sq_abs]

theorem the_same_fixed_dilation_curvature_has_its_actual_critical_bounds :
    ExpectedActualFixedDilationCurvatureCriticalBounds := by
  intro U A g ρ hU hCU hA hg hρ hGeometry hClose
  obtain ⟨F₂, F₃, hc₂, hc₃, hz₂, hz₃, hRead⟩ :=
    the_same_dilation_curvature_has_its_actual_continuous_lp_path U A hU hCU hA
  obtain ⟨m, _, hm, _, hBounds, _⟩ :=
    OriginalUnitBallDensityPreservesItsActualCriticalLpSlots.the_same_unit_ball_density_preserves_its_actual_critical_lp_slots.{0}
      ρ hρ (fun x hx => (hGeometry x hx).2.1)
  have hMin : ∀ x ∈ ClosedBall, m ≤ ρ x := fun x hx => (hBounds x hx).1
  have hInv := inverse_entries_continuous_on_closed_ball g hg fun x hx => (hGeometry x hx).1
  have hgU (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => g x i j) U := (hg i j).contDiffOn
  have hGeom (x : E4) (hx : x ∈ ClosedBall) :
      (g x).PosDef ∧ ρ x = Real.sqrt (g x).det := ⟨(hGeometry x hx).1, (hGeometry x hx).2.2⟩
  obtain ⟨hEnergy, M, hM, hL3⟩ :=
    OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy.the_same_fixed_connection_dilation_keeps_its_actual_energy_and_l3_bound
      U A g ρ hU hCU hA hgU hρ.continuous.continuousOn hGeom
  have hNormEnergy (t : Radius) (s : Lp ℝ 2 (originalMeasureAt ρ t))
      (hr : (fun x : E4 => s x) =ᵐ[originalMeasureAt ρ t] physicalSizeAt g A t) :
      ENNReal.ofReal (‖s‖ ^ 2) = originalBallCurvatureEnergy g ρ A t.val := by
    exact (two_norm_sq_on_same_measure s hr).trans (hEnergy t.val t.property)
  have hSizes₂ (t : Radius) :
      ∃ s : Lp ℝ 2 (originalMeasureAt ρ t),
        (fun x : E4 => s x) =ᵐ[originalMeasureAt ρ t] physicalSizeAt g A t ∧
        ‖F₂ t‖ ≤ 2 * m⁻¹ ^ (1 / 2 : ℝ) * ‖s‖ := by
    simpa only [ENNReal.toReal_ofNat, one_div] using
      curvature_size_with_original_weight (p := 2) (Or.inl rfl) A g ρ hρ m hm hMin hInv hClose t
        (F₂ t) (hRead t).1
  have hFinite : originalBallCurvatureEnergy g ρ A 1 < ⊤ := by
    let tOne : Radius := ⟨1, by norm_num⟩
    obtain ⟨s, hs, _⟩ := hSizes₂ tOne
    exact (hNormEnergy tOne s hs) ▸ ENNReal.ofReal_lt_top
  have hSmall :=
    (OriginalFixedConnectionDilationKeepsItsSmallEnergy.the_same_fixed_connection_dilation_keeps_its_small_energy
      U A g ρ hU hCU hA hgU hρ.continuous.continuousOn hGeom hFinite).2.2.2.2
  refine ⟨m, M, F₂, F₃, hm, hM, hMin, hc₂, hc₃, hz₂, hz₃, ?_⟩
  intro t
  obtain ⟨hR₂, hR₃⟩ := hRead t
  refine ⟨hR₂, hR₃, fun i j => (hR₂ i j).trans (hR₃ i j).symm, ?_⟩
  obtain ⟨s₂, hs₂, hNorm₂⟩ := hSizes₂ t
  obtain ⟨s₃, hs₃, hNorm₃⟩ :=
    curvature_size_with_original_weight (p := 3) (Or.inr rfl) A g ρ hρ m hm hMin hInv hClose t
      (F₃ t) hR₃
  have hSize₃ : ‖s₃‖ ≤ M := by
    rw [Lp.norm_def, eLpNorm_congr_ae hs₃]
    exact (hL3 t.val t.property).2
  have hBound₃ : ‖F₃ t‖ ≤ 2 * m⁻¹ ^ (1 / 3 : ℝ) * M := by
    have hNorm₃' : ‖F₃ t‖ ≤ 2 * m⁻¹ ^ (1 / 3 : ℝ) * ‖s₃‖ := by
      simpa only [ENNReal.toReal_ofNat, one_div] using hNorm₃
    exact hNorm₃'.trans (mul_le_mul_of_nonneg_left hSize₃ (by positivity))
  have hEnergy₂ := hNormEnergy t s₂ hs₂
  refine ⟨s₂, s₃, hs₂, hs₃, hEnergy₂, hSize₃, hNorm₂, hBound₃, ?_⟩
  intro ε hε hεEnergy
  have hεAt : ENNReal.ofReal (‖s₂‖ ^ 2) < ENNReal.ofReal (ε ^ 2) := by
    have hεDilation := hSmall ε hε hεEnergy t.val t.property
    exact hEnergy₂.trans (hEnergy t.val t.property).symm ▸ hεDilation
  have hStrict : ‖s₂‖ < ε := by
    by_contra! hn
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hn 2))) hεAt
  exact ⟨hStrict, hNorm₂.trans_lt (mul_lt_mul_of_pos_left hStrict (by positivity))⟩

#print axioms the_same_dilation_curvature_has_its_actual_continuous_lp_path
#print axioms the_same_fixed_dilation_curvature_has_its_actual_critical_bounds

end KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots
