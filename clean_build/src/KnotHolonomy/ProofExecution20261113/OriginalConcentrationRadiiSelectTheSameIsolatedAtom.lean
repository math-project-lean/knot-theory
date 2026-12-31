import KnotHolonomy.ProofExecution20261113.OriginalCurvatureConcentrationSelectsItsFirstMassRadius

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalConcentrationRadiiSelectTheSameIsolatedAtom

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B939:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B933_PARENT"

private abbrev X := S4StereographicMetric.E4

private theorem finite_atoms_bound (ν : Measure X) [IsFiniteMeasure ν] (α : ℝ) (s : Finset X)
    (h : ∀ x ∈ s, ENNReal.ofReal α ≤ ν {x}) :
    (s.card : ℝ) * α ≤ (ν univ).toReal := by
  calc
    (s.card : ℝ) * α = ∑ _x ∈ s, α := by simp
    _ ≤ ∑ x ∈ s, ν.real {x} :=
      Finset.sum_le_sum (fun x hx => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).mp (h x hx))
    _ = ν.real (s : Set X) := sum_measureReal_singleton s
    _ ≤ (ν univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (subset_univ _))

private theorem large_atoms (ν : Measure X) [IsFiniteMeasure ν] {α : ℝ} (hα : 0 < α) :
    let Z := {x : X | ENNReal.ofReal α ≤ ν {x}}
    Z.Finite ∧ (Z.ncard : ℝ) * α ≤ (ν univ).toReal := by
  intro Z
  have hZ : Z.Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt ((ν univ).toReal / α)
    have hInfinite : Z.Infinite := hinf
    obtain ⟨s, hs, hcard⟩ := hInfinite.exists_subset_card_eq n
    have hBound := finite_atoms_bound ν α s (fun x hx => hs hx)
    rw [hcard] at hBound
    exact (not_le_of_gt ((div_lt_iff₀ hα).mp hn)) hBound
  refine ⟨hZ, ?_⟩
  have hb := finite_atoms_bound ν α hZ.toFinset (fun x hx => hZ.mem_toFinset.mp hx)
  simpa [Set.ncard_eq_toFinset_card Z hZ] using hb

private theorem isolate_atom {Z U : Set X} (hZ : Z.Finite) (hU : IsOpen U)
    {x₀ : X} (hx₀ : x₀ ∈ Z) (hxU : x₀ ∈ U) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ Metric.closedBall x₀ (2 * r) ⊆ U ∧
      Z ∩ Metric.closedBall x₀ r = {x₀} := by
  have hOpen : IsOpen (U ∩ (Z \ {x₀})ᶜ) :=
    hU.inter (hZ.sdiff : (Z \ {x₀}).Finite).isClosed.isOpen_compl
  have hxOpen : x₀ ∈ U ∩ (Z \ {x₀})ᶜ := ⟨hxU, by simp⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hOpen x₀ hxOpen
  let r := min R (δ / 3)
  have hr : 0 < r := lt_min hR (by positivity)
  have hrδ : r ≤ δ / 3 := min_le_right _ _
  have h2r : Metric.closedBall x₀ (2 * r) ⊆ U ∩ (Z \ {x₀})ᶜ :=
    (Metric.closedBall_subset_ball (show 2 * r < δ by linarith)).trans hδU
  refine ⟨r, hr, min_le_left _ _, fun x hx => (h2r hx).1, ?_⟩
  apply le_antisymm
  · intro x hx
    have hx2 : x ∈ Metric.closedBall x₀ (2 * r) :=
      Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r) hx.2
    by_contra hxNot
    exact (h2r hx2).2 ⟨hx.1, hxNot⟩
  · intro x hx
    have hEq : x = x₀ := hx
    subst x
    exact ⟨hx₀, Metric.mem_closedBall_self hr.le⟩

private def plateauValue (z : X) (δ : ℝ) (x : X) : ℝ :=
  max 0 (min 1 (2 - 2 * dist x z / δ))

private theorem plateau_nonneg (z : X) (δ : ℝ) (x : X) : 0 ≤ plateauValue z δ x :=
  le_max_left _ _

private theorem plateau_le_one (z : X) (δ : ℝ) (x : X) : plateauValue z δ x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private def plateau (z : X) (δ : ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨plateauValue z δ, continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_const.mul (continuous_id.dist continuous_const)).div_const δ)))⟩
    1 (fun x y => by
      rw [Real.dist_eq, abs_le]
      change -(1 : ℝ) ≤ plateauValue z δ x - plateauValue z δ y ∧
        plateauValue z δ x - plateauValue z δ y ≤ 1
      constructor <;> linarith [plateau_nonneg z δ x, plateau_nonneg z δ y,
        plateau_le_one z δ x, plateau_le_one z δ y])

private theorem plateau_one {z x : X} {δ : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Metric.closedBall z (δ / 2)) : plateau z δ x = 1 := by
  have hd := Metric.mem_closedBall.mp hx
  have hdiv : 2 * dist x z / δ ≤ 1 := (div_le_iff₀ hδ).2 (by linarith)
  change max 0 (min 1 (2 - 2 * dist x z / δ)) = 1
  rw [min_eq_left (by linarith : 1 ≤ 2 - 2 * dist x z / δ)]
  norm_num

private theorem plateau_zero {z x : X} {δ : ℝ} (hδ : 0 < δ)
    (hx : x ∉ Metric.closedBall z δ) : plateau z δ x = 0 := by
  have hd : δ < dist x z := lt_of_not_ge (fun h => hx (Metric.mem_closedBall.mpr h))
  have hdiv : 2 ≤ 2 * dist x z / δ := (le_div_iff₀ hδ).2 (by linarith)
  change max 0 (min 1 (2 - 2 * dist x z / δ)) = 0
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hdiv))

private theorem plateau_integrable (μ : Measure X) [IsFiniteMeasure μ] (z : X) (δ : ℝ) :
    Integrable (fun x => plateau z δ x) μ := by
  apply (integrable_const (1 : ℝ)).mono' (plateau z δ).continuous.measurable.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  change ‖plateauValue z δ x‖ ≤ 1
  rw [Real.norm_of_nonneg (plateau_nonneg z δ x)]
  exact plateau_le_one z δ x

private theorem plateau_mass_lower (μ : Measure X) [IsFiniteMeasure μ] {z : X} {δ : ℝ} (hδ : 0 < δ)
    {B : Set X} (hB : MeasurableSet B) (hSub : B ⊆ Metric.closedBall z (δ / 2)) :
    (μ B).toReal ≤ ∫ x, plateau z δ x ∂μ := by
  change μ.real B ≤ ∫ x, plateau z δ x ∂μ
  rw [← integral_indicator_one hB]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hB) (plateau_integrable μ z δ) (fun x => ?_)
  by_cases hx : x ∈ B
  · simp [hx, plateau_one hδ (hSub hx)]
  · rw [Set.indicator_of_notMem hx]
    exact plateau_nonneg z δ x

private theorem plateau_mass_upper (μ : Measure X) [IsFiniteMeasure μ] {z : X} {δ : ℝ} (hδ : 0 < δ) :
    (∫ x, plateau z δ x ∂μ) ≤ (μ (Metric.closedBall z δ)).toReal := by
  have hB := Metric.isClosed_closedBall (x := z) (ε := δ) |>.measurableSet
  change (∫ x, plateau z δ x ∂μ) ≤ μ.real (Metric.closedBall z δ)
  rw [← integral_indicator_one hB]
  refine integral_mono (plateau_integrable μ z δ) ((integrable_const (1 : ℝ)).indicator hB) (fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall z δ
  · rw [Set.indicator_of_mem hx]
    exact plateau_le_one z δ x
  · rw [Set.indicator_of_notMem hx, plateau_zero hδ hx]

private theorem closed_ball_mass_at_limit (μ : ℕ → Measure X) (hμ : ∀ n, IsFiniteMeasure (μ n))
    (ν : Measure X) [IsFiniteMeasure ν]
    (hWeak : ∀ φ : X →ᵇ ℝ, Tendsto (fun n => ∫ x, φ x ∂μ n) atTop (𝓝 (∫ x, φ x ∂ν)))
    {y : ℕ → X} {ρ : ℕ → ℝ} {z : X} {α : ℝ} (hα : 0 ≤ α)
    (hy : Tendsto y atTop (𝓝 z)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hMass : ∀ n, μ n (Metric.closedBall (y n) (ρ n)) = ENNReal.ofReal α)
    {δ : ℝ} (hδ : 0 < δ) : ENNReal.ofReal α ≤ ν (Metric.closedBall z δ) := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).mpr
  refine (ge_of_tendsto (hWeak (plateau z δ)) ?_).trans (plateau_mass_upper ν hδ)
  have hδ4 : 0 < δ / 4 := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp hy) (δ / 4) hδ4,
    (Metric.tendsto_nhds.mp hρ) (δ / 4) hδ4] with n hY hR
  have hR' : ρ n < δ / 4 := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hR)
  have hSub : Metric.closedBall (y n) (ρ n) ⊆ Metric.closedBall z (δ / 2) := by
    intro x hx
    have ht := (dist_triangle x (y n) z).trans (add_le_add (Metric.mem_closedBall.mp hx) (le_refl (dist (y n) z)))
    exact Metric.mem_closedBall.mpr (ht.trans (by linarith))
  let _ : IsFiniteMeasure (μ n) := hμ n
  have hProbe := plateau_mass_lower (μ n) hδ Metric.isClosed_closedBall.measurableSet hSub
  rwa [hMass n, ENNReal.toReal_ofReal hα] at hProbe

private theorem atom_of_closed_balls (ν : Measure X) [IsFiniteMeasure ν] (z : X) {a : ℝ≥0∞}
    (hBalls : ∀ δ : ℝ, 0 < δ → a ≤ ν (Metric.closedBall z δ)) : a ≤ ν {z} := by
  let rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let D (n : ℕ) := Metric.closedBall z (rad n)
  have hRadPos (n : ℕ) : 0 < rad n := by dsimp [rad]; positivity
  have hAnti : Antitone D := by
    intro i j hij
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact Metric.closedBall_subset_closedBall (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hRad : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hInter : (⋂ n, D n) = {z} := by
    ext x
    constructor
    · intro hx
      have hxd (n : ℕ) : dist x z ≤ rad n := Metric.mem_closedBall.mp (mem_iInter.mp hx n)
      exact Set.mem_singleton_iff.mpr <|
        dist_eq_zero.mp (le_antisymm (ge_of_tendsto' hRad hxd) dist_nonneg)
    · intro hx
      have hx' : x = z := hx
      subst x
      exact mem_iInter.mpr (fun n => Metric.mem_closedBall_self (hRadPos n).le)
  have hMeasure : Tendsto (ν ∘ D) atTop (𝓝 (ν (⋂ n, D n))) :=
    tendsto_measure_iInter_atTop (fun _ => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
      hAnti ⟨0, measure_ne_top ν _⟩
  rw [← hInter]
  exact ge_of_tendsto' hMeasure (fun n => hBalls _ (hRadPos n))

private theorem atom_at_limit (μ : ℕ → Measure X) (hμ : ∀ n, IsFiniteMeasure (μ n))
    (ν : Measure X) [IsFiniteMeasure ν]
    (hWeak : ∀ φ : X →ᵇ ℝ, Tendsto (fun n => ∫ x, φ x ∂μ n) atTop (𝓝 (∫ x, φ x ∂ν)))
    {y : ℕ → X} {ρ : ℕ → ℝ} {z : X} {α : ℝ} (hα : 0 ≤ α)
    (hy : Tendsto y atTop (𝓝 z)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hMass : ∀ n, μ n (Metric.closedBall (y n) (ρ n)) = ENNReal.ofReal α) :
    ENNReal.ofReal α ≤ ν {z} :=
  atom_of_closed_balls ν z (fun _ hδ => closed_ball_mass_at_limit μ hμ ν hWeak hα hy hρ hMass hδ)

run_cmd recordBoundary "FINITE_LARGE_ATOMS_AND_LIMIT_OF_CENTERS"

theorem the_original_first_positive_mass_radii_converge_to_the_same_concentration_atom :
let E4 := S4StereographicMetric.E4;
  let μ := fun (e : ℕ → E4 → ℝ) n =>
    (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x));
  ∀ (e : ℕ → E4 → ℝ),
    (∀ n, Integrable (e n) (volume : Measure E4)) →
    (∀ n x, 0 ≤ e n x) →
    ∀ (ν : Measure E4), IsFiniteMeasure ν →
      (∀ φ : E4 →ᵇ ℝ,
        Tendsto (fun n => ∫ x, φ x ∂(μ e n)) atTop (𝓝 (∫ x, φ x ∂ν))) →
      ∀ (U : Set E4) (x₀ : E4) (α R : ℝ),
        IsOpen U → x₀ ∈ U → 0 < α → α < (ν {x₀}).toReal → 0 < R →
        let Z := {x : E4 | ENNReal.ofReal α ≤ ν {x}};
        Z.Finite ∧ (Z.ncard : ℝ) * α ≤ (ν Set.univ).toReal ∧
        ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ Metric.closedBall x₀ (2*r) ⊆ U ∧
          Z ∩ Metric.closedBall x₀ r = {x₀} ∧
          ∃ (N : ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ),
            Tendsto y atTop (𝓝 x₀) ∧ Tendsto ρ atTop (𝓝 0) ∧
            ∀ n, y n ∈ Metric.closedBall x₀ r ∧ 0 < ρ n ∧ ρ n ≤ r ∧
              Metric.closedBall (y n) (ρ n) ⊆ U ∧
              μ e (n+N) (Metric.ball (y n) (ρ n)) = ENNReal.ofReal α ∧
              μ e (n+N) (Metric.closedBall (y n) (ρ n)) = ENNReal.ofReal α ∧
              (∫ x in Metric.ball (y n) (ρ n), e (n+N) x) = α ∧
              (∫ x in Metric.closedBall (y n) (ρ n), e (n+N) x) = α ∧
              ∀ z ∈ Metric.closedBall x₀ r, ∀ t ≤ ρ n,
                μ e (n+N) (Metric.closedBall z t) ≤ ENNReal.ofReal α := by
  intro E4 μ e hInt hNonneg ν hν hWeak U x₀ α R hU hxU hα hAtom hR Z
  let _ : IsFiniteMeasure ν := hν
  obtain ⟨hZ, hCount⟩ := large_atoms ν hα
  have hxZ : x₀ ∈ Z :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).mpr hAtom.le
  obtain ⟨r, hr, hrR, hInside, hIso⟩ := isolate_atom hZ hU hxZ hxU hR
  let C := Metric.closedBall x₀ r
  have hC : IsCompact C := isCompact_closedBall _ _
  have hxC : x₀ ∈ C := Metric.mem_closedBall_self hr.le
  obtain ⟨hFinite, _, _, hSelect⟩ :=
    OriginalCurvatureConcentrationSelectsItsFirstMassRadius.the_original_curvature_measures_have_their_first_positive_mass_radius
      e hInt hNonneg
  obtain ⟨N, y, ρ, hρ, hSel⟩ := hSelect ν hν hWeak C x₀ α r hC hxC hα hAtom hr
  have hy : Tendsto y atTop (𝓝 x₀) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    by_contra hNot
    have hFrequently : ∃ᶠ n in atTop, y n ∈ C ∩ (Metric.ball x₀ δ)ᶜ :=
      (Filter.not_eventually.mp hNot).mono (fun n hn => ⟨(hSel n).1, hn⟩)
    obtain ⟨z, hz, φ, hφ, hLimit⟩ :=
      (hC.inter_right Metric.isOpen_ball.isClosed_compl).tendsto_subseq' hFrequently
    have hφTop : Tendsto φ atTop atTop := hφ.tendsto_atTop
    have hShift : Tendsto (fun n => φ n + N) atTop atTop :=
      (tendsto_add_atTop_nat N).comp hφTop
    have hzZ : z ∈ Z :=
      atom_at_limit (fun n => μ e (φ n + N)) (fun n => hFinite (φ n + N)) ν
        (fun ψ => (hWeak ψ).comp hShift) hα.le hLimit (hρ.comp hφTop)
        (fun n => (hSel (φ n)).2.2.2.2.1)
    have hzEq : z = x₀ := by
      have hMem : z ∈ Z ∩ Metric.closedBall x₀ r := ⟨hzZ, hz.1⟩
      rw [hIso] at hMem
      exact hMem
    exact hz.2 (hzEq ▸ Metric.mem_ball_self hδ)
  refine ⟨hZ, hCount, r, hr, hrR, hInside, hIso, N, y, ρ, hy, hρ, ?_⟩
  intro n
  obtain ⟨hCenter, hPos, hCap, hBall, hClosed, hOpenInt, hClosedInt, hUpper⟩ := hSel n
  have hBallInside : Metric.closedBall (y n) (ρ n) ⊆ U := by
    intro x hx
    apply hInside
    apply Metric.mem_closedBall.mpr
    have hDist := (dist_triangle x (y n) x₀).trans
      (add_le_add ((Metric.mem_closedBall.mp hx).trans hCap) (Metric.mem_closedBall.mp hCenter))
    exact hDist.trans (by ring_nf; exact le_rfl)
  exact ⟨hCenter, hPos, hCap, hBallInside, hBall, hClosed, hOpenInt, hClosedInt, hUpper⟩

run_cmd recordBoundary "SAME_EXACT_MASS_AND_ISOLATED_ATOM"

end KnotHolonomy.ProofExecution20261113.OriginalConcentrationRadiiSelectTheSameIsolatedAtom
