import KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedConnectionDilationKeepsItsSmallEnergy

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V Gram)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (dilatedConnection curvatureSize weightedBallVolume originalBallCurvatureEnergy)


set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

theorem the_actual_finite_energy_ball_mass_vanishes_at_zero :
  ∀ (ν : Measure E4) [IsFiniteMeasure ν], ν ({0} : Set E4) = 0 →
    Tendsto (fun t : ℝ => ν (Metric.ball (0 : E4) t)) (nhds 0) (nhds 0) := by
  intro ν _ hAtom
  let radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let B (n : ℕ) := Metric.closedBall (0 : E4) (radius n)
  have hPos (n : ℕ) : 0 < radius n := by
    exact one_div_pos.mpr (by positivity)
  have hRadius : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hAnti : Antitone B := by
    intro m n hmn
    apply Metric.closedBall_subset_closedBall
    apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
    exact add_le_add (Nat.cast_le.mpr hmn) le_rfl
  have hInter : (⋂ n, B n) = ({0} : Set E4) := by
    ext x
    constructor
    · intro hx
      have hxBound (n : ℕ) : dist x (0 : E4) ≤ radius n :=
        Metric.mem_closedBall.mp (Set.mem_iInter.mp hx n)
      have hxZero : dist x (0 : E4) ≤ 0 := ge_of_tendsto' hRadius hxBound
      exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp (le_antisymm hxZero dist_nonneg))
    · intro hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact Set.mem_iInter.mpr fun n => Metric.mem_closedBall_self (hPos n).le
  have hChain := tendsto_measure_iInter_atTop (μ := ν) (s := B)
    (fun _ => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
    hAnti ⟨0, measure_ne_top ν _⟩
  rw [hInter, hAtom] at hChain
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 hChain ε hε).exists
  filter_upwards [Iio_mem_nhds (hPos n)] with t ht
  exact (measure_mono (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (show t < radius n from ht).le))).trans hn




theorem the_same_fixed_connection_dilation_keeps_its_small_energy :
  let C := Metric.closedBall (0 : E4) 1
  ∀ (U : Set E4) (A : Fin 4 → E4 → V) (g : E4 → Gram) (ρ : E4 → ℝ),
    IsOpen U → C ⊆ U → (∀ i, ContDiffOn ℝ ∞ (A i) U) →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) → ContinuousOn ρ U →
    (∀ x ∈ C, (g x).PosDef ∧ ρ x = Real.sqrt (g x).det) →
    originalBallCurvatureEnergy g ρ A 1 < ⊤ →
    let energy := fun t : ℝ => originalBallCurvatureEnergy
      (fun x : E4 => g (t • x)) (fun x : E4 => ρ (t • x)) (dilatedConnection t A) 1
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → energy s ≤ energy t) ∧
    energy 0 = 0 ∧ energy 1 = originalBallCurvatureEnergy g ρ A 1 ∧
    Tendsto energy (nhdsWithin 0 (Icc (0 : ℝ) 1)) (nhds 0) ∧
    ∀ ε : ℝ, 0 < ε → originalBallCurvatureEnergy g ρ A 1 < ENNReal.ofReal (ε ^ 2) →
      ∀ t ∈ Icc (0 : ℝ) 1, energy t < ENNReal.ofReal (ε ^ 2) := by
  intro C U A g ρ hU hCU hA hg hρ hGeometry hFinite energy
  have hDilated := (KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy.the_same_fixed_connection_dilation_keeps_its_actual_energy_and_l3_bound U A g ρ hU hCU hA hg hρ hGeometry).1
  let d (x : E4) := ENNReal.ofReal ((curvatureSize g A x) ^ 2)
  let μ := weightedBallVolume ρ 1
  let ν := μ.withDensity d
  have hUniv : ν univ = originalBallCurvatureEnergy g ρ A 1 := by
    change μ.withDensity d univ = _
    rw [withDensity_apply d MeasurableSet.univ, Measure.restrict_univ]
    rfl
  let _ : IsFiniteMeasure ν := ⟨by rwa [hUniv]⟩
  have hμ : μ ≪ (volume : Measure E4) := by
    unfold μ weightedBallVolume
    exact (withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hν : ν ≪ (volume : Measure E4) := (withDensity_absolutelyContinuous μ d).trans hμ
  have hAtom : ν ({0} : Set E4) = 0 := hν (by simp)
  have hRestrict (t : ℝ) (ht : t ≤ 1) :
      μ.restrict (Metric.ball (0 : E4) t) = weightedBallVolume ρ t := by
    unfold μ weightedBallVolume
    rw [restrict_withDensity Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict_of_subset (Metric.ball_subset_ball ht)]
  have hMass (t : ℝ) (ht : t ≤ 1) :
      ν (Metric.ball (0 : E4) t) = originalBallCurvatureEnergy g ρ A t := by
    change μ.withDensity d (Metric.ball (0 : E4) t) = _
    rw [withDensity_apply d Metric.isOpen_ball.measurableSet, hRestrict t ht]
    rfl
  have hRead (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      energy t = ν (Metric.ball (0 : E4) t) :=
    (hDilated t ht).trans (hMass t ht.2).symm
  have hMono (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
      energy s ≤ energy t := by
    rw [hRead s hs, hRead t ht]
    exact measure_mono (Metric.ball_subset_ball hst)
  have hZero : energy 0 = 0 := by
    rw [hRead 0 (by norm_num), Metric.ball_zero, measure_empty]
  have hOne : energy 1 = originalBallCurvatureEnergy g ρ A 1 :=
    (hRead 1 (by norm_num)).trans (hMass 1 le_rfl)
  have hLimit : Tendsto energy (nhdsWithin 0 (Icc (0 : ℝ) 1)) (nhds 0) := by
    apply Tendsto.congr' _
      ((the_actual_finite_energy_ball_mass_vanishes_at_zero ν hAtom).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht using (hRead t ht).symm
  refine ⟨hMono, hZero, hOne, hLimit, ?_⟩
  intro ε _ hε t ht
  exact (hMono t ht 1 (by norm_num) ht.2).trans_lt (hOne ▸ hε)

#print axioms the_actual_finite_energy_ball_mass_vanishes_at_zero
#print axioms the_same_fixed_connection_dilation_keeps_its_small_energy

end KnotHolonomy.ProofExecution20261113.OriginalFixedConnectionDilationKeepsItsSmallEnergy
