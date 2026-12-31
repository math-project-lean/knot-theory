import KnotHolonomy.ProofExecution20261113.OriginalACompactSmoothRightSideGivesAllReflectedWeakOrdersOnOneSmallerBall
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalTraceSolutionGainsItsLocalJetsInTheChosenReflectedChart

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open scoped Classical Topology ContDiff BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

open KnotHolonomy.ProofExecution20261113.OriginalACompactSmoothRightSideGivesAllReflectedWeakOrdersOnOneSmallerBall
open private local_gain_on_the_reflected_ball from
  KnotHolonomy.ProofExecution20261113.OriginalThePhysicalTraceSolutionGainsItsLocalJetsInTheChosenReflectedChart

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameActualSignedEquationHasAllOrdersAfterOneRestriction

private theorem smaller_integral (D E : Set V) (hDE : D ⊆ E)
    (g : V → ℝ) (hg : ∀ z, z ∉ D → g z = 0) :
    (∫ z in D, g z) = ∫ z in E, g z := by
  have hE : ∀ z, z ∉ E → g z = 0 := fun z hz => hg z (fun h => hz (hDE h))
  calc
    _ = ∫ z, g z := setIntegral_eq_integral_of_forall_compl_eq_zero hg
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hE).symm

/-- Both sides of the signed equation vanish outside the support of
the test, regardless of the values of the two representatives there. -/
private theorem restrict_test (D E : Set V) (hDE : D ⊆ E)
    (A : V → Fin 4 → End) (B : V → End) (Y' f'c v : V → C)
    (hs : tsupport v ⊆ D) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let g := fun z : V => ⟪(∑ j, A z j (fderiv ℝ v z (b j))) + B z (v z), Y' z⟫_ℝ
    let a := fun z : V => ⟪v z, f'c z⟫_ℝ
    let μ := (volume : Measure V).restrict E
    let ν := (volume : Measure V).restrict D
    Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = (∫ z, a z ∂μ) →
      Integrable g ν ∧ Integrable a ν ∧ (∫ z, g z ∂ν) = ∫ z, a z ∂ν := by
  intro b g a μ ν h
  have hle : ν ≤ μ := Measure.restrict_mono hDE le_rfl
  have hout (z : V) (hz : z ∉ D) : z ∉ tsupport v := fun h => hz (hs h)
  have hg : ∀ z, z ∉ D → g z = 0 := by
    intro z hz
    simp [g, image_eq_zero_of_notMem_tsupport (hout z hz),
      fderiv_of_notMem_tsupport ℝ (hout z hz)]
  have ha : ∀ z, z ∉ D → a z = 0 := by
    intro z hz
    simp [a, image_eq_zero_of_notMem_tsupport (hout z hz)]
  exact ⟨h.1.mono_measure hle, h.2.1.mono_measure hle,
    (smaller_integral D E hDE g hg).trans
      (h.2.2.trans (smaller_integral D E hDE a ha).symm)⟩

theorem same_actual_signed_equation_has_all_orders_after_one_restriction :
  ∀ (r : ℝ) (_hr : 0 < r) (s : ℝ) (_hs : s = 1 ∨ s = -1)
    (A : V → Fin 4 → End) (B : V → End)
    (Y' f'c : V → C),
    let O₀ := Metric.ball (0 : V) (4 * r)
    let μ₀ := (volume : Measure V).restrict O₀
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    (∀ j, ContDiffOn ℝ ∞ (fun z => A z j) O₀) →
    ContDiffOn ℝ ∞ B O₀ →
    Metric.closedBall (0 : V) (4 * r) ⊆
      {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
      ‖A z j - signedPrincipal 1 s j‖ ≤ 1 / 16) →
    MemLp Y' 2 μ₀ → MemLp f'c 2 μ₀ →
    (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O₀ →
      let g := fun z : V => ⟪(∑ j, A z j (fderiv ℝ v z (b j))) + B z (v z), Y' z⟫_ℝ
      let a := fun z : V => ⟪v z, f'c z⟫_ℝ
      Integrable g μ₀ ∧ Integrable a μ₀ ∧ (∫ z, g z ∂μ₀) = ∫ z, a z ∂μ₀) →
    ∀ (U : Set V) (F : V → C), IsOpen U → (0 : V) ∈ U →
      ContDiffOn ℝ ∞ F U → (f'c =ᵐ[(volume : Measure V).restrict U] F) →
      ∃ t > 0, t ≤ r ∧ Metric.closedBall (0 : V) (4 * t) ⊆ U ∧
        let O := Metric.ball (0 : V) (3 * t)
        let L := Metric.closedBall (0 : V) t
        let μ := (volume : Measure V).restrict O
        ∀ n : ℕ, ∃ jets : List (Fin 4) → Lp C 2 μ, OrderedWeakJets O (n+1) jets ∧
          (fun z => jets [] z) =ᵐ[μ.restrict L] Y' := by
  intro r hr s hs A B Y' f'c O₀ μ₀ b hA hB hbox hsmall hY hf htest U F hU hz hF he
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 hz
  let t := min r (ε / 8)
  have ht : 0 < t := lt_min hr (by positivity)
  have htr : t ≤ r := min_le_left _ _
  have htε : t ≤ ε / 8 := min_le_right _ _
  have hclosed : Metric.closedBall (0 : V) (4 * t) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith : 4 * t < ε)).trans hball
  let D := Metric.ball (0 : V) (4 * t)
  have hDE : D ⊆ O₀ := Metric.ball_subset_ball (by linarith : 4 * t ≤ 4 * r)
  have hc : Metric.closedBall (0 : V) (4 * t) ⊆ Metric.closedBall (0 : V) (4 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hDU : D ⊆ U := Metric.ball_subset_closedBall.trans hclosed
  have hle : (volume : Measure V).restrict D ≤ μ₀ := Measure.restrict_mono hDE le_rfl
  obtain ⟨_u, g, _hu, hg, _hone, hgain⟩ :=
    local_gain_on_the_reflected_ball t ht s hs A B Y' f'c
      (fun j => (hA j).mono hDE) (hB.mono hDE) (hc.trans hbox)
      (fun z h => hsmall z (hc h)) (hY.mono_measure hle) (hf.mono_measure hle)
      (fun v hv hvc hvs => restrict_test D O₀ hDE A B Y' f'c v hvs
        (htest v hv hvc (hvs.trans hDE)))
  refine ⟨t, ht, htr, hclosed, ?_⟩
  intro O L μ n
  have hOD : O ⊆ D := Metric.ball_subset_ball (by linarith : 3 * t ≤ 4 * t)
  have hfF : f'c =ᵐ[μ] F := ae_restrict_of_ae_restrict_of_subset (hOD.trans hDU) he
  obtain ⟨rhs, hzero, hweak⟩ :=
    compact_smooth_right_side_gives_all_reflected_weak_orders_on_one_smaller_ball
      t ht F g (hF.mono hDU) (hg.trans hfF)
  exact hgain n rhs (hweak n) hzero

private theorem checkedExpected :
  ∀ (r : ℝ) (_hr : 0 < r) (s : ℝ) (_hs : s = 1 ∨ s = -1)
    (A : V → Fin 4 → End) (B : V → End)
    (Y' f'c : V → C),
    let O₀ := Metric.ball (0 : V) (4 * r)
    let μ₀ := (volume : Measure V).restrict O₀
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    (∀ j, ContDiffOn ℝ ∞ (fun z => A z j) O₀) →
    ContDiffOn ℝ ∞ B O₀ →
    Metric.closedBall (0 : V) (4 * r) ⊆
      {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
      ‖A z j - signedPrincipal 1 s j‖ ≤ 1 / 16) →
    MemLp Y' 2 μ₀ → MemLp f'c 2 μ₀ →
    (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O₀ →
      let g := fun z : V => ⟪(∑ j, A z j (fderiv ℝ v z (b j))) + B z (v z), Y' z⟫_ℝ
      let a := fun z : V => ⟪v z, f'c z⟫_ℝ
      Integrable g μ₀ ∧ Integrable a μ₀ ∧ (∫ z, g z ∂μ₀) = ∫ z, a z ∂μ₀) →
    ∀ (U : Set V) (F : V → C), IsOpen U → (0 : V) ∈ U →
      ContDiffOn ℝ ∞ F U → (f'c =ᵐ[(volume : Measure V).restrict U] F) →
      ∃ t > 0, t ≤ r ∧ Metric.closedBall (0 : V) (4 * t) ⊆ U ∧
        let O := Metric.ball (0 : V) (3 * t)
        let L := Metric.closedBall (0 : V) t
        let μ := (volume : Measure V).restrict O
        ∀ n : ℕ, ∃ jets : List (Fin 4) → Lp C 2 μ, OrderedWeakJets O (n+1) jets ∧
          (fun z => jets [] z) =ᵐ[μ.restrict L] Y' := same_actual_signed_equation_has_all_orders_after_one_restriction

end KnotHolonomy.ProofExecution20261113.OriginalTheSameActualSignedEquationHasAllOrdersAfterOneRestriction
