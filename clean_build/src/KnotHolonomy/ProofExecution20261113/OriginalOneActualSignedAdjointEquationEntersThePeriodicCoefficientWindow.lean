import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedSignedWindowKeepsTheExactPeriodicCoefficientsAndOneInnerCutoff

noncomputable section

open Set Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise Matrix InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 140000

open KnotHolonomy.ProofExecution20261113.OriginalTheSelectedSignedWindowKeepsTheExactPeriodicCoefficientsAndOneInnerCutoff

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualSignedAdjointEquationEntersThePeriodicCoefficientWindow

/-- On the annulus removed from the domain both pairings vanish. No
integrability hypotheses beyond the given equation are needed here. -/
private theorem restrict_test_identity
    (O₀ O : Set V) (h₀ : IsOpen O₀) (hsub : O ⊆ O₀)
    (A : V → Fin 4 → End) (B : V → End)
    (y f v : V → C) (hs : tsupport v ⊆ O) :
    let lhs := fun z : V =>
      ⟪(∑ j, A z j (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
        B z (v z), y z⟫_ℝ
    let rhs := fun z : V => ⟪v z, f z⟫_ℝ
    (∫ z in O₀, lhs z) = (∫ z in O₀, rhs z) →
    (∫ z in O, lhs z) = ∫ z in O, rhs z := by
  intro lhs rhs heq
  have hleft : (∫ z in O₀, lhs z) = ∫ z in O, lhs z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero h₀.measurableSet hsub
    intro z hz
    have hout : z ∉ tsupport v := fun h => hz.2 (hs h)
    have hv : v z = 0 := image_eq_zero_of_notMem_tsupport hout
    have hd : fderiv ℝ v z = 0 := fderiv_of_notMem_tsupport ℝ hout
    simp [lhs, hd, hv]
  have hright : (∫ z in O₀, rhs z) = ∫ z in O, rhs z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero h₀.measurableSet hsub
    intro z hz
    have hout : z ∉ tsupport v := fun h => hz.2 (hs h)
    have hv : v z = 0 := image_eq_zero_of_notMem_tsupport hout
    simp [rhs, hv]
  exact hleft.symm.trans (heq.trans hright)

/-- The same representatives work for all tests in the middle window. -/
private theorem actual_restricted_pair
    (O₀ O : Set V) (h₀ : IsOpen O₀) (hO : IsOpen O) (hsub : O ⊆ O₀)
    (A : V → Fin 4 → End) (B : V → End)
    (Aper : Fin 4 → V → End) (Bper : V → End)
    (heq : ∀ z ∈ closure O, (∀ j, Aper j z = A z j) ∧ Bper z = B z) :
    let μ := volume.restrict O
    let μ₀ := volume.restrict O₀
    ∀ (y f : V → C), MemLp y 2 μ₀ → MemLp f 2 μ₀ →
      (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O₀ →
        (∫ z, ⟪(∑ j, A z j (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
          B z (v z), y z⟫_ℝ ∂μ₀) = ∫ z, ⟪v z, f z⟫_ℝ ∂μ₀) →
      ∃ u g : Lp C 2 μ, (fun z => u z) =ᵐ[μ] y ∧ (fun z => g z) =ᵐ[μ] f ∧
        ∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
          (∫ z, ⟪(∑ j, Aper j z (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
            Bper z (v z), u z⟫_ℝ ∂μ) = ∫ z, ⟪v z, g z⟫_ℝ ∂μ := by
  intro μ μ₀ y f hy hf hweak
  have hle : μ ≤ μ₀ := Measure.restrict_mono hsub le_rfl
  have hyloc := hy.mono_measure hle
  have hfloc := hf.mono_measure hle
  let u : Lp C 2 μ := hyloc.toLp y
  let g : Lp C 2 μ := hfloc.toLp f
  have hu : (fun z => u z) =ᵐ[μ] y := hyloc.coeFn_toLp
  have hg : (fun z => g z) =ᵐ[μ] f := hfloc.coeFn_toLp
  refine ⟨u, g, hu, hg, ?_⟩
  intro v hv
  obtain ⟨hvs, hvc, hvo⟩ := hv
  have hlocal := restrict_test_identity O₀ O h₀ hsub A B y f v hvo
    (hweak v hvs hvc (hvo.trans hsub))
  have hmem : ∀ᵐ z ∂μ, z ∈ O := ae_restrict_mem hO.measurableSet
  refine Eq.trans ?_ (Eq.trans hlocal ?_)
  · apply integral_congr_ae
    filter_upwards [hmem, hu] with z hz hzu
    obtain ⟨hAz, hBz⟩ := heq z (subset_closure hz)
    change u z = y z at hzu
    simp only [hAz, hBz, hzu]
  · apply integral_congr_ae
    filter_upwards [hg] with z hzg
    change g z = f z at hzg
    exact congrArg (fun w => ⟪v z, w⟫_ℝ) hzg.symm

/-- The original signed adjoint equation, with the same test directions,
holds on the selected window for the actual periodic coefficients. -/
theorem actual_signed_adjoint_on_periodic_window :
    ∀ (r : ℝ), 0 < r →
    let O₀ := Metric.ball (0 : V) (4 * r)
    let O := Metric.ball (0 : V) (3 * r)
    let K := Metric.closedBall (0 : V) (2 * r)
    let L := Metric.closedBall (0 : V) r
    let Λ := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun j => 2 * Real.pi * (n j : ℝ)) : V)
    ∀ (s : ℝ) (A : V → Fin 4 → End) (B : V → End),
      (s = 1 ∨ s = -1) →
      (∀ j, ContDiffOn ℝ ∞ (fun z => A z j) O₀) →
      ContDiffOn ℝ ∞ B O₀ →
      Metric.closedBall (0 : V) (4 * r) ⊆
        {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
      (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
        ‖A z j - signedPrincipal 1 s j‖ ≤ 1 / 16) →
      IsOpen O ∧ IsCompact (closure O) ∧
      O ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
      IsCompact K ∧ K ⊆ O ∧ IsCompact L ∧ L ⊆ interior K ∧
      ∃ (Aper : Fin 4 → V → End) (Bper : V → End),
        (∀ j, ContDiff ℝ ∞ (Aper j)) ∧
        (∀ j n x, Aper j (x + Λ n) = Aper j x) ∧
        ContDiff ℝ ∞ Bper ∧ (∀ n x, Bper (x + Λ n) = Bper x) ∧
        (∀ j x, ‖Aper j x - signedPrincipal 1 s j‖ ≤ 1 / 16) ∧
        (∀ z ∈ closure O, (∀ j, Aper j z = A z j) ∧ Bper z = B z) ∧
        ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
          K ⊆ interior {z | χ z = 1} ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
          let μ := volume.restrict O
          let μ₀ := volume.restrict O₀
          ∀ (y f : V → C), MemLp y 2 μ₀ → MemLp f 2 μ₀ →
            (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O₀ →
              (∫ z, ⟪(∑ j, A z j (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
                B z (v z), y z⟫_ℝ ∂μ₀) = ∫ z, ⟪v z, f z⟫_ℝ ∂μ₀) →
            ∃ u g : Lp C 2 μ, (fun z => u z) =ᵐ[μ] y ∧ (fun z => g z) =ᵐ[μ] f ∧
              ∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
                (∫ z, ⟪(∑ j, Aper j z (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
                  Bper z (v z), u z⟫_ℝ ∂μ) = ∫ z, ⟪v z, g z⟫_ℝ ∂μ := by
  intro r hr O₀ O K L Λ s A B hs hA hB hbox hb
  obtain ⟨ho, hc, hob, hk, hko, hl, hlk,
    Aper, Bper, hAs, hAp, hBs, hBp, hAb, heq,
    χ, hχ, hχc, hχo, hχone, hχrange⟩ :=
    selected_signed_periodic_window r hr s A B hs hA hB hbox hb
  have hsub : O ⊆ O₀ :=
    Metric.ball_subset_ball (by linarith : 3 * r ≤ 4 * r)
  exact ⟨ho, hc, hob, hk, hko, hl, hlk,
    Aper, Bper, hAs, hAp, hBs, hBp, hAb, heq,
    χ, hχ, hχc, hχo, hχone, hχrange,
    actual_restricted_pair O₀ O Metric.isOpen_ball ho hsub A B Aper Bper heq⟩

private theorem checkedExpected :
  ∀ (r : ℝ), 0 < r →
    let O₀ := Metric.ball (0 : V) (4 * r)
    let O := Metric.ball (0 : V) (3 * r)
    let K := Metric.closedBall (0 : V) (2 * r)
    let L := Metric.closedBall (0 : V) r
    let Λ := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun j => 2 * Real.pi * (n j : ℝ)) : V)
    ∀ (s : ℝ) (A : V → Fin 4 → End) (B : V → End),
      (s = 1 ∨ s = -1) →
      (∀ j, ContDiffOn ℝ ∞ (fun z => A z j) O₀) →
      ContDiffOn ℝ ∞ B O₀ →
      Metric.closedBall (0 : V) (4 * r) ⊆
        {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
      (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
        ‖A z j - signedPrincipal 1 s j‖ ≤ 1 / 16) →
      IsOpen O ∧ IsCompact (closure O) ∧
      O ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
      IsCompact K ∧ K ⊆ O ∧ IsCompact L ∧ L ⊆ interior K ∧
      ∃ (Aper : Fin 4 → V → End) (Bper : V → End),
        (∀ j, ContDiff ℝ ∞ (Aper j)) ∧
        (∀ j n x, Aper j (x + Λ n) = Aper j x) ∧
        ContDiff ℝ ∞ Bper ∧ (∀ n x, Bper (x + Λ n) = Bper x) ∧
        (∀ j x, ‖Aper j x - signedPrincipal 1 s j‖ ≤ 1 / 16) ∧
        (∀ z ∈ closure O, (∀ j, Aper j z = A z j) ∧ Bper z = B z) ∧
        ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
          K ⊆ interior {z | χ z = 1} ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
          let μ := volume.restrict O
          let μ₀ := volume.restrict O₀
          ∀ (y f : V → C), MemLp y 2 μ₀ → MemLp f 2 μ₀ →
            (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O₀ →
              (∫ z, ⟪(∑ j, A z j (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
                B z (v z), y z⟫_ℝ ∂μ₀) = ∫ z, ⟪v z, f z⟫_ℝ ∂μ₀) →
            ∃ u g : Lp C 2 μ, (fun z => u z) =ᵐ[μ] y ∧ (fun z => g z) =ᵐ[μ] f ∧
              ∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
                (∫ z, ⟪(∑ j, Aper j z (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
                  Bper z (v z), u z⟫_ℝ ∂μ) = ∫ z, ⟪v z, g z⟫_ℝ ∂μ := actual_signed_adjoint_on_periodic_window

end KnotHolonomy.ProofExecution20261113.OriginalOneActualSignedAdjointEquationEntersThePeriodicCoefficientWindow
