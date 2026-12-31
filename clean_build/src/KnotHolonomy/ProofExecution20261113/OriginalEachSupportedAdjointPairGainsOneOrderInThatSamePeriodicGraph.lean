import KnotHolonomy.ProofExecution20261113.OriginalTheSupportedPhysicalAdjointReadsTheVerySameSignedMaximalGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedAllOrderPeriodicGain

noncomputable section

open Set Function MeasureTheory Filter
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 140000

open private boxRead from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

open OriginalTheSupportedPhysicalAdjointReadsTheVerySameSignedMaximalGraph
open OriginalASDMeasuredPRO002SignedAllOrderPeriodicGain
open private BodyH bodyLattice from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalEachSupportedAdjointPairGainsOneOrderInThatSamePeriodicGraph

/-- Choose the periodic estimate before the pair. Its forcing is exactly
the zero read of the given ordered graph, with no change of measure. -/
theorem supported_adjoint_pair_gains_one_periodic_order :
    ∀ (O K : Set V), IsOpen O → K ⊆ O →
      O ⊆ {x : V | ∀ j : Fin 4, x.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
    ∀ χ : V → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      K ⊆ interior {x | χ x = 1} →
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    ∀ (A : Fin 4 → V → End) (B : V → End) (_hA : ∀ j, ContDiff ℝ ∞ (A j)),
      (∀ j n x, A j (x + bodyLattice n) = A j x) →
    ∀ (_hB : ContDiff ℝ ∞ B),
      (∀ n x, B (x + bodyLattice n) = B x) →
      (∀ j x, ‖A j x - signedPrincipal 1 ε j‖ ≤ 1 / 16) →
    let μ := (volume : Measure V).restrict O
    let H₀ := Lp C 2 μ
    ∀ periodize : H₀ →L[ℝ] BodyH,
      (∀ u, (fun p => periodize u p) =ᵐ[(volume : Measure (UnitAddTorus (Fin 4)))]
        fun p => O.indicator (fun x => u x) (boxRead p)) →
      (∀ u, ‖periodize u‖ ^ 2 = (((2 * Real.pi) ^ 4)⁻¹) * ‖u‖ ^ 2) →
    ∀ r : ℕ, ∃ D > (0 : ℝ), ∀ (y z : H₀) (f : actualSignedHigherPeriodicGraph r),
      (∀ᵐ x ∂μ, x ∉ K → y x = 0) →
      (∀ᵐ x ∂μ, x ∉ K → z x = 0) →
      (∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
        (∫ x, ⟪(∑ j, A j x (fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)))) +
          B x (v x), y x⟫_ℝ ∂μ) = ∫ x, ⟪v x, z x⟫_ℝ ∂μ) →
      actualSignedHigherPeriodicZeroRead r f = periodize z →
      ∃ v : actualSignedHigherPeriodicGraph (r + 1),
        actualSignedHigherPeriodicZeroRead (r + 1) v = periodize y ∧
          ‖v‖ ≤ D * (‖f‖ + ‖periodize y‖) := by
  intro O K hO hKO hBox χ hχ hc hs hone ε hSign A B hA hAp hB hBp hSmall μ H₀
    periodize hPeriodize hNorm r
  obtain ⟨D, hD, hGain⟩ :=
    same_actual_signed_primal_and_adjoint_gain_every_finite_periodic_order
      ε hSign A hA hAp B hB hBp hSmall r
  refine ⟨D, hD, ?_⟩
  intro y z f hy hz hAdj hf
  have hPair := supported_physical_adjoint_reads_the_same_signed_maximal_graph
    O K hO hKO hBox χ hχ hc hs hone ε hSign A B hA hAp hB hSmall
    periodize hPeriodize hNorm y z hy hz hAdj
  apply (hGain (periodize y) f).2
  intro v
  rw [hf]
  exact hPair.2 v

private theorem checkedExpected :
  ∀ (O K : Set V), IsOpen O → K ⊆ O →
      O ⊆ {x : V | ∀ j : Fin 4, x.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
    ∀ χ : V → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      K ⊆ interior {x | χ x = 1} →
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    ∀ (A : Fin 4 → V → End) (B : V → End) (_hA : ∀ j, ContDiff ℝ ∞ (A j)),
      (∀ j n x, A j (x + bodyLattice n) = A j x) →
    ∀ (_hB : ContDiff ℝ ∞ B),
      (∀ n x, B (x + bodyLattice n) = B x) →
      (∀ j x, ‖A j x - signedPrincipal 1 ε j‖ ≤ 1 / 16) →
    let μ := (volume : Measure V).restrict O
    let H₀ := Lp C 2 μ
    ∀ periodize : H₀ →L[ℝ] BodyH,
      (∀ u, (fun p => periodize u p) =ᵐ[(volume : Measure (UnitAddTorus (Fin 4)))]
        fun p => O.indicator (fun x => u x) (boxRead p)) →
      (∀ u, ‖periodize u‖ ^ 2 = (((2 * Real.pi) ^ 4)⁻¹) * ‖u‖ ^ 2) →
    ∀ r : ℕ, ∃ D > (0 : ℝ), ∀ (y z : H₀) (f : actualSignedHigherPeriodicGraph r),
      (∀ᵐ x ∂μ, x ∉ K → y x = 0) →
      (∀ᵐ x ∂μ, x ∉ K → z x = 0) →
      (∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
        (∫ x, ⟪(∑ j, A j x (fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)))) +
          B x (v x), y x⟫_ℝ ∂μ) = ∫ x, ⟪v x, z x⟫_ℝ ∂μ) →
      actualSignedHigherPeriodicZeroRead r f = periodize z →
      ∃ v : actualSignedHigherPeriodicGraph (r + 1),
        actualSignedHigherPeriodicZeroRead (r + 1) v = periodize y ∧
          ‖v‖ ≤ D * (‖f‖ + ‖periodize y‖) := supported_adjoint_pair_gains_one_periodic_order

end KnotHolonomy.ProofExecution20261113.OriginalEachSupportedAdjointPairGainsOneOrderInThatSamePeriodicGraph
