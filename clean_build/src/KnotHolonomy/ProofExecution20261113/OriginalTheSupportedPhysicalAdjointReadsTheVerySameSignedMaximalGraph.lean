import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointIsItsActualPeriodicGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal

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

open OriginalASDMeasuredPRO002SignedBodyParametrices
open private FirstSpace FirstGraph firstRead BodyH bodyLattice bodyDifferential
  bodyFormalAdjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
open private periodic_of_adjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointIsItsActualPeriodicGraph
open private graph1_mem fcRead_apply frequency periodicDifferential_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSupportedPhysicalAdjointReadsTheVerySameSignedMaximalGraph

/-- Express membership using the literal Fourier integrals required by
the physical adjoint transport. The zeroth slot is the same read used by
the maximal-domain theorem. -/
private theorem first_graph_fourier (u : FirstSpace) :
    u ∈ FirstGraph ↔
      ∀ (r : Fin 3 × Fin 4) (j : Fin 4) (k : Fin 4 → ℤ),
        UnitAddTorus.mFourierCoeff
          (fun p : UnitAddTorus (Fin 4) => ((u.ofLp (some j) p).ofLp r : ℂ)) k =
        (Complex.I * (k j : ℂ)) * UnitAddTorus.mFourierCoeff
          (fun p : UnitAddTorus (Fin 4) => ((u.ofLp none p).ofLp r : ℂ)) k := by
  simpa only [fcRead_apply, frequency] using graph1_mem u

/-- Transport the compactly supported pair with identity weights on both
sides. The signed maximal domain gives a first graph representative and
recovers the equality against every member of that graph. -/
theorem supported_physical_adjoint_reads_the_same_signed_maximal_graph :
    ∀ (O K : Set V), IsOpen O → K ⊆ O →
      O ⊆ {x : V | ∀ j : Fin 4, x.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
    ∀ χ : V → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      K ⊆ interior {x | χ x = 1} →
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    ∀ (A : Fin 4 → V → End) (B : V → End) (hA : ∀ j, ContDiff ℝ ∞ (A j)),
      (∀ j n x, A j (x + bodyLattice n) = A j x) →
    ∀ (hB : ContDiff ℝ ∞ B),
      (∀ j x, ‖A j x - signedPrincipal 1 ε j‖ ≤ 1 / 16) →
    let μ := (volume : Measure V).restrict O
    let H₀ := Lp C 2 μ
    ∀ periodize : H₀ →L[ℝ] BodyH,
      (∀ u, (fun p => periodize u p) =ᵐ[(volume : Measure (UnitAddTorus (Fin 4)))]
        fun p => O.indicator (fun x => u x) (boxRead p)) →
      (∀ u, ‖periodize u‖ ^ 2 = (((2 * Real.pi) ^ 4)⁻¹) * ‖u‖ ^ 2) →
    ∀ y z : H₀,
      (∀ᵐ x ∂μ, x ∉ K → y x = 0) →
      (∀ᵐ x ∂μ, x ∉ K → z x = 0) →
      (∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
        (∫ x, ⟪(∑ j, A j x (fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)))) +
          B x (v x), y x⟫_ℝ ∂μ) = ∫ x, ⟪v x, z x⟫_ℝ ∂μ) →
      (∃ v : FirstGraph, firstRead v = periodize y ∧
        bodyFormalAdjoint A hA B hB.continuous v = periodize z) ∧
      ∀ v : FirstGraph,
        inner ℝ (periodize y) (bodyDifferential A (fun j => (hA j).continuous) B hB.continuous v) =
          inner ℝ (periodize z) (firstRead v) := by
  intro O K hO hKO hBox χ hχ hc hs hone ε hSign A B hA hAp hB hSmall μ H₀
    periodize hPeriodize hNorm y z hy hz hAdj
  have hOHaar : O ⊆ {x : V | ∀ j : Fin 4, x.ofLp j ∈ Ioc (-Real.pi) Real.pi} :=
    fun _ hx j => Ioo_subset_Ioc_self (hBox hx j)
  have hRead :=
    FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.1
  let P := bodyDifferential A (fun j => (hA j).continuous) B hB.continuous
  let Q := bodyFormalAdjoint A hA B hB.continuous
  have hP (v : FirstGraph) :
      (fun p => P v p) =ᵐ[(volume : Measure (UnitAddTorus (Fin 4)))] fun p =>
        (∑ j : Fin 4, A j (boxRead p) ((v : FirstSpace).ofLp (some j) p)) +
          B (boxRead p) (firstRead v p) :=
    periodicDifferential_value A (fun j => (hA j).continuous) B hB.continuous v
  have hGraph (u f : BodyH) :
      (∀ v : FirstGraph, inner ℝ u (P v) = inner ℝ f (firstRead v)) ↔
        ∃ w : FirstGraph, firstRead w = u ∧ Q w = f :=
    (same_retained_signed_body_operator_has_both_maximal_domains
      ε hSign A hA hAp B hB.continuous hSmall u f).2
  let G : V → End := fun _ => ContinuousLinearMap.id ℝ C
  let M : H₀ →L[ℝ] H₀ := ContinuousLinearMap.id ℝ H₀
  have hM (u : H₀) : (fun x => M u x) =ᵐ[μ] fun x => G x (u x) :=
    Filter.Eventually.of_forall fun _ => rfl
  let Adj : H₀ → H₀ → Prop := fun u f =>
    ∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
      (∫ x, ⟪(∑ j, A j x (fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)))) +
        B x (v x), u x⟫_ℝ ∂μ) = ∫ x, ⟪v x, f x⟫_ℝ ∂μ
  have hw : ∃ w : FirstGraph, firstRead w = periodize y ∧ Q w = periodize z :=
    periodic_of_adjoint (O := O) (K := K) (χ := χ) (Aper := A) (Bper := B)
      (S1 := FirstGraph) (J := firstRead) (P := P) (Pstar := Q)
      (periodize := periodize) (Gs := G) (Gt := G) (Ms := M) (Mt := M)
      (Adj := Adj) (y := y) (z := z)
      hO hKO hOHaar hχ hc hs hone hA hB hRead first_graph_fourier (fun _ => rfl)
      hP hGraph hPeriodize hNorm hM hM (fun _ _ => Iff.rfl) hy hz hAdj
  exact ⟨hw, (hGraph (periodize y) (periodize z)).mpr hw⟩

private theorem checkedExpected :
  ∀ (O K : Set V), IsOpen O → K ⊆ O →
      O ⊆ {x : V | ∀ j : Fin 4, x.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
    ∀ χ : V → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      K ⊆ interior {x | χ x = 1} →
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    ∀ (A : Fin 4 → V → End) (B : V → End) (hA : ∀ j, ContDiff ℝ ∞ (A j)),
      (∀ j n x, A j (x + bodyLattice n) = A j x) →
    ∀ (hB : ContDiff ℝ ∞ B),
      (∀ j x, ‖A j x - signedPrincipal 1 ε j‖ ≤ 1 / 16) →
    let μ := (volume : Measure V).restrict O
    let H₀ := Lp C 2 μ
    ∀ periodize : H₀ →L[ℝ] BodyH,
      (∀ u, (fun p => periodize u p) =ᵐ[(volume : Measure (UnitAddTorus (Fin 4)))]
        fun p => O.indicator (fun x => u x) (boxRead p)) →
      (∀ u, ‖periodize u‖ ^ 2 = (((2 * Real.pi) ^ 4)⁻¹) * ‖u‖ ^ 2) →
    ∀ y z : H₀,
      (∀ᵐ x ∂μ, x ∉ K → y x = 0) →
      (∀ᵐ x ∂μ, x ∉ K → z x = 0) →
      (∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
        (∫ x, ⟪(∑ j, A j x (fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)))) +
          B x (v x), y x⟫_ℝ ∂μ) = ∫ x, ⟪v x, z x⟫_ℝ ∂μ) →
      (∃ v : FirstGraph, firstRead v = periodize y ∧
        bodyFormalAdjoint A hA B hB.continuous v = periodize z) ∧
      ∀ v : FirstGraph,
        inner ℝ (periodize y) (bodyDifferential A (fun j => (hA j).continuous) B hB.continuous v) =
          inner ℝ (periodize z) (firstRead v) := supported_physical_adjoint_reads_the_same_signed_maximal_graph

end KnotHolonomy.ProofExecution20261113.OriginalTheSupportedPhysicalAdjointReadsTheVerySameSignedMaximalGraph
