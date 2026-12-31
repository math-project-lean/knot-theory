import KnotHolonomy.ProofExecution20261113.OriginalTheGaugeActionAndBothPhysicalDerivativesChangeByOneFixedSmoothFrameOnTheWholeOrdinaryPatch
import KnotHolonomy.ProofExecution20261113.OriginalOneLocalGaugeInTheActualNormalizedFrameSatisfiesEveryPulledBackMatrixEquation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame OriginalTheSameTransportedGaugeOnTheCurveReadsThePhysicalReferenceAndTheActualPerturbationTogether
set_option synthInstance.maxHeartbeats 1750000
set_option maxHeartbeats 59000000
set_option maxRecDepth 58000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

open OriginalTheActualPhysicalGaugeHasItsNormalizedSpecialUnitaryReadingOnEveryAtom

open OriginalTheGaugeActionAndBothPhysicalDerivativesChangeByOneFixedSmoothFrameOnTheWholeOrdinaryPatch OriginalOneLocalGaugeInTheActualNormalizedFrameSatisfiesEveryPulledBackMatrixEquation
set_option maxHeartbeats 285000000
set_option maxRecDepth 88000
set_option synthInstance.maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalInverseWindowHasItsGaugeEquationForEveryLiftAndOneCommonNormalizedAction

universe u

/-- The pointwise frame need only exist. Its matrix realizes the adjoint
reading and conjugates the entire family of gauge values at this point. -/
private theorem compare_at_a_compatible_frame
    (σ : V ≃ₗᵢ[ℝ] V)
    (Q G : ℕ → Matrix2)
    (n : ℕ) (c : Matrix2)
    (hframe : ∃ M : Matrix2, M * star M = 1 ∧
      (∀ a : V, matrixRead (σ a) = M * matrixRead a * star M) ∧
      ∀ i, G i = M * Q i * star M)
    (hlocal : ∀ M : Matrix2, M * star M = 1 →
      (∀ a : V, matrixRead (σ a) = M * matrixRead a * star M) →
      c = M * Q n * star M) :
    G n = c := by
  obtain ⟨M, hright, hread, hvalues⟩ := hframe
  exact (hvalues n).trans (hlocal M hright hread).symm

/-- The same open patch works for every index. The witnesses for the
conjugations may vary arbitrarily as we move inside the patch. -/
private theorem germ_of_the_actual_action
    (D : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V)
    (Q G : ℕ → E4 → Matrix2)
    (n : ℕ) (C : E4 → Matrix2)
    (hD : IsOpen D)
    (hframe : ∀ y ∈ D, ∃ M : Matrix2, M * star M = 1 ∧
      (∀ a : V, matrixRead (σ y a) = M * matrixRead a * star M) ∧
      ∀ i, G i y = M * Q i y * star M)
    (hlocal : ∀ y ∈ D, ∀ M : Matrix2, M * star M = 1 →
      (∀ a : V, matrixRead (σ y a) = M * matrixRead a * star M) →
      C y = M * Q n y * star M) :
    ∀ x ∈ D, G n =ᶠ[𝓝 x] C := by
  intro x hx
  filter_upwards [hD.mem_nhds hx] with y hy
  exact compare_at_a_compatible_frame (σ y) (fun i => Q i y) (fun i => G i y)
    n (C y) (hframe y hy) (hlocal y hy)

/-- Move the equation back to the given gauge, using the physical
direction in the normalized frame on its right-hand side. -/
private theorem derivative_in_the_given_global_gauge
    (G C : E4 → Matrix2) (x v : E4)
    (r d d' : V) (σ : V ≃ₗᵢ[ℝ] V) (b : Matrix2)
    (heq : G =ᶠ[𝓝 x] C) (hd : d' = σ d)
    (hC : fderiv ℝ C x v = C x * matrixRead (r + σ d) - b * C x) :
    fderiv ℝ G x v = G x * matrixRead (r + d') - b * G x := by
  have hderiv : fderiv ℝ G x = fderiv ℝ C x := heq.fderiv_eq
  have hvalue : G x = C x := heq.eq_of_nhds
  rw [hderiv, hvalue, hd]
  exact hC

theorem the_actual_normalized_gauge_has_the_same_velocity_equation_on_the_whole_chosen_inverse_window :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    ∀ (X : Atom S) (a : P) (D : Set E4) (τ : E4 → V ≃ₗᵢ[ℝ] V),
    let b := X.frameChart
    let χ := extChartAt (𝓡 4) a
    let q := fun z => χ.symm z
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let R := restrictedFrame E b
    let U := normalizedActualAdjointFrame E b
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let read := fun z (Y : ASDAdjoint.Section E) =>
      τ z (T.continuousLinearMapAt ℝ (q z) (Y (q z)))
    let frame := fun z (B : E.Fiber (q z) ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (Y : ASDAdjoint.Section E) (v : E.Fiber (q z)),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (read z Y) (B v) =
          B (ASDAdjoint.AdjointFiber.toEnd _ (Y (q z)) v)
    IsOpen D → D ⊆ χ.target → MapsTo q D T.baseSet →
    MapsTo q D (complementFrameDomain E b) →
    ContDiffOn ℝ ∞ (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) D →
    (∀ z ∈ D, ∃ B, frame z B) →

    ∀ (H : E4 → E4) (O : Set E4), ContDiffOn ℝ ∞ H D → IsOpen O → MapsTo H D O →
    ∃ L : E4 × (Fin 4 → V) → E4 →L[ℝ] Matrix2,
      ContDiffOn ℝ ∞ L (D ×ˢ Set.univ) ∧
      (∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        (Z : Set Y) (φ : Y → E4), IsOpen Z → ContDiffOn ℝ ∞ φ Z → MapsTo φ Z D →
        ContDiffOn ℝ ∞ (H ∘ φ) Z ∧
        ContDiffOn ℝ ∞ (fun p : Y × (Fin 4 → V) =>
          (L (φ p.1, p.2)).comp (fderiv ℝ φ p.1)) (Z ×ˢ Set.univ)) ∧
    ∀ (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) →
    ∀ (g : ℕ → P → SU2),
    (∀ n p w, op (g n p : Matrix2) (R p w) = R p (f n p w)) →
    ∀ (u₀ : ℕ → E4 → SU2) (A B : ℕ → Fin 4 → E4 → V),
    let Q := fun n x => (u₀ n x : Matrix2)
    (∀ n, ContDiffOn ℝ 1 (Q n) O ∧ ∀ z ∈ O, ∀ j,
      fderiv ℝ (Q n) z (S4StereographicMetric.basis j) =
        Q n z * matrixRead (A n j z) - matrixRead (B n j z) * Q n z) →
    (∀ x ∈ D, ∃ C, frame x C ∧ ∀ n w, op (Q n (H x)) (C w) = C (f n (q x) w)) →
    let G₀ := fun n x => (g n (q x) : Matrix2)
    ∀ n, ∀ x ∈ D, DifferentiableAt ℝ (G₀ n) x ∧
    ∀ (v : E4) (r₀ r₁ d : V),
    let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) q x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
    (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
      let A := fun w => read w Y
      DifferentiableAt ℝ A x ∧ fderiv ℝ A x v + bracket r₀ (A x) =
        τ x (T.continuousLinearMapAt ℝ (q x) (S.nativeAdjoint.val Y (q x) u))) →
    (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
      let B := fun p => U p (Y p)
      ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ B (q x) ∧
      mvfderiv (𝓡 4) B (q x) u + bracket r₁ (B (q x)) = U (q x) (S.nativeAdjoint.val Y (q x) u)) →
    (∑ j : Fin 4, (fderiv ℝ H x v) j • matrixRead (A n j (H x))) =
      matrixRead (r₀ + τ x d) →
    fderiv ℝ (G₀ n) x v =
      G₀ n x * matrixRead (r₁ + U (q x) (T.symm (q x) d)) -
        L (x, fun j => B n j (H x)) v * G₀ n x := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P X a D τ b χ q T R U op read frame hD hχ hT hR hτ hframe H O hH hO hHO

  -- Both the frame change and the pullback operator are fixed before f.
  obtain ⟨σ, hσ, hunit, hdirection, hsections, hglobal⟩ :=
    one_frame_in_the_actual_fiber_matches_all_gauge_matrices_and_all_physical_section_derivatives
      S X a D τ hD hχ hT hR hτ hframe
  obtain ⟨L, hL, hpull, hsolve⟩ :=
    the_single_chosen_gauge_in_the_normalized_frame_has_the_correct_equation_in_every_lifted_direction
      D σ hD hσ hunit H O hH hO hHO
  refine ⟨L, hL, hpull, ?_⟩
  intro f hHerm hDet g hg u₀ A B Q hrow hcompatible G₀
  obtain ⟨g', _, hunique, hframes⟩ := hglobal f hHerm hDet
  have hequal : g = g' := hunique g hg

  -- Use uniqueness on the whole complement before restricting to q.
  have hpoint (y : E4) (hy : y ∈ D) :
      ∃ M : Matrix2, M * star M = 1 ∧
        (∀ c : V, matrixRead (σ y c) = M * matrixRead c * star M) ∧
        ∀ i, G₀ i y = M * Q i (H y) * star M := by
    obtain ⟨F, hF, hQ⟩ := hcompatible y hy
    obtain ⟨M, hright, _, hread, hvalue⟩ := hframes y hy F hF
    refine ⟨M, hright, hread, ?_⟩
    intro i
    change (g i (q y) : Matrix2) = M * Q i (H y) * star M
    rw [hequal]
    exact hvalue i (Q i (H y)) (hQ i)

  intro n
  obtain ⟨C, hC⟩ := hsolve (u₀ n) (A n) (B n) (hrow n).1 (hrow n).2
  let C₀ : E4 → Matrix2 := fun y => (C y : Matrix2)
  have hgerm : ∀ x ∈ D, G₀ n =ᶠ[𝓝 x] C₀ :=
    germ_of_the_actual_action D σ (fun i y => Q i (H y)) G₀ n C₀ hD hpoint
      (fun y hy => (hC y hy).1)
  intro x hx
  have heq : G₀ n =ᶠ[𝓝 x] C₀ := hgerm x hx
  have hdiff : DifferentiableAt ℝ C₀ x := (hC x hx).2.1
  refine ⟨hdiff.congr_of_eventuallyEq heq, ?_⟩
  intro v r₀ r₁ d u hchosen hnormalized hsource
  have htest := hsections x hx v r₀ r₁ hchosen hnormalized
  have hvelocity := (hC x hx).2.2 v r₀ r₁ (τ x d) htest hsource
  exact derivative_in_the_given_global_gauge (G₀ n) C₀ x v r₁ (τ x d)
    (U (q x) (T.symm (q x) d)) (σ x) (L (x, fun j => B n j (H x)) v)
    heq (hdirection x hx d) hvelocity

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalInverseWindowHasItsGaugeEquationForEveryLiftAndOneCommonNormalizedAction
