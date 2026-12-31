import KnotHolonomy.ProofExecution20261113.OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
import KnotHolonomy.ProofExecution20261113.OriginalTheSmoothChangeOnAnOrdinaryPatchCarriesTheSamePhysicalReadingsToTheActualLoopVelocity
import KnotHolonomy.ProofExecution20261113.OriginalTheActualPhysicalGaugeHasItsNormalizedSpecialUnitaryReadingOnEveryAtom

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
open private normalized_derivative_in_coordinates pair_of_section_readings from
  KnotHolonomy.ProofExecution20261113.OriginalTheSmoothChangeOnAnOrdinaryPatchCarriesTheSamePhysicalReadingsToTheActualLoopVelocity
set_option maxHeartbeats 231000000
set_option maxRecDepth 80000
set_option synthInstance.maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheGaugeActionAndBothPhysicalDerivativesChangeByOneFixedSmoothFrameOnTheWholeOrdinaryPatch

universe u

/-- The equality on the actual fiber fixes the normalized matrix even away
from the chosen patch. No choice of a section or of a local lift enters. -/
private theorem global_uniqueness_of_the_fiber_action
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S)
    (f : ℕ → ∀ p : ASDGeometry.Complement S.completion, S.bundle.Fiber p ≃L[ℂ] S.bundle.Fiber p)
    (g h : ℕ → ASDGeometry.Complement S.completion → SU2) :
    let R := restrictedFrame S.bundle X.frameChart
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ n p w, op (g n p : Matrix2) (R p w) = R p (f n p w)) →
    (∀ n p w, op (h n p : Matrix2) (R p w) = R p (f n p w)) →
    h = g := by
  intro R op hg hh
  funext n p
  apply Subtype.ext
  apply op.injective
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := (R p).surjective z
  exact (hh n p w).trans (hg n p w).symm

/-- Fix the adjoint change before reading the gauge. The matrix of the
specified complex frame, including its phase, is used in both formulas. -/
private theorem gauge_in_every_compatible_frame
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (D : Set E4) (q : E4 → ASDGeometry.Complement S.completion)
    (σ : E4 → V ≃ₗᵢ[ℝ] V)
    (frame : ∀ x : E4, (S.bundle.Fiber (q x) ≃ₗᵢ[ℂ] SU2Model) → Prop) :
    let E := S.bundle
    let R := restrictedFrame E X.frameChart
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ x ∈ D, ∀ B, frame x B →
      let M := op.symm ((B.symm.trans (R (q x))).toContinuousLinearEquiv.toContinuousLinearMap)
      ∀ c : V, matrixRead (σ x c) = M * matrixRead c * star M) →
    ∀ (f : ℕ → ∀ p : ASDGeometry.Complement S.completion, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) →
      ∃ g : ℕ → ASDGeometry.Complement S.completion → SU2,
        (∀ n p w, op (g n p : Matrix2) (R p w) = R p (f n p w)) ∧
        (∀ h : ℕ → ASDGeometry.Complement S.completion → SU2,
          (∀ n p w, op (h n p : Matrix2) (R p w) = R p (f n p w)) → h = g) ∧
        ∀ x ∈ D, ∀ B, frame x B →
          ∃ M : Matrix2, M * star M = 1 ∧ star M * M = 1 ∧
            (∀ c : V, matrixRead (σ x c) = M * matrixRead c * star M) ∧
            ∀ (n : ℕ) (Q : Matrix2), (∀ w, op Q (B w) = B (f n (q x) w)) →
              (g n (q x) : Matrix2) = M * Q * star M := by
  intro E R op hmatrix f hHerm hDet
  obtain ⟨g, haction, hframes⟩ :=
    each_actual_fiber_action_has_one_normalized_special_unitary_reading_and_the_same_fixed_frame_changes
      S X f hHerm hDet
  refine ⟨g, haction, ?_, ?_⟩
  · intro h hh
    exact global_uniqueness_of_the_fiber_action S X f g h haction hh
  · intro x hx B hB
    let M := op.symm ((B.symm.trans (R (q x))).toContinuousLinearEquiv.toContinuousLinearMap)
    have hframe := hframes (q x) B
    have hright : M * star M = 1 := hframe.1
    have hleft : star M * M = 1 := hframe.2.1
    have hread : ∀ c : V, matrixRead (σ x c) = M * matrixRead c * star M :=
      hmatrix x hx B hB
    refine ⟨M, hright, hleft, hread, ?_⟩
    intro n Q hQ
    exact (hframe.2.2.2 n Q hQ).2

/-- Recover a direction given by its ordinary coordinates. The inverse
trivialization used in the physical row is the bundle map T.symm. -/
private theorem ordinary_direction_in_the_normalized_frame :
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
    ∀ (a p : ASDGeometry.Complement G) (U : ASDAdjoint.Fiber E p ≃ₗᵢ[ℝ] V)
      (τ σ : V ≃ₗᵢ[ℝ] V),
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    p ∈ T.baseSet →
    (∀ y, U y = σ (τ (T.continuousLinearMapAt ℝ p y))) →
    ∀ d : V, U (T.symm p d) = σ (τ d) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  intro a p U τ σ T hp hchange d
  have hrecover : T.continuousLinearMapAt ℝ p (T.symm p d) = d :=
    (congrArg (T.continuousLinearMapAt ℝ p)
      (T.symmL_apply (R := ℝ) hp d).symm).trans
        (T.continuousLinearMapAt_symmL (R := ℝ) hp d)
  exact (hchange (T.symm p d)).trans (congrArg (fun y => σ (τ y)) hrecover)

/-- Prescribe the chosen value first. Both derivatives are evaluated on
the same smooth section and the same pushed-forward tangent vector. -/
private theorem derivatives_of_one_actual_section :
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
    ∀ (X : Atom S) (a : P) (D : Set E4) (τ σ : E4 → V ≃ₗᵢ[ℝ] V),
    let χ := extChartAt (𝓡 4) a
    let q := fun z => χ.symm z
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U := normalizedActualAdjointFrame E X.frameChart
    let read := fun z (Y : ASDAdjoint.Section E) =>
      τ z (T.continuousLinearMapAt ℝ (q z) (Y (q z)))
    IsOpen D → D ⊆ χ.target →
    (∀ y ∈ D, ∀ d : ASDAdjoint.Fiber E (q y),
      U (q y) d = σ y (τ y (T.continuousLinearMapAt ℝ (q y) d))) →
    ∀ x ∈ D,
    (∀ c : V, ∃ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y ∧ read x Y = c) →
    ∀ (v : E4) (r₀ r₁ : V),
    let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) q x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
    (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
      let A := fun w => read w Y
      DifferentiableAt ℝ A x ∧ fderiv ℝ A x v + bracket r₀ (A x) =
        τ x (T.continuousLinearMapAt ℝ (q x) (S.nativeAdjoint.val Y (q x) u))) →
    (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
      let B := fun p => U p (Y p)
      ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ B (q x) ∧
      mvfderiv (𝓡 4) B (q x) u + bracket r₁ (B (q x)) = U (q x) (S.nativeAdjoint.val Y (q x) u)) →
    ∀ c : V, ∃ A B : E4 → V, A x = c ∧
      DifferentiableAt ℝ A x ∧ DifferentiableAt ℝ B x ∧
      (∀ᶠ y in 𝓝 x, B y = σ y (A y)) ∧
      fderiv ℝ B x v + bracket r₁ (B x) =
        σ x (fderiv ℝ A x v + bracket r₀ (A x)) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P X a D τ σ χ q T U read hD hχ hchange x hx hreal v r₀ r₁ u hchosen hnormalized c
  obtain ⟨Y, hY, hc⟩ := hreal c
  let C : E4 → V := fun y => read y Y
  let B : P → V := fun p => U p (Y p)
  let d : ASDAdjoint.Fiber E (q x) := S.nativeAdjoint.val Y (q x) u
  let L : ASDAdjoint.Fiber E (q x) → V :=
    fun y => τ x (T.continuousLinearMapAt ℝ (q x) y)
  have hC : DifferentiableAt ℝ C x := (hchosen Y hY).1
  have h₀ : fderiv ℝ C x v + bracket r₀ (C x) = L d :=
    (hchosen Y hY).2
  have hB : ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ B (q x) :=
    (hnormalized Y hY).1
  have hnative : mvfderiv (𝓡 4) B (q x) u + bracket r₁ (B (q x)) = U (q x) d :=
    (hnormalized Y hY).2
  obtain ⟨hdiff, hchain⟩ :=
    normalized_derivative_in_coordinates G a x v B (hχ hx) hB
  have h₁ : fderiv ℝ (B ∘ q) x v + bracket r₁ ((B ∘ q) x) = U (q x) d := by
    rw [hchain]
    exact hnative
  have hnear (y : E4) (hy : y ∈ D) : (B ∘ q) y = σ y (C y) :=
    hchange y hy (Y (q y))
  exact pair_of_section_readings D σ x v r₀ r₁ c C (B ∘ q) L (U (q x)) d
    hD hx hc hC hdiff hnear (hchange x hx) h₀ h₁

theorem one_frame_in_the_actual_fiber_matches_all_gauge_matrices_and_all_physical_section_derivatives :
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

    ∃ σ : E4 → V ≃ₗᵢ[ℝ] V,
    ContDiffOn ℝ ∞ (fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
    (∀ x ∈ D, ∃ M : Matrix2, M * star M = 1 ∧ star M * M = 1 ∧
      ∀ c : V, matrixRead (σ x c) = M * matrixRead c * star M) ∧
    (∀ x ∈ D, ∀ d : V, U (q x) (T.symm (q x) d) = σ x (τ x d)) ∧
    (∀ x ∈ D, ∀ (v : E4) (r₀ r₁ : V),
    let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) q x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
    (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
      let A := fun w => read w Y
      DifferentiableAt ℝ A x ∧ fderiv ℝ A x v + bracket r₀ (A x) =
        τ x (T.continuousLinearMapAt ℝ (q x) (S.nativeAdjoint.val Y (q x) u))) →
    (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
      let B := fun p => U p (Y p)
      ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ B (q x) ∧
      mvfderiv (𝓡 4) B (q x) u + bracket r₁ (B (q x)) = U (q x) (S.nativeAdjoint.val Y (q x) u)) →
    ∀ c : V, ∃ A B : E4 → V, A x = c ∧
      DifferentiableAt ℝ A x ∧ DifferentiableAt ℝ B x ∧
      (∀ᶠ y in 𝓝 x, B y = σ y (A y)) ∧
      fderiv ℝ B x v + bracket r₁ (B x) =
        σ x (fderiv ℝ A x v + bracket r₀ (A x))) ∧
    ∀ (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) →
      ∃ g : ℕ → P → SU2,
        (∀ n p w, op (g n p : Matrix2) (R p w) = R p (f n p w)) ∧
        (∀ h : ℕ → P → SU2,
          (∀ n p w, op (h n p : Matrix2) (R p w) = R p (f n p w)) → h = g) ∧
        ∀ x ∈ D, ∀ B, frame x B →
          ∃ M : Matrix2, M * star M = 1 ∧ star M * M = 1 ∧
            (∀ c : V, matrixRead (σ x c) = M * matrixRead c * star M) ∧
            ∀ (n : ℕ) (Q : Matrix2), (∀ w, op Q (B w) = B (f n (q x) w)) →
              (g n (q x) : Matrix2) = M * Q * star M := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P X a D τ b χ q T R U op read frame hD hχ hT hR hτ hframe
  obtain ⟨σ, hσ, hpoint⟩ :=
    the_normalized_loop_reading_is_one_smooth_change_from_the_entire_chosen_lift_with_its_exact_unitary_matrix
      S a b D τ hD hχ hT hR hτ hframe
  have hchange (y : E4) (hy : y ∈ D) (d : ASDAdjoint.Fiber E (q y)) :
      U (q y) d = σ y (τ y (T.continuousLinearMapAt ℝ (q y) d)) :=
    (hpoint y hy).1 d
  have hunit (y : E4) (hy : y ∈ D) :
      ∃ M : Matrix2, M * star M = 1 ∧ star M * M = 1 ∧
        ∀ c : V, matrixRead (σ y c) = M * matrixRead c * star M :=
    (hpoint y hy).2.2.1
  have hmatrix (y : E4) (hy : y ∈ D) (B : E.Fiber (q y) ≃ₗᵢ[ℂ] SU2Model) (hB : frame y B) :
      let M := op.symm ((B.symm.trans (R (q y))).toContinuousLinearEquiv.toContinuousLinearMap)
      ∀ c : V, matrixRead (σ y c) = M * matrixRead c * star M :=
    (hpoint y hy).2.2.2 B hB
  refine ⟨σ, hσ, hunit, ?_, ?_, ?_⟩
  · intro x hx
    exact ordinary_direction_in_the_normalized_frame S a (q x) (U (q x))
      (τ x) (σ x) (hT hx) (hchange x hx)
  · intro x hx
    exact derivatives_of_one_actual_section S X a D τ σ hD hχ hchange x hx
      (hpoint x hx).2.1
  · exact gauge_in_every_compatible_frame S X D q σ frame hmatrix

end KnotHolonomy.ProofExecution20261113.OriginalTheGaugeActionAndBothPhysicalDerivativesChangeByOneFixedSmoothFrameOnTheWholeOrdinaryPatch
