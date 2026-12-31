import KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualAdjointReadingsDetermineTheFullDifferentiatedMatrixOperatorAlongTheCurve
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

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
open OriginalTheTwoActualAdjointReadingsDetermineTheFullDifferentiatedMatrixOperatorAlongTheCurve OriginalTheActualPhysicalGaugeHasItsNormalizedSpecialUnitaryReadingOnEveryAtom
set_option synthInstance.maxHeartbeats 1550000
set_option maxRecDepth 49000
set_option maxHeartbeats 37000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
private abbrev actualVelocityOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualVelocityOperatorGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameTransportedGaugeOnTheCurveReadsThePhysicalReferenceAndTheActualPerturbationTogether

universe u

/-- Cancel the source reference in the target coordinates. The correction
is applied after transport, so its first term is the target reference. -/
private theorem cancel_source_reference
    (τ : V ≃ₗᵢ[ℝ] V) (r₀ r₁ a : V) :
    matrixRead (τ (r₀ + a)) + matrixRead (r₁ - τ r₀) =
      matrixRead (r₁ + τ a) := by
  obtain ⟨_, hsub, hadd, _, _⟩ :=
    the_original_adjoint_rows_read_the_same_unitary_matrix
  calc
    _ = (matrixRead (τ r₀) + matrixRead (τ a)) +
        (matrixRead r₁ - matrixRead (τ r₀)) := by
      rw [map_add, hadd, hsub]
    _ = matrixRead r₁ + matrixRead (τ a) := by abel
    _ = _ := (hadd r₁ (τ a)).symm

/-- Each perturbation may be specified separately. The reference and
its correction are the same for the whole family. -/
private theorem transfer_velocity_rows
    (τ : V ≃ₗᵢ[ℝ] V) (r₀ r₁ : V)
    (L : Matrix2 →L[ℝ] Matrix2)
    (hread : ∀ a : V, L (matrixRead a) = matrixRead (τ a))
    (A P₀ : ℕ → Matrix2)
    (hrows : ∀ n, ∃ a : V,
      A n = matrixRead (r₀ + a) ∧ P₀ n = matrixRead (r₁ + τ a)) :
    ∀ n, L (A n) + matrixRead (r₁ - τ r₀) = P₀ n := by
  intro n
  obtain ⟨a, ha, hp⟩ := hrows n
  rw [ha, hp, hread]
  exact cancel_source_reference τ r₀ r₁ a

/-- Work at one point, with the very frame supplied by the local action.
The operator is already fixed before this frame is chosen. -/
private theorem identify_local_matrix
    (τ : V ≃ₗᵢ[ℝ] V)
    (L : Matrix2 →L[ℝ] Matrix2)
    (hfull : ∀ D : Matrix2, D * star D = 1 →
      (∀ a : V, matrixRead (τ a) = D * matrixRead a * star D) →
      ∀ M, L M = D * M * star D)
    (D : Matrix2)
    (hright : D * star D = 1)
    (hread : ∀ a : V, matrixRead (τ a) = D * matrixRead a * star D)
    (Q : ℕ → Matrix2) (G : ℕ → SU2)
    (htransport : ∀ n, (G n : Matrix2) = D * Q n * star D) :
    ∀ n, L (Q n) = (G n : Matrix2) := by
  have hall : ∀ M, L M = D * M * star D :=
    hfull D hright hread
  intro n
  exact (hall (Q n)).trans (htransport n).symm

theorem both_the_unitary_action_and_the_physical_velocity_row_pass_through_the_same_differentiated_adjoint_reading :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (γ : ℝ → P S)
    (f : ℕ → ∀ p : P S, S.bundle.Fiber p ≃L[ℂ] S.bundle.Fiber p)
    (Q : ℕ → ℝ → Matrix2) (A P₀ : ℕ → Matrix2)
    (W : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V)
    (z : ℝ → E4) (t : ℝ) (v : E4) (r₀ r₁ : V),
    let E := S.bundle
    let U := restrictedFrame E X.frameChart
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) →
    let x := z t
    let F := fun y => (σ y).toContinuousLinearEquiv.toContinuousLinearMap
    let R := r₁ - σ x r₀
    IsOpen W → x ∈ W → ContDiffOn ℝ ∞ F W → HasDerivAt z v t →
    (∀ y ∈ W, ∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
      ∀ a : V, matrixRead (σ y a) = D * matrixRead a * star D) →
    (∀ a : V, ∃ A B : E4 → V, A x = a ∧
      DifferentiableAt ℝ A x ∧ DifferentiableAt ℝ B x ∧
      (∀ᶠ y in 𝓝 x, B y = σ y (A y)) ∧
      fderiv ℝ B x v + bracket r₁ (B x) = σ x (fderiv ℝ A x v + bracket r₀ (A x))) →
    (∀ᶠ s in 𝓝 t, ∃ B : E.Fiber (γ s) ≃ₗᵢ[ℂ] SU2Model,
      let D := op.symm ((B.symm.trans (U (γ s))).toContinuousLinearEquiv.toContinuousLinearMap)
      (∀ a : V, matrixRead (σ (z s) a) = D * matrixRead a * star D) ∧
      ∀ n w, op (Q n s) (B w) = B (f n (γ s) w)) →
    (∀ n, ∃ a : V, A n = matrixRead (r₀ + a) ∧ P₀ n = matrixRead (r₁ + σ x a)) →
    ∃ (T : ℝ → Matrix2 →L[ℝ] Matrix2) (dT : Matrix2 →L[ℝ] Matrix2) (r : Matrix2),
      HasDerivAt T dT t ∧
      (∀ M, dT M = T t M * r - r * T t M) ∧
      (∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧ ∀ M, T t M = D * M * star D) ∧
      (∀ n, ∀ᶠ s in 𝓝 t, ∀ w, op (T s (Q n s)) (U (γ s) w) = U (γ s) (f n (γ s) w)) ∧
      ∀ n, T t (A n) + r = P₀ n := by
  intro Knot disk ν omega S X γ f Q A P₀ W σ z t v r₀ r₁ E U op hHerm hDet x F R hW hx hF hz hunit hsections
    hlocal hrows
  obtain ⟨T, dT, hderiv, hcomm, hread, hnear, hfull⟩ :=
    the_same_reference_derivative_on_all_section_values_supplies_the_shift_in_every_moving_matrix_reading
      W σ z t v r₀ r₁ hW hx hF hz hunit hsections
  change ∀ M, dT M = T t M * matrixRead R - matrixRead R * T t M at hcomm
  obtain ⟨g, haction, hframes⟩ :=
    each_actual_fiber_action_has_one_normalized_special_unitary_reading_and_the_same_fixed_frame_changes
      S X f hHerm hDet

  -- The neighborhood can be kept common to all indices. We need no
  -- regularity of the local frames used to identify the matrix values.
  have hvalues : ∀ᶠ s in 𝓝 t, ∀ n, T s (Q n s) = (g n (γ s) : Matrix2) := by
    filter_upwards [hlocal] with s hs
    obtain ⟨B, hB⟩ := hs
    let D := op.symm ((B.symm.trans (U (γ s))).toContinuousLinearEquiv.toContinuousLinearMap)
    have hD : ∀ a : V, matrixRead (σ (z s) a) = D * matrixRead a * star D :=
      hB.1
    have hQ : ∀ n w, op (Q n s) (B w) = B (f n (γ s) w) :=
      hB.2
    have hframe := hframes (γ s) B
    have hright : D * star D = 1 := hframe.1
    have htransport : ∀ n, (g n (γ s) : Matrix2) = D * Q n s * star D := by
      intro n
      exact (hframe.2.2.2 n (Q n s) (hQ n)).2
    exact identify_local_matrix (σ (z s)) (T s) (hfull s) D hright hD
      (fun n => Q n s) (fun n => g n (γ s)) htransport

  have hfiber (n : ℕ) :
      ∀ᶠ s in 𝓝 t, ∀ w,
        op (T s (Q n s)) (U (γ s) w) = U (γ s) (f n (γ s) w) := by
    filter_upwards [hvalues] with s hs
    intro w
    rw [hs n]
    exact haction n (γ s) w

  have hrow : ∀ n, T t (A n) + matrixRead R = P₀ n :=
    transfer_velocity_rows (σ x) r₀ r₁ (T t) (hread t) A P₀ hrows
  exact ⟨T, dT, matrixRead R, hderiv, hcomm, hnear.self_of_nhds, hfiber, hrow⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheSameTransportedGaugeOnTheCurveReadsThePhysicalReferenceAndTheActualPerturbationTogether
