import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative
import KnotHolonomy.ProofExecution20261113.OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open ASDSectors (SU2Model)
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup
open OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative
set_option maxHeartbeats 50000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothTransportOfAllSectionsActsOnEveryContinuousSpecialUnitaryReading

universe u v

-- Recover the specified adjoint transformation from the two readings.
-- The parameter space need not come with a distinguished section at any v.
private theorem recover_adjoint_values
    {Γ : Type v}
    (a b : Γ → V)
    (σ ρ : V ≃ₗᵢ[ℝ] V)
    (L : Matrix2 →L[ℝ] Matrix2)
    (onto : Function.Surjective a)
    (given : ∀ γ, b γ = σ (a γ))
    (observed : ∀ γ, b γ = ρ (a γ))
    (read : ∀ r, L (matrixRead r) = matrixRead (ρ r)) :
    ∀ r, L (matrixRead r) = matrixRead (σ r) := by
  have agree (r : V) : ρ r = σ r := by
    obtain ⟨γ, hγ⟩ := onto r
    calc
      ρ r = ρ (a γ) := congrArg ρ hγ.symm
      _ = b γ := (observed γ).symm
      _ = σ (a γ) := given γ
      _ = σ r := congrArg σ hγ
  intro r
  calc
    L (matrixRead r) = matrixRead (ρ r) := read r
    _ = matrixRead (σ r) := congrArg matrixRead (agree r)

-- L was supplied only as a real continuous linear map. Its vector
-- action in the two complex frames determines the missing scalar law.
private theorem scalar_laws_from_vector_action
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A B : W ≃ₗᵢ[ℂ] SU2Model)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (L : Matrix2 →L[ℝ] Matrix2)
    (action : ∀ M x, op (L M) (B x) = B (A.symm (op M (A x)))) :
    L 1 = 1 ∧ ∀ (c : ℂ) (M : Matrix2), L (c • M) = c • L M := by
  have identity_action (y : SU2Model) : op 1 y = y := by
    rw [map_one]
    rfl
  have unit_on_frame (x : W) : op (L 1) (B x) = op 1 (B x) := by
    calc
      op (L 1) (B x) = B (A.symm (op 1 (A x))) := action 1 x
      _ = B (A.symm (A x)) := by rw [identity_action]
      _ = B x := by rw [A.symm_apply_apply]
      _ = op 1 (B x) := (identity_action _).symm
  have unit : L 1 = 1 := by
    apply op.injective
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := B.surjective y
    exact unit_on_frame x
  have scalar_action (c : ℂ) (M : Matrix2) (y : SU2Model) :
      op (c • M) y = c • op M y := by
    have h : op (c • M) = c • op M := op.map_smul' c M
    rw [h]
    rfl
  have scalar_in_frames (c : ℂ) (y : SU2Model) :
      B (A.symm (c • y)) = c • B (A.symm y) := by
    calc
      B (A.symm (c • y)) = B (c • A.symm y) :=
        congrArg B (map_smul A.symm c y)
      _ = c • B (A.symm y) := map_smul B c _
  refine ⟨unit, ?_⟩
  intro c M
  apply op.injective
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := B.surjective y
  calc
    op (L (c • M)) (B x) = B (A.symm (op (c • M) (A x))) :=
      action (c • M) x
    _ = B (A.symm (c • op M (A x))) := by
      rw [scalar_action]
    _ = c • B (A.symm (op M (A x))) :=
      scalar_in_frames c _
    _ = c • op (L M) (B x) :=
      congrArg (fun y : SU2Model => c • y) (action M x).symm
    _ = op (c • L M) (B x) :=
      (scalar_action c (L M) (B x)).symm

-- Evaluate on the scalar, real adjoint and imaginary adjoint parts
-- separately, keeping the order of addition used by the smooth extension.
private theorem evaluate_three_parts
    (L : Matrix2 →L[ℝ] Matrix2)
    (σ : V ≃ₗᵢ[ℝ] V)
    (unit : L 1 = 1)
    (scalar : ∀ (c : ℂ) (M : Matrix2), L (c • M) = c • L M)
    (read : ∀ r, L (matrixRead r) = matrixRead (σ r)) :
    ∀ (c : ℂ) (r s : V),
      L (c • (1 : Matrix2) + matrixRead r + Complex.I • matrixRead s) =
        c • (1 : Matrix2) + matrixRead (σ r) + Complex.I • matrixRead (σ s) := by
  intro c r s
  have central : L (c • (1 : Matrix2)) = c • (1 : Matrix2) := by
    calc
      L (c • (1 : Matrix2)) = c • L 1 := scalar c 1
      _ = c • (1 : Matrix2) :=
        congrArg (fun N : Matrix2 => c • N) unit
  have first_two :
      L (c • (1 : Matrix2) + matrixRead r) =
        c • (1 : Matrix2) + matrixRead (σ r) := by
    calc
      L (c • (1 : Matrix2) + matrixRead r) =
          L (c • (1 : Matrix2)) + L (matrixRead r) :=
        map_add L _ _
      _ = c • (1 : Matrix2) + matrixRead (σ r) :=
        congrArg₂ (fun M N : Matrix2 => M + N) central (read r)
  have last :
      L (Complex.I • matrixRead s) = Complex.I • matrixRead (σ s) := by
    calc
      L (Complex.I • matrixRead s) = Complex.I • L (matrixRead s) :=
        scalar Complex.I _
      _ = Complex.I • matrixRead (σ s) :=
        congrArg (fun N : Matrix2 => Complex.I • N) (read s)
  calc
    L (c • (1 : Matrix2) + matrixRead r + Complex.I • matrixRead s) =
        L (c • (1 : Matrix2) + matrixRead r) + L (Complex.I • matrixRead s) :=
      map_add L _ _
    _ = c • (1 : Matrix2) + matrixRead (σ r) + Complex.I • matrixRead (σ s) :=
      congrArg₂ (fun M N : Matrix2 => M + N) first_two last

-- No choice of a decomposition needs to vary smoothly with the matrix.
-- Pointwise existence suffices for equality of the two operators.
private theorem identify_matrix_operators
    (T L : Matrix2 →L[ℝ] Matrix2)
    (σ : V ≃ₗᵢ[ℝ] V)
    (decompose : ∀ M : Matrix2, ∃ (c : ℂ) (r s : V),
      M = c • (1 : Matrix2) + matrixRead r + Complex.I • matrixRead s)
    (smooth_value : ∀ (c : ℂ) (r s : V),
      T (c • (1 : Matrix2) + matrixRead r + Complex.I • matrixRead s) =
        c • (1 : Matrix2) + matrixRead (σ r) + Complex.I • matrixRead (σ s))
    (unit : L 1 = 1)
    (scalar : ∀ (c : ℂ) (M : Matrix2), L (c • M) = c • L M)
    (read : ∀ r, L (matrixRead r) = matrixRead (σ r)) :
    T = L := by
  apply ContinuousLinearMap.ext
  intro M
  obtain ⟨c, r, s, hM⟩ := decompose M
  calc
    T M = T (c • (1 : Matrix2) + matrixRead r + Complex.I • matrixRead s) :=
      congrArg T hM
    _ = c • (1 : Matrix2) + matrixRead (σ r) + Complex.I • matrixRead (σ s) :=
      smooth_value c r s
    _ = L (c • (1 : Matrix2) + matrixRead r + Complex.I • matrixRead s) :=
      (evaluate_three_parts L σ unit scalar read c r s).symm
    _ = L M := congrArg L hM.symm

-- Read both actions against the same map of W. The inverse implication
-- cancels B before applying A, so it needs no inverse matrix transport.
private theorem compare_frame_readings
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A B : W ≃ₗᵢ[ℂ] SU2Model)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (M N : Matrix2)
    (action : ∀ x, op N (B x) = B (A.symm (op M (A x))))
    (f : W ≃L[ℂ] W) :
    (∀ x, op M (A x) = A (f x)) ↔
      (∀ x, op N (B x) = B (f x)) := by
  constructor
  · intro hA x
    calc
      op N (B x) = B (A.symm (op M (A x))) := action x
      _ = B (A.symm (A (f x))) :=
        congrArg (fun y : SU2Model => B (A.symm y)) (hA x)
      _ = B (f x) := congrArg B (A.symm_apply_apply (f x))
  · intro hB x
    have from_B : A.symm (op M (A x)) = f x := by
      apply B.injective
      calc
        B (A.symm (op M (A x))) = op N (B x) := (action x).symm
        _ = B (f x) := hB x
    calc
      op M (A x) = A (A.symm (op M (A x))) :=
        (A.apply_symm_apply _).symm
      _ = A (f x) := congrArg A from_B

theorem one_smooth_matrix_transport_for_all_fibers_agrees_with_every_reading_of_every_actual_special_unitary_action :
  ∀ (D : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let F := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
    IsOpen D → ContDiffOn ℝ ∞ F D →
    ∃ T : E4 → Matrix2 →L[ℝ] Matrix2,
      ContDiffOn ℝ ∞ T D ∧ ∀ z ∈ D,
        ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
          (A B : W ≃ₗᵢ[ℂ] SU2Model) {Γ : Type v} (a b : Γ → V) (Z : Γ → (W →L[ℂ] W)),
          Function.Surjective a → (∀ γ, b γ = σ z (a γ)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x)) →
          ∀ Y : Matrix2, Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
            T z Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
            ∀ f : W ≃L[ℂ] W,
              (∀ x, op Y (A x) = A (f x)) ↔
              (∀ x, op (T z Y) (B x) = B (f x)) := by
  intro D σ
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  refine fun hD hF => ?_
  -- Fix the single smooth family before introducing any fiber or frame.
  obtain ⟨decompose, T, smooth, _, packed, _⟩ :=
    a_smooth_adjoint_frame_extends_to_all_complex_matrices_with_the_same_differentiated_commutator
      D σ hD hF
  refine ⟨T, smooth, ?_⟩
  intro z _ W _ _ A B Γ a b Z onto given ha hb
  -- The destination is the first frame of the universal reading theorem.
  obtain ⟨ρ, L, Φ, observed, read, special, _, _, action, _⟩ :=
    every_universal_reading_in_a_second_unitary_frame_recovers_the_same_fiber_endomorphism_and_determinant
      B A b a Z hb ha
  have adjoint : ∀ r, L (matrixRead r) = matrixRead (σ z r) :=
    recover_adjoint_values a b (σ z) ρ L onto given observed read
  obtain ⟨unit, scalar⟩ :=
    scalar_laws_from_vector_action A B op L action
  have same : T z = L :=
    identify_matrix_operators (T z) L (σ z) decompose (packed z)
      unit scalar adjoint
  intro Y hY
  let g : SU2 := ⟨Y, hY⟩
  have value : T z Y = (Φ g : Matrix2) := by
    calc
      T z Y = L Y := congrArg (fun U : Matrix2 →L[ℝ] Matrix2 => U Y) same
      _ = (Φ g : Matrix2) := special g
  constructor
  · rw [value]
    exact (Φ g).property
  · intro f
    have transported (x : W) :
        op (T z Y) (B x) = B (A.symm (op Y (A x))) := by
      rw [same]
      exact action Y x
    exact compare_frame_readings A B op Y (T z Y) transported f

end KnotHolonomy.ProofExecution20261113.OriginalSmoothTransportOfAllSectionsActsOnEveryContinuousSpecialUnitaryReading
