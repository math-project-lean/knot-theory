import KnotHolonomy.ProofExecution20261113.OriginalAdjointTransportDeterminesTheActualSpecialUnitaryCocycle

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
open OriginalAdjointTransportDeterminesTheActualSpecialUnitaryCocycle

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalFrameComparisonsIgnoreTheChoiceOfTargetLift

universe u

/-- The two comparisons of the same section determine the intervening
isometry on each sampled value. Surjectivity extends the matrix identity
to the entire real space on which the original transports are specified. -/
private theorem intermediate_frame
    {Γ : Type u} (a b c : Γ → V)
    (τ σ : V ≃ₗᵢ[ℝ] V) (D : SU2)
    (hb : Function.Surjective b)
    (ha : ∀ γ, a γ = τ (b γ))
    (hc : ∀ γ, a γ = σ (c γ))
    (hdeck : ∀ γ, matrixRead (c γ) =
      (D : Matrix2) * matrixRead (b γ) * star (D : Matrix2)) :
    ∃ ρ : V ≃ₗᵢ[ℝ] V,
      (∀ v, σ (ρ v) = τ v) ∧
      ∀ v, matrixRead (ρ v) =
        (D : Matrix2) * matrixRead v * star (D : Matrix2) := by
  let ρ := τ.trans σ.symm
  have route (v : V) : σ (ρ v) = τ v := by
    change σ (σ.symm (τ v)) = τ v
    exact σ.apply_symm_apply (τ v)
  have sampled (γ : Γ) : ρ (b γ) = c γ := by
    apply σ.injective
    calc
      σ (ρ (b γ)) = τ (b γ) := route (b γ)
      _ = a γ := (ha γ).symm
      _ = σ (c γ) := hc γ
  refine ⟨ρ, route, ?_⟩
  intro v
  obtain ⟨γ, hγ⟩ := hb v
  calc
    matrixRead (ρ v) = matrixRead (ρ (b γ)) :=
      congrArg (fun t => matrixRead (ρ t)) hγ.symm
    _ = matrixRead (c γ) := congrArg matrixRead (sampled γ)
    _ = (D : Matrix2) * matrixRead (b γ) * star (D : Matrix2) :=
      hdeck γ
    _ = (D : Matrix2) * matrixRead v * star (D : Matrix2) := by
      rw [hγ]

/-- Relate the inverse in the group to the adjoint in the matrix ring.
The left cancellation identity is also used in multiplying conjugates. -/
private theorem inverse_on_matrices (D : SU2) :
    ((D⁻¹ : SU2) : Matrix2) = star (D : Matrix2) ∧
    star (D : Matrix2) * (D : Matrix2) = 1 := by
  have leftInv :
      ((D⁻¹ : SU2) : Matrix2) * (D : Matrix2) = 1 := by
    change ((D⁻¹ * D : SU2) : Matrix2) = 1
    exact congrArg (fun g : SU2 => (g : Matrix2)) (inv_mul_cancel D)
  have rightInv : (D : Matrix2) * star (D : Matrix2) = 1 :=
    Unitary.mul_star_self_of_mem D.property.1
  have identify : ((D⁻¹ : SU2) : Matrix2) = star (D : Matrix2) := by
    calc
      ((D⁻¹ : SU2) : Matrix2) =
          ((D⁻¹ : SU2) : Matrix2) * 1 := (mul_one _).symm
      _ = ((D⁻¹ : SU2) : Matrix2) *
          ((D : Matrix2) * star (D : Matrix2)) :=
        congrArg (fun M : Matrix2 => ((D⁻¹ : SU2) : Matrix2) * M)
          rightInv.symm
      _ = (((D⁻¹ : SU2) : Matrix2) * (D : Matrix2)) *
          star (D : Matrix2) := (mul_assoc _ _ _).symm
      _ = 1 * star (D : Matrix2) := by rw [leftInv]
      _ = star (D : Matrix2) := one_mul _
  refine ⟨identify, ?_⟩
  rw [← identify]
  exact leftInv

/-- Extend the deck action to a real operator on all matrices and
verify the three restrictions required by the composition theorem. -/
private theorem conjugation_operator
    (ρ : V ≃ₗᵢ[ℝ] V) (D : SU2)
    (hρ : ∀ v, matrixRead (ρ v) =
      (D : Matrix2) * matrixRead v * star (D : Matrix2)) :
    ∃ L : Matrix2 →L[ℝ] Matrix2,
      (∀ v, L (matrixRead v) = matrixRead (ρ v)) ∧
      (∀ g : SU2, L (g : Matrix2) = ((D * g * D⁻¹ : SU2) : Matrix2)) ∧
      ∀ M N, L (M * N) = L M * L N := by
  let d : Matrix2 := D
  let e : Matrix2 := star d
  let C : Matrix2 →ₗ[ℝ] Matrix2 :=
    { toFun := fun M => d * M * e
      map_add' := by
        intro M N
        change d * (M + N) * e = d * M * e + d * N * e
        rw [mul_add, add_mul]
      map_smul' := by
        intro r M
        change d * (r • M) * e = r • (d * M * e)
        rw [mul_smul_comm, smul_mul_assoc] }
  let L : Matrix2 →L[ℝ] Matrix2 := C.toContinuousLinearMap
  have formula (M : Matrix2) : L M = d * M * e := rfl
  obtain ⟨hinv, hcancel⟩ := inverse_on_matrices D
  have he : ((D⁻¹ : SU2) : Matrix2) = e := hinv
  have hed : e * d = 1 := hcancel
  refine ⟨L, ?_, ?_, ?_⟩
  · intro v
    calc
      L (matrixRead v) = d * matrixRead v * e := formula _
      _ = matrixRead (ρ v) := (hρ v).symm
  · intro g
    calc
      L (g : Matrix2) = d * (g : Matrix2) * e := formula _
      _ = d * (g : Matrix2) * ((D⁻¹ : SU2) : Matrix2) :=
        congrArg (fun M : Matrix2 => d * (g : Matrix2) * M) he.symm
      _ = ((D * g * D⁻¹ : SU2) : Matrix2) := rfl
  · intro M N
    have inner : e * (d * N * e) = N * e := by
      calc
        e * (d * N * e) = (e * (d * N)) * e :=
          (mul_assoc _ _ _).symm
        _ = ((e * d) * N) * e := by rw [← mul_assoc e d N]
        _ = (1 * N) * e := by rw [hed]
        _ = N * e := by rw [one_mul]
    calc
      L (M * N) = d * (M * N) * e := formula _
      _ = (d * M) * N * e := by rw [mul_assoc d M N]
      _ = (d * M) * (N * e) := mul_assoc _ _ _
      _ = (d * M) * (e * (d * N * e)) :=
        congrArg (fun X : Matrix2 => (d * M) * X) inner.symm
      _ = (d * M * e) * (d * N * e) := (mul_assoc _ _ _).symm
      _ = L M * L N := by rw [formula M, formula N]

/-- The second lift is the outer transport. The whole route has
operator T because its action on the real rows is σ after ρ. -/
private theorem compare_lifted_actions
    (τ σ ρ : V ≃ₗᵢ[ℝ] V)
    (T P : Matrix2 →L[ℝ] Matrix2)
    (Ψ Φ : SU2 → SU2) (D : SU2)
    (route : ∀ v, σ (ρ v) = τ v)
    (hρ : ∀ v, matrixRead (ρ v) =
      (D : Matrix2) * matrixRead v * star (D : Matrix2))
    (hT : ∀ v, T (matrixRead v) = matrixRead (τ v))
    (hΨ : ∀ g : SU2, T (g : Matrix2) = (Ψ g : Matrix2))
    (mulT : ∀ M N, T (M * N) = T M * T N)
    (hP : ∀ v, P (matrixRead v) = matrixRead (σ v))
    (hΦ : ∀ g : SU2, P (g : Matrix2) = (Φ g : Matrix2))
    (mulP : ∀ M N, P (M * N) = P M * P N) :
    ∀ g : SU2, Φ (D * g * D⁻¹) = Ψ g := by
  obtain ⟨L, hL, hgroup, mulL⟩ := conjugation_operator ρ D hρ
  have htotal (v : V) : T (matrixRead v) = matrixRead (σ (ρ v)) := by
    calc
      T (matrixRead v) = matrixRead (τ v) := hT v
      _ = matrixRead (σ (ρ v)) := congrArg matrixRead (route v).symm
  let conjugate : SU2 → SU2 := fun g => D * g * D⁻¹
  have lift (g : SU2) : L (g : Matrix2) = (conjugate g : Matrix2) :=
    hgroup g
  have outer :=
    the_same_adjoint_transport_agrees_with_every_actual_frame_and_cancels_on_triple_overlaps
      σ P Φ hP hΦ mulP
  have both := outer.2.2 ρ L T conjugate Ψ
    hL htotal lift hΨ mulL mulT
  exact both.1

/-- Read a left quotient as a single group value. This does not
require assuming that a matrix extension preserves arbitrary adjoints. -/
private theorem read_ordered_pair
    (P : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2)
    (hΦ : ∀ g : SU2, P (g : Matrix2) = (Φ g : Matrix2))
    (x y : SU2) :
    P (star (x : Matrix2) * (y : Matrix2)) =
      (Φ (x⁻¹ * y) : Matrix2) := by
  have hx : ((x⁻¹ : SU2) : Matrix2) = star (x : Matrix2) :=
    (inverse_on_matrices x).1
  have pair : star (x : Matrix2) * (y : Matrix2) =
      ((x⁻¹ * y : SU2) : Matrix2) := by
    calc
      star (x : Matrix2) * (y : Matrix2) =
          ((x⁻¹ : SU2) : Matrix2) * (y : Matrix2) :=
        congrArg (fun M : Matrix2 => M * (y : Matrix2)) hx.symm
      _ = ((x⁻¹ * y : SU2) : Matrix2) := rfl
  calc
    P (star (x : Matrix2) * (y : Matrix2)) =
        P ((x⁻¹ * y : SU2) : Matrix2) := congrArg P pair
    _ = (Φ (x⁻¹ * y) : Matrix2) := hΦ _


theorem two_transports_of_all_the_same_sections_give_the_same_special_unitary_and_pair_values_on_every_deck_word :
  ∀ {Γ : Type u} (a b c : Γ → V)
    (τ σ : V ≃ₗᵢ[ℝ] V) (T P : Matrix2 →L[ℝ] Matrix2) (Ψ Φ : SU2 → SU2)
    (D : SU2) (U W : ℕ → SU2),
    Function.Surjective b →
    (∀ γ, a γ = τ (b γ)) → (∀ γ, a γ = σ (c γ)) →
    (∀ γ, matrixRead (c γ) = (D : Matrix2) * matrixRead (b γ) * star (D : Matrix2)) →
    (∀ v, T (matrixRead v) = matrixRead (τ v)) →
    (∀ g : SU2, T (g : Matrix2) = (Ψ g : Matrix2)) →
    (∀ M N, T (M * N) = T M * T N) →
    (∀ v, P (matrixRead v) = matrixRead (σ v)) →
    (∀ g : SU2, P (g : Matrix2) = (Φ g : Matrix2)) →
    (∀ M N, P (M * N) = P M * P N) →
    (∀ n, W n = D * U n * D⁻¹) →
    (∀ g : SU2, Φ (D * g * D⁻¹) = Ψ g) ∧
    (∀ n, Φ (W n) = Ψ (U n)) ∧
    (∀ m n, P (star (W m : Matrix2) * (W n : Matrix2)) =
      T (star (U m : Matrix2) * (U n : Matrix2))) ∧
    ∀ (A : ℕ → SU2) (m n : ℕ),
      let h := fun i => (A i : Matrix2) * star (Ψ (U i) : Matrix2)
      let g := fun i => (A i : Matrix2) * star (Φ (W i) : Matrix2)
      g m = h m ∧ g m * star (g n) = h m * star (h n) := by
  intro Γ a b c τ σ T P Ψ Φ D U W hb ha hc hdeck
  intro hT hΨ mulT hP hΦ mulP hW
  obtain ⟨ρ, route, hρ⟩ :=
    intermediate_frame a b c τ σ D hb ha hc hdeck
  have allWords : ∀ g : SU2, Φ (D * g * D⁻¹) = Ψ g :=
    compare_lifted_actions τ σ ρ T P Ψ Φ D route hρ
      hT hΨ mulT hP hΦ mulP
  have samples (n : ℕ) : Φ (W n) = Ψ (U n) := by
    calc
      Φ (W n) = Φ (D * U n * D⁻¹) := congrArg Φ (hW n)
      _ = Ψ (U n) := allWords (U n)
  refine ⟨allWords, samples, ?_, ?_⟩
  · intro m n
    have inverseWord : (W m)⁻¹ = D * (U m)⁻¹ * D⁻¹ := by
      calc
        (W m)⁻¹ = (D * U m * D⁻¹)⁻¹ :=
          congrArg (fun x : SU2 => x⁻¹) (hW m)
        _ = (D⁻¹)⁻¹ * (D * U m)⁻¹ := _root_.mul_inv_rev _ _
        _ = D * ((U m)⁻¹ * D⁻¹) := by rw [inv_inv, _root_.mul_inv_rev]
        _ = D * (U m)⁻¹ * D⁻¹ := (mul_assoc _ _ _).symm
    have cancel : D⁻¹ * W n = U n * D⁻¹ := by
      calc
        D⁻¹ * W n = D⁻¹ * (D * U n * D⁻¹) := by rw [hW n]
        _ = (D⁻¹ * (D * U n)) * D⁻¹ := (mul_assoc _ _ _).symm
        _ = U n * D⁻¹ := by rw [inv_mul_cancel_left]
    have pairWord : (W m)⁻¹ * W n = D * ((U m)⁻¹ * U n) * D⁻¹ := by
      calc
        (W m)⁻¹ * W n = (D * (U m)⁻¹ * D⁻¹) * W n := by
          rw [inverseWord]
        _ = (D * (U m)⁻¹) * (D⁻¹ * W n) := mul_assoc _ _ _
        _ = (D * (U m)⁻¹) * (U n * D⁻¹) := by rw [cancel]
        _ = (D * (U m)⁻¹ * U n) * D⁻¹ := (mul_assoc _ _ _).symm
        _ = D * ((U m)⁻¹ * U n) * D⁻¹ := by rw [mul_assoc D]
    have pairImage : Φ ((W m)⁻¹ * W n) = Ψ ((U m)⁻¹ * U n) := by
      calc
        Φ ((W m)⁻¹ * W n) = Φ (D * ((U m)⁻¹ * U n) * D⁻¹) :=
          congrArg Φ pairWord
        _ = Ψ ((U m)⁻¹ * U n) := allWords _
    calc
      P (star (W m : Matrix2) * (W n : Matrix2)) =
          (Φ ((W m)⁻¹ * W n) : Matrix2) :=
        read_ordered_pair P Φ hΦ (W m) (W n)
      _ = (Ψ ((U m)⁻¹ * U n) : Matrix2) :=
        congrArg (fun x : SU2 => (x : Matrix2)) pairImage
      _ = T (star (U m : Matrix2) * (U n : Matrix2)) :=
        (read_ordered_pair T Ψ hΨ (U m) (U n)).symm
  · intro A m n
    let h := fun i => (A i : Matrix2) * star (Ψ (U i) : Matrix2)
    let g := fun i => (A i : Matrix2) * star (Φ (W i) : Matrix2)
    have relative (i : ℕ) : g i = h i := by
      exact congrArg (fun x : SU2 => (A i : Matrix2) * star (x : Matrix2))
        (samples i)
    refine ⟨relative m, ?_⟩
    calc
      g m * star (g n) = h m * star (g n) :=
        congrArg (fun X : Matrix2 => X * star (g n)) (relative m)
      _ = h m * star (h n) :=
        congrArg (fun X : Matrix2 => h m * star X) (relative n)

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalFrameComparisonsIgnoreTheChoiceOfTargetLift
