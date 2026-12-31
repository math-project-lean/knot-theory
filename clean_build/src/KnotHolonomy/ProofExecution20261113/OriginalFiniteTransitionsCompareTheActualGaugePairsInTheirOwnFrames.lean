import KnotHolonomy.ProofExecution20261113.OriginalTransitionPairsApproachIdentityWithTheirActualWeakProductRows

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
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
private abbrev relativeOperatorSpace : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] relativeOperatorSpace
open OriginalTransitionPairsApproachIdentityWithTheirActualWeakProductRows

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteTransitionsCompareTheActualGaugePairsInTheirOwnFrames

universe u

private theorem inverseMatrixIsAdjoint (U : SU2) :
    (↑(U⁻¹ : SU2) : Matrix2) = star (U : Matrix2) := by
  have back : (↑(U⁻¹ : SU2) : Matrix2) * (U : Matrix2) = 1 := by
    change ((U⁻¹ * U : SU2) : Matrix2) = 1
    simp
  have right : (U : Matrix2) * star (U : Matrix2) = 1 :=
    Unitary.mul_star_self_of_mem U.property.1
  calc
    _ = (↑(U⁻¹ : SU2) : Matrix2) * ((U : Matrix2) * star (U : Matrix2)) := by
      rw [right, mul_one]
    _ = star (U : Matrix2) := by rw [← mul_assoc, back, one_mul]

private theorem transportOfOne
    (R : Matrix2 →L[ℝ] Matrix2) (ψ : SU2 → SU2)
    (maps : ∀ a : SU2, R (a : Matrix2) = (ψ a : Matrix2))
    (prod : ∀ A B : Matrix2, R (A * B) = R A * R B) :
    R 1 = 1 := by
  have oneImage : R 1 = (ψ 1 : Matrix2) := maps 1
  have right : R 1 * star (R 1) = 1 := by
    rw [oneImage]
    exact Unitary.mul_star_self_of_mem (ψ 1).property.1
  have idem : R 1 * R 1 = R 1 := by rw [← prod, one_mul]
  calc
    R 1 = R 1 * (R 1 * star (R 1)) := by rw [right, mul_one]
    _ = 1 := by rw [← mul_assoc, idem, right]

private theorem transportOfAdjoint
    (R : Matrix2 →L[ℝ] Matrix2) (ψ : SU2 → SU2)
    (maps : ∀ a : SU2, R (a : Matrix2) = (ψ a : Matrix2))
    (prod : ∀ A B : Matrix2, R (A * B) = R A * R B)
    (a : SU2) :
    R (star (a : Matrix2)) = star (ψ a : Matrix2) := by
  have left : R (star (a : Matrix2)) * (ψ a : Matrix2) = 1 := by
    rw [← maps a, ← prod, Unitary.star_mul_self_of_mem a.property.1]
    exact transportOfOne R ψ maps prod
  have right : (ψ a : Matrix2) * star (ψ a : Matrix2) = 1 :=
    Unitary.mul_star_self_of_mem (ψ a).property.1
  calc
    _ = R (star (a : Matrix2)) * ((ψ a : Matrix2) * star (ψ a : Matrix2)) := by
      rw [right, mul_one]
    _ = star (ψ a : Matrix2) := by rw [← mul_assoc, left, one_mul]

private theorem comparisonInSourceFrame
    (R : Matrix2 →L[ℝ] Matrix2) (ψ : SU2 → SU2)
    (maps : ∀ a : SU2, R (a : Matrix2) = (ψ a : Matrix2))
    (prod : ∀ A B : Matrix2, R (A * B) = R A * R B)
    (u v a b : SU2) :
    ((u * (ψ a)⁻¹ : SU2) : Matrix2) * star ((v * (ψ b)⁻¹ : SU2) : Matrix2) =
      (u : Matrix2) * R (star (a : Matrix2) * (b : Matrix2)) * star (v : Matrix2) := by
  change (u : Matrix2) * (↑((ψ a)⁻¹ : SU2) : Matrix2) *
    star ((v : Matrix2) * (↑((ψ b)⁻¹ : SU2) : Matrix2)) = _
  rw [inverseMatrixIsAdjoint, inverseMatrixIsAdjoint, star_mul, star_star,
    prod, transportOfAdjoint R ψ maps prod a, maps b]
  simp only [mul_assoc]

theorem one_cutoff_works_for_the_two_actual_sample_frames_on_every_finite_family_of_buffered_changes :
  ∀ {I : Type u} (O K : I → Set E4) (F : I → OpenPartialHomeomorph E4 E4)
    (U W : I → ℕ → E4 → SU2)
    (T : I → E4 → Matrix2 →L[ℝ] Matrix2) (Ψ : I → E4 → SU2 → SU2)
    (D : I → ℕ → Fin 4 → E4 → Matrix2) (L : ∀ i, OverlapWindowLimit (K i)),
    let η := fun i => (volume : Measure E4).restrict (O i)
    let h := fun i n => overlapGaugeValue (U i n) (fun x => Ψ i x (W i n (F i x)))
    let H := fun i m n x => h i m x * star (h i n x)
    let J := fun i m n k x => D i m k x * star (h i n x) + h i m x * star (D i n k x)
    let w := fun i m n (x : ↥(K i)) => (L i).rep m x * star ((L i).rep n x)
    let t := fun i m n k (x : ↥(K i)) =>
      (L i).firstRep m k x * star ((L i).rep n x) + (L i).rep m x * star ((L i).firstRep n k x)
    (∀ i, IsOpen (O i) ∧ O i ⊆ Ball ∧ IsCompact (K i) ∧ K i ⊆ O i) →
    (∀ i, ∀ x ∈ O i, (∀ a : SU2, T i x (a : Matrix2) = (Ψ i x a : Matrix2)) ∧
      ∀ A B : Matrix2, T i x (A * B) = T i x A * T i x B) →
    (∀ i n, MemLp (h i n) ⊤ (η i) ∧
      ∀ k, MemLp (D i n k) ⊤ (η i) ∧ overlapWeakDerivative (O i) (h i n) (D i n k) k) →
    (∀ i, OverlapWindowLimitOf (h i) (D i) (L i) ∧
      (∀ x ∈ interior (K i), onAmbient (L i).value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ k x, ∃ a b : V, (L i).firstValue k x =
        (L i).value x * matrixRead b - matrixRead a * (L i).value x) →
    (∀ i m n, (∀ x ∈ O i, H i m n x = (U i m x : Matrix2) *
        T i x (star (W i m (F i x) : Matrix2) * (W i n (F i x) : Matrix2)) * star (U i n x : Matrix2)) ∧
      MemLp (H i m n) ⊤ (η i) ∧
      (∀ k, MemLp (J i m n k) 6 (η i) ∧ overlapWeakDerivative (O i) (H i m n) (J i m n k) k) ∧
      Continuous (w i m n) ∧ (∀ k, Continuous (t i m n k)) ∧
      ∀ᵐ x ∂(volume : Measure E4).restrict (K i), ∀ hx : x ∈ K i,
        w i m n ⟨x,hx⟩ = H i m n x ∧ ∀ k, t i m n k ⟨x,hx⟩ = J i m n k x) ∧
    ∀ (E : Finset I) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∀ i ∈ E, ∀ x : ↥(K i), x.val ∈ interior (K i) →
        ‖w i m n x - 1‖ < ε ∧ ∀ k, ‖t i m n k x‖ < ε := by
  intro I O K F U W T Ψ D L η h H J w t windows transport weak limits
  have paired (i : I) :=
    the_quotients_of_two_late_transitions_have_their_true_weak_row_and_approach_identity_in_both_slots
      (O i) (K i) (h i) (D i) (L i)
      (windows i).1 (windows i).2.1 (windows i).2.2.1 (windows i).2.2.2
      (weak i) (limits i).1 (limits i).2.1 (limits i).2.2
  constructor
  · intro i m n
    refine ⟨?_, (paired i).1 m n⟩
    intro x hx
    obtain ⟨maps, prod⟩ := transport i x hx
    exact comparisonInSourceFrame (T i x) (Ψ i x) maps prod
      (U i m x) (U i n x) (W i m (F i x)) (W i n (F i x))
  · intro E ε hε
    have common :
        ∀ᶠ p : ℕ × ℕ in atTop, ∀ i ∈ E, ∀ x : ↥(K i), x.val ∈ interior (K i) →
          ‖w i p.1 p.2 x - 1‖ < ε ∧ ∀ k, ‖t i p.1 p.2 k x‖ < ε := by
      apply (eventually_all_finset E).mpr
      intro i _hi
      obtain ⟨N, hN⟩ := (paired i).2 ε hε
      exact eventually_atTop_prod_self'.mpr ⟨N, hN⟩
    exact eventually_atTop_prod_self'.mp common


end KnotHolonomy.ProofExecution20261113.OriginalFiniteTransitionsCompareTheActualGaugePairsInTheirOwnFrames
