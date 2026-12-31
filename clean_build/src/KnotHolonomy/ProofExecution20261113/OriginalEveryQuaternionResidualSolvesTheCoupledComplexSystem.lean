import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalResidualHasFourSquareIntegrableComplexReadings
import KnotHolonomy.ProofExecution20261113.OriginalAllFourQuaternionComponentsReadOneRealWeakSystem
import KnotHolonomy.ProofExecution20261113.OriginalScalarTestingGivesTheExactComplexAdjointOnEveryOpenWindow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 65000
set_option synthInstance.maxSize 8100
set_option synthInstance.maxHeartbeats 5000000
set_option maxHeartbeats 180000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4)
open OriginalOnePhysicalResidualHasFourSquareIntegrableComplexReadings (read_residual)
open OriginalAllFourQuaternionComponentsReadOneRealWeakSystem (read_real_system)
open OriginalScalarTestingGivesTheExactComplexAdjointOnEveryOpenWindow (testAdjoint)

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryQuaternionResidualSolvesTheCoupledComplexSystem

/-- The norm estimate holds on W. Only the tests are confined to U, so one
can remove the axis from their supports without changing the four fields. -/
theorem read_coupled_system :
    ∀ (U W : Set E4), IsOpen U → U ⊆ W → ∀ (R B C : Fin 4 → E4 → (Quaternion ℝ)),
    let ν := volume.restrict U
    (∀ i, MemLp (R i) 2 (volume.restrict W)) → (∀ i, ContinuousOn (B i) U) → (∀ i, ContinuousOn (C i) U) →
    ∀ (g : Fin 4 → Fin 4 → E4 → ℝ) (c : Fin 3 → Fin 4 → Fin 4 → E4 → ℝ),
    (∀ i j, ContDiff ℝ ∞ (g i j)) → (∀ k i j, ContDiff ℝ ∞ (c k i j)) →
    let d := fun (j : Fin 4) (v : E4 → ℝ) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (x : E4) (q : (Quaternion ℝ)) => B j x * q - q * C j x
    let D := fun (j : Fin 4) (v : E4 → (Quaternion ℝ)) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j x
    (∀ φ : E4 → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) ∧
      ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
    let P := fun (a j i : Fin 4) (x : E4) =>
      Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
    ∀ b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ),
    let h := fun (l s a i : Fin 4) (x : E4) =>
      (∑ j, P a j i x * ⟪b s, L j x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    ∀ (coord : (Fin 2 × Fin 2) ≃ Fin 4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
      (H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4),
    (∀ j, ContDiff ℝ ∞ (A j)) →
    (∀ j x, ∀ (u : C4) (r : Fin 2 × Fin 2),
      A j x u r = ∑ i : Fin 2 × Fin 2, P (coord r) j (coord i) x • u i) →
    (∀ l s x, ∀ (u : C4) (r : Fin 2 × Fin 2),
      H l s x u r = ∑ i : Fin 2 × Fin 2, h l s (coord r) (coord i) x • u i) →
    ∃ v : Fin 4 → E4 → C4,
      (∀ l x i, v l x i = (⟪b l, R (coord i) x⟫_ℝ : ℂ)) ∧
      (∀ l, MemLp (v l) 2 (volume.restrict W)) ∧
      (∑ l, (eLpNorm (v l) 2 (volume.restrict W)).toReal) ≤
        4 * (∑ i, (eLpNorm (R i) 2 (volume.restrict W)).toReal) ∧
      let f := fun (l : Fin 4) (x : E4) => ∑ s : Fin 4, H l s x (v s x)
      ∀ (l : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (f l x)) ∧
      Integrable (fun x => inner ℂ (adj x) (v l x)) ∧
      (∫ x, inner ℂ (φ x) (f l x)) = ∫ x, inner ℂ (adj x) (v l x) := by
  intro U W hU hUW R B C ν hR hB hC g c hg hc d L D hTest P b h coord A H hA hAP hH
  have hRU : ∀ i, MemLp (R i) 2 ν :=
    fun i => (hR i).mono_measure (Measure.restrict_mono hUW le_rfl)
  have rows := read_real_system U hU R B C hRU hB hC g c hg hc hTest b
  have hP : ∀ a j i, ContDiff ℝ ∞ (P a j i) := by
    intro a j i
    cases a using Fin.cases with
    | zero =>
      simp only [P, Fin.cases_zero]
      exact (hg i j).neg
    | succ k =>
      simp only [P, Fin.cases_succ]
      exact (hc k i j).sub (hc k j i)
  obtain ⟨v, hv, hmem, hbound, hcouple⟩ := read_residual W R b coord hR
  refine ⟨v, hv, hmem, hbound, ?_⟩
  intro f l
  let X := fun (s i : Fin 4) (x : E4) => ⟪b s, R i x⟫_ℝ
  let F := fun (a : Fin 4) (x : E4) =>
    ∑ s : Fin 4, ∑ i : Fin 4, h l s a i x * X s i x
  have hsource : ∀ x r, f l x r = (F (coord r) x : ℂ) :=
    hcouple h H hH l
  exact testAdjoint U P hP (X l) F (rows l) coord A hA hAP
    (v l) (f l) (hv l) hsource

private theorem checkedExpected :
  ∀ (U W : Set E4), IsOpen U → U ⊆ W → ∀ (R B C : Fin 4 → E4 → (Quaternion ℝ)),
    let ν := volume.restrict U
    (∀ i, MemLp (R i) 2 (volume.restrict W)) → (∀ i, ContinuousOn (B i) U) → (∀ i, ContinuousOn (C i) U) →
    ∀ (g : Fin 4 → Fin 4 → E4 → ℝ) (c : Fin 3 → Fin 4 → Fin 4 → E4 → ℝ),
    (∀ i j, ContDiff ℝ ∞ (g i j)) → (∀ k i j, ContDiff ℝ ∞ (c k i j)) →
    let d := fun (j : Fin 4) (v : E4 → ℝ) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (x : E4) (q : (Quaternion ℝ)) => B j x * q - q * C j x
    let D := fun (j : Fin 4) (v : E4 → (Quaternion ℝ)) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j x
    (∀ φ : E4 → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) ∧
      ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
    let P := fun (a j i : Fin 4) (x : E4) =>
      Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
    ∀ b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ),
    let h := fun (l s a i : Fin 4) (x : E4) =>
      (∑ j, P a j i x * ⟪b s, L j x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    ∀ (coord : (Fin 2 × Fin 2) ≃ Fin 4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
      (H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4),
    (∀ j, ContDiff ℝ ∞ (A j)) →
    (∀ j x, ∀ (u : C4) (r : Fin 2 × Fin 2),
      A j x u r = ∑ i : Fin 2 × Fin 2, P (coord r) j (coord i) x • u i) →
    (∀ l s x, ∀ (u : C4) (r : Fin 2 × Fin 2),
      H l s x u r = ∑ i : Fin 2 × Fin 2, h l s (coord r) (coord i) x • u i) →
    ∃ v : Fin 4 → E4 → C4,
      (∀ l x i, v l x i = (⟪b l, R (coord i) x⟫_ℝ : ℂ)) ∧
      (∀ l, MemLp (v l) 2 (volume.restrict W)) ∧
      (∑ l, (eLpNorm (v l) 2 (volume.restrict W)).toReal) ≤
        4 * (∑ i, (eLpNorm (R i) 2 (volume.restrict W)).toReal) ∧
      let f := fun (l : Fin 4) (x : E4) => ∑ s : Fin 4, H l s x (v s x)
      ∀ (l : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (f l x)) ∧
      Integrable (fun x => inner ℂ (adj x) (v l x)) ∧
      (∫ x, inner ℂ (φ x) (f l x)) = ∫ x, inner ℂ (adj x) (v l x) := read_coupled_system

end KnotHolonomy.ProofExecution20261113.OriginalEveryQuaternionResidualSolvesTheCoupledComplexSystem
