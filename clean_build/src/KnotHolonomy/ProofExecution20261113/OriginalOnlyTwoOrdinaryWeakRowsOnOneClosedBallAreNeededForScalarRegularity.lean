import KnotHolonomy.ProofExecution20261113.OriginalPositiveSmoothDensityRemovesTheLastScalarFrameChoice

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped _root_.Topology ContDiff BigOperators Matrix.Norms.Elementwise Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyTwoOrdinaryWeakRowsOnOneClosedBallAreNeededForScalarRegularity

theorem only_two_ordinary_weak_rows_on_one_closed_ball_are_needed_for_scalar_regularity :
  ∀ (x : V) (r : ℝ), 0 < r →
    let K := Metric.closedBall x r
    ∀ (A : V → G4) (X : V → Fin 4 → ℝ), ContDiffOn ℝ ∞ A K →
    (A x).PosDef →
    (∀ i, MemLp (fun z => X z i) 2 ((volume : Measure V).restrict K)) →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun (ψ : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ ψ z (b j)
    (∀ ψ : V → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
      (∀ i j : Fin 4, Integrable (fun z => X z j * d ψ i z) ∧
        (∫ z, X z j * d ψ i z) = ∫ z, X z i * d ψ j z) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d ψ j z;
       Integrable g (volume.restrict K) ∧ (∫ z in K, g z) = 0)) →
    ∃ O : Set V, IsOpen O ∧ x ∈ O ∧ O ⊆ K ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) O) ∧
      H =ᵐ[(volume : Measure V).restrict O] X := by
  intro x r hr K A X hA hp hX b d hw
  let U := Metric.ball x r
  have hUK : U ⊆ K := Metric.ball_subset_closedBall
  have hμ : (volume : Measure V).restrict U ≤ volume.restrict K :=
    Measure.restrict_mono hUK le_rfl
  have hXU : ∀ i, MemLp (fun z => X z i) 2 ((volume : Measure V).restrict U) :=
    fun i => (hX i).mono_measure hμ
  have htest : ∀ ψ : V → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U \ (∅ : Set V) →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d ψ j z) (volume.restrict U) ∧
        (∫ z in U, X z i * d ψ j z) = ∫ z in U, X z j * d ψ i z) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d ψ j z;
       Integrable g (volume.restrict U) ∧ (∫ z in U, g z) = 0) := by
    intro ψ hψ hc hs
    have hsU : tsupport ψ ⊆ U := fun _ hz => (hs hz).1
    obtain ⟨hcurl, hdiv⟩ := hw ψ hψ hc (hsU.trans hUK)
    have hd : ∀ z ∉ U, ∀ i, d ψ i z = 0 := by
      intro z hz i
      have hz' : z ∉ tsupport ψ := fun h => hz (hsU h)
      change fderiv ℝ ψ z (b i) = 0
      rw [fderiv_of_notMem_tsupport ℝ hz']
      rfl
    constructor
    · have heq : ∀ i j, (∫ z in U, X z i * d ψ j z) = ∫ z, X z i * d ψ j z := by
        intro i j
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        exact mul_eq_zero_of_right _ (hd z hz j)
      intro i j
      refine ⟨(hcurl j i).1.restrict, ?_⟩
      rw [heq i j, heq j i]
      exact (hcurl j i).2
    · let g := fun z => ∑ j, ∑ i, A z j i * X z i * d ψ j z
      have hg : ∀ z ∉ U, g z = 0 := by
        intro z hz
        simp only [g, hd z hz, mul_zero, Finset.sum_const_zero]
      have hgu : (∫ z in U, g z) = ∫ z, g z :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hg
      have hgk : (∫ z in K, g z) = ∫ z, g z :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z hz => hg z (fun hu => hz (hUK hu)))
      exact ⟨hdiv.1.mono_measure hμ, hgu.trans (hgk.symm.trans hdiv.2)⟩
  obtain ⟨O, ho, hx, hsub, hH⟩ :=
    OriginalPositiveSmoothDensityRemovesTheLastScalarFrameChoice.positive_smooth_density_removes_the_last_scalar_frame_choice
      x U ∅ Metric.isOpen_ball (Metric.mem_ball_self hr) (Or.inl rfl)
      A X (hA.mono hUK) hXU htest hp
  exact ⟨O, ho, hx, hsub.trans hUK, hH⟩

private theorem checkedExpected :
  ∀ (x : V) (r : ℝ), 0 < r →
    let K := Metric.closedBall x r
    ∀ (A : V → G4) (X : V → Fin 4 → ℝ), ContDiffOn ℝ ∞ A K →
    (A x).PosDef →
    (∀ i, MemLp (fun z => X z i) 2 ((volume : Measure V).restrict K)) →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun (ψ : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ ψ z (b j)
    (∀ ψ : V → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
      (∀ i j : Fin 4, Integrable (fun z => X z j * d ψ i z) ∧
        (∫ z, X z j * d ψ i z) = ∫ z, X z i * d ψ j z) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d ψ j z;
       Integrable g (volume.restrict K) ∧ (∫ z in K, g z) = 0)) →
    ∃ O : Set V, IsOpen O ∧ x ∈ O ∧ O ⊆ K ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) O) ∧
      H =ᵐ[(volume : Measure V).restrict O] X := only_two_ordinary_weak_rows_on_one_closed_ball_are_needed_for_scalar_regularity

end KnotHolonomy.ProofExecution20261113.OriginalOnlyTwoOrdinaryWeakRowsOnOneClosedBallAreNeededForScalarRegularity
