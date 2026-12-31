import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalFlatAdjointHasItsActualCutoffCommutatorOnOneWindow
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointBootstrapsOnItsSameNestedCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open KnotHolonomy.ProofExecution20261113.OriginalThePhysicalFlatAdjointHasItsActualCutoffCommutatorOnOneWindow
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open private nested_cutoff_gain from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointBootstrapsOnItsSameNestedCutoffs

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCompactAdjointGainGivesTheSameLocalJetsWithoutSupport

/-- Only the compact estimate requires supported data. The new jets
agree with the original section on the smaller compact set. -/
theorem compact_gain_gives_local_jets :
    let V := EuclideanSpace ℝ (Fin 4)
    let C := EuclideanSpace ℝ (Fin 3 × Fin 4)
    let End := C →L[ℝ] C
    ∀ O : Set V, IsOpen O → IsCompact (closure O) →
      ∀ (A : Fin 4 → V → End) (B : V → End),
        (∀ j, ContDiff ℝ ∞ (A j)) → ContDiff ℝ ∞ B →
        let μ := (volume : Measure V).restrict O
        let H := Lp C 2 μ
        let Adj := fun u g : H =>
          ∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
            (∫ z, ⟪(∑ j, A j z (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
              B z (v z), u z⟫_ℝ ∂μ) = ∫ z, ⟪v z, g z⟫_ℝ ∂μ
        ∀ K : Set V, IsCompact K → K ⊆ O →
          (∀ r : ℕ, ∃ D > (0 : ℝ), ∀ (y : H) (rhs : List (Fin 4) → H),
            (∀ᵐ x ∂μ, x ∉ K → y x = 0) → OrderedWeakJets O r rhs →
            (∀ w : List (Fin 4), w.length ≤ r → ∀ᵐ x ∂μ, x ∉ K → rhs w x = 0) →
            Adj y (rhs []) →
            ∃ jets : List (Fin 4) → H, OrderedWeakJets O (r+1) jets ∧ jets [] = y ∧
              ∀ word : List (Fin 4), word.length ≤ r+1 →
                ‖jets word‖ ≤ D * (‖y‖ +
                  ∑ a : (Σ k : Fin (r+1), Fin k.val → Fin 4), ‖rhs (List.ofFn a.2)‖)) →
          ∀ L : Set V, IsCompact L → L ⊆ interior K →
            ∀ r : ℕ, ∃ D > (0 : ℝ), ∀ (y : H) (rhs : List (Fin 4) → H),
              OrderedWeakJets O r rhs → Adj y (rhs []) →
              ∃ jets : List (Fin 4) → H, OrderedWeakJets O (r+1) jets ∧
                ((fun x => jets [] x) =ᵐ[μ.restrict L] fun x => y x) ∧
                ∀ word : List (Fin 4), word.length ≤ r+1 →
                  ‖jets word‖ ≤ D * (‖y‖ +
                    ∑ a : (Σ k : Fin (r+1), Fin k.val → Fin 4), ‖rhs (List.ofFn a.2)‖) := by
  intro V C End O hO hOc A B hA hB μ H Adj K hK hKO gain L hL hLK r
  let G : V → End := fun _ => ContinuousLinearMap.id ℝ C
  let I := ContinuousLinearMap.id ℝ H
  have hG : ContDiffOn ℝ ∞ G univ := contDiff_const.contDiffOn
  have hI : ∀ t : H, (fun x : V => I t x) =ᵐ[μ] fun x => G x (t x) :=
    fun _ => Filter.EventuallyEq.rfl
  have newCut := flat_adjoint_cutoff_commutator O hO hOc A B hA hB
  have localResult := nested_cutoff_gain isOpen_univ hO hOc (subset_univ _) hK hKO
    Adj (fun _ _ _ => True) I (invGs := G) hG hI A G
    (fun j => (hA j).contDiffOn) hG newCut (by
      intro s
      obtain ⟨D, hD, hgain⟩ := gain s
      refine ⟨D, hD, ?_⟩
      intro y rhs hy hrhs hs hadj
      obtain ⟨jets, hj, h0, hbound⟩ := hgain y rhs hy hrhs hs hadj
      exact ⟨jets, hj, h0, True.intro, hbound⟩) L hL hLK r
  obtain ⟨D, hD, _, _, _, _, _, _, _, _, _, hlocal⟩ := localResult
  refine ⟨D, hD, ?_⟩
  intro y rhs hrhs hadj
  obtain ⟨jets, _, hj, _, _, _, _, _, hon, _, _, hbound⟩ := hlocal y rhs hrhs hadj
  exact ⟨jets, hj, hon, hbound⟩

private theorem checkedExpected :
  let V := EuclideanSpace ℝ (Fin 4)
    let C := EuclideanSpace ℝ (Fin 3 × Fin 4)
    let End := C →L[ℝ] C
    ∀ O : Set V, IsOpen O → IsCompact (closure O) →
      ∀ (A : Fin 4 → V → End) (B : V → End),
        (∀ j, ContDiff ℝ ∞ (A j)) → ContDiff ℝ ∞ B →
        let μ := (volume : Measure V).restrict O
        let H := Lp C 2 μ
        let Adj := fun u g : H =>
          ∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
            (∫ z, ⟪(∑ j, A j z (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
              B z (v z), u z⟫_ℝ ∂μ) = ∫ z, ⟪v z, g z⟫_ℝ ∂μ
        ∀ K : Set V, IsCompact K → K ⊆ O →
          (∀ r : ℕ, ∃ D > (0 : ℝ), ∀ (y : H) (rhs : List (Fin 4) → H),
            (∀ᵐ x ∂μ, x ∉ K → y x = 0) → OrderedWeakJets O r rhs →
            (∀ w : List (Fin 4), w.length ≤ r → ∀ᵐ x ∂μ, x ∉ K → rhs w x = 0) →
            Adj y (rhs []) →
            ∃ jets : List (Fin 4) → H, OrderedWeakJets O (r+1) jets ∧ jets [] = y ∧
              ∀ word : List (Fin 4), word.length ≤ r+1 →
                ‖jets word‖ ≤ D * (‖y‖ +
                  ∑ a : (Σ k : Fin (r+1), Fin k.val → Fin 4), ‖rhs (List.ofFn a.2)‖)) →
          ∀ L : Set V, IsCompact L → L ⊆ interior K →
            ∀ r : ℕ, ∃ D > (0 : ℝ), ∀ (y : H) (rhs : List (Fin 4) → H),
              OrderedWeakJets O r rhs → Adj y (rhs []) →
              ∃ jets : List (Fin 4) → H, OrderedWeakJets O (r+1) jets ∧
                ((fun x => jets [] x) =ᵐ[μ.restrict L] fun x => y x) ∧
                ∀ word : List (Fin 4), word.length ≤ r+1 →
                  ‖jets word‖ ≤ D * (‖y‖ +
                    ∑ a : (Σ k : Fin (r+1), Fin k.val → Fin 4), ‖rhs (List.ofFn a.2)‖) := compact_gain_gives_local_jets

end KnotHolonomy.ProofExecution20261113.OriginalOneCompactAdjointGainGivesTheSameLocalJetsWithoutSupport
