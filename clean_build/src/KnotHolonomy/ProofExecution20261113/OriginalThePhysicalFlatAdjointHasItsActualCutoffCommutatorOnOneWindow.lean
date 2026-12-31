import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyHasItsExactClosedWeakAdjoint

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

open private bounded_mul_on_window closed_weak_adjoint_higher_and_cutoff from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyHasItsExactClosedWeakAdjoint

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalFlatAdjointHasItsActualCutoffCommutatorOnOneWindow

/-- On the flat window the source and target weights are identities.
The zeroth-order coefficient cancels from the commutator. -/
theorem flat_adjoint_cutoff_commutator :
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
        ∀ θ : V → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
          ∃ cut comm : H →L[ℝ] H,
            (∀ y : H, (fun x => cut y x) =ᵐ[μ] fun x => θ x • y x) ∧
            (∀ y : H, (fun x => comm y x) =ᵐ[μ] fun x =>
              ∑ j : Fin 4, (fderiv ℝ θ x (EuclideanSpace.single j (1 : ℝ))) •
                (A j x).adjoint (y x)) ∧
            ∀ y z : H, Adj y z → Adj (cut y) (cut z - comm y) := by
  intro V C End O hO hOc A B hA hB μ H Adj
  let d : Fin 4 → V := fun j => EuclideanSpace.single j (1 : ℝ)
  let G : V → End := fun _ => ContinuousLinearMap.id ℝ C
  let I := ContinuousLinearMap.id ℝ H
  have hOU : closure O ⊆ (univ : Set V) := subset_univ _
  have hG : ContDiffOn ℝ ∞ G univ := contDiff_const.contDiffOn
  have hI : ∀ u : H, (fun x : V => I u x) =ᵐ[μ] fun x => G x (u x) :=
    fun _ => Filter.EventuallyEq.rfl
  have hII : I.comp I = ContinuousLinearMap.id ℝ H := by
    apply ContinuousLinearMap.ext
    intro u
    rfl
  have principal (j : Fin 4) :=
    bounded_mul_on_window (volume : Measure V) hO hOc hOU (hA j).continuous.continuousOn
  choose Am hAm using principal
  obtain ⟨Bm, hBm⟩ :=
    bounded_mul_on_window (volume : Measure V) hO hOc hOU hB.continuous.continuousOn
  obtain ⟨_, _, _, _, _, _, _, hcut⟩ :=
    closed_weak_adjoint_higher_and_cutoff (X := V) (F := C) (volume : Measure V) d
      isOpen_univ hO hOc hOU A B G G (fun j => (hA j).contDiffOn) hB.contDiffOn hG
      Am Bm I I I hAm hBm hI hI hII Adj (fun _ _ => Iff.rfl)
  exact hcut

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
        ∀ θ : V → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
          ∃ cut comm : H →L[ℝ] H,
            (∀ y : H, (fun x => cut y x) =ᵐ[μ] fun x => θ x • y x) ∧
            (∀ y : H, (fun x => comm y x) =ᵐ[μ] fun x =>
              ∑ j : Fin 4, (fderiv ℝ θ x (EuclideanSpace.single j (1 : ℝ))) •
                (A j x).adjoint (y x)) ∧
            ∀ y z : H, Adj y z → Adj (cut y) (cut z - comm y) := flat_adjoint_cutoff_commutator

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalFlatAdjointHasItsActualCutoffCommutatorOnOneWindow
