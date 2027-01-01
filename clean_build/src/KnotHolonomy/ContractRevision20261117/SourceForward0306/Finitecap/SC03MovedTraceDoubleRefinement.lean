import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03MovedTraceTwoSupports
noncomputable section
set_option autoImplicit false
open Set Function Topology MeasureTheory
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry SC02

theorem movedTrace_double_refinement {X ι κ : Type*} [TopologicalSpace X] [Fintype ι] [Fintype κ]
    (σ : X ≃ₜ X) (e : ι → OpenPartialHomeomorph X E4) (f : κ → OpenPartialHomeomorph X E4)
    (u : ι → X → ℝ) (v : κ → X → ℝ) (A : ι → E4 → ℂ) (B : κ → E4 → ℂ)
    (hA : ∀ i z, z ∈ (e i).target → A i z ≠ 0 → ∑ j, v j (σ ((e i).symm z)) = 1)
    (hB : ∀ j z, z ∈ (f j).target → B j z ≠ 0 → ∑ i, u i (σ.symm ((f j).symm z)) = 1)
    (hIe : ∀ i j, Integrable (chartSupportedCoefficient (e i) (u i * (v j ∘ σ)) (A i)) volume)
    (hIf : ∀ j i, Integrable (chartSupportedCoefficient (f j) (v j * (u i ∘ σ.symm)) (B j)) volume)
    (hT : ∀ i j, chartTrace (e i) (u i * (v j ∘ σ)) (A i) =
       chartTrace (f j) (v j * (u i ∘ σ.symm)) (B j)) :
    (∑ i, chartTrace (e i) (u i) (A i)) = ∑ j, chartTrace (f j) (v j) (B j) := by
  calc
    _ = ∑ i, ∑ j, chartTrace (e i) (u i * (v j ∘ σ)) (A i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact chartTrace_weight_refinement (e i) (u i) (fun j => v j ∘ σ) (A i) (hA i) (hIe i)
    _ = ∑ j, ∑ i, chartTrace (f j) (v j * (u i ∘ σ.symm)) (B j) := by
      simp_rw [hT]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact (chartTrace_weight_refinement (f j) (v j) (fun i => u i ∘ σ.symm) (B j) (hB j) (hIf j)).symm

#print axioms movedTrace_double_refinement
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
