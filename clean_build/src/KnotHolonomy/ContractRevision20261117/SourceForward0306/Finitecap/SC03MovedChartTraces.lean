import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02
noncomputable section
set_option autoImplicit false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry SC02
variable {X : Type*} [TopologicalSpace X]

theorem movedChart_trace (f : OpenPartialHomeomorph X E4)
    (σ : X ≃ₜ X) (u v : X → ℝ) (b : E4 → ℂ) :
    chartTrace (σ.toOpenPartialHomeomorph.trans f) (u * (v ∘ σ)) b =
      chartTrace f (v * (u ∘ σ.symm)) b := by
  let g := σ.toOpenPartialHomeomorph.trans f
  let w := u * (v ∘ σ)
  let W := v * (u ∘ σ.symm)
  have hGt : g.target = f.target := by
    ext y
    change y ∈ f.target ∧ f.symm y ∈ (Set.univ : Set X) ↔ y ∈ f.target
    simp
  have H (z : E4) : w (g.symm z) = W (f.symm z) := by
    change u (σ.symm (f.symm z)) * v (σ (σ.symm (f.symm z))) =
      v (f.symm z) * u (σ.symm (f.symm z))
    rw [σ.apply_symm_apply,mul_comm]
  change (∫ z, chartSupportedCoefficient g w b z ∂volume) =
    ∫ z, chartSupportedCoefficient f W b z ∂volume
  apply integral_congr_ae
  filter_upwards with z
  unfold chartSupportedCoefficient
  rw [hGt]
  by_cases hz : z ∈ f.target
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,H]
  · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz]

#print axioms movedChart_trace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
