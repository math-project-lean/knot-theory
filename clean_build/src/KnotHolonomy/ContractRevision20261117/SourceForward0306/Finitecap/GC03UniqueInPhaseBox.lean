import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03CompactGeodesics
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03

theorem uniqueInPhaseBox {m : ℕ} (g : MetricCoeff m) (z : Coord m × Coord m)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) z.1)
    (hn : (g z.1).det ≠ 0) :
    ∃ r > 0, ∀ {a b t₀ : ℝ} (Y Z : ℝ → Coord m × Coord m),
      t₀ ∈ Ioo a b → Y t₀ = Z t₀ →
      (∀ t ∈ Ioo a b, HasDerivAt Y (spray g (Y t)) t ∧ Y t ∈ Metric.ball z r) →
      (∀ t ∈ Ioo a b, HasDerivAt Z (spray g (Z t)) t ∧ Z t ∈ Metric.ball z r) →
      EqOn Y Z (Ioo a b) := by
  have h1 := (spray_contDiffAt g z hs hn).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  obtain ⟨L, S, hS, hL⟩ := h1.exists_lipschitzOnWith
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨r,hr,?_⟩
  intro a b t₀ Y Z ht he hY hZ
  exact ODE_solution_unique_of_mem_Ioo (s := fun _ => Metric.ball z r)
    (v := fun _ => spray g) (fun _ _ => hL.mono hrS) ht hY hZ he

theorem geodesic_germ_unique {m : ℕ} (g : MetricCoeff m) (t₀ : ℝ)
    (Y Z : ℝ → Coord m × Coord m) (he : Y t₀ = Z t₀)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) (Y t₀).1)
    (hn : (g (Y t₀).1).det ≠ 0)
    (hY : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y (spray g (Y t)) t)
    (hZ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Z (spray g (Z t)) t) : Y =ᶠ[𝓝 t₀] Z := by
  have h1 := (spray_contDiffAt g (Y t₀) hs hn).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  obtain ⟨L,S,hS,hL⟩ := h1.exists_lipschitzOnWith
  have cy := (mem_of_mem_nhds hY).continuousAt
  have cz := (mem_of_mem_nhds hZ).continuousAt
  apply ODE_solution_unique_of_eventually (K := L) (s := fun _ => S)
    (v := fun _ => spray g) (Eventually.of_forall fun _ => hL) _ _ he
  · exact hY.and (cy hS)
  · exact hZ.and (cz (he ▸ hS))
#print axioms uniqueInPhaseBox
#print axioms geodesic_germ_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03
