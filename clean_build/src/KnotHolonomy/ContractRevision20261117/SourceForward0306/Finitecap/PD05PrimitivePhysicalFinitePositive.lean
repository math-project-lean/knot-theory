import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PrimitiveSignedPhysicalLeaf
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05FiniteClosedStarCover
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open PD04
variable {X E I : Type} [TopologicalSpace X] [T2Space X] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Glue the actual signed primitive cube on a finite physical cover. Each
nonempty geometric overlap provides its actual normalized chart and positive
transition to the literal point chart. There is no positive homology class
or exactness assumption on any leaf or on the union. -/
theorem actualPrimitivePhysicalFinitePositive
    (j : ℕ) (rank : Module.finrank ℝ E = j+2)
    (μ : integralLocalHomology (j+2) (0:E))
    (cal : integralLocalHomology (j+2) (0:E) ≃ₗ[ℤ] ℤ) (calμ : cal μ = 1)
    (a : X → OpenPartialHomeomorph X E) (ac : ∀ p, p ∈ (a p).source)
    (K : I → Set X) (Kc : ∀ i, IsCompact (K i))
    (charts : ∀ s : Finset I, s.Nonempty → (closedStarIntersection K s).Nonempty →
      ∃ e : OpenPartialHomeomorph X E, let T := closedStarIntersection K s
        T ⊆ e.source ∧ StarConvex ℝ 0 (e '' T) ∧
        ∀ p ∈ T, DifferentiableAt ℝ (actualRelativeChartOverlap e (a p)) (e p) ∧
          0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e (a p)) (e p)).toLinearMap)
    (s : Finset I) :
    (∀ n, j+2 < n → Subsingleton (supportH n (⋃ i ∈ s, K i))) ∧
      allPointRestrictionInjective (j+2) (⋃ i ∈ s, K i) ∧
      ∃! z : supportH (j+2) (⋃ i ∈ s, K i), positiveReadback (j+2) (primitivePointOrientation (j+2) μ a ac) z := by
  let ori := primitivePointOrientation (j+2) μ a ac
  have leaves (b : Finset I) (hb : b.Nonempty) : FiniteSupportFold (j+2) ori (closedStarIntersection K b) := by
    let T := closedStarIntersection K b
    change FiniteSupportFold (j+2) ori T
    by_cases hn : T.Nonempty
    · obtain ⟨e,hs,hstar,hpositive⟩ := charts b hb hn
      obtain ⟨i,hi⟩ := hb
      have hT : T = ⋂ k ∈ b,K k := by ext x; simp [T,closedStarIntersection]
      have cl : IsClosed T := hT.symm ▸ isClosed_iInter (fun k => isClosed_iInter (fun _ => (Kc k).isClosed))
      have cp : IsCompact T := (Kc i).of_isClosed_subset cl (fun _ hx => hx i hi)
      exact actualPrimitivePhysicalStarLeaf j rank μ cal calμ a ac e cp hs (hstar.mem (hn.image e)) hstar hpositive
    · rw [Set.not_nonempty_iff_eq_empty.mp hn]
      exact emptySupportFold (j+2) ori
  exact (finiteSupportFold_checked (j+2) ori (actualClosedStar_supportFold (j+2) ori K leaves s)).2

#print axioms actualPrimitivePhysicalFinitePositive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
