import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactCellRefinement

noncomputable section
open Set Function Filter Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactCellRefinement
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryGivenCellRefinement

/-- Refine the exact cells already returned together with the ordinary local
operator estimate. No second normalized-cell choice is made, so each finite
cutoff retains the very same anchor, L, Uhat, and hence the same local row and
estimate supplied by its caller. The finite cover and scalar cutoffs are
constructed here from compactness. -/
theorem same_given_ordinary_cells_have_a_finite_actual_compact_refinement
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) :
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    ∀ (L : P → Model 4 ≃L[ℝ] Model 4) (Uhat : P → Set (Model 4)),
      (∀ a : P, IsOpen (Uhat a) ∧ (0 : Model 4) ∈ Uhat a ∧
        ∀ z ∈ Uhat a,
          (extChartAt (𝓡 4) a) a + L a z ∈ (extChartAt (𝓡 4) a).target) →
      ∀ Kbody : Set P, IsCompact Kbody →
      ∃ (q : ℕ) (anchor : Fin q → P) (O Kc : Fin q → Set (Model 4))
        (V : Fin q → Set P) (ρ : Fin q → P → ℝ),
        (∀ j : Fin q,
          IsOpen (O j) ∧ IsCompact (closure (O j)) ∧ closure (O j) ⊆ Uhat (anchor j) ∧
          IsCompact (Kc j) ∧ Kc j ⊆ O j ∧
          IsOpen (V j) ∧ anchor j ∈ V j ∧ IsCompact (closure (V j)) ∧
          closure (V j) ⊆
            (fun z : Model 4 => (extChartAt (𝓡 4) (anchor j)).symm
              ((extChartAt (𝓡 4) (anchor j)) (anchor j) + L (anchor j) z)) '' Kc j ∧
          ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ρ j) ∧ HasCompactSupport (ρ j) ∧
          tsupport (ρ j) ⊆ V j ∧
          tsupport (ρ j) ⊆
            (fun z : Model 4 => (extChartAt (𝓡 4) (anchor j)).symm
              ((extChartAt (𝓡 4) (anchor j)) (anchor j) + L (anchor j) z)) '' Kc j ∧
          ∀ p : P, 0 ≤ ρ j p ∧ ρ j p ≤ 1) ∧
        Kbody ⊆ ⋃ j : Fin q, V j ∧
        ∀ p ∈ Kbody, ∑ j : Fin q, ρ j p = 1 := by
  classical
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  intro P L Uhat hCells Kbody hKbody
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  have hAll (a : P) :
      ∃ (O Kc : Set (Model 4)) (V : Set P),
        IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat a ∧
        IsCompact Kc ∧ Kc ⊆ O ∧
        IsOpen V ∧ a ∈ V ∧ IsCompact (closure V) ∧
        closure V ⊆ (fun z : Model 4 => (extChartAt (𝓡 4) a).symm
          ((extChartAt (𝓡 4) a) a + L a z)) '' Kc :=
    same_actual_ordinary_cell_has_a_smaller_compact_physical_neighborhood
      G a (L a) (Uhat a) (hCells a).1 (hCells a).2.1 (hCells a).2.2
  choose O Kc V hO hCO hOU hKC hKO hV haV hCV hVSub using hAll
  have hCover : Kbody ⊆ ⋃ a : P, V a :=
    fun p _ => mem_iUnion_of_mem p (haV p)
  obtain ⟨sites, hsites⟩ := hKbody.elim_finite_subcover V hV hCover
  let q := sites.card
  let anchor : Fin q → P := fun j => (sites.equivFin.symm j).1
  have hChosenCover : Kbody ⊆ ⋃ j : Fin q, V (anchor j) := by
    intro p hp
    obtain ⟨a, ha, hpV⟩ := mem_iUnion₂.mp (hsites hp)
    let j : Fin q := sites.equivFin ⟨a, ha⟩
    have he : anchor j = a := by simp [anchor, j]
    exact mem_iUnion_of_mem j (he.symm ▸ hpV)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡 4) hKbody.isClosed (fun j : Fin q => V (anchor j))
    (fun j => hV (anchor j)) hChosenCover
  refine ⟨q, anchor, (fun j => O (anchor j)), (fun j => Kc (anchor j)),
    (fun j => V (anchor j)), (fun j => ρ j), ?_, hChosenCover, ?_⟩
  · intro j
    have hSupport : HasCompactSupport (fun p : P => ρ j p) :=
      (hCV (anchor j)).of_isClosed_subset isClosed_closure
        ((hρ j).trans subset_closure)
    exact ⟨hO (anchor j), hCO (anchor j), hOU (anchor j),
      hKC (anchor j), hKO (anchor j), hV (anchor j), haV (anchor j),
      hCV (anchor j), hVSub (anchor j), (ρ j).contMDiff, hSupport, hρ j,
      (hρ j).trans (subset_closure.trans (hVSub (anchor j))),
      fun p => ⟨ρ.nonneg j p, ρ.le_one j p⟩⟩
  · intro p hp
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hp

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryGivenCellRefinement
