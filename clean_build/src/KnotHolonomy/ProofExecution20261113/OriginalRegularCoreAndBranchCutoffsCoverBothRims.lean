import KnotHolonomy.ProofExecution20261113.OriginalDisjointBranchCutoffsRecoverTheSameRegularNormal
import KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsExactSimpleZeros

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport
open CompletionOrientedNormalFrame OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open OriginalDisjointBranchCutoffsRecoverTheSameRegularNormal OriginalGlobalSheetProductHasItsExactSimpleZeros

namespace KnotHolonomy.ProofExecution20261113.OriginalRegularCoreAndBranchCutoffsCoverBothRims

universe u

private theorem radial_excision {X I : Type} [TopologicalSpace X] [Finite I]
    (u : I → X → ℂ) (Ω : I → Set X) (rim D : Set X) (r ρ : ℝ)
    (hr : 0 < r) (hrρ : r < ρ) (hc : ∀ i, Continuous (u i))
    (hd : ∀ p ∈ D, ∃ i, u i p = 0)
    (hΩ : ∀ i p, ‖u i p‖ < ρ → p ∈ Ω i)
    (hrim : ∀ i, Disjoint (Ω i) rim) :
    let V := {p | ∀ i, r < ‖u i p‖}
    IsOpen V ∧ rim ⊆ V ∧ (∀ p ∈ V, p ∉ D) ∧
    ∀ p, p ∈ V ∨ ∃ i, p ∈ Ω i := by
  intro V
  have hcover (p : X) : p ∈ V ∨ ∃ i, p ∈ Ω i := by
    by_cases h : ∀ i, r < ‖u i p‖
    · exact Or.inl h
    · obtain ⟨i,hi⟩ := not_forall.mp h
      exact Or.inr ⟨i,hΩ i p (lt_of_le_of_lt (le_of_not_gt hi) hrρ)⟩
  refine ⟨?_,?_,?_,hcover⟩
  · change IsOpen {p | ∀ i, r < ‖u i p‖}
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc i).norm
  · intro p hp
    rcases hcover p with h|⟨i,hi⟩
    · exact h
    · exact (Set.disjoint_left.mp (hrim i) hi hp).elim
  · intro p hp h
    obtain ⟨i,hi⟩ := hd p h
    have hlt : r < ‖u i p‖ := hp i
    rw [hi,norm_zero] at hlt
    exact (not_lt_of_ge hr.le) hlt

theorem the_regular_core_and_branch_cutoffs_cover_both_rims :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let I := ActualDoublePoint d × Bool
    let c := fun i : I => sourceSheetComplexChart d i.1 i.2
    let U := fun p : PuncturedSource d => ∏ i : I, c i p
    let A := fun i : I => Completion.surfaceCore d ((c i).symm 0)
    let rim := range (outerSourceCircle d) ∪ range (innerSourceCircle d)
    ∃ ρ : ℝ, 0 < ρ ∧
      let Ω := fun i : I => {p : PuncturedSource d | p ∈ (c i).source ∧ ‖c i p‖ < ρ}
      (∀ i, IsOpen (Ω i) ∧ Ω i ⊆ goodCorePatch d (A i) ∧ Disjoint (Ω i) rim) ∧
      Pairwise (fun i j => Disjoint (Ω i) (Ω j)) ∧
      ∀ r : ℝ, 0 < r → r < ρ →
      let V := {p : PuncturedSource d | ∀ i : I, r < ‖c i p‖}
      IsOpen V ∧ rim ⊆ V ∧
      (∀ p ∈ V, d.map (p : E2) ∉ doubleImages d.map) ∧
      (∀ p, p ∈ V ∨ ∃ i, p ∈ Ω i) ∧
      ∃ T : I → PuncturedSource d → ℂ, ∀ i,
        ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (T i) (Ω i) ∧
        (∀ p ∈ Ω i, T i p ≠ 0) ∧
        ∀ p ∈ V ∩ Ω i, r ≤ ‖c i p‖ ∧ U p ≠ 0 ∧
          ∃ hp : d.map (p : E2) ∉ doubleImages d.map,
            normalVector d (A i) (Completion.surfaceCore d p)
              (Complex.orthonormalBasisOneI.repr (T i p / U p)) =
                coreNormalTransport d p (actualPositiveNormal d p hp) := by
  intro K d I c U A rim
  obtain ⟨_,_,hu,_,_,_⟩ := the_actual_global_sheet_product_has_its_exact_simple_zeros d
  obtain ⟨_,ρ,hρ,hB,hΩ,hdis,_,hcut⟩ :=
    the_actual_core_branch_cutoffs_recover_the_same_regular_normal d
  refine ⟨ρ,hρ,?_⟩
  intro Ω
  refine ⟨fun i => ⟨(hΩ i).1,(hΩ i).2.2.1,(hΩ i).2.2.2⟩,hdis,?_⟩
  intro r hr hrρ V
  let D := {p : PuncturedSource d | d.map (p : E2) ∈ doubleImages d.map}
  have hd (p : PuncturedSource d) (hp : p ∈ D) : ∃ i : I, c i p = 0 := by
    let y : ActualDoublePoint d := ⟨d.map (p : E2),hp⟩
    let s := disjointDoublePointSites d y
    rcases closed_double_fiber d s.first_mem s.second_mem s.distinct
      (s.first_image.trans s.second_image.symm) p.property.1 s.first_image.symm with h|h
    · exact ⟨(y,false),((hu (y,false)).2 p).mpr (Subtype.ext h)⟩
    · exact ⟨(y,true),((hu (y,true)).2 p).mpr (Subtype.ext h)⟩
  have hin (i : I) (p : PuncturedSource d) (h : ‖c i p‖ < ρ) : p ∈ Ω i := by
    refine ⟨?_,h⟩
    let s := disjointDoublePointSites d i.1
    change dist (p : E2) (siteSheetCenter s i.2) < s.radius
    rw [← siteSheetCoordinate_norm]
    exact h.trans (hB i).2.1
  obtain ⟨hopen,hrim,hreg,hcov⟩ := radial_excision (fun i : I => fun p => c i p) Ω rim D
    r ρ hr hrρ (fun i => (hu i).1.continuous) hd hin (fun i => (hΩ i).2.2.2)
  obtain ⟨T,hT⟩ := hcut r hr hrρ
  refine ⟨hopen,hrim,hreg,hcov,T,?_⟩
  intro i
  refine ⟨fun p hp => (hT i p hp).1.contMDiffWithinAt,fun p hp => (hT i p hp).2.1,?_⟩
  intro p hp
  have hle : r ≤ ‖c i p‖ := (hp.1 i).le
  obtain ⟨hn,_,hq,_,he⟩ := (hT i p hp.2).2.2.2 hle
  exact ⟨hle,hn,hq,he⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let I := ActualDoublePoint d × Bool
    let c := fun i : I => sourceSheetComplexChart d i.1 i.2
    let U := fun p : PuncturedSource d => ∏ i : I, c i p
    let A := fun i : I => Completion.surfaceCore d ((c i).symm 0)
    let rim := range (outerSourceCircle d) ∪ range (innerSourceCircle d)
    ∃ ρ : ℝ, 0 < ρ ∧
      let Ω := fun i : I => {p : PuncturedSource d | p ∈ (c i).source ∧ ‖c i p‖ < ρ}
      (∀ i, IsOpen (Ω i) ∧ Ω i ⊆ goodCorePatch d (A i) ∧ Disjoint (Ω i) rim) ∧
      Pairwise (fun i j => Disjoint (Ω i) (Ω j)) ∧
      ∀ r : ℝ, 0 < r → r < ρ →
      let V := {p : PuncturedSource d | ∀ i : I, r < ‖c i p‖}
      IsOpen V ∧ rim ⊆ V ∧
      (∀ p ∈ V, d.map (p : E2) ∉ doubleImages d.map) ∧
      (∀ p, p ∈ V ∨ ∃ i, p ∈ Ω i) ∧
      ∃ T : I → PuncturedSource d → ℂ, ∀ i,
        ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (T i) (Ω i) ∧
        (∀ p ∈ Ω i, T i p ≠ 0) ∧
        ∀ p ∈ V ∩ Ω i, r ≤ ‖c i p‖ ∧ U p ≠ 0 ∧
          ∃ hp : d.map (p : E2) ∉ doubleImages d.map,
            normalVector d (A i) (Completion.surfaceCore d p)
              (Complex.orthonormalBasisOneI.repr (T i p / U p)) =
                coreNormalTransport d p (actualPositiveNormal d p hp) := the_regular_core_and_branch_cutoffs_cover_both_rims

end KnotHolonomy.ProofExecution20261113.OriginalRegularCoreAndBranchCutoffsCoverBothRims
