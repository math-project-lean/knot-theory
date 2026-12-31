import KnotHolonomy.Dots.Development.ImmersedCobordism.SourceSheetChartRegularity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism

namespace KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsExactSimpleZeros

private theorem splitProduct {ι M : Type} [Fintype ι] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] (Z : ι → M) (hZ : Injective Z)
    (u : ι → M → ℂ) (hu : ∀ a, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (u a) ∧ ∀ p, u a p = 0 ↔ p = Z a) :
    let U := fun p => ∏ a, u a p
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ U ∧
    (∀ p, U p ≠ 0 ↔ ∀ a, p ≠ Z a) ∧
    ∀ a : ι, ∃ V : M → ℂ,
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ V ∧
      (∀ p, U p = u a p * V p) ∧
      (∀ p, V p ≠ 0 ↔ ∀ b : ι, b ≠ a → p ≠ Z b) ∧
      ∀ᶠ p in 𝓝 (Z a), V p ≠ 0 := by
  classical
  intro U
  have hs (s : Finset ι) :
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun p => ∏ i ∈ s, u i p) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact contMDiff_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      have hm : ContDiff ℝ ∞ (fun x : ℂ × ℂ => x.1 * x.2) := contDiff_fst.mul contDiff_snd
      exact hm.contMDiff.comp ((hu i).1.prodMk_space ih)
  have hn (s : Finset ι) (p : M) :
      (∏ i ∈ s, u i p) ≠ 0 ↔ ∀ i ∈ s, p ≠ Z i := by
    rw [Finset.prod_ne_zero_iff]
    exact forall_congr' fun i => forall_congr' fun _ => not_congr ((hu i).2 p)
  refine ⟨hs Finset.univ,?_,?_⟩
  · intro p
    simpa only [Finset.mem_univ, forall_const] using hn Finset.univ p
  intro a
  let S := Finset.univ.erase a
  let V := fun p => ∏ i ∈ S, u i p
  have hv (p : M) : V p ≠ 0 ↔ ∀ i : ι, i ≠ a → p ≠ Z i := by
    simpa only [S,Finset.mem_erase,Finset.mem_univ,and_true] using hn S p
  refine ⟨V,hs S,fun p => (Finset.mul_prod_erase Finset.univ (fun i => u i p)
    (Finset.mem_univ a)).symm,hv,?_⟩
  have h0 : V (Z a) ≠ 0 := (hv _).mpr fun i hi h => hi (hZ h.symm)
  exact (hs S).continuous.continuousAt.eventually_ne h0

theorem the_actual_global_sheet_product_has_its_exact_simple_zeros :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let I := ActualDoublePoint d × Bool
    let Z := fun a : I => globalIncidenceSource d a.1 a.2
    let u := fun (a : I) (p : PuncturedSource d) => sourceSheetComplexChart d a.1 a.2 p
    let U := fun p => ∏ a : I, u a p
    Fintype.card (ActualDoublePoint d × Bool) = 2 * totalDoublePointCount d ∧
    Injective Z ∧
    (∀ a, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (u a) ∧ ∀ p, u a p = 0 ↔ p = Z a) ∧
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ U ∧
    (∀ p, U p ≠ 0 ↔ ∀ a, p ≠ Z a) ∧
    ∀ a : I, ∃ V : PuncturedSource d → ℂ,
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ V ∧
      (∀ p, U p = u a p * V p) ∧
      (∀ p, V p ≠ 0 ↔ ∀ b : I, b ≠ a → p ≠ Z b) ∧
      ∀ᶠ p in 𝓝 (Z a), V p ≠ 0 := by
  intro K d I Z u U
  have him (a : I) : d.map (Z a : E2) = (a.1 : E4) := by
    rcases a with ⟨y,b⟩
    cases b
    · exact (disjointDoublePointSites d y).first_image
    · exact (disjointDoublePointSites d y).second_image
  have hZ : Injective Z := by
    rintro ⟨y,b⟩ ⟨y',b'⟩ he
    have hy : y = y' := Subtype.ext ((him (y,b)).symm.trans
      ((congrArg (fun p : PuncturedSource d => d.map (p : E2)) he).trans (him (y',b'))))
    subst y'
    exact Prod.ext rfl (globalIncidenceSource_injective d y he)
  have hu : ∀ a, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (u a) ∧ ∀ p, u a p = 0 ↔ p = Z a := by
    rintro ⟨y,b⟩
    refine ⟨sourceSheetComplexChart_smooth d y b,?_⟩
    intro p
    constructor
    · intro hp
      apply Subtype.ext
      apply siteSheetCoordinate_injective (disjointDoublePointSites d y) b
      exact hp.trans (sourceSheetComplexChart_zero d y b).symm
    · rintro rfl
      exact sourceSheetComplexChart_zero d y b
  refine ⟨?_,hZ,hu,splitProduct Z hZ u hu⟩
  rw [Fintype.card_prod,actualDoublePoint_card,Fintype.card_bool,mul_comm]

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let I := ActualDoublePoint d × Bool
    let Z := fun a : I => globalIncidenceSource d a.1 a.2
    let u := fun (a : I) (p : PuncturedSource d) => sourceSheetComplexChart d a.1 a.2 p
    let U := fun p => ∏ a : I, u a p
    Fintype.card (ActualDoublePoint d × Bool) = 2 * totalDoublePointCount d ∧
    Injective Z ∧
    (∀ a, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (u a) ∧ ∀ p, u a p = 0 ↔ p = Z a) ∧
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ U ∧
    (∀ p, U p ≠ 0 ↔ ∀ a, p ≠ Z a) ∧
    ∀ a : I, ∃ V : PuncturedSource d → ℂ,
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ V ∧
      (∀ p, U p = u a p * V p) ∧
      (∀ p, V p ≠ 0 ↔ ∀ b : I, b ≠ a → p ≠ Z b) ∧
      ∀ᶠ p in 𝓝 (Z a), V p ≠ 0 := the_actual_global_sheet_product_has_its_exact_simple_zeros

end KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsExactSimpleZeros
