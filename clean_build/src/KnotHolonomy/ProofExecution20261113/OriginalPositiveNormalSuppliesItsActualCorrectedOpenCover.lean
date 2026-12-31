import KnotHolonomy.ProofExecution20261113.OriginalRegularCoreAndBranchCutoffsCoverBothRims
import KnotHolonomy.ProofExecution20261113.OriginalRegularPositiveNormalMatchesSheetProductExtensions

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
open OriginalRegularCoreAndBranchCutoffsCoverBothRims OriginalRegularPositiveNormalMatchesSheetProductExtensions

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveNormalSuppliesItsActualCorrectedOpenCover

universe u

private theorem patch_cover {X B I : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] (Y : X → Type)
    (read : ∀ p : X, B → ℂ → Y p)
    (P : B → Set X) (V : Set X) (Ω : I → Set X) (A : I → B)
    (g : B → X → ℂ) (T : I → X → ℂ)
    (cover : ∀ p, ∃ b, p ∈ P b) (exc : ∀ p, p ∈ V ∨ ∃ i, p ∈ Ω i)
    (reg : ∀ b, IsOpen (V ∩ P b) ∧ ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (g b) (V ∩ P b) ∧
      ∀ p ∈ V ∩ P b, g b p ≠ 0)
    (branch : ∀ i, IsOpen (Ω i) ∧ Ω i ⊆ P (A i) ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (T i) (Ω i) ∧ ∀ p ∈ Ω i, T i p ≠ 0)
    (sep : Pairwise (fun i j => Disjoint (Ω i) (Ω j)))
    (both : ∀ a b p, p ∈ V ∩ P a → p ∈ V ∩ P b →
      read p a (g a p) = read p b (g b p))
    (mix : ∀ b i p, p ∈ V ∩ P b → p ∈ Ω i →
      read p b (g b p) = read p (A i) (T i p)) :
    let W := Sum.elim (fun b => V ∩ P b) Ω
    let a := Sum.elim id A
    let F := Sum.elim g T
    (∀ i, IsOpen (W i)) ∧ (∀ p, ∃ i, p ∈ W i) ∧
    (∀ i, W i ⊆ P (a i)) ∧
    (∀ i, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (F i) (W i)) ∧
    (∀ i p, p ∈ W i → F i p ≠ 0) ∧
    (∀ i j p, p ∈ W i → p ∈ W j → read p (a i) (F i p) = read p (a j) (F j p)) := by
  intro W a F
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro (b|i)
    · exact (reg b).1
    · exact (branch i).1
  · intro p
    rcases exc p with hp|⟨i,hi⟩
    · obtain ⟨b,hb⟩ := cover p
      exact ⟨Sum.inl b,hp,hb⟩
    · exact ⟨Sum.inr i,hi⟩
  · rintro (b|i)
    · exact inter_subset_right
    · exact (branch i).2.1
  · rintro (b|i)
    · exact (reg b).2.1
    · exact (branch i).2.2.1
  · rintro (b|i)
    · exact (reg b).2.2
    · exact (branch i).2.2.2
  · rintro (b|i) (c|j) p hp hq
    · exact both b c p hp hq
    · exact mix b j p hp hq
    · exact (mix c i p hq hp).symm
    · have h : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (sep hne) hp hq
      subst j
      rfl

theorem the_positive_normal_supplies_its_actual_corrected_open_cover :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let I := ActualDoublePoint d × Bool
    let J := Completion.Surface d ⊕ I
    let U := fun p : PuncturedSource d => ∏ i : I, sourceSheetComplexChart d i.1 i.2 p
    let rim := range (outerSourceCircle d) ∪ range (innerSourceCircle d)
    ∃ (W : J → Set (PuncturedSource d)) (a : J → Completion.Surface d)
      (F : J → PuncturedSource d → ℂ) (V : Set (PuncturedSource d))
      (f : Completion.Surface d → PuncturedSource d → ℂ),
      (∀ i, IsOpen (W i)) ∧ (∀ p, ∃ i, p ∈ W i) ∧
      (∀ i, W i ⊆ goodCorePatch d (a i)) ∧
      (∀ i, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (F i) (W i)) ∧
      (∀ i p, p ∈ W i → F i p ≠ 0) ∧
      (∀ i j p, p ∈ W i → p ∈ W j →
        normalVector d (a i) (Completion.surfaceCore d p) (Complex.orthonormalBasisOneI.repr (F i p)) =
        normalVector d (a j) (Completion.surfaceCore d p) (Complex.orthonormalBasisOneI.repr (F j p))) ∧
      IsOpen V ∧ rim ⊆ V ∧ (∀ p ∈ V, d.map (p : E2) ∉ doubleImages d.map) ∧
      (∀ i : I, Disjoint (W (Sum.inr i)) rim) ∧
      (∀ b : Completion.Surface d, W (Sum.inl b) = V ∩ goodCorePatch d b ∧ a (Sum.inl b) = b ∧
        F (Sum.inl b) = (fun p => f b p * U p) ∧
        ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (f b) (W (Sum.inl b)) ∧
        ∀ p ∈ W (Sum.inl b), f b p ≠ 0 ∧
          ∀ hp : d.map (p : E2) ∉ doubleImages d.map,
            Complex.orthonormalBasisOneI.repr (f b p) =
              normalCoordinates d b (Completion.surfaceCore d p)
                (coreNormalTransport d p (actualPositiveNormal d p hp))) ∧
      ∀ p ∈ rim, p ∈ W (Sum.inl (Completion.surfaceCore d p)) := by
  intro K d I J U rim
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let c := fun i : I => sourceSheetComplexChart d i.1 i.2
  let A := fun i : I => Completion.surfaceCore d ((c i).symm 0)
  obtain ⟨ρ,hρ,hΩ,hsep,hcut⟩ := the_regular_core_and_branch_cutoffs_cover_both_rims d
  let Ω := fun i : I => {p : PuncturedSource d | p ∈ (c i).source ∧ ‖c i p‖ < ρ}
  let r := ρ / 2
  let V := {p : PuncturedSource d | ∀ i : I, r < ‖c i p‖}
  obtain ⟨ho,hrim,hreg,hcover,T,hT⟩ := hcut r (half_pos hρ) (half_lt_self hρ)
  obtain ⟨_,_,f,hf,hboth,hmix⟩ := the_regular_positive_normal_matches_sheet_product_extensions d
  let R := {p : PuncturedSource d | d.map (p : E2) ∉ doubleImages d.map}
  let P := goodCorePatch d
  let g := fun (b : Completion.Surface d) (p : PuncturedSource d) => f b p * U p
  let Y := fun p : PuncturedSource d => CompletedNormalFiber d (Completion.surfaceCore d p)
  let read : ∀ p, Completion.Surface d → ℂ → Y p := fun p b z =>
    normalVector d b (Completion.surfaceCore d p) (Complex.orthonormalBasisOneI.repr z)
  have hself (p : PuncturedSource d) : p ∈ P (Completion.surfaceCore d p) :=
    (surfaceChart_spec d (Completion.surfaceCore d p)).2.1
  have sub (b : Completion.Surface d) : V ∩ P b ⊆ P b ∩ R :=
    fun p hp => ⟨hp.2,hreg p hp.1⟩
  have reg (b : Completion.Surface d) :
      IsOpen (V ∩ P b) ∧ ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (g b) (V ∩ P b) ∧
        ∀ p ∈ V ∩ P b, g b p ≠ 0 := by
    have hb : IsOpen (P b) :=
      (surfaceChart d b).open_target.preimage G.surfaceCore_smooth.continuous
    exact ⟨ho.inter hb,(hf b).2.2.1.mono (sub b),fun p hp => (hf b).2.2.2.1 p (sub b hp)⟩
  have mix (b : Completion.Surface d) (i : I) (p : PuncturedSource d)
      (hp : p ∈ V ∩ P b) (hi : p ∈ Ω i) :
      read p b (g b p) = read p (A i) (T i p) := by
    obtain ⟨_,_,hq,he⟩ := (hT i).2.2 p ⟨hp.1,hi⟩
    exact hmix b (A i) p (sub b hp) ((hΩ i).2.1 hi) hq (T i p) he
  obtain ⟨hopen,hcov,hpatch,hs,hn,hmatch⟩ := patch_cover Y read P V Ω A g T
    (fun p => ⟨Completion.surfaceCore d p,hself p⟩) hcover reg
    (fun i => ⟨(hΩ i).1,(hΩ i).2.1,(hT i).1,(hT i).2.1⟩) hsep
    (fun b e p hb he => hboth b e p (sub b hb) (sub e he)) mix
  refine ⟨Sum.elim (fun b => V ∩ P b) Ω,Sum.elim id A,Sum.elim g T,V,f,
    hopen,hcov,hpatch,hs,hn,hmatch,ho,hrim,hreg,fun i => (hΩ i).2.2,?_,?_⟩
  · intro b
    refine ⟨rfl,rfl,rfl,(hf b).2.1.mono (sub b),?_⟩
    intro p hp
    have hmem : p ∈ V ∩ P b := hp
    refine ⟨left_ne_zero_of_mul ((reg b).2.2 p hmem),?_⟩
    intro h
    have hl : Completion.surfaceCore d p ∈ (surfaceChart d b).target := hmem.2
    rw [(surfaceChart_spec d b).1] at hl
    have he := (hf b).2.2.2.2 p (sub b hmem) h
    rw [← he]
    exact ((normalCoordinates_spec d b (Completion.surfaceCore d p) hl).1 _).symm
  · intro p hp
    exact ⟨hrim hp,hself p⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let I := ActualDoublePoint d × Bool
    let J := Completion.Surface d ⊕ I
    let U := fun p : PuncturedSource d => ∏ i : I, sourceSheetComplexChart d i.1 i.2 p
    let rim := range (outerSourceCircle d) ∪ range (innerSourceCircle d)
    ∃ (W : J → Set (PuncturedSource d)) (a : J → Completion.Surface d)
      (F : J → PuncturedSource d → ℂ) (V : Set (PuncturedSource d))
      (f : Completion.Surface d → PuncturedSource d → ℂ),
      (∀ i, IsOpen (W i)) ∧ (∀ p, ∃ i, p ∈ W i) ∧
      (∀ i, W i ⊆ goodCorePatch d (a i)) ∧
      (∀ i, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (F i) (W i)) ∧
      (∀ i p, p ∈ W i → F i p ≠ 0) ∧
      (∀ i j p, p ∈ W i → p ∈ W j →
        normalVector d (a i) (Completion.surfaceCore d p) (Complex.orthonormalBasisOneI.repr (F i p)) =
        normalVector d (a j) (Completion.surfaceCore d p) (Complex.orthonormalBasisOneI.repr (F j p))) ∧
      IsOpen V ∧ rim ⊆ V ∧ (∀ p ∈ V, d.map (p : E2) ∉ doubleImages d.map) ∧
      (∀ i : I, Disjoint (W (Sum.inr i)) rim) ∧
      (∀ b : Completion.Surface d, W (Sum.inl b) = V ∩ goodCorePatch d b ∧ a (Sum.inl b) = b ∧
        F (Sum.inl b) = (fun p => f b p * U p) ∧
        ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (f b) (W (Sum.inl b)) ∧
        ∀ p ∈ W (Sum.inl b), f b p ≠ 0 ∧
          ∀ hp : d.map (p : E2) ∉ doubleImages d.map,
            Complex.orthonormalBasisOneI.repr (f b p) =
              normalCoordinates d b (Completion.surfaceCore d p)
                (coreNormalTransport d p (actualPositiveNormal d p hp))) ∧
      ∀ p ∈ rim, p ∈ W (Sum.inl (Completion.surfaceCore d p)) := the_positive_normal_supplies_its_actual_corrected_open_cover

end KnotHolonomy.ProofExecution20261113.OriginalPositiveNormalSuppliesItsActualCorrectedOpenCover
