import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ActualBoundaryFiniteTensor
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
abbrev SignedProductModel := BoundaryModel.prod (modelWithCornersSelf ℝ ℝ)

variable {B M : Type*} [TopologicalSpace B] [ChartedSpace BoundaryCoordinates B]
  [IsManifold BoundaryModel ∞ B] [TopologicalSpace M] [ChartedSpace DoubleCoordinates M]
  [IsManifold DoubleModel ∞ M]

/-- Recognition of the two smooth maps for the given, rather than a replacement,
signed collar. The factors in the atlas are exactly the original boundary
coordinates times the unchanged signed real coordinate. -/
theorem signedCollar_bismooth_of_chart_readback
    (Φ : OpenPartialHomeomorph M (B × ℝ))
    (C : B → OpenPartialHomeomorph M DoubleCoordinates)
    (hC : ∀ b, C b ∈ atlas DoubleCoordinates M)
    (hread : ∀ q ∈ Φ.source, ∀ b : B, (Φ q).1 ∈ (chartAt BoundaryCoordinates b).source →
      q ∈ (C b).source ∧ C b q = (chartAt BoundaryCoordinates b (Φ q).1, (Φ q).2)) :
    ContMDiffOn DoubleModel SignedProductModel ∞ Φ Φ.source ∧
    ContMDiffOn SignedProductModel DoubleModel ∞ Φ.symm Φ.target := by
  have hmax : ∀ b, C b ∈ IsManifold.maximalAtlas DoubleModel ∞ M :=
    fun b => (StructureGroupoid.subset_maximalAtlas _) (hC b)
  constructor
  · intro q hq
    let b := (Φ q).1
    let c := chartAt BoundaryCoordinates b
    have hb : (Φ q).1 ∈ c.source := mem_chart_source _ _
    have H := hread q hq b hb
    have hc := contMDiffAt_of_mem_maximalAtlas (hmax b) H.1
    have hfirst : (C b q).1 ∈ c.target := by
      rw [H.2]
      exact c.map_source hb
    have hbd : ContMDiffAt BoundaryModel BoundaryModel ∞ c.symm (C b q).1 :=
      contMDiffAt_symm_of_mem_maximalAtlas ((StructureGroupoid.subset_maximalAtlas _) (chart_mem_atlas BoundaryCoordinates b)) hfirst
    have hr : ContMDiffAt DoubleModel SignedProductModel ∞
        (Prod.map c.symm id) (C b q) := by
      have ht := hbd.prodMap (contMDiffAt_id (I := modelWithCornersSelf ℝ ℝ) (x := (C b q).2) (n := ∞))
      nth_rw 1 [← modelWithCornersSelf_prod] at ht
      rw [chartedSpaceSelf_prod] at ht
      exact ht
    apply ContMDiffAt.contMDiffWithinAt
    apply (hr.comp q hc).congr_of_eventuallyEq
    have hopen : IsOpen (Φ.source ∩ (Prod.fst ∘ Φ) ⁻¹' c.source) := by
      exact Φ.continuousOn_toFun.fst.isOpen_inter_preimage Φ.open_source c.open_source
    filter_upwards [hopen.mem_nhds ⟨hq,hb⟩] with z hz
    have H := (hread z hz.1 b hz.2).2
    change Φ z = (c.symm (C b z).1,(C b z).2)
    rw [H]
    exact Prod.ext (c.left_inv hz.2).symm rfl
  · intro z hz
    let b := z.1
    let c := chartAt BoundaryCoordinates b
    have hb : z.1 ∈ c.source := mem_chart_source _ _
    have hfirst : ContMDiffAt BoundaryModel BoundaryModel ∞ c z.1 :=
      contMDiffAt_of_mem_maximalAtlas ((StructureGroupoid.subset_maximalAtlas _) (chart_mem_atlas BoundaryCoordinates b)) hb
    have hp : ContMDiffAt SignedProductModel DoubleModel ∞ (Prod.map c id) z := by
      have ht := hfirst.prodMap (contMDiffAt_id (I := modelWithCornersSelf ℝ ℝ) (x := z.2) (n := ∞))
      nth_rw 2 [← modelWithCornersSelf_prod] at ht
      rw [chartedSpaceSelf_prod] at ht
      exact ht
    have H := hread (Φ.symm z) (Φ.map_target hz) b (by rwa [Φ.right_inv hz])
    have htar : Prod.map c id z ∈ (C b).target := by
      have ht := (C b).map_source H.1
      rw [H.2,Φ.right_inv hz] at ht
      exact ht
    have hs := contMDiffAt_symm_of_mem_maximalAtlas (hmax b) htar
    apply ContMDiffAt.contMDiffWithinAt
    apply (hs.comp z hp).congr_of_eventuallyEq
    filter_upwards [(Φ.open_target.inter (c.open_source.preimage continuous_fst)).mem_nhds ⟨hz,hb⟩] with w hw
    rcases hw with ⟨hw1,hw2⟩
    have H := hread (Φ.symm w) (Φ.map_target hw1) b (by rwa [Φ.right_inv hw1])
    change Φ.symm w = (C b).symm (c w.1,w.2)
    rw [Φ.right_inv hw1] at H
    rw [← H.2, (C b).left_inv H.1]

#print axioms signedCollar_bismooth_of_chart_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
