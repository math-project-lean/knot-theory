import KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
open Set Function Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SmoothGluing
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing

variable {M N X E EM EN HM HN : Type*}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HM] [TopologicalSpace HN]
  [ChartedSpace HM M] [ChartedSpace HN N]
  (I : ModelWithCorners ℝ EM HM) (J : ModelWithCorners ℝ EN HN)

theorem lifted_cross_smooth
    (e : PartialDiffeomorph I J M N ∞)
    (f : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (g : PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (L : M → X) (R : N → X) (hL : IsOpenEmbedding L) (hR : IsOpenEmbedding R)
    (bridge : ∀ a b, L a = R b ↔ a ∈ e.source ∧ e a = b) :
    ContDiffOn ℝ ∞
      ((f.toOpenPartialHomeomorph.lift_openEmbedding hL).symm.trans
        (g.toOpenPartialHomeomorph.lift_openEmbedding hR))
      ((f.toOpenPartialHomeomorph.lift_openEmbedding hL).symm.trans
        (g.toOpenPartialHomeomorph.lift_openEmbedding hR)).source := by
  let F := f.toOpenPartialHomeomorph.lift_openEmbedding hL
  let G := g.toOpenPartialHomeomorph.lift_openEmbedding hR
  let C := (f.symm.trans e).trans g
  have hdom : (F.symm.trans G).source ⊆ C.source := by
    intro z hz
    change z ∈ f.target ∧ L (f.symm z) ∈ R '' g.source at hz
    obtain ⟨y, hy, heq⟩ := hz.2
    obtain ⟨he, hv⟩ := (bridge (f.symm z) y).mp heq.symm
    change (z ∈ f.target ∧ f.symm z ∈ e.source) ∧ e (f.symm z) ∈ g.source
    exact ⟨⟨hz.1, he⟩, hv ▸ hy⟩
  have heq : EqOn (F.symm.trans G) C (F.symm.trans G).source := by
    intro z hz
    change z ∈ f.target ∧ L (f.symm z) ∈ R '' g.source at hz
    obtain ⟨y, hy, hxy⟩ := hz.2
    have hv := ((bridge (f.symm z) y).mp hxy.symm).2
    change (g.toOpenPartialHomeomorph.lift_openEmbedding hR) (L (f.symm z)) =
      g (e (f.symm z))
    rw [← hxy, OpenPartialHomeomorph.lift_openEmbedding_apply, hv]
    rfl
  exact (C.contMDiffOn_toFun.contDiffOn.mono hdom).congr heq

theorem reverse_bridge
    (e : OpenPartialHomeomorph M N) (L : M → X) (R : N → X)
    (bridge : ∀ a b, L a = R b ↔ a ∈ e.source ∧ e a = b) :
    ∀ b a, R b = L a ↔ b ∈ e.target ∧ e.symm b = a := by
  intro b a
  constructor
  · intro h
    obtain ⟨ha, hab⟩ := (bridge a b).mp h.symm
    exact ⟨hab ▸ e.map_source ha, hab ▸ e.left_inv ha⟩
  · rintro ⟨hb, hba⟩
    apply Eq.symm
    apply (bridge a b).mpr
    exact ⟨hba ▸ e.map_target hb, hba ▸ e.right_inv hb⟩

/-- A genuine chart cover with its actual smooth coordinate changes supplies
the global structure. There is no manifold or smooth-overlap conclusion
assumed by any later original-data constructor. -/
def chartedOfCover {ι : Type*} (C : ι → OpenPartialHomeomorph X E)
    (cover : ∀ p : X, ∃ i, p ∈ (C i).source) : ChartedSpace E X where
  atlas := range C
  chartAt p := C (Classical.choose (cover p))
  mem_chart_source p := Classical.choose_spec (cover p)
  chart_mem_atlas p := mem_range_self _

theorem manifoldOfCover {ι : Type*} (C : ι → OpenPartialHomeomorph X E)
    (cover : ∀ p : X, ∃ i, p ∈ (C i).source)
    (smooth : ∀ i j, ContDiffOn ℝ ∞ ((C i).symm.trans (C j))
      ((C i).symm.trans (C j)).source) :
    letI := chartedOfCover C cover
    IsManifold 𝓘(ℝ,E) ∞ X := by
  letI := chartedOfCover C cover
  apply isManifold_of_contDiffOn 𝓘(ℝ,E) ∞ X
  rintro f g ⟨i, rfl⟩ ⟨j, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id,
    Set.inter_univ] using smooth i j

def coverPartialDiffeomorph {ι : Type*} (C : ι → OpenPartialHomeomorph X E)
    (cover : ∀ p : X, ∃ i, p ∈ (C i).source)
    (smooth : ∀ i j, ContDiffOn ℝ ∞ ((C i).symm.trans (C j))
      ((C i).symm.trans (C j)).source) (i : ι) :
    letI := chartedOfCover C cover
    PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) X E ∞ := by
  letI := chartedOfCover C cover
  letI := manifoldOfCover C cover smooth
  have hc : C i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X :=
    IsManifold.subset_maximalAtlas (mem_range_self i)
  exact {
    toPartialEquiv := (C i).toPartialEquiv
    open_source := (C i).open_source
    open_target := (C i).open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hc
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc }

variable {ι κ : Type*}
def gluedCharts (e : PartialDiffeomorph I J M N ∞)
    (CM : ι → PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (CN : κ → PartialDiffeomorph J 𝓘(ℝ,E) N E ∞) :
    ι ⊕ κ → OpenPartialHomeomorph (GluedCollar e.toOpenPartialHomeomorph) E
  | .inl i => (CM i).toOpenPartialHomeomorph.lift_openEmbedding
      (leftInclusion_isOpenEmbedding e.toOpenPartialHomeomorph)
  | .inr j => (CN j).toOpenPartialHomeomorph.lift_openEmbedding
      (rightInclusion_isOpenEmbedding e.toOpenPartialHomeomorph)

theorem gluedCharts_cover (e : PartialDiffeomorph I J M N ∞)
    (CM : ι → PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (CN : κ → PartialDiffeomorph J 𝓘(ℝ,E) N E ∞)
    (hM : ∀ p : M, ∃ i, p ∈ (CM i).source)
    (hN : ∀ p : N, ∃ j, p ∈ (CN j).source)
    (p : GluedCollar e.toOpenPartialHomeomorph) :
    ∃ i, p ∈ (gluedCharts I J e CM CN i).source := by
  obtain ⟨q, rfl⟩ := collarQuotient_surjective e.toOpenPartialHomeomorph p
  rcases q with a | b
  · obtain ⟨i, hi⟩ := hM a
    exact ⟨.inl i, ⟨a, hi, rfl⟩⟩
  · obtain ⟨j, hj⟩ := hN b
    exact ⟨.inr j, ⟨b, hj, rfl⟩⟩

theorem gluedCharts_smooth (e : PartialDiffeomorph I J M N ∞)
    (CM : ι → PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (CN : κ → PartialDiffeomorph J 𝓘(ℝ,E) N E ∞) (a b : ι ⊕ κ) :
    ContDiffOn ℝ ∞
      ((gluedCharts I J e CM CN a).symm.trans (gluedCharts I J e CM CN b))
      ((gluedCharts I J e CM CN a).symm.trans (gluedCharts I J e CM CN b)).source := by
  rcases a with i | i <;> rcases b with j | j
  · simp only [gluedCharts, OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact ((CM i).symm.trans (CM j)).contMDiffOn_toFun.contDiffOn
  · exact lifted_cross_smooth I J e (CM i) (CN j)
      (leftInclusion e.toOpenPartialHomeomorph) (rightInclusion e.toOpenPartialHomeomorph)
      (leftInclusion_isOpenEmbedding e.toOpenPartialHomeomorph)
      (rightInclusion_isOpenEmbedding e.toOpenPartialHomeomorph)
      (fun a b => left_right_eq_iff e.toOpenPartialHomeomorph a b)
  · exact lifted_cross_smooth J I e.symm (CN i) (CM j)
      (rightInclusion e.toOpenPartialHomeomorph) (leftInclusion e.toOpenPartialHomeomorph)
      (rightInclusion_isOpenEmbedding e.toOpenPartialHomeomorph)
      (leftInclusion_isOpenEmbedding e.toOpenPartialHomeomorph)
      (reverse_bridge e.toOpenPartialHomeomorph _ _
        (fun a b => left_right_eq_iff e.toOpenPartialHomeomorph a b))
  · simp only [gluedCharts, OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact ((CN i).symm.trans (CN j)).contMDiffOn_toFun.contDiffOn

#print axioms lifted_cross_smooth
#print axioms manifoldOfCover
#print axioms gluedCharts_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SmoothGluing
