import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupManifold

/-! # Diffeomorphisms onto actual open chart images

This bounded half-space lemma is applied below to the already constructed piece
embeddings. Both smooth directions are proved from their actual lifted charts.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
namespace HalfspaceOpenEmbedding

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : M → N}

def imageOpen (hf : IsOpenEmbedding f) : TopologicalSpace.Opens N := ⟨range f, hf.isOpen_range⟩

def imageHomeomorph (hf : IsOpenEmbedding f) : M ≃ₜ imageOpen hf := hf.isEmbedding.toHomeomorph

@[simp] theorem imageHomeomorph_value (hf : IsOpenEmbedding f) (x : M) :
    (imageHomeomorph hf x).val = f x := rfl

theorem imageHomeomorph_inverse_value (hf : IsOpenEmbedding f) (y : imageOpen hf) :
    f ((imageHomeomorph hf).symm y) = y.val :=
  congrArg Subtype.val ((imageHomeomorph hf).apply_symm_apply y)

variable [ChartedSpace (EuclideanHalfSpace 4) M] [ChartedSpace (EuclideanHalfSpace 4) N]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- Lifted source charts in the actual target atlas prove smoothness of the open embedding. -/
theorem smooth (hf : IsOpenEmbedding f)
    (hcharts : ∀ x : M, (chartAt (EuclideanHalfSpace 4) x).lift_openEmbedding hf ∈
      IsManifold.maximalAtlas (𝓡∂ 4) ∞ N) : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ f := by
  intro x
  let c := chartAt (EuclideanHalfSpace 4) x
  let C := c.lift_openEmbedding hf
  have hx : x ∈ c.source := mem_chart_source (EuclideanHalfSpace 4) x
  have hc := contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 4) (n := ∞) x) hx
  have hi := contMDiffAt_symm_of_mem_maximalAtlas (hcharts x) (c.map_source hx)
  apply (hi.comp x hc).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  change f y = f (c.symm (c y))
  rw [c.left_inv hy]

/-- The genuine inverse on the actual open image is smooth by the same local inverse-chart identities. -/
theorem inverse_smooth (hf : IsOpenEmbedding f)
    (hcharts : ∀ x : M, (chartAt (EuclideanHalfSpace 4) x).lift_openEmbedding hf ∈
      IsManifold.maximalAtlas (𝓡∂ 4) ∞ N) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (imageHomeomorph hf).symm := by
  intro y
  let x := (imageHomeomorph hf).symm y
  let c := chartAt (EuclideanHalfSpace 4) x
  let C := c.lift_openEmbedding hf
  have hx : x ∈ c.source := mem_chart_source (EuclideanHalfSpace 4) x
  have hxy : f x = y.val := imageHomeomorph_inverse_value hf y
  have hy : y.val ∈ C.source := by
    rw [← hxy]
    exact ⟨x, hx, rfl⟩
  have hc := contMDiffAt_of_mem_maximalAtlas (hcharts x) hy
  have hi := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 4) (n := ∞) x) (C.map_source hy)
  have hincl := (contMDiff_subtype_val (I := 𝓡∂ 4) (U := imageOpen hf) (n := ∞)) y
  apply (hi.comp y (hc.comp y hincl)).congr_of_eventuallyEq
  filter_upwards [(C.open_source.preimage continuous_subtype_val).mem_nhds hy] with z hz
  apply hf.injective
  change f ((imageHomeomorph hf).symm z) = f (c.symm (C z.val))
  calc
    f ((imageHomeomorph hf).symm z) = z.val := imageHomeomorph_inverse_value hf z
    _ = f (c.symm (C z.val)) := (C.left_inv hz).symm

variable [IsManifold (𝓡∂ 4) ∞ N]

/-- No smooth inverse is assumed: both directions were proved above. -/
def diffeomorph (hf : IsOpenEmbedding f)
    (hcharts : ∀ x : M, (chartAt (EuclideanHalfSpace 4) x).lift_openEmbedding hf ∈
      IsManifold.maximalAtlas (𝓡∂ 4) ∞ N) :
    Diffeomorph (𝓡∂ 4) (𝓡∂ 4) M (imageOpen hf) ∞ where
  toEquiv := (imageHomeomorph hf).toEquiv
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (imageOpen hf) _).mp
    exact smooth hf hcharts
  contMDiff_invFun := inverse_smooth hf hcharts

end HalfspaceOpenEmbedding
end KnotHolonomy.Dots.Development.ImmersedCobordism
