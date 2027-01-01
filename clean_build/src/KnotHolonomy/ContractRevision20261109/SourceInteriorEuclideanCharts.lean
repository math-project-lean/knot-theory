import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-
The actual interior of a manifold with corners, with its unchanged
subspace topology, admits Euclidean smooth charts. The construction
restricts the original charts to the interior of the model range; it
does not declare the original model with corners boundaryless.

The small model-chart construction follows the pinned Apache-2.0
TauCeti InteriorChart source. Its actual proofs are supplied here.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Manifold Topology
open scoped Manifold ContDiff Topology

namespace KnotHolonomy.ContractRevision20261109.SourceInteriorEuclideanCharts

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def modelInteriorChart : OpenPartialHomeomorph H E where
  toFun := I
  invFun := I.symm
  source := I ⁻¹' interior (range I)
  target := interior (range I)
  map_source' _ hx := hx
  map_target' _ hy := by
    rwa [mem_preimage, I.right_inv (interior_subset hy)]
  left_inv' x _ := I.left_inv x
  right_inv' _ hy := I.right_inv (interior_subset hy)
  open_source := isOpen_interior.preimage I.continuous
  open_target := isOpen_interior
  continuousOn_toFun := I.continuous.continuousOn
  continuousOn_invFun := I.continuousOn_symm.mono interior_subset

def euclideanChart (p : M) : OpenPartialHomeomorph M E :=
  (chartAt H p).trans (modelInteriorChart I)

theorem euclideanChart_source (p : M) :
    (euclideanChart I p).source =
      (chartAt H p).source ∩ (fun q => I (chartAt H p q)) ⁻¹' interior (range I) := rfl

theorem euclideanChart_target (p : M) :
    (euclideanChart I p).target =
      interior (range I) ∩ I.symm ⁻¹' (chartAt H p).target := rfl

theorem euclideanChart_value (p q : M) : euclideanChart I p q = I (chartAt H p q) := rfl

theorem euclideanChart_inverse (p : M) (v : E) :
    (euclideanChart I p).symm v = (chartAt H p).symm (I.symm v) := rfl

theorem euclideanChart_mem_source (p : M) (hp : I.IsInteriorPoint p) :
    p ∈ (euclideanChart I p).source := ⟨mem_chart_source H p, hp⟩

variable [IsManifold I ∞ M]

theorem euclideanChart_smooth (p : M) :
    ContMDiffOn I 𝓘(𝕜,E) ∞ (euclideanChart I p) (euclideanChart I p).source := by
  exact I.contMDiff.comp_contMDiffOn
    ((contMDiffOn_chart (I := I) (x := p)).mono fun _ h => h.1)

theorem euclideanChart_inverse_smooth (p : M) :
    ContMDiffOn 𝓘(𝕜,E) I ∞ (euclideanChart I p).symm (euclideanChart I p).target := by
  exact (contMDiffOn_chart_symm (I := I) (x := p)).comp
    (I.contMDiffOn_symm.mono fun _ h => interior_subset h.1) fun _ h => h.2

theorem euclideanChart_transition_smooth (p q : M) :
    ContDiffOn 𝕜 ∞ ((euclideanChart I p).symm.trans (euclideanChart I q))
      ((euclideanChart I p).symm.trans (euclideanChart I q)).source := by
  exact ((euclideanChart_smooth I q).comp
    ((euclideanChart_inverse_smooth I p).mono fun _ h => h.1) fun _ h => h.2).contDiffOn

section BoundarylessCharts

variable [BoundarylessManifold I M]

def euclideanChartedSpace : ChartedSpace E M where
  atlas := range (euclideanChart I (M := M))
  chartAt := euclideanChart I
  mem_chart_source p := euclideanChart_mem_source I p BoundarylessManifold.isInteriorPoint
  chart_mem_atlas p := ⟨p,rfl⟩

theorem euclideanIsManifold :
    letI := euclideanChartedSpace I (M := M)
    IsManifold 𝓘(𝕜,E) ∞ M := by
  letI := euclideanChartedSpace I (M := M)
  apply isManifold_of_contDiffOn
  rintro e f ⟨p,rfl⟩ ⟨q,rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
    using euclideanChart_transition_smooth I p q

theorem euclideanIdentity_smooth :
    letI := euclideanChartedSpace I (M := M)
    ContMDiff 𝓘(𝕜,E) I ∞ (id : M → M) := by
  letI := euclideanChartedSpace I (M := M)
  letI := euclideanIsManifold I (M := M)
  intro p
  let e := euclideanChart I p
  have hp : p ∈ e.source := euclideanChart_mem_source I p
    BoundarylessManifold.isInteriorPoint
  have hforward : ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) ∞ e p :=
    (contMDiffOn_chart (I := 𝓘(𝕜,E)) (x := p)).contMDiffAt
      (e.open_source.mem_nhds hp)
  have hinverse := (euclideanChart_inverse_smooth I p).contMDiffAt
    (e.open_target.mem_nhds (e.map_source hp))
  exact (hinverse.comp p hforward).congr_of_eventuallyEq
    (Filter.eventually_of_mem (e.open_source.mem_nhds hp) fun q hq => (e.left_inv hq).symm)

theorem originalIdentity_smooth :
    letI := euclideanChartedSpace I (M := M)
    ContMDiff I 𝓘(𝕜,E) ∞ (id : M → M) := by
  letI := euclideanChartedSpace I (M := M)
  letI := euclideanIsManifold I (M := M)
  intro p
  let e := euclideanChart I p
  have hp : p ∈ e.source := euclideanChart_mem_source I p
    BoundarylessManifold.isInteriorPoint
  have hforward := (euclideanChart_smooth I p).contMDiffAt (e.open_source.mem_nhds hp)
  have hinverse : ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) ∞ e.symm (e p) :=
    (contMDiffOn_chart_symm (I := 𝓘(𝕜,E)) (x := p)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hp))
  exact (hinverse.comp p hforward).congr_of_eventuallyEq
    (Filter.eventually_of_mem (e.open_source.mem_nhds hp) fun q hq => (e.left_inv hq).symm)

def euclideanModelDiffeomorph :
    letI := euclideanChartedSpace I (M := M)
    M ≃ₘ^∞⟮𝓘(𝕜,E),I⟯ M := by
  letI := euclideanChartedSpace I (M := M)
  exact { Equiv.refl M with
    contMDiff_toFun := euclideanIdentity_smooth I
    contMDiff_invFun := originalIdentity_smooth I }

theorem euclideanModelDiffeomorph_value (p : M) :
    letI := euclideanChartedSpace I (M := M)
    euclideanModelDiffeomorph I p = p := rfl

end BoundarylessCharts

def interiorOpen : TopologicalSpace.Opens M :=
  ⟨I.interior M,I.isOpen_interior (n := ∞) (by simp)⟩

theorem interior_boundaryless : BoundarylessManifold I (interiorOpen I (M := M)) where
  isInteriorPoint' p := I.isInteriorPoint_iff_isInteriorPoint_val.mpr p.property

def interiorEuclideanChartedSpace : ChartedSpace E (interiorOpen I (M := M)) := by
  letI := interior_boundaryless I (M := M)
  exact euclideanChartedSpace I

theorem interiorEuclideanIsManifold :
    letI := interiorEuclideanChartedSpace I (M := M)
    IsManifold 𝓘(𝕜,E) ∞ (interiorOpen I (M := M)) := by
  letI := interior_boundaryless I (M := M)
  exact euclideanIsManifold I

#print axioms euclideanIsManifold
#print axioms euclideanModelDiffeomorph
#print axioms interiorEuclideanIsManifold

end KnotHolonomy.ContractRevision20261109.SourceInteriorEuclideanCharts
