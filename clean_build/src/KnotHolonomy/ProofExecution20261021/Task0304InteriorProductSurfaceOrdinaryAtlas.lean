import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
open Set Filter Function _root_.Topology Manifold IsManifold
open scoped _root_.Topology Manifold ContDiff

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304InteriorProductSurfaceOrdinaryAtlas

noncomputable def nativeProductToPlane :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 1)).symm

private abbrev NativeE :=
  EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
private abbrev NativeH :=
  ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)
private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev NativeI : ModelWithCorners ℝ NativeE NativeH :=
  (𝓡 1).prod (𝓡∂ 1)

section Construction
variable {M : Type u} [TopologicalSpace M] [ChartedSpace NativeH M]
  [IsManifold NativeI ∞ M]

private theorem extended_target_open
    (hInterior : ∀ x : M, NativeI.IsInteriorPoint x) (x : M) :
    IsOpen (extChartAt NativeI x).target := by
  let q : PartialEquiv M NativeE := extChartAt NativeI x
  change IsOpen q.target
  apply subset_interior_iff_isOpen.mp
  intro z hz
  have hy : q.symm z ∈ (chartAt NativeH x).source := by
    simpa only [q, extChartAt_source] using q.map_target hz
  have hz' : q (q.symm z) ∈ interior q.target :=
    (NativeI.isInteriorPoint_iff_of_mem_atlas
      (n := ∞) (by simp) (chart_mem_atlas NativeH x) hy).1
        (hInterior (q.symm z))
  simpa only [q.right_inv hz] using hz'

private def extended_open_chart
    (hInterior : ∀ x : M, NativeI.IsInteriorPoint x) (x : M) :
    OpenPartialHomeomorph M NativeE where
  toPartialEquiv := extChartAt NativeI x
  open_source := isOpen_extChartAt_source (I := NativeI) x
  open_target := extended_target_open hInterior x
  continuousOn_toFun := continuousOn_extChartAt (I := NativeI) x
  continuousOn_invFun := continuousOn_extChartAt_symm (I := NativeI) x

private def plane_chart
    (hInterior : ∀ x : M, NativeI.IsInteriorPoint x) (x : M) :
    OpenPartialHomeomorph M Plane :=
  (extended_open_chart hInterior x).transHomeomorph nativeProductToPlane.toHomeomorph

@[instance_reducible]
private def plane_charts
    (hInterior : ∀ x : M, NativeI.IsInteriorPoint x) :
    ChartedSpace Plane M where
  atlas := Set.range (plane_chart hInterior)
  chartAt := plane_chart hInterior
  mem_chart_source x := mem_extChartAt_source (I := NativeI) x
  chart_mem_atlas x := ⟨x, rfl⟩

private def native_domain (x y : M) : Set NativeE :=
  (extChartAt NativeI x).target ∩
    (extChartAt NativeI x).symm ⁻¹' (extChartAt NativeI y).source

private theorem native_transition_smooth (x y : M) :
    ContDiffOn ℝ ∞
      (extChartAt NativeI y ∘ (extChartAt NativeI x).symm)
      (native_domain x y) := by
  exact contDiffOn_ext_coord_change (I := NativeI) y x

private theorem plane_transition_domain
    (hInterior : ∀ x : M, NativeI.IsInteriorPoint x) (x y : M) :
    ((plane_chart hInterior x).symm ≫ₕ plane_chart hInterior y).source =
      nativeProductToPlane.symm ⁻¹' native_domain x y := by
  rfl

private theorem native_identity_domain
    (hInterior : ∀ x : M, NativeI.IsInteriorPoint x) (x y : M) :
    (extChartAt NativeI x).target ∩
      (extChartAt NativeI x).symm ⁻¹' id ⁻¹' (plane_chart hInterior y).source =
        native_domain x y := by
  rfl

private theorem plane_identity_domain
    (hInterior : ∀ x : M, NativeI.IsInteriorPoint x) (x y : M) :
    (plane_chart hInterior x).target ∩
      (plane_chart hInterior x).symm ⁻¹' id ⁻¹' (extChartAt NativeI y).source =
        nativeProductToPlane.symm ⁻¹' native_domain x y := by
  rfl

private theorem plane_transition_smooth
    (hInterior : ∀ x : M, NativeI.IsInteriorPoint x) (x y : M) :
    ContDiffOn ℝ ∞
      ((plane_chart hInterior x).symm ≫ₕ plane_chart hInterior y)
      ((plane_chart hInterior x).symm ≫ₕ plane_chart hInterior y).source := by
  rw [plane_transition_domain]
  change ContDiffOn ℝ ∞
    (nativeProductToPlane ∘
      (extChartAt NativeI y ∘ (extChartAt NativeI x).symm) ∘
        nativeProductToPlane.symm)
    (nativeProductToPlane.symm ⁻¹' native_domain x y)
  exact (nativeProductToPlane.symm.contDiffOn_comp_iff).2
    ((nativeProductToPlane.comp_contDiffOn_iff).2 (native_transition_smooth x y))

private theorem self_plane_domain (s : Set Plane) :
    (𝓡 2).symm ⁻¹' s ∩ Set.range (𝓡 2) = s := by
  ext z
  change ((z ∈ s) ∧ ∃ w : Plane, w = z) ↔ z ∈ s
  exact ⟨And.left, fun hz => ⟨hz, ⟨z, rfl⟩⟩⟩

private theorem self_plane_wrap (g : Plane → Plane) :
    (𝓡 2) ∘ g ∘ (𝓡 2).symm = g := by
  funext z
  rfl

private theorem plane_isManifold
    (hInterior : ∀ x : M, NativeI.IsInteriorPoint x) :
    letI : ChartedSpace Plane M := plane_charts hInterior
    IsManifold (𝓡 2) ∞ M := by
  let : ChartedSpace Plane M := plane_charts hInterior
  apply isManifold_of_contDiffOn (𝓡 2) ∞ M
  intro e e' he he'
  change e ∈ Set.range (plane_chart hInterior) at he
  change e' ∈ Set.range (plane_chart hInterior) at he'
  rcases he with ⟨x, rfl⟩
  rcases he' with ⟨y, rfl⟩
  rw [self_plane_domain, self_plane_wrap]
  exact plane_transition_smooth hInterior x y

private theorem ordinary_extChartAt
    (hInterior : ∀ x : M, NativeI.IsInteriorPoint x) (x : M) :
    letI : ChartedSpace Plane M := plane_charts hInterior
    extChartAt (𝓡 2) x = (plane_chart hInterior x).toPartialEquiv := by
  let : ChartedSpace Plane M := plane_charts hInterior
  change (plane_chart hInterior x).toPartialEquiv.trans (𝓡 2).toPartialEquiv = _
  simp only [modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]

private theorem identity_bridges
    (hInterior : ∀ x : M, NativeI.IsInteriorPoint x) :
    letI : ChartedSpace Plane M := plane_charts hInterior
    ContMDiff NativeI (𝓡 2) ∞ (id : M → M) ∧
      ContMDiff (𝓡 2) NativeI ∞ (id : M → M) := by
  let : ChartedSpace Plane M := plane_charts hInterior
  let : IsManifold (𝓡 2) ∞ M := plane_isManifold hInterior
  constructor
  · rw [contMDiff_iff]
    refine ⟨continuous_id, ?_⟩
    intro x y
    rw [ordinary_extChartAt hInterior y]
    rw [native_identity_domain]
    change ContDiffOn ℝ ∞
      (nativeProductToPlane ∘
        (extChartAt NativeI y ∘ (extChartAt NativeI x).symm))
      (native_domain x y)
    exact (nativeProductToPlane.comp_contDiffOn_iff).2 (native_transition_smooth x y)
  · rw [contMDiff_iff]
    refine ⟨continuous_id, ?_⟩
    intro x y
    rw [ordinary_extChartAt hInterior x]
    change ContDiffOn ℝ ∞
      ((extChartAt NativeI y ∘ (extChartAt NativeI x).symm) ∘
        nativeProductToPlane.symm)
      (nativeProductToPlane.symm ⁻¹' native_domain x y)
    exact (nativeProductToPlane.symm.contDiffOn_comp_iff).2
      (native_transition_smooth x y)

end Construction

theorem interior_product_ordinary_atlas
    (M : Type u) [TopologicalSpace M]
    [ChartedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ M]
    (hInterior : ∀ x : M, ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint x) :
    ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M,
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M := c
      IsManifold (𝓡 2) ∞ M ∧
        ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ (id : M → M) ∧
        ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡∂ 1)) ∞ (id : M → M) ∧
        (∀ x : M, (chartAt (EuclideanSpace ℝ (Fin 2)) x).toPartialEquiv =
          (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).transEquiv
            nativeProductToPlane.toHomeomorph.toEquiv) := by
  refine ⟨plane_charts hInterior, ?_⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M := plane_charts hInterior
  exact ⟨plane_isManifold hInterior,
    (identity_bridges hInterior).1, (identity_bridges hInterior).2, fun _ => rfl⟩

end KnotHolonomy.ProofExecution20261021.Task0304InteriorProductSurfaceOrdinaryAtlas
