import KnotHolonomy.Dots.Development.ImmersedCobordism.DisjointDoublePointSites
import Mathlib.Data.Set.Card.Arithmetic

/-! # Unchanged actual image counts as sums over the constructed disjoint sites -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal BigOperators
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The actual disjoint open sites cover every actual double image. -/
theorem double_images_subset_site_union (d : ImmersedDisk K) :
    doubleImages d.map ⊆ ⋃ y : ActualDoublePoint d, (disjointDoublePointSites d y).ambientOpen := by
  intro x hx
  exact mem_iUnion.mpr ⟨⟨x, hx⟩, (disjointDoublePointSites d ⟨x, hx⟩).center_mem_ambientOpen⟩

theorem doublePointSites_open_pairwise (d : ImmersedDisk K) :
    Pairwise (fun x y => Disjoint (disjointDoublePointSites d x).ambientOpen
      (disjointDoublePointSites d y).ambientOpen) := by
  intro x y hxy
  exact (disjointDoublePointSites_pairwise d hxy).mono
    (disjointDoublePointSites d x).ambientOpen_subset_closed
    (disjointDoublePointSites d y).ambientOpen_subset_closed

/-- A genuine finite disjoint cover yields a sum of literal intersection ncards. -/
theorem ncard_eq_sum_inter_of_disjoint_cover {X ι : Type*} [Fintype ι]
    (S : Set X) (hS : S.Finite) (U : ι → Set X)
    (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hc : S ⊆ ⋃ i, U i) : S.ncard = ∑ i, (S ∩ U i).ncard := by
  have heq : S = ⋃ i, S ∩ U i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
      exact mem_iUnion.mpr ⟨i, hx, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hi.1
  calc
    S.ncard = (⋃ i, S ∩ U i).ncard := congrArg Set.ncard heq
    _ = ∑ᶠ i, (S ∩ U i).ncard := Set.ncard_iUnion_of_finite
      (fun _ => hS.subset inter_subset_left)
      (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right)
    _ = ∑ i, (S ∩ U i).ncard := finsum_eq_sum_of_fintype _

/-- The frozen total count is a sum of actual image intersections, one index per image. -/
theorem totalDoublePointCount_eq_sum_sites (d : ImmersedDisk K) :
    totalDoublePointCount d = ∑ y : ActualDoublePoint d,
      (doubleImages d.map ∩ (disjointDoublePointSites d y).ambientOpen).ncard :=
  ncard_eq_sum_inter_of_disjoint_cover _ d.finiteDoubleImages _
    (doublePointSites_open_pairwise d) (double_images_subset_site_union d)

/-- The frozen positive count is unchanged; the sites do not redefine it. -/
theorem positiveDoublePointCount_eq_sum_sites (d : ImmersedDisk K) :
    positiveDoublePointCount d = ∑ y : ActualDoublePoint d,
      (positiveDoubleImages d.map ∩ (disjointDoublePointSites d y).ambientOpen).ncard :=
  ncard_eq_sum_inter_of_disjoint_cover _ d.positiveDoubleImages_finite _
    (doublePointSites_open_pairwise d)
    ((positiveDoubleImages_subset d.map).trans (double_images_subset_site_union d))

theorem negativeDoublePointCount_eq_sum_sites (d : ImmersedDisk K) :
    negativeDoublePointCount d = ∑ y : ActualDoublePoint d,
      (negativeDoubleImages d.map ∩ (disjointDoublePointSites d y).ambientOpen).ncard :=
  ncard_eq_sum_inter_of_disjoint_cover _ (negativeDoubleImages_finite d) _
    (doublePointSites_open_pairwise d)
    ((negativeDoubleImages_subset d.map).trans (double_images_subset_site_union d))

namespace DoublePointSite
variable {d : ImmersedDisk K} {y : ActualDoublePoint d}

theorem local_total_ncard (s : DoublePointSite d y) :
    (doubleImages d.map ∩ s.ambientOpen).ncard = 1 := by
  rw [s.double_images_inter_ambientOpen]
  simp

theorem local_positive_ncard (s : DoublePointSite d y) :
    (positiveDoubleImages d.map ∩ s.ambientOpen).ncard =
      if 0 < LinearMap.det (fderiv ℝ s.chart 0).toLinearMap then 1 else 0 := by
  rw [s.jacobian_center]
  apply isolated_positive_image_ncard d s.first_mem s.second_mem s.distinct
    (s.first_image.trans s.second_image.symm)
  simpa only [s.first_image] using s.double_images_inter_ambientOpen

theorem local_negative_ncard (s : DoublePointSite d y) :
    (negativeDoubleImages d.map ∩ s.ambientOpen).ncard =
      if LinearMap.det (fderiv ℝ s.chart 0).toLinearMap < 0 then 1 else 0 := by
  rw [s.jacobian_center]
  apply isolated_negative_image_ncard d s.first_mem s.second_mem s.distinct
    (s.first_image.trans s.second_image.symm)
  simpa only [s.first_image] using s.double_images_inter_ambientOpen

end DoublePointSite

/-- The actual positive count equals the number of these actual coordinate charts
with positive Jacobian. No mirror invariance or forced chart orientation is used. -/
theorem positiveDoublePointCount_eq_sum_chart_signs (d : ImmersedDisk K) :
    positiveDoublePointCount d = ∑ y : ActualDoublePoint d,
      if 0 < LinearMap.det (fderiv ℝ (disjointDoublePointSites d y).chart 0).toLinearMap then 1 else 0 := by
  rw [positiveDoublePointCount_eq_sum_sites]
  exact Finset.sum_congr rfl (fun y _ => (disjointDoublePointSites d y).local_positive_ncard)

theorem negativeDoublePointCount_eq_sum_chart_signs (d : ImmersedDisk K) :
    negativeDoublePointCount d = ∑ y : ActualDoublePoint d,
      if LinearMap.det (fderiv ℝ (disjointDoublePointSites d y).chart 0).toLinearMap < 0 then 1 else 0 := by
  rw [negativeDoublePointCount_eq_sum_sites]
  exact Finset.sum_congr rfl (fun y _ => (disjointDoublePointSites d y).local_negative_ncard)

end KnotHolonomy.Dots.Development.ImmersedCobordism
