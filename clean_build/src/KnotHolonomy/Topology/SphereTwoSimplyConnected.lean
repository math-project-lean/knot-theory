import KnotHolonomy.Unknotting.SphereChart
import KnotHolonomy.Topology.BasedVanKampen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

/-! The actual unit two-sphere is simply connected, using its two stereographic
patches and the already proved based van Kampen universal property. -/

noncomputable section
open Set Function Topology
open scoped Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Topology.SphereTwoSimplyConnected

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := KnotHolonomy.Unknotting.SphereChart.E3
abbrev UnitS2 := Metric.sphere (0 : E3) 1

local instance : Fact (Module.finrank ℝ E3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

def northPoint : UnitS2 := ⟨EuclideanSpace.single 0 1, by simp⟩
def southPoint : UnitS2 := -northPoint
def equatorBasePoint : UnitS2 := ⟨EuclideanSpace.single 1 1, by simp⟩
def northPatch : Set UnitS2 := {northPoint}ᶜ
def southPatch : Set UnitS2 := {southPoint}ᶜ

theorem north_ne_south : northPoint ≠ southPoint := by
  intro h
  have := congrArg (fun x : UnitS2 => x.1 0) h
  norm_num [northPoint, southPoint, PiLp.single_apply] at this

theorem equator_mem_intersection : equatorBasePoint ∈ northPatch ∩ southPatch := by
  constructor <;> intro h
  · have := congrArg (fun x : UnitS2 => x.1 0) (Set.mem_singleton_iff.mp h)
    norm_num [equatorBasePoint, northPoint, PiLp.single_apply] at this
  · have := congrArg (fun x : UnitS2 => x.1 0) (Set.mem_singleton_iff.mp h)
    norm_num [equatorBasePoint, northPoint, southPoint, PiLp.single_apply] at this

/-- Each actual stereographic patch is homeomorphic to the entire E2 plane. -/
def stereographicPatchHomeomorph (p : UnitS2) : ({p}ᶜ : Set UnitS2) ≃ₜ E2 :=
  (Homeomorph.setCongr (stereographic'_source p).symm).trans
    ((stereographic' 2 p).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target p)).trans (Homeomorph.Set.univ E2)))

@[simp] theorem stereographicPatchHomeomorph_apply (p : UnitS2) (x : ({p}ᶜ : Set UnitS2)) :
    stereographicPatchHomeomorph p x = stereographic' 2 p x.1 := rfl

theorem stereographic_south_eq_zero : stereographic' 2 northPoint southPoint = 0 := by
  simp [stereographic', southPoint]

theorem south_mem_north_source : southPoint ∈ (stereographic' 2 northPoint).source := by
  simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using north_ne_south.symm

theorem intersection_image :
    (stereographic' 2 northPoint) '' (northPatch ∩ southPatch) = ({0}ᶜ : Set E2) := by
  let e := stereographic' 2 northPoint
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩ hzero
    have hzero' : e x = e southPoint := by
      simpa only [e, mem_singleton_iff, stereographic_south_eq_zero] using hzero
    have hxsource : x ∈ e.source := by simpa [e, northPatch] using hx.1
    have hxs : x = southPoint := e.injOn hxsource south_mem_north_source hzero'
    exact hx.2 (by simp [hxs])
  · intro hy
    have hytarget : y ∈ e.target := by simp [e]
    refine ⟨e.symm y, ?_, e.right_inv hytarget⟩
    constructor
    · simpa [e, northPatch] using e.map_target hytarget
    · intro hs
      have hs' : e.symm y = southPoint := Set.mem_singleton_iff.mp hs
      have : y = 0 := by
        rw [← e.right_inv hytarget, hs']
        exact stereographic_south_eq_zero
      exact hy (by simp [this])

/-- The actual overlap is the punctured stereographic plane. -/
def stereographicOverlapHomeomorph : (northPatch ∩ southPatch : Set UnitS2) ≃ₜ
    ({0}ᶜ : Set E2) :=
  (stereographic' 2 northPoint).homeomorphOfImageSubsetSource
    (by intro x hx; simpa [northPatch] using hx.1) intersection_image

theorem northPatch_contractible : ContractibleSpace northPatch :=
  (stereographicPatchHomeomorph northPoint).contractibleSpace

theorem southPatch_contractible : ContractibleSpace southPatch :=
  (stereographicPatchHomeomorph southPoint).contractibleSpace

theorem overlap_pathConnected : PathConnectedSpace (northPatch ∩ southPatch : Set UnitS2) := by
  have hrank : 1 < Module.rank ℝ E2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let : PathConnectedSpace ({0}ᶜ : Set E2) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_compl_singleton_of_one_lt_rank hrank (0 : E2))
  exact stereographicOverlapHomeomorph.symm.pathConnectedSpace

theorem unitS2_pathConnected : PathConnectedSpace UnitS2 := by
  have hrank : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hrank (0 : E3) (r := 1) (by norm_num))

theorem northPatch_union_southPatch : northPatch ∪ southPatch = Set.univ := by
  ext x
  simp only [northPatch, southPatch, mem_union, mem_compl_iff, mem_singleton_iff, mem_univ,
    iff_true]
  by_cases hx : x = northPoint
  · exact Or.inr (fun hs => north_ne_south (hx.symm.trans hs))
  · exact Or.inl hx

/-- At the explicit equator point the actual fundamental group is trivial. -/
theorem unitS2_pi1_subsingleton : Subsingleton (FundamentalGroup UnitS2 equatorBasePoint) := by
  let := northPatch_contractible
  let := southPatch_contractible
  let := overlap_pathConnected
  let pN : northPatch := ⟨equatorBasePoint, equator_mem_intersection.1⟩
  let pS : southPatch := ⟨equatorBasePoint, equator_mem_intersection.2⟩
  let G := FundamentalGroup UnitS2 equatorBasePoint
  let fN : FundamentalGroup northPatch pN →* G := 1
  let fS : FundamentalGroup southPatch pS →* G := 1
  obtain ⟨h, _, hu⟩ := BasedVanKampen.basedOpenCoverUniversal northPatch southPatch
    equatorBasePoint equator_mem_intersection
    (isClosed_singleton.isOpen_compl) (isClosed_singleton.isOpen_compl)
    northPatch_union_southPatch G fN fS (by ext; rfl)
  have hi : MonoidHom.id G = h := hu _ (by
    constructor <;> ext a <;>
      have ha : a = 1 := Subsingleton.elim _ _ <;>
      simp only [ha, map_one])
  have hz : (1 : G →* G) = h := hu _ (by constructor <;> ext <;> rfl)
  have hid : MonoidHom.id G = 1 := hi.trans hz.symm
  refine ⟨fun a b => ?_⟩
  have ha : a = 1 := by
    change a = (1 : G)
    exact DFunLike.congr_fun hid a
  have hb : b = 1 := by
    change b = (1 : G)
    exact DFunLike.congr_fun hid b
  exact ha.trans hb.symm

/-- Simply connectedness follows from the proved equator group, actual sphere
path connectedness, and the native based-point transport equivalence. -/
theorem unitS2_simplyConnected : SimplyConnectedSpace UnitS2 := by
  let := unitS2_pathConnected
  let := unitS2_pi1_subsingleton
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x γ => ?_⟩
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected equatorBasePoint x
  have he : (⟦γ⟧ : FundamentalGroup UnitS2 x) = ⟦Path.refl x⟧ :=
    e.symm.injective (Subsingleton.elim _ _)
  exact Quotient.eq.mp he

end KnotHolonomy.Topology.SphereTwoSimplyConnected


