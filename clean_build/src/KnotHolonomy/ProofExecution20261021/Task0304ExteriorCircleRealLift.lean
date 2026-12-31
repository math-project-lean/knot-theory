import KnotHolonomy.Unknotting.SphereChart
import KnotHolonomy.Topology.BasedVanKampen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Homeomorph.Lemmas

/-!
The actual Euclidean-four unit sphere is simply connected. The actual open
exterior is homeomorphic to its unit sphere times the radius interval (1,infinity),
hence homotopy equivalent to the sphere. The interval contraction uses an
interior radius such as2; the unit sphere itself is not a subset of the exterior.
The covering-map theorem then gives a continuous real lift of every actual
AddCircle1 map, including maps on an arbitrary-universe ULift of that exterior.
This is a source-only draft pending the Root gate and strict Lean execution.
-/

noncomputable section
open Set Function Topology
open KnotHolonomy.Unknotting
open scoped Manifold ContinuousMap
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ExteriorCircleRealLift

private abbrev ChartE3 := EuclideanSpace ℝ (Fin 3)
private abbrev AmbientE4 := SphereChart.E4
private abbrev UnitS3 := Metric.sphere (0 : AmbientE4) 1

local instance : Fact (Module.finrank ℝ AmbientE4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private def northPointS3 : UnitS3 := ⟨EuclideanSpace.single 0 1, by simp⟩
private def southPointS3 : UnitS3 := -northPointS3
private def equatorBasePointS3 : UnitS3 := ⟨EuclideanSpace.single 1 1, by simp⟩
private def northPatchS3 : Set UnitS3 := {northPointS3}ᶜ
private def southPatchS3 : Set UnitS3 := {southPointS3}ᶜ

private theorem north_ne_south_S3 : northPointS3 ≠ southPointS3 := by
  intro h
  have := congrArg (fun x : UnitS3 => x.1 0) h
  norm_num [northPointS3, southPointS3, PiLp.single_apply] at this

private theorem equator_mem_intersection_S3 : equatorBasePointS3 ∈ northPatchS3 ∩ southPatchS3 := by
  constructor <;> intro h
  · have := congrArg (fun x : UnitS3 => x.1 0) (Set.mem_singleton_iff.mp h)
    norm_num [equatorBasePointS3, northPointS3, PiLp.single_apply] at this
  · have := congrArg (fun x : UnitS3 => x.1 0) (Set.mem_singleton_iff.mp h)
    norm_num [equatorBasePointS3, northPointS3, southPointS3, PiLp.single_apply] at this

/-- Each actual stereographic patch is homeomorphic to the entire ChartE3 space. -/
private def stereographicPatchHomeomorphS3 (p : UnitS3) : ({p}ᶜ : Set UnitS3) ≃ₜ ChartE3 :=
  (Homeomorph.setCongr (stereographic'_source p).symm).trans
    ((stereographic' 3 p).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target p)).trans (Homeomorph.Set.univ ChartE3)))

@[simp] private theorem stereographicPatchHomeomorphS3_apply (p : UnitS3) (x : ({p}ᶜ : Set UnitS3)) :
    stereographicPatchHomeomorphS3 p x = stereographic' 3 p x.1 := rfl

private theorem stereographic_south_eq_zero_S3 : stereographic' 3 northPointS3 southPointS3 = 0 := by
  simp [stereographic', southPointS3]

private theorem south_mem_north_source_S3 : southPointS3 ∈ (stereographic' 3 northPointS3).source := by
  simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using north_ne_south_S3.symm

private theorem intersection_image_S3 :
    (stereographic' 3 northPointS3) '' (northPatchS3 ∩ southPatchS3) = ({0}ᶜ : Set ChartE3) := by
  let e := stereographic' 3 northPointS3
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩ hzero
    have hzero' : e x = e southPointS3 := by
      simpa only [e, mem_singleton_iff, stereographic_south_eq_zero_S3] using hzero
    have hxsource : x ∈ e.source := by simpa [e, northPatchS3] using hx.1
    have hxs : x = southPointS3 := e.injOn hxsource south_mem_north_source_S3 hzero'
    exact hx.2 (by simp [hxs])
  · intro hy
    have hytarget : y ∈ e.target := by simp [e]
    refine ⟨e.symm y, ?_, e.right_inv hytarget⟩
    constructor
    · simpa [e, northPatchS3] using e.map_target hytarget
    · intro hs
      have hs' : e.symm y = southPointS3 := Set.mem_singleton_iff.mp hs
      have : y = 0 := by
        rw [← e.right_inv hytarget, hs']
        exact stereographic_south_eq_zero_S3
      exact hy (by simp [this])

/-- The actual overlap is the punctured stereographic three-space. -/
private def stereographicOverlapHomeomorphS3 : (northPatchS3 ∩ southPatchS3 : Set UnitS3) ≃ₜ
    ({0}ᶜ : Set ChartE3) :=
  (stereographic' 3 northPointS3).homeomorphOfImageSubsetSource
    (by intro x hx; simpa [northPatchS3] using hx.1) intersection_image_S3

private theorem northPatchS3_contractible : ContractibleSpace northPatchS3 :=
  (stereographicPatchHomeomorphS3 northPointS3).contractibleSpace

private theorem southPatchS3_contractible : ContractibleSpace southPatchS3 :=
  (stereographicPatchHomeomorphS3 southPointS3).contractibleSpace

private theorem overlap_pathConnected_S3 : PathConnectedSpace (northPatchS3 ∩ southPatchS3 : Set UnitS3) := by
  have hrank : 1 < Module.rank ℝ ChartE3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  letI : PathConnectedSpace ({0}ᶜ : Set ChartE3) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_compl_singleton_of_one_lt_rank hrank (0 : ChartE3))
  exact stereographicOverlapHomeomorphS3.symm.pathConnectedSpace

private theorem unitS3_pathConnected : PathConnectedSpace UnitS3 := by
  have hrank : 1 < Module.rank ℝ AmbientE4 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hrank (0 : AmbientE4) (r := 1) (by norm_num))

private theorem northPatchS3_union_southPatchS3 : northPatchS3 ∪ southPatchS3 = Set.univ := by
  ext x
  simp only [northPatchS3, southPatchS3, mem_union, mem_compl_iff, mem_singleton_iff, mem_univ,
    iff_true]
  by_cases hx : x = northPointS3
  · exact Or.inr (fun hs => north_ne_south_S3 (hx.symm.trans hs))
  · exact Or.inl hx

/-- At the explicit equator point the actual fundamental group is trivial. -/
private theorem unitS3_pi1_subsingleton : Subsingleton (FundamentalGroup UnitS3 equatorBasePointS3) := by
  letI : ContractibleSpace northPatchS3 := northPatchS3_contractible
  letI : ContractibleSpace southPatchS3 := southPatchS3_contractible
  letI : PathConnectedSpace (northPatchS3 ∩ southPatchS3 : Set UnitS3) := overlap_pathConnected_S3
  let pN : northPatchS3 := ⟨equatorBasePointS3, equator_mem_intersection_S3.1⟩
  let pS : southPatchS3 := ⟨equatorBasePointS3, equator_mem_intersection_S3.2⟩
  let G := FundamentalGroup UnitS3 equatorBasePointS3
  let fN : FundamentalGroup northPatchS3 pN →* G := 1
  let fS : FundamentalGroup southPatchS3 pS →* G := 1
  obtain ⟨h, _, hu⟩ := KnotHolonomy.Topology.BasedVanKampen.basedOpenCoverUniversal northPatchS3 southPatchS3
    equatorBasePointS3 equator_mem_intersection_S3
    (isClosed_singleton.isOpen_compl) (isClosed_singleton.isOpen_compl)
    northPatchS3_union_southPatchS3 G fN fS (by ext; rfl)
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
path connectedness, and the actual based-point transport equivalence. -/
theorem unitS3_simplyConnected :
    SimplyConnectedSpace (Metric.sphere (0 : SphereChart.E4) 1) := by
  letI : PathConnectedSpace UnitS3 := unitS3_pathConnected
  letI : Subsingleton (FundamentalGroup UnitS3 equatorBasePointS3) := unitS3_pi1_subsingleton
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x γ => ?_⟩
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected equatorBasePointS3 x
  have he : (⟦γ⟧ : FundamentalGroup UnitS3 x) = ⟦Path.refl x⟧ :=
    e.symm.injective (Subsingleton.elim _ _)
  exact Quotient.eq.mp he

/- Actual open exterior geometry; the unit sphere is not included in this open set. -/
private abbrev Exterior := {x : SphereChart.E4 // 1 < ‖x‖}

private theorem exterior_norm_pos (x : Exterior) : 0 < ‖x.val‖ :=
  lt_trans zero_lt_one x.property

private noncomputable def exteriorSphereProd :
    Exterior ≃ₜ (UnitS3 × Set.Ioi (1 : ℝ)) where
  toFun x :=
    (⟨‖x.val‖⁻¹ • x.val, by
      rw [mem_sphere_zero_iff_norm]
      simp [norm_smul, abs_of_pos (exterior_norm_pos x),
        (exterior_norm_pos x).ne']⟩,
      ⟨‖x.val‖, x.property⟩)
  invFun y :=
    ⟨y.2.val • y.1.val, by
      have hu : ‖y.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.1.property
      have hr : 0 < y.2.val := lt_trans zero_lt_one y.2.property
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
      exact y.2.property⟩
  left_inv x := by
    apply Subtype.ext
    exact smul_inv_smul₀ (exterior_norm_pos x).ne' x.val
  right_inv y := by
    rcases y with ⟨⟨u, hu⟩, ⟨r, hr⟩⟩
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    apply Prod.ext
    · apply Subtype.ext
      change ‖r • u‖⁻¹ • (r • u) = u
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hu1, mul_one]
      exact inv_smul_smul₀ hr0.ne' u
    · apply Subtype.ext
      change ‖r • u‖ = r
      simp [norm_smul, abs_of_pos hr0, hu1]
  continuous_toFun := by
    have hn : Continuous (fun x : Exterior => ‖x.val‖) := continuous_subtype_val.norm
    have h0 : ∀ x : Exterior, ‖x.val‖ ≠ 0 := fun x => (exterior_norm_pos x).ne'
    exact (((hn.inv₀ h0).smul continuous_subtype_val).subtype_mk _).prodMk
      (hn.subtype_mk _)
  continuous_invFun := by
    have hr : Continuous (fun y : UnitS3 × Set.Ioi (1 : ℝ) => y.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hu : Continuous (fun y : UnitS3 × Set.Ioi (1 : ℝ) => y.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact (hr.smul hu).subtype_mk _

private theorem exteriorRadius_contractible :
    ContractibleSpace (Set.Ioi (1 : ℝ)) :=
  (convex_Ioi (𝕜 := ℝ) (1 : ℝ)).contractibleSpace ⟨2, by norm_num⟩

private noncomputable def exteriorSphereHomotopyEquiv : Exterior ≃ₕ UnitS3 := by
  letI : ContractibleSpace (Set.Ioi (1 : ℝ)) := exteriorRadius_contractible
  let e : Set.Ioi (1 : ℝ) ≃ₕ Unit :=
    (ContractibleSpace.hequiv_unit (Set.Ioi (1 : ℝ))).some
  exact exteriorSphereProd.toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl UnitS3).prodCongr e).trans
      (Homeomorph.prodUnique UnitS3 Unit).toHomotopyEquiv)

private theorem exterior_simplyConnected : SimplyConnectedSpace Exterior := by
  letI : SimplyConnectedSpace UnitS3 := unitS3_simplyConnected
  exact exteriorSphereHomotopyEquiv.simplyConnectedSpace

private theorem exterior_locallyPathConnected : LocallyPathConnectedSpace Exterior := by
  have hOpen : IsOpen {x : SphereChart.E4 | 1 < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  exact hOpen.locallyPathConnectedSpace

/-- Lift on the actual small exterior, using internally proved SC/LPC only. -/
private theorem exterior_real_continuous_lift
    (hSC : SimplyConnectedSpace Exterior)
    (hLPC : LocallyPathConnectedSpace Exterior)
    (f : C(Exterior, AddCircle (1 : ℝ))) :
    ∃ L : C(Exterior, ℝ), ∀ y : Exterior, (L y : AddCircle (1 : ℝ)) = f y := by
  classical
  letI : SimplyConnectedSpace Exterior := hSC
  letI : LocallyPathConnectedSpace Exterior := hLPC
  have hNonempty : Nonempty Exterior :=
    ((simply_connected_iff_unique_homotopic Exterior).mp hSC).1
  let y₀ : Exterior := Classical.choice hNonempty
  obtain ⟨r₀, hr₀⟩ :=
    (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap.surjective (f y₀)
  obtain ⟨L, hL, _hUnique⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts f y₀ r₀ hr₀
  exact ⟨L, fun y => congr_fun hL.2 y⟩

/-- Lower the SAME ULift map to the small exterior and precompose its lift with down. -/
private theorem exterior_ulift_real_continuous_lift
    (hSC : SimplyConnectedSpace Exterior)
    (hLPC : LocallyPathConnectedSpace Exterior)
    (f : C(ULift.{u} Exterior, AddCircle (1 : ℝ))) :
    ∃ L : C(ULift.{u} Exterior, ℝ),
      ∀ y : ULift.{u} Exterior, (L y : AddCircle (1 : ℝ)) = f y := by
  let downHomeomorph : ULift.{u} Exterior ≃ₜ Exterior := Homeomorph.ulift
  let f₀ : C(Exterior, AddCircle (1 : ℝ)) :=
    f.comp ⟨downHomeomorph.symm, downHomeomorph.symm.continuous⟩
  obtain ⟨L₀, hL₀⟩ := exterior_real_continuous_lift hSC hLPC f₀
  let L : C(ULift.{u} Exterior, ℝ) := L₀.comp ⟨downHomeomorph, downHomeomorph.continuous⟩
  refine ⟨L, ?_⟩
  intro y
  cases y with
  | up x =>
      change (L₀ x : AddCircle (1 : ℝ)) = f (ULift.up x)
      exact hL₀ x

/-- Every actual open-exterior circle map has a continuous real lift, also after
an arbitrary-universe ULift. All connectedness facts are proved internally. -/
theorem exterior_circle_real_lift :
    (∀ f : C({x : SphereChart.E4 // 1 < ‖x‖}, AddCircle (1 : ℝ)),
      ∃ b : C({x : SphereChart.E4 // 1 < ‖x‖}, ℝ),
        ∀ x, (b x : AddCircle (1 : ℝ)) = f x) ∧
    (∀ f : C(ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}, AddCircle (1 : ℝ)),
      ∃ b : C(ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}, ℝ),
        ∀ x, (b x : AddCircle (1 : ℝ)) = f x) := by
  constructor
  · intro f
    exact exterior_real_continuous_lift
      exterior_simplyConnected exterior_locallyPathConnected f
  · intro f
    exact exterior_ulift_real_continuous_lift
      exterior_simplyConnected exterior_locallyPathConnected f

end KnotHolonomy.ProofExecution20261021.Task0304ExteriorCircleRealLift
