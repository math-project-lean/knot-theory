import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Instances.Sphere
import KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate
import KnotHolonomy.Topology.BasedVanKampen
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
open Set
open scoped _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveAnnuliAreActuallySimplyConnected

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)

def positiveAnnulus (a b : ℝ) : Set E4 :=
  {x : E4 | a < ‖x‖ ∧ ‖x‖ < b}

def positiveRay (u : E4) : Set E4 :=
  Set.range fun t : Set.Ioi (0 : ℝ) => (t : ℝ) • u

def ExpectedActualPositiveAnnuliAreSimplyConnected : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    (∀ u : E4, ‖u‖ = 1 →
      IsOpen (positiveAnnulus a b \ positiveRay u) ∧
      ContractibleSpace ↥(positiveAnnulus a b \ positiveRay u)) ∧
    IsSimplyConnected (positiveAnnulus a b)


open Function _root_.Topology
open scoped Manifold ContinuousMap

private abbrev UnitSphere := Metric.sphere (0 : E4) 1

private theorem annular_norm_pos {a b : ℝ} (ha : 0 < a) (x : positiveAnnulus a b) :
    0 < ‖(x : E4)‖ :=
  ha.trans x.property.1

private noncomputable def annularRadialHomeomorph {a b : ℝ} (ha : 0 < a) :
    (positiveAnnulus a b) ≃ₜ (UnitSphere × Set.Ioo a b) where
  toFun x :=
    (⟨‖(x : E4)‖⁻¹ • (x : E4), by
      rw [mem_sphere_zero_iff_norm]
      simp [norm_smul, (annular_norm_pos ha x).ne']⟩,
      ⟨‖(x : E4)‖, x.property⟩)
  invFun y :=
    ⟨(y.2 : ℝ) • (y.1 : E4), by
      have hu : ‖(y.1 : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp y.1.property
      have hr : 0 < (y.2 : ℝ) := ha.trans y.2.property.1
      change a < ‖(y.2 : ℝ) • (y.1 : E4)‖ ∧ ‖(y.2 : ℝ) • (y.1 : E4)‖ < b
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
      exact y.2.property⟩
  left_inv x := by
    apply Subtype.ext
    exact smul_inv_smul₀ (annular_norm_pos ha x).ne' (x : E4)
  right_inv y := by
    rcases y with ⟨⟨u, hu⟩, ⟨r, hr⟩⟩
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hr0 : 0 < r := ha.trans hr.1
    apply Prod.ext
    · apply Subtype.ext
      change ‖r • u‖⁻¹ • (r • u) = u
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hu1, mul_one]
      exact inv_smul_smul₀ hr0.ne' u
    · apply Subtype.ext
      change ‖r • u‖ = r
      simp [norm_smul, abs_of_pos hr0, hu1]
  continuous_toFun := by
    have hn : Continuous (fun x : positiveAnnulus a b => ‖(x : E4)‖) := continuous_subtype_val.norm
    have h0 : ∀ x : positiveAnnulus a b, ‖(x : E4)‖ ≠ 0 :=
      fun x => (annular_norm_pos ha x).ne'
    exact (((hn.inv₀ h0).smul continuous_subtype_val).subtype_mk _).prodMk
      (hn.subtype_mk _)
  continuous_invFun := by
    have hr : Continuous (fun y : UnitSphere × Set.Ioo a b => (y.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hu : Continuous (fun y : UnitSphere × Set.Ioo a b => (y.1 : E4)) :=
      continuous_subtype_val.comp continuous_fst
    exact (hr.smul hu).subtype_mk _

private theorem annular_mem_ray_iff_direction {a b : ℝ} (ha : 0 < a)
    (u : UnitSphere) (x : positiveAnnulus a b) :
    (x : E4) ∈ positiveRay (u : E4) ↔ (annularRadialHomeomorph ha x).1 = u := by
  have hu : ‖(u : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  constructor
  · rintro ⟨t, ht⟩
    have ht0 : 0 < (t : ℝ) := t.property
    apply Subtype.ext
    change ‖(x : E4)‖⁻¹ • (x : E4) = (u : E4)
    rw [← ht, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hu, mul_one]
    exact inv_smul_smul₀ ht0.ne' (u : E4)
  · intro h
    have he : ‖(x : E4)‖⁻¹ • (x : E4) = (u : E4) := congrArg Subtype.val h
    refine ⟨⟨‖(x : E4)‖, annular_norm_pos ha x⟩, ?_⟩
    change ‖(x : E4)‖ • (u : E4) = (x : E4)
    rw [← he]
    exact smul_inv_smul₀ (annular_norm_pos ha x).ne' (x : E4)

private theorem slit_open {a b : ℝ} (ha : 0 < a) (u : UnitSphere) :
    IsOpen (positiveAnnulus a b \ positiveRay (u : E4)) := by
  let f := fun x : E4 => ‖x‖⁻¹ • x
  have hA : IsOpen (positiveAnnulus a b) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hf : ContinuousOn f (positiveAnnulus a b) :=
    (continuous_norm.continuousOn.inv₀ (fun x hx => (ha.trans hx.1).ne')).smul continuousOn_id
  have he : positiveAnnulus a b \ positiveRay (u : E4) =
      (positiveAnnulus a b) ∩ f ⁻¹' ({(u : E4)}ᶜ) := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      intro he
      exact h ((annular_mem_ray_iff_direction ha u ⟨x, hx⟩).mpr
        (Subtype.ext (Set.mem_singleton_iff.mp he)))
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      intro he
      exact h (Set.mem_singleton_iff.mpr
        (congrArg Subtype.val ((annular_mem_ray_iff_direction ha u ⟨x, hx⟩).mp he)))
  rw [he]
  exact hf.isOpen_inter_preimage hA isOpen_compl_singleton

private noncomputable def slitRadialHomeomorph {a b : ℝ} (ha : 0 < a) (u : UnitSphere) :
    ↥(positiveAnnulus a b \ positiveRay (u : E4)) ≃ₜ (({u}ᶜ : Set UnitSphere) × Set.Ioo a b) := by
  let e := annularRadialHomeomorph (b := b) ha
  let A := positiveAnnulus a b
  let S := positiveAnnulus a b \ positiveRay (u : E4)
  let P : Set UnitSphere := {u}ᶜ
  let forget : S → A := fun x => ⟨x.val, x.property.1⟩
  let extend : P × Set.Ioo a b → UnitSphere × Set.Ioo a b := fun y => (y.1.val, y.2)
  have hForward (x : S) : (e (forget x)).1 ∈ P := by
    intro h
    exact x.property.2 ((annular_mem_ray_iff_direction ha u (forget x)).mpr
      (Set.mem_singleton_iff.mp h))
  have hBackward (y : P × Set.Ioo a b) : (e.symm (extend y) : E4) ∉ positiveRay (u : E4) := by
    intro h
    have hr := (annular_mem_ray_iff_direction ha u (e.symm (extend y))).mp h
    exact y.1.property (Set.mem_singleton_iff.mpr
      ((congrArg Prod.fst (e.apply_symm_apply (extend y))).symm.trans hr))
  have hForget : Continuous forget := continuous_subtype_val.subtype_mk _
  have hExtend : Continuous extend :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine
    { toFun := fun x => (⟨(e (forget x)).1, hForward x⟩, (e (forget x)).2)
      invFun := fun y => ⟨(e.symm (extend y) : E4), (e.symm (extend y)).property, hBackward y⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro x
    apply Subtype.ext
    change (e.symm (e (forget x)) : E4) = (forget x : E4)
    exact congrArg (fun z : A => (z : E4)) (e.symm_apply_apply (forget x))
  · intro y
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (e.apply_symm_apply (extend y))
    · change (e (e.symm (extend y))).2 = (extend y).2
      exact congrArg Prod.snd (e.apply_symm_apply (extend y))
  · have he := e.continuous.comp hForget
    exact ((continuous_fst.comp he).subtype_mk _).prodMk (continuous_snd.comp he)
  · exact (continuous_subtype_val.comp (e.symm.continuous.comp hExtend)).subtype_mk _

private noncomputable def slitSphereHomeomorph (u : UnitSphere) :
    ({u}ᶜ : Set UnitSphere) ≃ₜ (ℝ ∙ (u : E4))ᗮ := by
  let hNorm := mem_sphere_zero_iff_norm.mp u.property
  let e := stereographic hNorm
  have hs : e.source = {u}ᶜ := stereographic_source hNorm
  have ht : e.target = univ := stereographic_target hNorm
  exact (Homeomorph.setCongr hs.symm).trans
    (e.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr ht).trans (Homeomorph.Set.univ _)))

private theorem radius_contractible {a b : ℝ} (hab : a < b) :
    ContractibleSpace (Set.Ioo a b) :=
  (convex_Ioo (𝕜 := ℝ) a b).contractibleSpace ⟨(a + b) / 2, by constructor <;> linarith⟩

private theorem slit_contractible {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (u : UnitSphere) : ContractibleSpace ↥(positiveAnnulus a b \ positiveRay (u : E4)) := by
  let : ContractibleSpace (Set.Ioo a b) := radius_contractible hab
  exact ((slitRadialHomeomorph ha u).trans
    ((slitSphereHomeomorph u).prodCongr (Homeomorph.refl _))).contractibleSpace

private abbrev ChartE3 := EuclideanSpace ℝ (Fin 3)
private abbrev AmbientE4 := E4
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
  let : PathConnectedSpace ({0}ᶜ : Set ChartE3) :=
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
  let : ContractibleSpace northPatchS3 := northPatchS3_contractible
  let : ContractibleSpace southPatchS3 := southPatchS3_contractible
  let : PathConnectedSpace (northPatchS3 ∩ southPatchS3 : Set UnitS3) := overlap_pathConnected_S3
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
private theorem unit_sphere_simplyConnected :
    SimplyConnectedSpace (Metric.sphere (0 : E4) 1) := by
  let : PathConnectedSpace UnitS3 := unitS3_pathConnected
  let : Subsingleton (FundamentalGroup UnitS3 equatorBasePointS3) := unitS3_pi1_subsingleton
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x γ => ?_⟩
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected equatorBasePointS3 x
  have he : (⟦γ⟧ : FundamentalGroup UnitS3 x) = ⟦Path.refl x⟧ :=
    e.symm.injective (Subsingleton.elim _ _)
  exact Quotient.eq.mp he



private theorem full_annulus_simplyConnected {a b : ℝ}
    (ha : 0 < a) (hab : a < b) : IsSimplyConnected (positiveAnnulus a b) := by
  let : SimplyConnectedSpace UnitSphere := unit_sphere_simplyConnected
  let : ContractibleSpace (Set.Ioo a b) := radius_contractible hab
  let e : Set.Ioo a b ≃ₕ Unit := (ContractibleSpace.hequiv_unit (Set.Ioo a b)).some
  exact (((annularRadialHomeomorph ha).toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.refl UnitSphere).prodCongr e)).trans
    (Homeomorph.prodUnique UnitSphere Unit).toHomotopyEquiv).simplyConnectedSpace

theorem the_actual_positive_annuli_are_simply_connected :
    ExpectedActualPositiveAnnuliAreSimplyConnected := by
  intro a b ha hab
  refine ⟨?_, full_annulus_simplyConnected ha hab⟩
  intro u hu
  let v : UnitSphere := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  exact ⟨slit_open ha v, slit_contractible ha hab v⟩

end KnotHolonomy.ProofExecution20261113.OriginalPositiveAnnuliAreActuallySimplyConnected
