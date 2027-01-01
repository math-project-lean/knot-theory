import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentEquatorDeformation
import TauCeti.AlgebraicTopology.Singular.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Action
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentPuncturedSphere
open CurrentSphereGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def normalize (v : E) := ‖v‖⁻¹ • v

private theorem norm_normalize {v : E} (h : v ≠ 0) : ‖normalize v‖ = 1 := by
  rw [normalize,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

private theorem norm_smul_normalize (v : E) : ‖v‖ • normalize v = v := by
  by_cases h : v=0
  · simp [h,normalize]
  · rw [normalize,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

private theorem normalize_eq_self_of_norm_eq_one {v : E} (h : ‖v‖ = 1) :
    normalize v = v := by simp [normalize,h]

private theorem normalize_neg (v : E) : normalize (-v) = -normalize v := by
  simp [normalize]

private theorem smul_sub_smul_ne_zero_of_ne {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1)
    (hxp : x ≠ p) (u : ℝ) : (1 - u) • x - u • p ≠ 0 := by
  intro h
  have h' : (1 - u) • x = u • p := by rwa [sub_eq_zero] at h
  have habs : |1 - u| = |u| := by
    simpa [norm_smul, hx, hp, Real.norm_eq_abs] using congrArg norm h'
  have hu : u = 1 / 2 := by
    have hsquare := congrArg (fun r : ℝ => r ^ 2) habs
    simp only [sq_abs] at hsquare
    nlinarith
  refine hxp ?_
  have h2 : (2 : ℝ) • ((1 - u) • x) = (2 : ℝ) • (u • p) := by rw [h']
  rw [smul_smul, smul_smul, hu] at h2
  norm_num at h2
  exact h2

private def segmentFn {Y : Type*} (f g : Y → E) (z : I × Y) : E :=
  (1-(z.1:ℝ)) • f z.2 + (z.1:ℝ) • g z.2

private def normalizeSegmentToSphere {Y : Type*} [TopologicalSpace Y]
    (f g : Y → E) (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ z : I × Y, segmentFn f g z ≠ 0) :
    C(I × Y,sphere (0:E) 1) where
  toFun z := ⟨normalize (segmentFn f g z),mem_sphere_zero_iff_norm.mpr (norm_normalize (h0 z))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hs : Continuous (segmentFn f g) := by
      unfold segmentFn
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hf.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (hg.comp continuous_snd))
    exact (hs.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (h0 z))).smul hs

private theorem coe_normalizeSegmentToSphere_apply {Y : Type*} [TopologicalSpace Y]
    {f g : Y → E} {hf : Continuous f} {hg : Continuous g}
    {h0 : ∀ z : I × Y, segmentFn f g z ≠ 0} (u : I) (y : Y) :
    ((normalizeSegmentToSphere f g hf hg h0 (u,y) : sphere (0:E) 1) : E) =
      normalize ((1 - (u : ℝ)) • f y + (u : ℝ) • g y) := rfl

private theorem coe_normalizeSegmentToSphere_zero_left {Y : Type*} [TopologicalSpace Y]
    {f g : Y → E} {hf : Continuous f} {hg : Continuous g}
    {h0 : ∀ z : I × Y, segmentFn f g z ≠ 0} (y : Y) :
    ((normalizeSegmentToSphere f g hf hg h0 (0,y) : sphere (0:E) 1) : E) = normalize (f y) := by
  rw [coe_normalizeSegmentToSphere_apply]
  simp

private theorem coe_normalizeSegmentToSphere_one_left {Y : Type*} [TopologicalSpace Y]
    {f g : Y → E} {hf : Continuous f} {hg : Continuous g}
    {h0 : ∀ z : I × Y, segmentFn f g z ≠ 0} (y : Y) :
    ((normalizeSegmentToSphere f g hf hg h0 (1,y) : sphere (0:E) 1) : E) = normalize (g y) := by
  rw [coe_normalizeSegmentToSphere_apply]
  simp

private theorem normalize_smul_sub_smul_ne_of_ne {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1)
    (hxp : x ≠ p) (u : I) : normalize ((1 - (u : ℝ)) • x - (u : ℝ) • p) ≠ p := by
  let v := (1 - (u : ℝ)) • x - (u : ℝ) • p
  have hv0 : v ≠ 0 := smul_sub_smul_ne_zero_of_ne hx hp hxp u
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  intro hvp
  have hscale : ‖v‖ • p = v := by
    rw [← hvp]
    exact norm_smul_normalize v
  have heq : (‖v‖ + (u : ℝ)) • p = (1 - (u : ℝ)) • x := by
    rw [add_smul, hscale]
    simp only [v]
    abel
  have hleft : 0 < ‖v‖ + (u : ℝ) := add_pos_of_pos_of_nonneg hvnorm u.2.1
  have hright : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr u.2.2
  have hcoeff : ‖v‖ + (u : ℝ) = 1 - (u : ℝ) := by
    simpa [norm_smul, hp, hx, Real.norm_eq_abs, abs_of_pos hleft, abs_of_nonneg hright] using
      congrArg norm heq
  have hright' : 0 < 1 - (u : ℝ) := hcoeff ▸ hleft
  rw [hcoeff] at heq
  have hinv := congrArg (fun y : E => (1 - (u : ℝ))⁻¹ • y) heq
  simp only [smul_smul, inv_mul_cancel₀ hright'.ne', one_smul] at hinv
  exact hxp hinv.symm

/-- **The unit sphere minus one point is contractible.** Radial projection of the segment towards
the antipode of the deleted point gives a contraction that stays inside the punctured sphere. -/
theorem contractibleSpace_sphere_compl_singleton (p : sphere (0 : E) 1) :
    ContractibleSpace ({p}ᶜ : Set (sphere (0 : E) 1)) := by
  refine (contractible_iff_id_nullhomotopic _).mpr ?_
  have hp : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  let inclusion : ({p}ᶜ : Set (sphere (0 : E) 1)) → E := fun q =>
    ((q : sphere (0 : E) 1) : E)
  have hinclusion : Continuous inclusion := continuous_subtype_val.comp continuous_subtype_val
  have hsegment : ∀ z : I × ({p}ᶜ : Set (sphere (0 : E) 1)),
      (1 - (z.1 : ℝ)) • inclusion z.2 + (z.1 : ℝ) • (-(p : E)) ≠ 0 := by
    rintro ⟨u, q⟩
    simpa only [inclusion, smul_neg, sub_eq_add_neg] using smul_sub_smul_ne_zero_of_ne
      (mem_sphere_zero_iff_norm.mp (q : sphere (0 : E) 1).2) hp
      (fun hq => q.2 (Set.mem_singleton_iff.mpr (Subtype.ext hq))) u
  let G := normalizeSegmentToSphere inclusion (fun _ => -(p : E))
    hinclusion continuous_const hsegment
  have hGne : ∀ z, G z ≠ p := by
    rintro ⟨u, q⟩ hG
    refine normalize_smul_sub_smul_ne_of_ne
      (mem_sphere_zero_iff_norm.mp (q : sphere (0 : E) 1).2) hp
      (fun hq => q.2 (Set.mem_singleton_iff.mpr (Subtype.ext hq))) u ?_
    have hval := congrArg Subtype.val hG
    change normalize ((1-(u:ℝ)) • inclusion q + (u:ℝ) • (-p.val)) = p.val at hval
    simpa only [inclusion, smul_neg, ← sub_eq_add_neg] using hval
  have hneg : -p ≠ p := (ne_neg_of_mem_unit_sphere ℝ p).symm
  refine ⟨⟨-p, by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff]⟩, ⟨?_⟩⟩
  exact
    { toFun := fun z => ⟨G z,
        by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hGne z⟩
      continuous_toFun := G.continuous.subtype_mk fun z => by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hGne z
      map_zero_left := fun q => by
        apply Subtype.ext ∘ Subtype.ext
        change normalize ((1-(0:ℝ)) • inclusion q + (0:ℝ) • (-p.val)) = inclusion q
        simpa using normalize_eq_self_of_norm_eq_one
          (mem_sphere_zero_iff_norm.mp (q : sphere (0 : E) 1).2)
      map_one_left := fun q => by
        apply Subtype.ext ∘ Subtype.ext
        change normalize ((1-(1:ℝ)) • inclusion q + (1:ℝ) • (-p.val)) = -p.val
        simp [normalize_neg,normalize_eq_self_of_norm_eq_one hp] }


#print axioms contractibleSpace_sphere_compl_singleton
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentPuncturedSphere
