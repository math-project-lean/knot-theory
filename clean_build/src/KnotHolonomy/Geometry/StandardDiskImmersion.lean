import KnotHolonomy.Geometry.StandardDiskAmbientSmooth
import KnotHolonomy.Unknotting.DiagramEquivalence.CurveImmersion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Actual native normal forms for the standard disk

Source charts retain the actual inward half-space coordinate. Their literal
unclamped Euclidean inverse extensions and genuine augmented inverse-function
charts construct native immersion normal forms; no normal form is assumed.
-/
noncomputable section
open Function Filter Topology Manifold
open Set hiding inclusion
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Geometry.StandardDiskImmersion
open KnotHolonomy.Dots.SharedGeometry StandardDiskManifold StandardDiskAmbientSmooth
abbrev E1 := PuncturedTorusCharts.E1
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
local instance : Fact ((0 : ℝ) < epsilon) := ⟨epsilon_pos⟩

/-- Actual native Circle charts have the whole actual Euclidean line as target. -/
theorem circleChart_target (z : Circle) : (chartAt E1 z).target = univ := by
  change (stereographic' (E := ℂ) 1 (-z)).target = univ
  exact stereographic'_target _

/-- Literal Euclidean inverse extension of the actual boundary chart; no radial Icc clamp. -/
def boundaryUnclampedInverse (q : CollarDomain) (x : E2) : E2 :=
  (1 - PuncturedTorusCharts.oneCoordinate (PuncturedTorusSmoothCoordinates.productCoordinates.symm x).2) •
    circlePoint ((chartAt E1 q.1.1).symm (PuncturedTorusSmoothCoordinates.productCoordinates.symm x).1)

theorem boundaryUnclampedInverse_contDiff (q : CollarDomain) :
    ContDiff ℝ ∞ (boundaryUnclampedInverse q) := by
  have ha : ContMDiff (𝓡 1) (𝓡 1) ∞ (chartAt E1 q.1.1).symm := by
    rw [← contMDiffOn_univ, ← circleChart_target q.1.1]
    exact contMDiffOn_chart_symm
  have hc : ContDiff ℝ ∞ (fun x : E2 => (PuncturedTorusSmoothCoordinates.productCoordinates.symm x).1) :=
    contDiff_fst.comp PuncturedTorusSmoothCoordinates.productCoordinates.symm.contDiff
  have ht : ContDiff ℝ ∞ (fun x : E2 =>
      PuncturedTorusCharts.oneCoordinate (PuncturedTorusSmoothCoordinates.productCoordinates.symm x).2) :=
    PuncturedTorusCharts.oneCoordinate.contDiff.comp
      (contDiff_snd.comp PuncturedTorusSmoothCoordinates.productCoordinates.symm.contDiff)
  exact ((contMDiff_const.sub ht.contMDiff).smul
    (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp (ha.comp hc.contMDiff))).contDiff

/-- The actual boundary inverse extension agrees with the actual inverse chart on its actual target. -/
theorem boundaryUnclampedInverse_chart (q v : CollarDomain)
    (hv : v ∈ (chartAt productBoundaryH q).source) :
    boundaryUnclampedInverse q ((𝓡∂ 2) (boundaryChart q (collarDomainMap v))) = (collarDomainMap v : E2) := by
  rw [boundaryUnclampedInverse, boundaryChart_apply, PuncturedTorusSmoothCoordinates.productHalfSpace_model]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  change (1 - PuncturedTorusCharts.oneCoordinate ((chartAt (EuclideanHalfSpace 1) q.1.2 v.1.2).val)) •
    circlePoint ((chartAt E1 q.1.1).symm (chartAt E1 q.1.1 v.1.1)) = closedCollarAmbient v.1
  have hs : v.1.1 ∈ (chartAt E1 q.1.1).source := hv.2.1
  rw [(chartAt E1 q.1.1).left_inv hs, Icc_chartedSpaceChartAt_of_le_top q.property]
  simp [IccLeftChart, PuncturedTorusCharts.oneCoordinate, closedCollarAmbient]

/-- The literal affine Euclidean inverse extension of each actual interior chart. -/
def interiorUnclampedInverse (q : interiorOpen) (x : E2) : E2 := (affineDiffeomorph (q : E2)).symm x

theorem interiorUnclampedInverse_contDiff (q : interiorOpen) :
    ContDiff ℝ ∞ (interiorUnclampedInverse q) := (affineDiffeomorph (q : E2)).symm.contMDiff.contDiff

def unclampedInverse : AtlasIndex → E2 → E2 := Sum.elim boundaryUnclampedInverse interiorUnclampedInverse

theorem unclampedInverse_contDiff (a : AtlasIndex) : ContDiff ℝ ∞ (unclampedInverse a) := by
  cases a with
  | inl q => exact boundaryUnclampedInverse_contDiff q
  | inr q => exact interiorUnclampedInverse_contDiff q

/-- Exact agreement on the actual chart target, including its boundary points. -/
theorem unclampedInverse_target (a : AtlasIndex) (w : HalfSpace) (hw : w ∈ (actualChart a).target) :
    unclampedInverse a ((𝓡∂ 2) w) = inclusion ((actualChart a).symm w) := by
  cases a with
  | inl q =>
    have hp := (boundaryChart q).map_target hw
    obtain ⟨v, hv, he⟩ := hp
    have hwe : boundaryChart q (collarDomainMap v) = w := by
      rw [he]
      exact (boundaryChart q).right_inv hw
    rw [← hwe]
    change boundaryUnclampedInverse q ((𝓡∂ 2) (boundaryChart q (collarDomainMap v))) =
      inclusion ((boundaryChart q).symm (boundaryChart q (collarDomainMap v)))
    rw [(boundaryChart q).left_inv (mem_image_of_mem _ hv)]
    exact boundaryUnclampedInverse_chart q v hv
  | inr q =>
    change interiorUnclampedInverse q ((𝓡∂ 2) w) = ((interiorChart q).symm w : E2)
    rw [interiorChart_symm_ambient q w hw]
    rfl


/-- The actual Euclidean inverse extension has an injective actual derivative at every actual chart point. -/
theorem unclampedInverse_fderiv_injective (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    Function.Injective (fderiv ℝ (unclampedInverse a) ((𝓡∂ 2) (actualChart a p))) := by
  let w := actualChart a p
  have hw : w ∈ (actualChart a).target := (actualChart a).map_source hp
  have heq : inclusion ∘ (actualChart a).symm =ᶠ[𝓝 w] unclampedInverse a ∘ (𝓡∂ 2) :=
    Filter.eventually_of_mem ((actualChart a).open_target.mem_nhds hw)
      (fun u hu => (unclampedInverse_target a u hu).symm)
  have hd := heq.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, E2))
  have hd' : mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) (inclusion ∘ (actualChart a).symm) w =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) (unclampedInverse a ∘ (𝓡∂ 2)) w := by
    ext v
    exact congrArg (fun L : TangentSpace (𝓡∂ 2) w →L[ℝ]
      TangentSpace 𝓘(ℝ, E2) ((inclusion ∘ (actualChart a).symm) w) => L v) hd
  have hc := (mdifferentiable_of_mem_atlas (I := 𝓡∂ 2) (actualChart_mem_atlas a)).symm
  have hleft := mfderiv_comp w ((inclusion_contMDiff ((actualChart a).symm w)).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt hw)
  have hmodel : mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) (𝓡∂ 2) w = ContinuousLinearMap.id ℝ E2 :=
    (𝓡∂ 2).hasMFDerivAt.mfderiv
  have hright : mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) (unclampedInverse a ∘ (𝓡∂ 2)) w =
      fderiv ℝ (unclampedInverse a) ((𝓡∂ 2) w) := by
    rw [mfderiv_comp w ((unclampedInverse_contDiff a).contMDiff.mdifferentiableAt (by simp))
      (𝓡∂ 2).mdifferentiableAt, mfderiv_eq_fderiv, hmodel]
    ext v
    rfl
  rw [hleft, hright] at hd'
  have hi : Function.Injective ((mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) inclusion ((actualChart a).symm w)).comp
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (actualChart a).symm w)) :=
    (inclusion_mfderiv_injective _).comp (hc.mfderiv_injective hw)
  rw [hd'] at hi
  exact hi

theorem unclampedInverse_fderiv_bijective (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    Function.Bijective (fderiv ℝ (unclampedInverse a) ((𝓡∂ 2) (actualChart a p))) :=
  ⟨unclampedInverse_fderiv_injective a p hp,
    LinearMap.injective_iff_surjective.mp (unclampedInverse_fderiv_injective a p hp)⟩

/-- Genuine augmented E2×E2→E4 inverse-function charts, with the source coordinate kept literally unchanged. -/
theorem exists_euclidean_normal_form {g : E2 → E4} (hg : ContDiff ℝ ∞ g) (a : E2)
    (hinj : Function.Injective (fderiv ℝ g a)) :
    ∃ (U : Set E2) (T : (E2 × E2) ≃L[ℝ] E4) (c : OpenPartialHomeomorph E4 E4),
      IsOpen U ∧ a ∈ U ∧ g a ∈ c.source ∧
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E4) ∞ E4 ∧ MapsTo g U c.source ∧
      EqOn (c ∘ g) (fun u => T (u, 0)) U := by
  let L := fderiv ℝ g a
  obtain ⟨Q, hQ⟩ := L.range.exists_isCompl
  have hL : Module.finrank ℝ L.range = 2 := by
    simpa [E2] using LinearMap.finrank_range_of_inj hinj
  have hdim : Module.finrank ℝ E2 = Module.finrank ℝ Q := by
    have hs := Submodule.finrank_add_eq_of_isCompl hQ
    have hE2 : Module.finrank ℝ E2 = 2 := by simp [E2]
    have hE4 : Module.finrank ℝ E4 = 4 := by simp [E4]
    omega
  let C : E2 ≃L[ℝ] Q := (LinearEquiv.ofFinrankEq E2 Q hdim).toContinuousLinearEquiv
  let T : (E2 × E2) ≃L[ℝ] E4 :=
    (((LinearEquiv.ofInjective L.toLinearMap hinj).prodCongr C.toLinearEquiv).trans
      (L.range.prodEquivOfIsCompl Q hQ)).toContinuousLinearEquiv
  have hT : ∀ z : E2 × E2, T z = L z.1 + (C z.2 : E4) := fun _ => rfl
  let G : E2 × E2 → E4 := fun z => g z.1 + (C z.2 : E4)
  have hG : ContDiff ℝ ∞ G := (hg.comp contDiff_fst).add
    ((Q.subtypeL.contDiff.comp C.contDiff).comp contDiff_snd)
  have hG' : HasFDerivAt G (T : (E2 × E2) →L[ℝ] E4) (a, 0) := by
    convert ((hg.differentiable (by simp) a).hasFDerivAt.comp (a, (0 : E2)) hasFDerivAt_fst).add
      ((Q.subtypeL.comp C.toContinuousLinearMap).hasFDerivAt.comp (a, (0 : E2)) hasFDerivAt_snd) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro z
      exact hT z
  obtain ⟨e, he, hea, hes, het⟩ :=
    KnotHolonomy.Unknotting.DiagramEquivalence.exists_smooth_inverse_chart hG T hG'
  let U : Set E2 := {u | (u, (0 : E2)) ∈ e.source}
  have hU : IsOpen U := e.open_source.preimage (continuous_id.prodMk continuous_const)
  let c : OpenPartialHomeomorph E4 E4 := e.symm.trans T.toHomeomorph.toOpenPartialHomeomorph
  have hcsource : c.source = e.target := by simp [c]
  have hcs : ContDiffOn ℝ ∞ c c.source := by
    simpa [c] using T.contDiff.comp_contDiffOn het
  have hct : ContDiffOn ℝ ∞ c.symm c.target := by
    apply hes.comp T.symm.contDiff.contDiffOn
    intro y hy
    exact hy.2
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E4) ∞ E4 :=
    (IsManifold.mem_maximalAtlas_iff_contMDiffOn c).mpr ⟨hcs.contMDiffOn, hct.contMDiffOn⟩
  have hmap : MapsTo g U c.source := by
    intro u hu
    rw [hcsource]
    have ht := e.map_source hu
    simpa only [he, G, map_zero, Submodule.coe_zero, add_zero] using ht
  refine ⟨U, T, c, hU, hea, hmap hea, hc, hmap, ?_⟩
  intro u hu
  change T (e.symm (g u)) = T (u, 0)
  apply congrArg T
  have ht := e.left_inv hu
  simpa only [he, G, map_zero, Submodule.coe_zero, add_zero] using ht

@[simp] theorem unclampedInverse_center (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    unclampedInverse a ((𝓡∂ 2) (actualChart a p)) = inclusion p := by
  rw [unclampedInverse_target a _ ((actualChart a).map_source hp), (actualChart a).left_inv hp]

/-- Literal native normal form on the actual half-space target, at boundary and interior alike. -/
theorem global_restriction_isImmersionAtOfComplement (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    (p : Disk) (hreg : Function.Injective (fderiv ℝ f (inclusion p))) :
    IsImmersionAtOfComplement E2 (𝓡∂ 2) 𝓘(ℝ, E4) ∞ (restriction f) p := by
  let a := selectedIndex p
  have hp : p ∈ (actualChart a).source := selectedIndex_mem_source p
  let x := (𝓡∂ 2) (actualChart a p)
  let g : E2 → E4 := f ∘ unclampedInverse a
  have hg : ContDiff ℝ ∞ g := hf.comp (unclampedInverse_contDiff a)
  have hinj : Function.Injective (fderiv ℝ g x) := by
    rw [fderiv_comp x (hf.differentiable (by simp) _) ((unclampedInverse_contDiff a).differentiable (by simp) _)]
    rw [unclampedInverse_center a p hp]
    exact hreg.comp (unclampedInverse_fderiv_injective a p hp)
  obtain ⟨U, T, c, hU, hxU, _, hc, hmapG, hnormalG⟩ := exists_euclidean_normal_form hg x hinj
  let V : Set HalfSpace := (𝓡∂ 2) ⁻¹' U
  have hV : IsOpen V := hU.preimage (𝓡∂ 2).continuous
  let r : OpenPartialHomeomorph HalfSpace HalfSpace := OpenPartialHomeomorph.ofSet V hV
  let d : OpenPartialHomeomorph Disk HalfSpace := (actualChart a).trans r
  have hpD : p ∈ d.source := ⟨hp, hxU⟩
  have hcA : actualChart a ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ Disk :=
    IsManifold.subset_maximalAtlas (actualChart_mem_atlas a)
  have hd : d ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ Disk := by
    apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn d).mpr
    constructor
    · change ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (actualChart a) d.source
      exact (contMDiffOn_of_mem_maximalAtlas hcA).mono (fun _ hy => hy.1)
    · change ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (actualChart a).symm d.target
      exact (contMDiffOn_symm_of_mem_maximalAtlas hcA).mono (fun _ hy => hy.2)
  have hmap : MapsTo (restriction f) d.source c.source := by
    intro y hy
    have h := hmapG hy.2
    change f (unclampedInverse a ((𝓡∂ 2) (actualChart a y))) ∈ c.source at h
    rw [unclampedInverse_center a y hy.1] at h
    exact h
  apply IsImmersionAtOfComplement.mk_of_charts T d c hpD (hmap hpD) hd hc hmap
  intro u hu
  have hu' : (𝓡∂ 2).symm u ∈ d.target ∧ u ∈ range (𝓡∂ 2) := by
    simpa only [OpenPartialHomeomorph.extend_target, mem_inter_iff, mem_preimage] using hu
  have huC : (𝓡∂ 2).symm u ∈ (actualChart a).target := hu'.1.2
  have huU : u ∈ U := by
    have h : (𝓡∂ 2) ((𝓡∂ 2).symm u) ∈ U := hu'.1.1
    rwa [(𝓡∂ 2).right_inv hu'.2] at h
  have hphi := unclampedInverse_target a ((𝓡∂ 2).symm u) huC
  rw [(𝓡∂ 2).right_inv hu'.2] at hphi
  change c (f (inclusion ((actualChart a).symm ((𝓡∂ 2).symm u)))) = T (u, 0)
  rw [← hphi]
  exact hnormalG huU

/-- Genuine globally smooth regular ambient maps restrict to native strong immersions with the same fixed E2 complement. -/
theorem global_restriction_isImmersionOfComplement (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ p : Disk, Function.Injective (fderiv ℝ f (inclusion p))) :
    IsImmersionOfComplement E2 (𝓡∂ 2) 𝓘(ℝ, E4) ∞ (restriction f) :=
  fun p => global_restriction_isImmersionAtOfComplement f hf p (hreg p)

theorem global_restriction_isImmersion (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ p : Disk, Function.Injective (fderiv ℝ f (inclusion p))) :
    IsImmersion (𝓡∂ 2) 𝓘(ℝ, E4) ∞ (restriction f) :=
  (global_restriction_isImmersionOfComplement f hf hreg).isImmersion

/-- Actual ambient-neighborhood data gives native immersion normal forms via its proved actual cutoff representative. -/
theorem restriction_isImmersion (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hreg : ∀ p : Disk, Function.Injective (fderiv ℝ f (inclusion p))) :
    IsImmersion (𝓡∂ 2) 𝓘(ℝ, E4) ∞ (restriction f) := by
  obtain ⟨F, hF, _, V, _, hDV, _, hEq, hDeriv⟩ :=
    NeighborhoodDiskExtension.exists_global_smooth_extension_eq_near_closedD2_with_fderiv f U hU hDU hf
  have hregF : ∀ p : Disk, Function.Injective (fderiv ℝ F (inclusion p)) := by
    intro p
    change Function.Injective (fderiv ℝ F (p : E2))
    rw [hDeriv (hDV p.property)]
    exact hreg p
  have hMaps : restriction F = restriction f := funext (fun p => hEq (hDV p.property))
  exact (global_restriction_isImmersion F hF hregF).congr hMaps

/-- Native smooth embedding uses the PROVED normal form and actual compact-domain embedding. -/
theorem restriction_isSmoothEmbedding (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hreg : ∀ p : Disk, Function.Injective (fderiv ℝ f (inclusion p))) (hinj : InjOn f closedD2) :
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E4) ∞ (restriction f) :=
  ⟨restriction_isImmersion f U hU hDU hf hreg,
    restriction_isEmbedding_of_injOn f U hU hDU hf hinj⟩

open KnotHolonomy.Unknotting.KnotType NeighborhoodImmersedDisk

/-- Receiver for the actual existing proper-neighborhood disk data, with genuine native normal forms. -/
theorem intrinsicMap_isImmersion {K : Representative} (D : NeighborhoodProperImmersedDisk K) :
    IsImmersion (𝓡∂ 2) 𝓘(ℝ, E4) ∞ (intrinsicMap D) :=
  restriction_isImmersion D.map D.smoothDomain D.smoothDomain_open D.closedD2_subset D.smooth
    (fun p => D.regular (p : E2) p.property)

theorem intrinsicMap_isSmoothEmbedding_of_injOn {K : Representative} (D : NeighborhoodProperImmersedDisk K)
    (hinj : InjOn D.map closedD2) : IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E4) ∞ (intrinsicMap D) :=
  restriction_isSmoothEmbedding D.map D.smoothDomain D.smoothDomain_open D.closedD2_subset D.smooth
    (fun p => D.regular (p : E2) p.property) hinj

/-- Frozen actual collared zero-double data now gives genuine native smooth embedding of the literal intrinsic map. -/
theorem collared_zero_double_isSmoothEmbedding {K : Representative} (D : ImmersedDisk K)
    (hzero : doubleImages D.map = ∅) : IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E4) ∞ (restriction D.map) :=
  restriction_isSmoothEmbedding D.map univ isOpen_univ (subset_univ _) D.smooth.contDiffOn
    (fun p => D.regular (p : E2) p.property)
    ((CollaredSliceDisk.doubleImages_eq_empty_iff_injOn D).mp hzero)
end KnotHolonomy.Geometry.StandardDiskImmersion
