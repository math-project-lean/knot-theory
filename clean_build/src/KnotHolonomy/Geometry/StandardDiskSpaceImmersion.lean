import KnotHolonomy.Geometry.StandardDiskImmersion
import KnotHolonomy.Family.SmoothTwistBox

/-!
# Actual standard-disk normal forms in native real three-space

The target is the actual Pi-norm space Fin 3 → ℝ. A genuine one-dimensional
complement and augmented inverse-function chart give literal native immersion
normal forms, including boundary points of the unchanged standard disk.
-/
noncomputable section
open Function Filter Topology Manifold
open Set hiding inclusion
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Geometry.StandardDiskSpaceImmersion
open KnotHolonomy.Dots.SharedGeometry StandardDiskManifold StandardDiskAmbientSmooth
open StandardDiskImmersion
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

/-- The frozen actual native Pi space, with no Euclidean-norm identification. -/
abbrev Space := KnotHolonomy.Family.SmoothTwistBox.Space

/-- Restriction of an actual ambient map to the unchanged shared closed disk. -/
def restriction (f : E2 → Space) : Disk → Space := f ∘ inclusion

@[simp] theorem restriction_apply (f : E2 → Space) (p : Disk) : restriction f p = f (p : E2) := rfl

/-- Actual open-neighborhood smoothness gives actual ambient smoothness at every disk point. -/
theorem ambient_contDiffAt (f : E2 → Space) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (p : Disk) :
    ContDiffAt ℝ ∞ f (inclusion p) := (hf _ (hDU p.property)).contDiffAt (hU.mem_nhds (hDU p.property))

/-- Genuine open-neighborhood ambient C∞ regularity restricts to intrinsic C∞ regularity. -/
theorem restriction_contMDiff (f : E2 → Space) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Space) ∞ (restriction f) :=
  fun p => (ambient_contDiffAt f U hU hDU hf p).contMDiffAt.comp p (inclusion_contMDiff p)

/-- Actual ambient-valued intrinsic differential under the canonical normed target tangent identification. -/
def restrictionDerivative (f : E2 → Space) (p : Disk) : TangentSpace (𝓡∂ 2) p →L[ℝ] Space :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (restriction f p)).toContinuousLinearMap.comp
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, Space) (restriction f) p)

/-- Exact actual ambient-to-intrinsic chain rule, including boundary points. -/
theorem restrictionDerivative_eq (f : E2 → Space) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (p : Disk) :
    restrictionDerivative f p = (fderiv ℝ f (inclusion p)).comp (inclusionDerivative p) := by
  have hg := (ambient_contDiffAt f U hU hDU hf p).contMDiffAt.mdifferentiableAt (by simp)
  have hi := (inclusion_contMDiff p).mdifferentiableAt (by simp)
  unfold restrictionDerivative restriction
  rw [mfderiv_comp p hg hi, mfderiv_eq_fderiv]
  ext v
  rfl

/-- The actual mfderiv itself, with the canonical target tangent identification explicit. -/
theorem restriction_mfderiv_eq (f : E2 → Space) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (p : Disk) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Space) (restriction f) p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (restriction f p)).symm.toContinuousLinearMap.comp
        ((fderiv ℝ f (inclusion p)).comp (inclusionTangent p).toContinuousLinearMap) := by
  rw [inclusionTangent_toContinuousLinearMap, ← restrictionDerivative_eq f U hU hDU hf p]
  ext v
  rfl

/-- Ambient and intrinsic injective-differential regularity agree on the actual disk. -/
theorem restrictionDerivative_injective_iff (f : E2 → Space) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (p : Disk) :
    Function.Injective (restrictionDerivative f p) ↔ Function.Injective (fderiv ℝ f (inclusion p)) := by
  rw [restrictionDerivative_eq f U hU hDU hf p, ← inclusionTangent_toContinuousLinearMap p]
  constructor
  · intro hi x y hxy
    apply (inclusionTangent p).symm.injective
    apply hi
    change fderiv ℝ f (inclusion p) (inclusionTangent p ((inclusionTangent p).symm x)) =
      fderiv ℝ f (inclusion p) (inclusionTangent p ((inclusionTangent p).symm y))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hxy
  · intro hi
    exact hi.comp (inclusionTangent p).injective

/-- The same equivalence stated for genuine manifold derivatives. -/
theorem restriction_mfderiv_injective_iff (f : E2 → Space) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (p : Disk) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Space) (restriction f) p) ↔
      Function.Injective (fderiv ℝ f (inclusion p)) := by
  rw [← restrictionDerivative_injective_iff f U hU hDU hf p]
  constructor
  · intro hi
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (restriction f p)).injective.comp hi
  · intro hi v w h
    apply hi
    exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (restriction f p)) h

/-- Actual rank two follows from actual ambient regularity and the proved differential bridge. -/
theorem restriction_rank_two (f : E2 → Space) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (p : Disk)
    (hreg : Function.Injective (fderiv ℝ f (inclusion p))) :
    Module.finrank ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ, Space) (restriction f) p).range = 2 := by
  have hi := (restriction_mfderiv_injective_iff f U hU hDU hf p).mpr hreg
  change Module.finrank ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ, Space) (restriction f) p).toLinearMap.range = 2
  rw [LinearMap.finrank_range_of_inj hi]
  exact tangent_dimension p

/-- Native differential immersion uses the actual split-differential criterion, not a normal-form assumption. -/
theorem restriction_isDiffImmersionAt (f : E2 → Space) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (p : Disk)
    (hreg : Function.Injective (fderiv ℝ f (inclusion p))) :
    IsDiffImmersionAt (𝓡∂ 2) 𝓘(ℝ, Space) (restriction f) p :=
  IsDiffImmersionAt.of_injective_of_finiteDimensional
    ((restriction_mfderiv_injective_iff f U hU hDU hf p).mpr hreg)

/-- Genuine augmented E2×ℝ→Space inverse-function charts, with the source coordinate kept literally unchanged. -/
theorem exists_euclidean_normal_form {g : E2 → Space} (hg : ContDiff ℝ ∞ g) (a : E2)
    (hinj : Function.Injective (fderiv ℝ g a)) :
    ∃ (U : Set E2) (T : (E2 × ℝ) ≃L[ℝ] Space) (c : OpenPartialHomeomorph Space Space),
      IsOpen U ∧ a ∈ U ∧ g a ∈ c.source ∧
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Space) ∞ Space ∧ MapsTo g U c.source ∧
      EqOn (c ∘ g) (fun u => T (u, 0)) U := by
  let L := fderiv ℝ g a
  obtain ⟨Q, hQ⟩ := L.range.exists_isCompl
  have hL : Module.finrank ℝ L.range = 2 := by
    simpa [E2] using LinearMap.finrank_range_of_inj hinj
  have hdim : Module.finrank ℝ ℝ = Module.finrank ℝ Q := by
    have hs := Submodule.finrank_add_eq_of_isCompl hQ
    have hE2 : Module.finrank ℝ E2 = 2 := by simp [E2]
    have hSpace : Module.finrank ℝ Space = 3 := by simp [Space, KnotHolonomy.Family.SmoothTwistBox.Space]
    have hReal : Module.finrank ℝ ℝ = 1 := by simp
    omega
  let C : ℝ ≃L[ℝ] Q := (LinearEquiv.ofFinrankEq ℝ Q hdim).toContinuousLinearEquiv
  let T : (E2 × ℝ) ≃L[ℝ] Space :=
    (((LinearEquiv.ofInjective L.toLinearMap hinj).prodCongr C.toLinearEquiv).trans
      (L.range.prodEquivOfIsCompl Q hQ)).toContinuousLinearEquiv
  have hT : ∀ z : E2 × ℝ, T z = L z.1 + (C z.2 : Space) := fun _ => rfl
  let G : E2 × ℝ → Space := fun z => g z.1 + (C z.2 : Space)
  have hG : ContDiff ℝ ∞ G := (hg.comp contDiff_fst).add
    ((Q.subtypeL.contDiff.comp C.contDiff).comp contDiff_snd)
  have hG' : HasFDerivAt G (T : (E2 × ℝ) →L[ℝ] Space) (a, 0) := by
    convert ((hg.differentiable (by simp) a).hasFDerivAt.comp (a, (0 : ℝ)) hasFDerivAt_fst).add
      ((Q.subtypeL.comp C.toContinuousLinearMap).hasFDerivAt.comp (a, (0 : ℝ)) hasFDerivAt_snd) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro z
      exact hT z
  obtain ⟨e, he, hea, hes, het⟩ :=
    KnotHolonomy.Unknotting.DiagramEquivalence.exists_smooth_inverse_chart hG T hG'
  let U : Set E2 := {u | (u, (0 : ℝ)) ∈ e.source}
  have hU : IsOpen U := e.open_source.preimage (continuous_id.prodMk continuous_const)
  let c : OpenPartialHomeomorph Space Space := e.symm.trans T.toHomeomorph.toOpenPartialHomeomorph
  have hcsource : c.source = e.target := by simp [c]
  have hcs : ContDiffOn ℝ ∞ c c.source := by
    simpa [c] using T.contDiff.comp_contDiffOn het
  have hct : ContDiffOn ℝ ∞ c.symm c.target := by
    apply hes.comp T.symm.contDiff.contDiffOn
    intro y hy
    exact hy.2
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Space) ∞ Space :=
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

/-- Literal native normal form on the actual half-space target, at boundary and interior alike. -/
theorem global_restriction_isImmersionAtOfComplement (f : E2 → Space) (hf : ContDiff ℝ ∞ f)
    (p : Disk) (hreg : Function.Injective (fderiv ℝ f (inclusion p))) :
    IsImmersionAtOfComplement ℝ (𝓡∂ 2) 𝓘(ℝ, Space) ∞ (restriction f) p := by
  let a := selectedIndex p
  have hp : p ∈ (actualChart a).source := selectedIndex_mem_source p
  let x := (𝓡∂ 2) (actualChart a p)
  let g : E2 → Space := f ∘ unclampedInverse a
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

/-- Genuine globally smooth regular ambient maps restrict to native strong immersions with the actual fixed one-dimensional complement. -/
theorem global_restriction_isImmersionOfComplement (f : E2 → Space) (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ p : Disk, Function.Injective (fderiv ℝ f (inclusion p))) :
    IsImmersionOfComplement ℝ (𝓡∂ 2) 𝓘(ℝ, Space) ∞ (restriction f) :=
  fun p => global_restriction_isImmersionAtOfComplement f hf p (hreg p)

theorem global_restriction_isImmersion (f : E2 → Space) (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ p : Disk, Function.Injective (fderiv ℝ f (inclusion p))) :
    IsImmersion (𝓡∂ 2) 𝓘(ℝ, Space) ∞ (restriction f) :=
  (global_restriction_isImmersionOfComplement f hf hreg).isImmersion

/-- The frozen actual scalar cutoff also localizes Space-valued maps; this
private proof preserves values and actual derivatives on an open disk neighborhood. -/
private theorem exists_global_representative (f : E2 → Space) (U : Set E2)
    (hU : IsOpen U) (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F : E2 → Space, ContDiff ℝ ∞ F ∧
      ∃ V : Set E2, IsOpen V ∧ closedD2 ⊆ V ∧ EqOn F f V ∧
        EqOn (fderiv ℝ F) (fderiv ℝ f) V := by
  obtain ⟨φ, hφ, _, hSupport, _, V, hV, hDV, _, hOne⟩ :=
    NeighborhoodDiskExtension.exists_smooth_cutoff_near_closedD2 U hU hDU
  let F : E2 → Space := fun p => φ p • f p
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ U
    · exact hφ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hp))
    · have hpSupport : p ∉ tsupport φ := fun h => hp (hSupport h)
      have hZero : F =ᶠ[𝓝 p] (fun _ => (0 : Space)) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hpSupport] with q hq
        change φ q • f q = 0
        rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hZero
  have hEq : EqOn F f V := by
    intro p hp
    change φ p • f p = f p
    rw [hOne hp, one_smul]
  refine ⟨F, hF, V, hV, hDV, hEq, ?_⟩
  intro p hp
  have hEvent : F =ᶠ[𝓝 p] f := eventually_of_mem (hV.mem_nhds hp) hEq
  exact hEvent.fderiv_eq

/-- Actual neighborhood smoothness and actual closed-disk regularity give genuine
native chart-normal-form immersion in the native Pi target space. -/
theorem restriction_isImmersion (f : E2 → Space) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hreg : ∀ p : Disk, Function.Injective (fderiv ℝ f (inclusion p))) :
    IsImmersion (𝓡∂ 2) 𝓘(ℝ, Space) ∞ (restriction f) := by
  obtain ⟨F, hF, V, _, hDV, hEq, hDeriv⟩ := exists_global_representative f U hU hDU hf
  have hregF : ∀ p : Disk, Function.Injective (fderiv ℝ F (inclusion p)) := by
    intro p
    change Function.Injective (fderiv ℝ F (p : E2))
    rw [hDeriv (hDV p.property)]
    exact hreg p
  have hMaps : restriction F = restriction f := funext (fun p => hEq (hDV p.property))
  exact (global_restriction_isImmersion F hF hregF).congr hMaps

/-- Compactness plus actual disk injectivity gives the actual topological closed embedding. -/
theorem restriction_isClosedEmbedding (f : E2 → Space) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (hinj : InjOn f closedD2) :
    IsClosedEmbedding (restriction f) := by
  have hi : Function.Injective (restriction f) := fun p q hpq =>
    Subtype.ext (hinj p.property q.property hpq)
  exact (restriction_contMDiff f U hU hDU hf).continuous.isClosedEmbedding hi

/-- The genuine normal form and the actual compact-domain embedding give strong native smooth embedding. -/
theorem restriction_isSmoothEmbedding (f : E2 → Space) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hreg : ∀ p : Disk, Function.Injective (fderiv ℝ f (inclusion p))) (hinj : InjOn f closedD2) :
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, Space) ∞ (restriction f) :=
  ⟨restriction_isImmersion f U hU hDU hf hreg,
    (restriction_isClosedEmbedding f U hU hDU hf hinj).isEmbedding⟩

theorem global_restriction_isSmoothEmbedding (f : E2 → Space) (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ p : Disk, Function.Injective (fderiv ℝ f (inclusion p))) (hinj : InjOn f closedD2) :
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, Space) ∞ (restriction f) :=
  restriction_isSmoothEmbedding f univ isOpen_univ (subset_univ _) hf.contDiffOn hreg hinj

/-- Literal boundary restriction, without any change of the frozen boundary parametrization. -/
@[simp] theorem restriction_boundary (f : E2 → Space) (z : Circle) :
    restriction f (boundaryCircle z) = f (circlePoint z) := rfl

/-- An actual translated linear plane lift; callers supply their actual injective linear map. -/
def affineLift (c : Space) (L : E2 →L[ℝ] Space) (f : E2 → E2) (p : E2) : Space := c + L (f p)

theorem affineLift_contDiffOn (c : Space) (L : E2 →L[ℝ] Space) (f : E2 → E2)
    (U : Set E2) (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (affineLift c L f) U :=
  contDiff_const.contDiffOn.add (L.contDiff.comp_contDiffOn hf)

theorem affineLift_fderiv (c : Space) (L : E2 →L[ℝ] Space) (f : E2 → E2)
    (p : E2) (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (affineLift c L f) p = L.comp (fderiv ℝ f p) := by
  exact ((L.hasFDerivAt.comp p hf.hasFDerivAt).const_add c).fderiv

theorem affineLift_fderiv_injective (c : Space) (L : E2 →L[ℝ] Space)
    (hL : Function.Injective L) (f : E2 → E2) (p : E2) (hf : DifferentiableAt ℝ f p)
    (hreg : Function.Injective (fderiv ℝ f p)) :
    Function.Injective (fderiv ℝ (affineLift c L f) p) := by
  rw [affineLift_fderiv c L f p hf]
  exact hL.comp hreg

theorem affineLift_injOn (c : Space) (L : E2 →L[ℝ] Space)
    (hL : Function.Injective L) (f : E2 → E2) (S : Set E2) (hinj : InjOn f S) :
    InjOn (affineLift c L f) S := by
  intro p hp q hq heq
  exact hinj hp hq (hL (add_left_cancel heq))

/-- An actual ambient plane lift restricts to a genuine native disk smooth embedding. -/
theorem affineLift_restriction_isSmoothEmbedding (c : Space) (L : E2 →L[ℝ] Space)
    (hL : Function.Injective L) (f : E2 → E2) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hreg : ∀ p : Disk, Function.Injective (fderiv ℝ f (inclusion p))) (hinj : InjOn f closedD2) :
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, Space) ∞ (restriction (affineLift c L f)) := by
  apply restriction_isSmoothEmbedding (affineLift c L f) U hU hDU
    (affineLift_contDiffOn c L f U hf)
  · intro p
    exact affineLift_fderiv_injective c L hL f (inclusion p)
      ((hf.contDiffAt (hU.mem_nhds (hDU p.property))).differentiableAt (by simp)) (hreg p)
  · exact affineLift_injOn c L hL f closedD2 hinj

end KnotHolonomy.Geometry.StandardDiskSpaceImmersion
