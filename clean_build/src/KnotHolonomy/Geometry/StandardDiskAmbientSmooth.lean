import KnotHolonomy.Geometry.StandardDiskManifold
import KnotHolonomy.Geometry.NeighborhoodImmersedDisk
import KnotHolonomy.Geometry.CollaredSliceDisk
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ImmersionDiff
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Actual ambient restriction to the named intrinsic standard disk

The literal shared closed-disk carrier and frozen named atlas are unchanged.
The inclusion and its genuine differential, including at boundary points,
connect ambient C∞ maps/regularity to intrinsic ones. No converse extension
existence or classical genus classification is assumed.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.StandardDiskAmbientSmooth
open KnotHolonomy.Dots.SharedGeometry StandardDiskManifold
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace

/-- The literal inclusion of the unchanged shared disk into its ambient plane. -/
def inclusion : Disk → E2 := Subtype.val

@[simp] theorem inclusion_apply (p : Disk) : inclusion p = (p : E2) := rfl

theorem inclusion_continuous : Continuous inclusion := continuous_subtype_val

theorem actualChart_mem_atlas (a : AtlasIndex) : actualChart a ∈ atlas HalfSpace Disk := ⟨a, rfl⟩

/-- Intrinsic smoothness is proved from the actual chart inverses, including boundary charts. -/
theorem inclusion_contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E2) ∞ inclusion := by
  intro p
  let a := selectedIndex p
  have hp : p ∈ (actualChart a).source := selectedIndex_mem_source p
  have hc : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (actualChart a) (actualChart a).source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (actualChart_mem_atlas a))
  have hcomp : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E2) ∞
      ((fun x : HalfSpace => ((actualChart a).symm x : E2)) ∘ actualChart a)
      (actualChart a).source :=
    (actualChart_symm_ambient_contMDiffOn a).comp hc (actualChart a).mapsTo
  have hloc : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E2) ∞ inclusion (actualChart a).source := by
    apply hcomp.congr
    intro y hy
    exact congrArg Subtype.val ((actualChart a).left_inv hy).symm
  exact hloc.contMDiffAt ((actualChart a).open_source.mem_nhds hp)

/-- The ambient chart extension is an actual within-smooth local left inverse of the inclusion. -/
theorem chart_forward_derivative_factorization (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (actualChart a) p =
      (mfderivWithin 𝓘(ℝ, E2) (𝓡∂ 2) (actualAmbientForward a)
        (actualAmbientForwardDomain a) (inclusion p)).comp
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) inclusion p) := by
  have hn := (actualChart a).open_source.mem_nhds hp
  have hg : MDifferentiableWithinAt 𝓘(ℝ, E2) (𝓡∂ 2) (actualAmbientForward a)
      (actualAmbientForwardDomain a) (inclusion p) :=
    (actualAmbientForward_contMDiffOn a _ (actualChart_source_ambient a p hp)).mdifferentiableWithinAt
      (by simp)
  have hf : MDifferentiableWithinAt (𝓡∂ 2) 𝓘(ℝ, E2) inclusion (actualChart a).source p :=
    (inclusion_contMDiff p).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt
  have hchain := mfderivWithin_comp p hg hf
    (fun y hy => actualChart_source_ambient a y hy)
    ((actualChart a).open_source.uniqueMDiffWithinAt hp)
  have heq : (actualChart a : Disk → HalfSpace) =ᶠ[𝓝 p] actualAmbientForward a ∘ inclusion :=
    Filter.eventually_of_mem hn (fun y hy => actualChart_ambient_formula a y hy)
  have hderiv := heq.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓡∂ 2)
  have hderiv' : mfderiv (𝓡∂ 2) (𝓡∂ 2) (actualChart a) p =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (actualAmbientForward a ∘ inclusion) p := by
    ext v
    exact congrArg (fun L : TangentSpace (𝓡∂ 2) p →L[ℝ] TangentSpace (𝓡∂ 2) (actualChart a p) => L v) hderiv
  rw [mfderivWithin_of_mem_nhds hn, mfderivWithin_of_mem_nhds hn] at hchain
  exact hderiv'.trans hchain

/-- The genuine differential of the actual inclusion is injective at every point, including boundary. -/
theorem inclusion_mfderiv_injective (p : Disk) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) inclusion p) := by
  let a := selectedIndex p
  have hp : p ∈ (actualChart a).source := selectedIndex_mem_source p
  have hc := (mdifferentiable_of_mem_atlas (I := 𝓡∂ 2) (actualChart_mem_atlas a)).mfderiv_injective hp
  rw [chart_forward_derivative_factorization a p hp] at hc
  intro v w h
  apply hc
  exact congrArg (mfderivWithin 𝓘(ℝ, E2) (𝓡∂ 2) (actualAmbientForward a)
    (actualAmbientForwardDomain a) (inclusion p)) h

/-- The genuine ambient-valued inclusion differential, using the canonical normed-space tangent identification. -/
def inclusionDerivative (p : Disk) : TangentSpace (𝓡∂ 2) p →L[ℝ] E2 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (inclusion p)).toContinuousLinearMap.comp
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) inclusion p)

theorem inclusionDerivative_bijective (p : Disk) : Function.Bijective (inclusionDerivative p) := by
  have hi : Function.Injective (inclusionDerivative p) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (inclusion p)).injective.comp (inclusion_mfderiv_injective p)
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- Actual tangent coordinates from the proved bijective inclusion differential, not an arbitrary model-space identification. -/
def inclusionTangent (p : Disk) : TangentSpace (𝓡∂ 2) p ≃L[ℝ] E2 :=
  let e : TangentSpace (𝓡∂ 2) p ≃ₗ[ℝ] E2 :=
    LinearEquiv.ofBijective (inclusionDerivative p).toLinearMap (inclusionDerivative_bijective p)
  e.toContinuousLinearEquiv

@[simp] theorem inclusionTangent_toContinuousLinearMap (p : Disk) :
    (inclusionTangent p).toContinuousLinearMap = inclusionDerivative p :=
  rfl


/-- Exact computation of the actual inclusion differential in the actual selected extended chart. -/
theorem inclusionDerivative_eq_chart (p : Disk) :
    inclusionDerivative p = fderivWithin ℝ
      (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, E2) p inclusion) (range (𝓡∂ 2))
        (extChartAt (𝓡∂ 2) p p) := by
  exact (inclusion_contMDiff p).mdifferentiableAt (by simp) |>.mvfderiv

/-- Restriction of an actual ambient map to the unchanged shared closed disk. -/
def restriction (f : E2 → E4) : Disk → E4 := f ∘ inclusion

@[simp] theorem restriction_apply (f : E2 → E4) (p : Disk) : restriction f p = f (p : E2) := rfl

/-- Actual open-neighborhood smoothness gives actual ambient smoothness at every disk point. -/
theorem ambient_contDiffAt (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (p : Disk) :
    ContDiffAt ℝ ∞ f (inclusion p) := (hf _ (hDU p.property)).contDiffAt (hU.mem_nhds (hDU p.property))

/-- Genuine open-neighborhood ambient C∞ regularity restricts to intrinsic C∞ regularity. -/
theorem restriction_contMDiff (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ (restriction f) :=
  fun p => (ambient_contDiffAt f U hU hDU hf p).contMDiffAt.comp p (inclusion_contMDiff p)

/-- Actual ambient-valued intrinsic differential under the canonical Euclidean target tangent identification. -/
def restrictionDerivative (f : E2 → E4) (p : Disk) : TangentSpace (𝓡∂ 2) p →L[ℝ] E4 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (restriction f p)).toContinuousLinearMap.comp
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (restriction f) p)

/-- Exact actual ambient-to-intrinsic chain rule, including boundary points. -/
theorem restrictionDerivative_eq (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (p : Disk) :
    restrictionDerivative f p = (fderiv ℝ f (inclusion p)).comp (inclusionDerivative p) := by
  have hg := (ambient_contDiffAt f U hU hDU hf p).contMDiffAt.mdifferentiableAt (by simp)
  have hi := (inclusion_contMDiff p).mdifferentiableAt (by simp)
  unfold restrictionDerivative restriction
  rw [mfderiv_comp p hg hi, mfderiv_eq_fderiv]
  ext v
  rfl

/-- The actual mfderiv itself, with the canonical target tangent identification explicit. -/
theorem restriction_mfderiv_eq (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (p : Disk) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (restriction f) p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (restriction f p)).symm.toContinuousLinearMap.comp
        ((fderiv ℝ f (inclusion p)).comp (inclusionTangent p).toContinuousLinearMap) := by
  rw [inclusionTangent_toContinuousLinearMap, ← restrictionDerivative_eq f U hU hDU hf p]
  ext v
  rfl

/-- Ambient and intrinsic injective-differential regularity agree on the actual disk. -/
theorem restrictionDerivative_injective_iff (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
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
theorem restriction_mfderiv_injective_iff (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (p : Disk) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (restriction f) p) ↔
      Function.Injective (fderiv ℝ f (inclusion p)) := by
  rw [← restrictionDerivative_injective_iff f U hU hDU hf p]
  constructor
  · intro hi
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (restriction f p)).injective.comp hi
  · intro hi v w h
    apply hi
    exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (restriction f p)) h

/-- Actual rank two follows from actual ambient regularity and the proved differential bridge. -/
theorem restriction_rank_two (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (p : Disk)
    (hreg : Function.Injective (fderiv ℝ f (inclusion p))) :
    Module.finrank ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (restriction f) p).range = 2 := by
  have hi := (restriction_mfderiv_injective_iff f U hU hDU hf p).mpr hreg
  change Module.finrank ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (restriction f) p).toLinearMap.range = 2
  rw [LinearMap.finrank_range_of_inj hi]
  exact tangent_dimension p

/-- Native differential immersion uses the actual split-differential criterion, not a normal-form assumption. -/
theorem restriction_isDiffImmersionAt (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (p : Disk)
    (hreg : Function.Injective (fderiv ℝ f (inclusion p))) :
    IsDiffImmersionAt (𝓡∂ 2) 𝓘(ℝ, E4) (restriction f) p :=
  IsDiffImmersionAt.of_injective_of_finiteDimensional
    ((restriction_mfderiv_injective_iff f U hU hDU hf p).mpr hreg)

open KnotHolonomy.Unknotting.KnotType NeighborhoodImmersedDisk

/-- The actual receiver on the same literal domain, without changing any ambient representative. -/
def intrinsicMap {K : Representative} (D : NeighborhoodProperImmersedDisk K) : Disk → E4 := restriction D.map

theorem intrinsicMap_contMDiff {K : Representative} (D : NeighborhoodProperImmersedDisk K) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ (intrinsicMap D) :=
  restriction_contMDiff D.map D.smoothDomain D.smoothDomain_open D.closedD2_subset D.smooth

theorem intrinsicMap_mfderiv_eq {K : Representative} (D : NeighborhoodProperImmersedDisk K) (p : Disk) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (intrinsicMap D) p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (intrinsicMap D p)).symm.toContinuousLinearMap.comp
        ((fderiv ℝ D.map (p : E2)).comp (inclusionTangent p).toContinuousLinearMap) :=
  restriction_mfderiv_eq D.map D.smoothDomain D.smoothDomain_open D.closedD2_subset D.smooth p

theorem intrinsicMap_regular {K : Representative} (D : NeighborhoodProperImmersedDisk K) (p : Disk) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (intrinsicMap D) p) :=
  (restriction_mfderiv_injective_iff D.map D.smoothDomain D.smoothDomain_open D.closedD2_subset D.smooth p).mpr
    (D.regular (p : E2) p.property)

theorem intrinsicMap_rank_two {K : Representative} (D : NeighborhoodProperImmersedDisk K) (p : Disk) :
    Module.finrank ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (intrinsicMap D) p).range = 2 :=
  restriction_rank_two D.map D.smoothDomain D.smoothDomain_open D.closedD2_subset D.smooth p
    (D.regular (p : E2) p.property)

theorem intrinsicMap_isDiffImmersionAt {K : Representative} (D : NeighborhoodProperImmersedDisk K) (p : Disk) :
    IsDiffImmersionAt (𝓡∂ 2) 𝓘(ℝ, E4) (intrinsicMap D) p :=
  IsDiffImmersionAt.of_injective_of_finiteDimensional (intrinsicMap_regular D p)

@[simp] theorem intrinsicMap_boundary {K : Representative} (D : NeighborhoodProperImmersedDisk K) (z : Circle) :
    intrinsicMap D (boundaryCircle z) = ambientKnot K z := D.boundary_eq z

/-- The actual outward radial tangent vector transported by the genuine inclusion differential. -/
def outwardVector (z : Circle) : TangentSpace (𝓡∂ 2) (boundaryCircle z) :=
  (inclusionTangent (boundaryCircle z)).symm (circlePoint z)

@[simp] theorem inclusionDerivative_outwardVector (z : Circle) :
    inclusionDerivative (boundaryCircle z) (outwardVector z) = circlePoint z :=
  (inclusionTangent (boundaryCircle z)).apply_symm_apply _

/-- Actual neatness is transferred along the actual outward radial tangent, with its positive sign preserved. -/
theorem intrinsicMap_neat {K : Representative} (D : NeighborhoodNeatImmersedDisk K) (z : Circle) :
    0 < ⟪ambientKnot K z,
      restrictionDerivative D.map (boundaryCircle z) (outwardVector z)⟫_ℝ := by
  rw [restrictionDerivative_eq D.map D.smoothDomain D.smoothDomain_open D.closedD2_subset D.smooth,
    ContinuousLinearMap.comp_apply, inclusionDerivative_outwardVector]
  exact D.neat z

/-- The actual inclusion is a topological embedding on the unchanged subtype carrier. -/
theorem inclusion_isEmbedding : IsEmbedding inclusion := IsEmbedding.subtypeVal

/-- Actual intrinsic C∞ and compactness turn proved actual disk injectivity into a topological embedding. -/
theorem restriction_isEmbedding_of_injOn (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (hinj : InjOn f closedD2) :
    IsEmbedding (restriction f) := by
  have hi : Function.Injective (restriction f) := fun p q hpq =>
    Subtype.ext (hinj p.property q.property hpq)
  exact ((restriction_contMDiff f U hU hDU hf).continuous.isClosedEmbedding hi).isEmbedding

/-- Zero actual double-image count supplies the actual injectivity proof from the frozen collared-disk helper. -/
theorem collared_zero_double_restriction_isEmbedding {K : Representative} (D : ImmersedDisk K)
    (hzero : doubleImages D.map = ∅) : IsEmbedding (restriction D.map) :=
  restriction_isEmbedding_of_injOn D.map univ isOpen_univ (subset_univ _) D.smooth.contDiffOn
    ((CollaredSliceDisk.doubleImages_eq_empty_iff_injOn D).mp hzero)

/-- A frozen neighborhood disk's proved global representative induces the very same intrinsic map and differential. -/
theorem exists_globalRepresentative_intrinsic {K : Representative} (D : NeighborhoodProperImmersedDisk K) :
    ∃ G : NeighborhoodProperImmersedDisk K, ContDiff ℝ ∞ G.map ∧ HasCompactSupport G.map ∧
      EqOn G.map D.map closedD2 ∧ EqOn (fderiv ℝ G.map) (fderiv ℝ D.map) closedD2 ∧
      intrinsicMap G = intrinsicMap D ∧
      (∀ p : Disk, mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (intrinsicMap G) p =
        mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (intrinsicMap D) p) ∧
      doubleImages G.map = doubleImages D.map ∧
      positiveDoubleImages G.map = positiveDoubleImages D.map := by
  obtain ⟨G, hG, hCompact, hEq, hDeriv, hDouble, hPositive⟩ := D.exists_globalRepresentative
  have hMap : intrinsicMap G = intrinsicMap D := funext (fun p => hEq p.property)
  refine ⟨G, hG, hCompact, hEq, hDeriv, hMap, ?_, hDouble, hPositive⟩
  intro p
  rw [hMap]
end KnotHolonomy.Geometry.StandardDiskAmbientSmooth
