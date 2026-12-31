import KnotHolonomy.Handoff20261011.BirthPeripheralCollarExactness
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarScalarExtension
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Extending the actual native collar section with the existing strict cutoff

The inverse is used smoothly only on the actual open extension domain.  The
scalar cutoff is exactly the already constructed collar extension of one.
Its support lies strictly inside that domain.  Mathlib's native vector-bundle
support theorem then extends the pulled-back section, with no global bundle
trivialization or boundedness assumption at the removed knot.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open scoped Manifold ContDiff
open Set Function Filter Topology Bundle Manifold

namespace KnotHolonomy.Handoff20261011.BirthNativeCollarExtension
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FlatCorrespondence
open BirthPeripheralCollarExactness
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
attribute [local instance] pullbackFlatFiber_addCommGroup pullbackFlatFiber_topologicalAddGroup
  pullbackFlatFiber_continuousSMul pullbackSourceTriv_memAtlas pullbackFlatTriv_memAtlas

/-- The actual inverse on its true domain, totalized by one existing collar point. -/
def collarInverse (K : Representative) (x : Complement K) : collarSourceOpen (innerRadius K) := by
  classical
  exact if hx : x ∈ collarExtensionDomain K then
    ⟨tubeInverse K x, tubeInverse_mem_collarSourceDomain K hx⟩
  else collarOpenCover (innerRadius K) (innerRadius_pos K) 0

/-- On the actual domain the totalization is the unchanged geometric inverse. -/
theorem collarInverse_val (K : Representative) {x : Complement K}
    (hx : x ∈ collarExtensionDomain K) : (collarInverse K x).val = tubeInverse K x := by
  simp only [collarInverse, hx, ↓reduceDIte]

/-- Smoothness is asserted only where the actual inverse is smooth. -/
theorem collarInverse_contMDiffAt (K : Representative) {x : Complement K}
    (hx : x ∈ collarExtensionDomain K) :
    ContMDiffAt (𝓡 3) sourceModel ∞ (collarInverse K) x := by
  apply (ContMDiffAt.subtypeVal_comp_iff (collarSourceOpen (innerRadius K)) _ x).mp
  apply (tubeInverse_contMDiffAt K hx.1).congr_of_eventuallyEq
  filter_upwards [(collarExtensionDomain_isOpen K).mem_nhds hx] with y hy
  exact collarInverse_val K hy

/-- The true collar map projects the actual inverse back to the same complement point. -/
theorem collarSmoothMap_inverse (K : Representative) {x : Complement K}
    (hx : x ∈ collarExtensionDomain K) : collarSmoothMap K (collarInverse K x) = x := by
  apply Subtype.ext
  change tubeMap K (collarInverse K x).val = (x : S3)
  rw [collarInverse_val K hx]
  exact tubeInverse_right_inv K hx.1

/-- The original collar point is recovered, using the original tubular inverse. -/
theorem collarInverse_collarSmoothMap (K : Representative)
    (z : collarSourceOpen (innerRadius K)) :
    collarInverse K (collarSmoothMap K z) = z := by
  have ht : collarSmoothMap K z ∈ puncturedTube K :=
    nativeTubeParam_mem_puncturedTube K (collarTubeInclusion K z)
  have hi : tubeInverse K (collarSmoothMap K z) = z.val :=
    tubeInverse_nativeTubeParam K (collarTubeInclusion K z)
  have hd : collarSmoothMap K z ∈ collarExtensionDomain K :=
    ⟨ht, by simpa only [Set.mem_setOf_eq, hi] using z.property.2⟩
  apply Subtype.ext
  rw [collarInverse_val K hd, hi]

/-- The exact existing scalar collar extension applied to the constant one. -/
def globalCollarCutoff (K : Representative) : Complement K → ℝ :=
  extendCollarScalar K (fun _ => 1)

theorem globalCollarCutoff_contMDiff (K : Representative) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (globalCollarCutoff K) :=
  extendCollarScalar_contMDiff K (fun _ => 1) contMDiffOn_const

/-- The closed support has a strict margin inside the genuine extension domain. -/
theorem globalCollarCutoff_tsupport_subset_domain (K : Representative) :
    tsupport (globalCollarCutoff K) ⊆ collarExtensionDomain K := by
  have hs : Function.support (globalCollarCutoff K) ⊆ collarExtensionRegion K := by
    intro x hx
    by_contra hn
    exact hx (extendCollarScalar_zero_outside_region K (fun _ => 1) hn)
  exact (closure_minimal hs (collarExtensionRegion_isClosed K)).trans
    (collarExtensionRegion_subset_domain K)

/-- The same cutoff is exactly one throughout the original smaller radial collar. -/
theorem globalCollarCutoff_one (K : Representative) {x : Complement K}
    (hx : x ∈ puncturedTube K)
    (hr : ‖(tubeInverse K x).2‖ ≤ collarExtensionInnerRadius K) :
    globalCollarCutoff K x = 1 :=
  extendCollarScalar_near K (fun _ => 1) hx hr

variable (K : Representative)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ (Complement K) F ι) [Z.IsContMDiff (𝓡 3) ∞]
  (σ : ContMDiffSection sourceModel F ∞
    ((collarSmoothMap K : collarSourceOpen (innerRadius K) → Complement K) *ᵖ Z.Fiber))

/-- Actual inverse pullback, totalized as a section of the same native bundle. -/
def inverseNativeCollarSection (x : Complement K) : Z.Fiber x :=
  show F from σ (collarInverse K x)

/-- Native coordinates agree because the actual base points agree on the true domain. -/
theorem inverseNativeCollarSection_coordinate (i : ι) {x : Complement K}
    (hx : x ∈ collarExtensionDomain K) :
    sectionCoordinate Z i (inverseNativeCollarSection K Z σ) x =
      pullbackSectionCoordinate (𝓡 3) sourceModel Z (collarSmoothMap K) i σ (collarInverse K x) := by
  simp only [sectionCoordinate_apply, pullbackSectionCoordinate_apply,
    collarSmoothMap_inverse K hx, inverseNativeCollarSection]

/-- The raw inverse section is genuinely smooth in native bundle charts on the actual domain. -/
theorem inverseNativeCollarSection_contMDiffAt {x : Complement K}
    (hx : x ∈ collarExtensionDomain K) :
    ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, inverseNativeCollarSection K Z σ y⟩ : Z.TotalSpace)) x := by
  let i := Z.indexAt x
  apply ((Z.localTriv i).contMDiffAt_section_iff (IB := 𝓡 3) (Z.mem_baseSet_at x)).mpr
  have hm : collarSmoothMap K (collarInverse K x) ∈ Z.baseSet i := by
    rw [collarSmoothMap_inverse K hx]
    exact Z.mem_baseSet_at x
  have hc := (((Z.localTriv i).pullback (collarSmoothMap K)).contMDiffAt_section_iff
    (IB := sourceModel) hm).mp (σ.contMDiff (collarInverse K x))
  have hh := hc.comp x (collarInverse_contMDiffAt K hx)
  apply hh.congr_of_eventuallyEq
  filter_upwards [(collarExtensionDomain_isOpen K).mem_nhds hx] with y hy
  exact inverseNativeCollarSection_coordinate K Z σ i hy

/-- The actual smooth section extends by the existing scalar cutoff and native bundle support theorem. -/
def extendNativeCollarSection : ContMDiffSection (𝓡 3) F ∞ Z.Fiber where
  toFun := globalCollarCutoff K • inverseNativeCollarSection K Z σ
  contMDiff_toFun := by
    apply (globalCollarCutoff_contMDiff K).contMDiffOn.smul_section_of_tsupport
      (collarExtensionDomain_isOpen K) (globalCollarCutoff_tsupport_subset_domain K)
    intro x hx
    exact (inverseNativeCollarSection_contMDiffAt K Z σ hx).contMDiffWithinAt

/-- On the smaller actual collar the extension retains the same native fiber value. -/
theorem extendNativeCollarSection_near {x : Complement K}
    (hx : x ∈ puncturedTube K)
    (hr : ‖(tubeInverse K x).2‖ ≤ collarExtensionInnerRadius K) :
    (show F from extendNativeCollarSection K Z σ x) = (show F from σ (collarInverse K x)) := by
  change globalCollarCutoff K x • (show F from σ (collarInverse K x)) = _
  rw [globalCollarCutoff_one K hx hr, one_smul]

/-- The extension pulls back to the original native collar primitive on the same smaller collar. -/
theorem extendNativeCollarSection_collar (z : collarSourceOpen (innerRadius K))
    (hz : ‖z.val.2‖ ≤ collarExtensionInnerRadius K) :
    extendNativeCollarSection K Z σ (collarSmoothMap K z) = σ z := by
  have ht : collarSmoothMap K z ∈ puncturedTube K :=
    nativeTubeParam_mem_puncturedTube K (collarTubeInclusion K z)
  have hi : tubeInverse K (collarSmoothMap K z) = z.val :=
    tubeInverse_nativeTubeParam K (collarTubeInclusion K z)
  change (show F from extendNativeCollarSection K Z σ (collarSmoothMap K z)) = (show F from σ z)
  rw [extendNativeCollarSection_near K Z σ ht (by simpa only [hi] using hz),
    collarInverse_collarSmoothMap K z]

end KnotHolonomy.Handoff20261011.BirthNativeCollarExtension
