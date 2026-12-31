import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarExtensionCutoff

/-! Extend a genuinely smooth real collar function to the actual complement
with the proved strict radial support margin. No tube inverse regularity
outside its actual domain or boundedness near the deleted knot is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Filter Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- Actual cutoff extension of a real function defined on the inner source. -/
def extendCollarScalar (K : Representative) (Q : Source → ℝ) (x : Complement K) : ℝ := by
  classical
  exact if x ∈ collarExtensionDomain K then
    collarExtensionCutoff K (tubeInverse K x).2 * Q (tubeInverse K x) else 0

theorem extendCollarScalar_eq_inside (K : Representative) (Q : Source → ℝ) {x : Complement K}
    (hx : x ∈ collarExtensionDomain K) :
    extendCollarScalar K Q x = collarExtensionCutoff K (tubeInverse K x).2 * Q (tubeInverse K x) := by
  simp only [extendCollarScalar, hx, ↓reduceIte]

theorem extendCollarScalar_eq_zero (K : Representative) (Q : Source → ℝ) {x : Complement K}
    (hx : x ∉ collarExtensionDomain K) : extendCollarScalar K Q x = 0 := by
  simp only [extendCollarScalar, hx, ↓reduceIte]

/-- The genuine support-control margin makes the extension zero near the edge. -/
theorem extendCollarScalar_zero_outside_region (K : Representative) (Q : Source → ℝ)
    {x : Complement K} (hx : x ∉ collarExtensionRegion K) : extendCollarScalar K Q x = 0 := by
  by_cases hd : x ∈ collarExtensionDomain K
  · rw [extendCollarScalar_eq_inside K Q hd, collarExtensionCutoff_zero_outside_region K hd.1 hx, zero_mul]
  · exact extendCollarScalar_eq_zero K Q hd

/-- Global native smoothness follows from genuine inverse-tube smoothness
inside and an actual identically zero germ outside the strict support region. -/
theorem extendCollarScalar_contMDiff (K : Representative) (Q : Source → ℝ)
    (hQ : ContMDiffOn sourceModel 𝓘(ℝ, ℝ) ∞ Q (collarSourceDomain (innerRadius K))) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (extendCollarScalar K Q) := by
  intro x
  by_cases hx : x ∈ collarExtensionDomain K
  · have hi := tubeInverse_contMDiffAt K hx.1
    have hq := ((hQ _ (tubeInverse_mem_collarSourceDomain K hx)).contMDiffAt
      ((collarSourceDomain_isOpen (innerRadius K)).mem_nhds
        (tubeInverse_mem_collarSourceDomain K hx))).comp x hi
    have hc := (collarExtensionCutoff_contDiff K).contDiffAt.contMDiffAt.comp x
      (contMDiffAt_snd.comp x hi)
    apply (hc.mul hq).congr_of_eventuallyEq
    filter_upwards [(collarExtensionDomain_isOpen K).mem_nhds hx] with y hy
    exact extendCollarScalar_eq_inside K Q hy
  · have hc : x ∉ collarExtensionRegion K := fun h => hx (collarExtensionRegion_subset_domain K h)
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(collarExtensionRegion_isClosed K).isOpen_compl.mem_nhds hc] with y hy
    exact extendCollarScalar_zero_outside_region K Q hy

/-- The real normalizer is unchanged on a genuine smaller collar. -/
theorem extendCollarScalar_near (K : Representative) (Q : Source → ℝ) {x : Complement K}
    (hx : x ∈ puncturedTube K) (hr : ‖(tubeInverse K x).2‖ ≤ collarExtensionInnerRadius K) :
    extendCollarScalar K Q x = Q (tubeInverse K x) := by
  have hd : x ∈ collarExtensionDomain K :=
    ⟨hx, hr.trans_lt (collarExtensionInnerRadius_lt_inner K)⟩
  rw [extendCollarScalar_eq_inside K Q hd, collarExtensionCutoff_one K hr, one_mul]

/-- The exact near-collar equality uses the actual forward and inverse tube maps. -/
theorem extendCollarScalar_tube (K : Representative) (Q : Source → ℝ)
    (x : collarSourceOpen (innerRadius K)) (hx : ‖x.val.2‖ ≤ collarExtensionInnerRadius K) :
    extendCollarScalar K Q (collarTubeMap K x) = Q x.val := by
  have ht : collarTubeMap K x ∈ puncturedTube K :=
    nativeTubeParam_mem_puncturedTube K (collarTubeInclusion K x)
  have hi : tubeInverse K (collarTubeMap K x) = x.val :=
    tubeInverse_nativeTubeParam K (collarTubeInclusion K x)
  rw [extendCollarScalar_near K Q ht (by simpa only [hi] using hx), hi]

end KnotHolonomy.Dots.Development.FlatCorrespondence
