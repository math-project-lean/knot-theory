import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarNativeDomain
import KnotHolonomy.Dots.Development.ReferenceConnection.TubeGeometry

/-! A genuine smaller radial cutoff for extending the actual collar normalizer.
It reuses the existing smooth radial profile at four times the normal vector,
leaving a strict margin inside the domain where that normalizer is smooth. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Filter Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

def collarExtensionInnerRadius (K : Representative) : ℝ := innerRadius K / 4
def collarExtensionOuterRadius (K : Representative) : ℝ := outerRadius K / 4

theorem collarExtensionInnerRadius_pos (K : Representative) : 0 < collarExtensionInnerRadius K :=
  div_pos (innerRadius_pos K) (by norm_num)

theorem collarExtensionOuterRadius_pos (K : Representative) : 0 < collarExtensionOuterRadius K :=
  div_pos (outerRadius_pos K) (by norm_num)

theorem collarExtensionInnerRadius_lt_inner (K : Representative) :
    collarExtensionInnerRadius K < innerRadius K := by
  dsimp [collarExtensionInnerRadius]
  linarith [innerRadius_pos K]

theorem collarExtensionOuterRadius_lt_inner (K : Representative) :
    collarExtensionOuterRadius K < innerRadius K := by
  dsimp [collarExtensionOuterRadius, outerRadius, innerRadius]
  linarith [tubeRadius_pos K]

/-- The existing actual smooth cutoff, evaluated at the scaled normal vector. -/
def collarExtensionCutoff (K : Representative) (z : E2) : ℝ := radialCutoff K ((4 : ℝ) • z)

theorem collarExtensionCutoff_contDiff (K : Representative) : ContDiff ℝ ∞ (collarExtensionCutoff K) :=
  (radialCutoff_contDiff K).comp (by fun_prop)

theorem collarExtensionCutoff_one (K : Representative) {z : E2}
    (hz : ‖z‖ ≤ collarExtensionInnerRadius K) : collarExtensionCutoff K z = 1 := by
  apply radialCutoff_eq_one K
  rw [norm_smul]
  norm_num
  dsimp [collarExtensionInnerRadius] at hz
  linarith

theorem collarExtensionCutoff_zero (K : Representative) {z : E2}
    (hz : collarExtensionOuterRadius K ≤ ‖z‖) : collarExtensionCutoff K z = 0 := by
  apply radialCutoff_eq_zero K
  rw [norm_smul]
  norm_num
  dsimp [collarExtensionOuterRadius] at hz
  linarith

/-- The actual portion of the complement corresponding to the inner source. -/
def collarExtensionDomain (K : Representative) : Set (Complement K) :=
  puncturedTube K ∩ {x | ‖(tubeInverse K x).2‖ < innerRadius K}

theorem collarExtensionDomain_isOpen (K : Representative) : IsOpen (collarExtensionDomain K) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hc := (tubeInverse_contMDiffAt K hx.1).continuousAt.snd.norm
  have hr : ∀ᶠ y in 𝓝 x, ‖(tubeInverse K y).2‖ < innerRadius K :=
    hc.eventually_lt continuousAt_const hx.2
  exact Filter.inter_mem ((puncturedTube_isOpen K).mem_nhds hx.1) hr

theorem tubeInverse_mem_collarSourceDomain (K : Representative) {x : Complement K}
    (hx : x ∈ collarExtensionDomain K) : tubeInverse K x ∈ collarSourceDomain (innerRadius K) :=
  ⟨tubeInverse_normal_ne_zero K hx.1, hx.2⟩

/-- Closed support-control region in the complement, obtained from an actual
smaller closed tube in S3. Compactness in the complement is not asserted. -/
def collarExtensionRegion (K : Representative) : Set (Complement K) :=
  ((↑) : Complement K → S3) ⁻¹' (tubeMap K '' closedRadialDomain (collarExtensionOuterRadius K))

theorem collarExtensionRegion_isClosed (K : Representative) : IsClosed (collarExtensionRegion K) :=
  (((closedRadialDomain_isCompact (collarExtensionOuterRadius K)).image
    (tubeMap_contMDiff K).continuous).isClosed).preimage continuous_subtype_val

theorem collarExtensionRegion_subset_domain (K : Representative) :
    collarExtensionRegion K ⊆ collarExtensionDomain K := by
  rintro x ⟨y, hy, he⟩
  have hyt : y ∈ (tubeDomainOpen K : Set Source) := by
    exact hy.trans_lt ((collarExtensionOuterRadius_lt_inner K).trans
      ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)))
  have hx : x ∈ puncturedTube K := by
    change (x : S3) ∈ (tubeImageOpen K : Set S3)
    rw [← he]
    exact (tubularHomeomorph K).map_source hyt
  have hi : tubeInverse K x = y := by
    change (tubularHomeomorph K).symm (x : S3) = y
    rw [← he]
    exact (tubularHomeomorph K).left_inv hyt
  refine ⟨hx, ?_⟩
  change ‖(tubeInverse K x).2‖ < innerRadius K
  rw [hi]
  exact hy.trans_lt (collarExtensionOuterRadius_lt_inner K)

/-- The cutoff vanishes before the normalizer's genuine smooth domain ends. -/
theorem collarExtensionCutoff_zero_outside_region (K : Representative) {x : Complement K}
    (hx : x ∈ puncturedTube K) (hc : x ∉ collarExtensionRegion K) :
    collarExtensionCutoff K (tubeInverse K x).2 = 0 := by
  apply collarExtensionCutoff_zero K
  by_contra h
  exact hc ⟨tubeInverse K x, (lt_of_not_ge h).le, tubeInverse_right_inv K hx⟩

end KnotHolonomy.Dots.Development.FlatCorrespondence
