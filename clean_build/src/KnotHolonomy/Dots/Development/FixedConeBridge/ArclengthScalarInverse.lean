import KnotHolonomy.Dots.Development.FixedConeBridge.ArclengthSingleCutoff

/-!
# Genuine inverse construction of compact arclength scalar cutoffs

A smooth compact scalar on the actual source, supported inside one genuine
arclength chart, gives a compact Schwartz scalar on Spatial.  The construction
first restricts to the chart target and then extends by zero; the periodic
global extension of the inverse angle map is never used outside that target.
The resulting scalar has exactly the original source value and source radius.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory TopologicalSpace
open scoped Manifold ContDiff InnerProductSpace SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotNormalTwoFrame
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection
open KnotHolonomy.Dots.Development.EuclideanDirac
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The actual target open set, before any extension beyond the chart. -/
def arclengthSpatialOpen (K : Representative) (c : Circle) : Opens Spatial :=
  ⟨(tubeArclengthSpatialChart K c).target,(tubeArclengthSpatialChart K c).open_target⟩

def arclengthSpatialScalarRestricted (K : Representative) (c : Circle)
    (f : Source → ℝ) (v : arclengthSpatialOpen K c) : ℝ :=
  f ((tubeArclengthSpatialChart K c).symm (v : Spatial))

/-- Inverse pullback only on the actual target, followed by genuine zero extension. -/
def arclengthSpatialScalar (K : Representative) (c : Circle) (f : Source → ℝ) : Spatial → ℝ :=
  Function.extend (Subtype.val : arclengthSpatialOpen K c → Spatial)
    (arclengthSpatialScalarRestricted K c f) 0

theorem arclengthSpatialScalar_apply (K : Representative) (c : Circle) (f : Source → ℝ)
    (v : Spatial) (hv : v ∈ (tubeArclengthSpatialChart K c).target) :
    arclengthSpatialScalar K c f v = f ((tubeArclengthSpatialChart K c).symm v) :=
  Subtype.val_injective.extend_apply _ _ (⟨v,hv⟩ : arclengthSpatialOpen K c)

theorem arclengthSpatialScalar_zero (K : Representative) (c : Circle) (f : Source → ℝ)
    (v : Spatial) (hv : v ∉ (tubeArclengthSpatialChart K c).target) :
    arclengthSpatialScalar K c f v = 0 := by
  apply Function.extend_apply'
  rintro ⟨w,rfl⟩
  exact hv w.property

theorem arclengthSpatialScalarRestricted_tsupport (K : Representative) (c : Circle)
    (f : Source → ℝ) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (tubeArclengthSpatialChart K c).source) :
    tsupport (arclengthSpatialScalarRestricted K c f) ⊆
      (Subtype.val : arclengthSpatialOpen K c → Spatial) ⁻¹'
        ((tubeArclengthSpatialChart K c) '' tsupport f) := by
  have hi : IsCompact ((tubeArclengthSpatialChart K c) '' tsupport f) :=
    hc.image_of_continuousOn ((tubeArclengthSpatialChart K c).continuousOn.mono hs)
  apply closure_minimal _ (hi.isClosed.preimage continuous_subtype_val)
  intro v hv
  exact ⟨(tubeArclengthSpatialChart K c).symm (v : Spatial), subset_tsupport f hv,
    (tubeArclengthSpatialChart K c).right_inv v.property⟩

theorem arclengthSpatialScalarRestricted_hasCompactSupport (K : Representative) (c : Circle)
    (f : Source → ℝ) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (tubeArclengthSpatialChart K c).source) :
    HasCompactSupport (arclengthSpatialScalarRestricted K c f) := by
  let S : Set Spatial := (tubeArclengthSpatialChart K c) '' tsupport f
  have hS : IsCompact S :=
    hc.image_of_continuousOn ((tubeArclengthSpatialChart K c).continuousOn.mono hs)
  have hsub : S ⊆ Set.range (Subtype.val : arclengthSpatialOpen K c → Spatial) := by
    rintro v ⟨x,hx,rfl⟩
    exact ⟨⟨_,(tubeArclengthSpatialChart K c).mapsTo (hs hx)⟩,rfl⟩
  have hp : IsCompact ((Subtype.val : arclengthSpatialOpen K c → Spatial) ⁻¹' S) :=
    (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff hsub).mpr hS
  exact HasCompactSupport.of_support_subset_isCompact hp
    ((subset_tsupport _).trans (arclengthSpatialScalarRestricted_tsupport K c f hc hs))

/-- Smoothness includes the actual target boundary and its zero exterior. -/
theorem arclengthSpatialScalar_contMDiff (K : Representative) (c : Circle)
    (f : Source → ℝ) (hf : ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ f)
    (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (tubeArclengthSpatialChart K c).source) :
    ContMDiff 𝓘(ℝ,Spatial) 𝓘(ℝ,ℝ) ∞ (arclengthSpatialScalar K c f) := by
  apply ContMDiff.extend_zero (arclengthSpatialScalarRestricted_hasCompactSupport K c f hc hs)
  exact hf.comp ((tubeArclengthSpatialChart_symm_contMDiff K c).comp contMDiff_subtype_val)

theorem arclengthSpatialScalar_hasCompactSupport (K : Representative) (c : Circle)
    (f : Source → ℝ) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (tubeArclengthSpatialChart K c).source) :
    HasCompactSupport (arclengthSpatialScalar K c f) :=
  (arclengthSpatialScalarRestricted_hasCompactSupport K c f hc hs).extend_zero continuous_subtype_val

/-- The entire topological support lies in the genuine chart image of the old support. -/
theorem arclengthSpatialScalar_tsupport (K : Representative) (c : Circle)
    (f : Source → ℝ) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (tubeArclengthSpatialChart K c).source) :
    tsupport (arclengthSpatialScalar K c f) ⊆
      (tubeArclengthSpatialChart K c) '' tsupport f := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ :=
    (arclengthSpatialScalarRestricted_hasCompactSupport K c f hc hs).tsupport_extend_zero_subset
      continuous_subtype_val hv
  exact arclengthSpatialScalarRestricted_tsupport K c f hc hs hw

theorem arclengthSpatialScalar_tsupport_target (K : Representative) (c : Circle)
    (f : Source → ℝ) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (tubeArclengthSpatialChart K c).source) :
    tsupport (arclengthSpatialScalar K c f) ⊆ (tubeArclengthSpatialChart K c).target := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := arclengthSpatialScalar_tsupport K c f hc hs hv
  exact (tubeArclengthSpatialChart K c).mapsTo (hs hx)

/-- The source-to-target-to-source construction recovers the literal original scalar. -/
theorem arclengthSourceScalar_spatialScalar (K : Representative) (c : Circle)
    (f : Source → ℝ) (hs : tsupport f ⊆ (tubeArclengthSpatialChart K c).source) :
    arclengthSourceScalar K c (arclengthSpatialScalar K c f) = f := by
  funext x
  by_cases hx : x ∈ (tubeArclengthSpatialChart K c).source
  · rw [arclengthSourceScalar_apply K c _ x hx,
      arclengthSpatialScalar_apply K c f _ ((tubeArclengthSpatialChart K c).mapsTo hx),
      (tubeArclengthSpatialChart K c).left_inv hx]
  · rw [arclengthSourceScalar_zero K c _ x hx]
    exact (notMem_support.mp (fun hh => hx (hs (subset_tsupport f hh)))).symm

/-- Compact smooth source data gives an actual Schwartz scalar, without an
additional decay or chart-extension hypothesis. -/
def arclengthSourceToSchwartz (K : Representative) (c : Circle)
    (f : Source → ℝ) (hf : ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ f)
    (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (tubeArclengthSpatialChart K c).source) : 𝓢(Spatial,ℝ) :=
  (arclengthSpatialScalar_hasCompactSupport K c f hc hs).toSchwartzMap
    (arclengthSpatialScalar_contMDiff K c f hf hc hs).contDiff

theorem arclengthSourceToSchwartz_hasCompactSupport (K : Representative) (c : Circle)
    (f : Source → ℝ) (hf : ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ f)
    (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (tubeArclengthSpatialChart K c).source) :
    HasCompactSupport (arclengthSourceToSchwartz K c f hf hc hs : Spatial → ℝ) :=
  arclengthSpatialScalar_hasCompactSupport K c f hc hs

theorem arclengthSourceToSchwartz_tsupport_target (K : Representative) (c : Circle)
    (f : Source → ℝ) (hf : ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ f)
    (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (tubeArclengthSpatialChart K c).source) :
    tsupport (arclengthSourceToSchwartz K c f hf hc hs) ⊆
      (tubeArclengthSpatialChart K c).target :=
  arclengthSpatialScalar_tsupport_target K c f hc hs

theorem arclengthSourceScalar_sourceToSchwartz (K : Representative) (c : Circle)
    (f : Source → ℝ) (hf : ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ f)
    (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (tubeArclengthSpatialChart K c).source) :
    arclengthSourceScalar K c (arclengthSourceToSchwartz K c f hf hc hs) = f :=
  arclengthSourceScalar_spatialScalar K c f hs

/-- The actual chart keeps the normal radius unchanged. -/
theorem arclengthSpatialChart_mem_region (K : Representative) (c : Circle) (R : ℝ)
    (x : Source) (hx : x ∈ (tubeArclengthSpatialChart K c).source) (hr : ‖x.2‖ < R) :
    tubeArclengthSpatialChart K c x ∈ tubeArclengthSpatialRegion K c R := by
  have ht := (tubeArclengthSpatialChart K c).mapsTo hx
  rw [tubeArclengthSpatialChart_target] at ht
  have he : arclengthSpatialCoordinates.symm (tubeArclengthSpatialChart K c x) =
      (tubeArclengthChart K c x.1,x.2) := by
    apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro i
      fin_cases i <;> rfl
  change arclengthSpatialCoordinates.symm (tubeArclengthSpatialChart K c x) ∈
    (tubeArclengthChart K c).target ×ˢ Metric.ball (0 : E2) R
  rw [he]
  exact ⟨ht, by simpa only [Metric.mem_ball,dist_zero_right] using hr⟩

/-- Source support with its genuine radius gives precisely the Spatial region
required by the proved original maximal-to-minimal cutoff consumer. -/
theorem arclengthSourceToSchwartz_tsupport_region (K : Representative) (c : Circle) (R : ℝ)
    (f : Source → ℝ) (hf : ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ f)
    (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (tubeArclengthSpatialChart K c).source)
    (hr : ∀ x ∈ tsupport f, ‖x.2‖ < R) :
    tsupport (arclengthSourceToSchwartz K c f hf hc hs) ⊆
      tubeArclengthSpatialRegion K c R := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := arclengthSpatialScalar_tsupport K c f hc hs hv
  exact arclengthSpatialChart_mem_region K c R x (hs hx) (hr x hx)

end KnotHolonomy.Dots.Development.FixedConeBridge
