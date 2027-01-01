import KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalMapBundle

/-!
Actual surface product-end metric on the original completed Surface d.
The original Circle, original seam time including zero, actual knot speed,
angular longitude covector and the original G surface structure are kept.
This source is frozen and unexecuted. It does not modify the frozen normal
metric74 owner, old normal metric or normal-map realization.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeNormalFullSurfaceIntegrability
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamSurfacePreimage
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndLocalInverse
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryBackgroundMetric
open KnotHolonomy.ContractRevision20261025.NativeLiteralConePositiveTensor
open KnotHolonomy.ContractRevision20261025.NativeOpenMetricPatch
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndAgreement
open KnotHolonomy.ContractRevision20261026.NativeActualNormalEndParameterRegularity

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeam_immersion,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeam_openEmbedding,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeam_mfderiv_bijective,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeam_isLocalDiffeomorphAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamHomeomorph,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamHomeomorph_source,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamHomeomorph_target,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamHomeomorph_symm_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamOpen,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamCoordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamImagePoint,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamCoordinates_imagePoint,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamImagePoint_coordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamImagePoint_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamCoordinates_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamDiffeomorph,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamCoordinates_mfderiv_injective,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceEndBoundary,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceEndBoundary_val_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualClosedSurfaceEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualClosedSurfaceEnd_eq_range,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualClosedSurfaceEnd_isClosed,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualClosedSurfaceEnd_subset_seam,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamOpen_disjoint,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.exists_actualSurfaceEndMetricCutoff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamTimeInclusion_mfderiv,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSourceLongitudeForm,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSourceTimeForm,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSourceMetricTensor,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSourceMetricTensor_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSourceMetricTensor_symmetric,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSourceMetricTensor_positive,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSourceLongitudeVelocity_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSourceTimeVelocity_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSourceMetricTensor_quadratic_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamMetricTensor,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamMetricTensor_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamMetricTensor_symmetric,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamMetricTensor_positive,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamMetricTensor_quadratic_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamMetricTensor_polarization,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamMetricTensor_coefficients_smooth,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamMetric,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.actualSurfaceSeamMetric_pullback,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric.exists_actualWholeSurfaceProductEndMetric
  ] do
    if env.contains name then
      throwError "Actual surface product-end metric declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric

variable {K : Representative} {d : ImmersedDisk K}

theorem actualSurfaceSeam_immersion (G : Geometry d) (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    IsImmersion surfaceEndModel (𝓡 2) ∞ (originalSurfaceSeam (d := d) side) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  cases side
  · exact G.innerSurfaceSeam_immersion
  · exact G.outerSurfaceSeam_immersion

theorem actualSurfaceSeam_openEmbedding (G : Geometry d) (side : Bool) :
    IsOpenEmbedding (originalSurfaceSeam (d := d) side) := by
  cases side
  · exact G.innerSurfaceSeam_openEmbedding
  · exact G.outerSurfaceSeam_openEmbedding

/-- Same actual derivative; the two-dimensional model dimension is literal. -/
theorem actualSurfaceSeam_mfderiv_bijective (G : Geometry d) (side : Bool)
    (p : Circle × SeamTime d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Bijective (mfderiv surfaceEndModel (𝓡 2) (originalSurfaceSeam (d := d) side) p) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hi := (actualSurfaceSeam_immersion G side).mfderiv_injective (by simp) p
  have hdim : Module.finrank ℝ (TangentSpace surfaceEndModel p) =
      Module.finrank ℝ (TangentSpace (𝓡 2) (originalSurfaceSeam (d := d) side p)) := by
    change Module.finrank ℝ (Model 1 × ℝ) = Module.finrank ℝ (Model 2)
    simp [Model, Module.finrank_prod]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

theorem actualSurfaceSeam_isLocalDiffeomorphAt (G : Geometry d) (side : Bool)
    (p : Circle × SeamTime d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    IsLocalDiffeomorphAt surfaceEndModel (𝓡 2) ∞ (originalSurfaceSeam (d := d) side) p := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : ChartedSpace (Model 1 × ℝ) (Circle × SeamTime d) :=
    inferInstanceAs (ChartedSpace (ModelProd (Model 1) ℝ) (Circle × SeamTime d))
  letI nativeSurfaceSeamManifold : IsManifold surfaceEndModel ∞ (Circle × SeamTime d) :=
    IsManifold.prod Circle (SeamTime d)
  have hmodel : surfaceEndModel = 𝓘(ℝ, Model 1 × ℝ) := modelWithCornersSelf_prod.symm
  letI : IsManifold 𝓘(ℝ, Model 1 × ℝ) ∞ (Circle × SeamTime d) := by
    rw [← hmodel]
    exact nativeSurfaceSeamManifold
  have hs : ContMDiff 𝓘(ℝ, Model 1 × ℝ) (𝓡 2) ∞ (originalSurfaceSeam (d := d) side) := by
    simpa only [hmodel] using originalSurfaceSeam_smooth G side
  have hb : Bijective
      (mfderiv 𝓘(ℝ, Model 1 × ℝ) (𝓡 2) (originalSurfaceSeam (d := d) side) p) := by
    have h := actualSurfaceSeam_mfderiv_bijective G side p
    rw [hmodel] at h
    exact h
  rw [hmodel]
  exact local_inverse_of_actual_derivative _ hs p hb

def actualSurfaceSeamHomeomorph (G : Geometry d) (side : Bool) :
    OpenPartialHomeomorph (Circle × SeamTime d) (Surface d) := by
  letI : Nonempty (Circle × SeamTime d) := ⟨(Circle.exp 0, seamTimeOfEndTime d endTimeZero)⟩
  exact (actualSurfaceSeam_openEmbedding G side).toOpenPartialHomeomorph
    (originalSurfaceSeam (d := d) side)

theorem actualSurfaceSeamHomeomorph_source (G : Geometry d) (side : Bool) :
    (actualSurfaceSeamHomeomorph G side).source = univ := rfl

theorem actualSurfaceSeamHomeomorph_target (G : Geometry d) (side : Bool) :
    (actualSurfaceSeamHomeomorph G side).target = range (originalSurfaceSeam (d := d) side) := by
  change originalSurfaceSeam (d := d) side '' univ = range (originalSurfaceSeam (d := d) side)
  exact image_univ

/-- The actual inverse is smooth on its entire original seam image by
agreement with the existing qualified actual-manifold inverse theorem. -/
theorem actualSurfaceSeamHomeomorph_symm_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) surfaceEndModel ∞ (actualSurfaceSeamHomeomorph G side).symm
      (actualSurfaceSeamHomeomorph G side).target := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro y hy
  let H := actualSurfaceSeamHomeomorph G side
  let h := actualSurfaceSeam_isLocalDiffeomorphAt G side (H.symm y)
  have hT : originalSurfaceSeam (d := d) side (H.symm y) = y := H.right_inv hy
  have hi : ContMDiffAt (𝓡 2) surfaceEndModel ∞ h.localInverse y :=
    (congrArg (fun p : Surface d => ContMDiffAt (𝓡 2) surfaceEndModel ∞ h.localInverse p)
      hT).mp h.contMDiffAt_localInverse
  have hH : ContinuousAt H.symm y :=
    H.continuousOn_symm.continuousAt (H.open_target.mem_nhds hy)
  have hn : ∀ᶠ z in 𝓝 y, H.symm z ∈ h.localInverse.target :=
    hH.preimage_mem_nhds (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)
  have he : H.symm =ᶠ[𝓝 y] h.localInverse := by
    filter_upwards [hn, H.open_target.mem_nhds hy] with z hz ht
    have hzT : originalSurfaceSeam (d := d) side (H.symm z) = z := H.right_inv ht
    have hl := h.localInverse_left_inv hz
    rw [hzT] at hl
    exact hl.symm
  exact (hi.congr_of_eventuallyEq he).contMDiffWithinAt

def actualSurfaceSeamOpen (G : Geometry d) (side : Bool) : TopologicalSpace.Opens (Surface d) :=
  ⟨range (originalSurfaceSeam (d := d) side), (actualSurfaceSeam_openEmbedding G side).isOpen_range⟩

def actualSurfaceSeamCoordinates (G : Geometry d) (side : Bool) :
    actualSurfaceSeamOpen G side → Circle × SeamTime d :=
  fun q => (actualSurfaceSeamHomeomorph G side).symm q.val

def actualSurfaceSeamImagePoint (G : Geometry d) (side : Bool) :
    Circle × SeamTime d → actualSurfaceSeamOpen G side :=
  fun p => ⟨originalSurfaceSeam (d := d) side p, ⟨p, rfl⟩⟩

theorem actualSurfaceSeamCoordinates_imagePoint (G : Geometry d) (side : Bool)
    (p : Circle × SeamTime d) :
    actualSurfaceSeamCoordinates G side (actualSurfaceSeamImagePoint G side p) = p :=
  (actualSurfaceSeamHomeomorph G side).left_inv (mem_univ p)

theorem actualSurfaceSeamImagePoint_coordinates (G : Geometry d) (side : Bool)
    (q : actualSurfaceSeamOpen G side) :
    actualSurfaceSeamImagePoint G side (actualSurfaceSeamCoordinates G side q) = q := by
  apply Subtype.ext
  exact (actualSurfaceSeamHomeomorph G side).right_inv
    (by rw [actualSurfaceSeamHomeomorph_target]; exact q.property)

theorem actualSurfaceSeamImagePoint_contMDiff (G : Geometry d) (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiff surfaceEndModel (𝓡 2) ∞ (actualSurfaceSeamImagePoint G side) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (ContMDiff.subtypeVal_comp_iff (I := surfaceEndModel) (I' := 𝓡 2)
    (actualSurfaceSeamOpen G side) (actualSurfaceSeamImagePoint G side)).mp
      (originalSurfaceSeam_smooth G side)

theorem actualSurfaceSeamCoordinates_contMDiff (G : Geometry d) (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiff (𝓡 2) surfaceEndModel ∞ (actualSurfaceSeamCoordinates G side) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (actualSurfaceSeamHomeomorph_symm_contMDiffOn G side).comp_contMDiff
    (contMDiff_subtype_val (I := 𝓡 2) (U := actualSurfaceSeamOpen G side) (n := ∞))
    (fun q => by rw [actualSurfaceSeamHomeomorph_target]; exact q.property)

def actualSurfaceSeamDiffeomorph (G : Geometry d) (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Diffeomorph surfaceEndModel (𝓡 2) (Circle × SeamTime d) (actualSurfaceSeamOpen G side) ∞ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact
    { toFun := actualSurfaceSeamImagePoint G side
      invFun := actualSurfaceSeamCoordinates G side
      left_inv := actualSurfaceSeamCoordinates_imagePoint G side
      right_inv := actualSurfaceSeamImagePoint_coordinates G side
      contMDiff_toFun := actualSurfaceSeamImagePoint_contMDiff G side
      contMDiff_invFun := actualSurfaceSeamCoordinates_contMDiff G side }

theorem actualSurfaceSeamCoordinates_mfderiv_injective (G : Geometry d) (side : Bool)
    (q : actualSurfaceSeamOpen G side) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Injective (mfderiv (𝓡 2) surfaceEndModel (actualSurfaceSeamCoordinates G side) q) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (((actualSurfaceSeamDiffeomorph G side).symm.isLocalDiffeomorph q).isInvertible_mfderiv
    (by simp)).injective

/-- Literal original source-boundary maps, without a choice of new end base. -/
def actualSurfaceEndBoundary (d : ImmersedDisk K) : Bool → Circle → SourceBoundary d
  | true => outerSourceBoundary d
  | false => innerSourceBoundary d

theorem actualSurfaceEndBoundary_val_continuous (d : ImmersedDisk K) (side : Bool) :
    Continuous (fun c => (actualSurfaceEndBoundary d side c).val) := by
  cases side
  · exact (innerSourceCircle_smooth d).continuous
  · exact (outerSourceCircle_smooth d).continuous

/-- The original closed surface end, including its actual zero seam. -/
def actualClosedSurfaceEnd (d : ImmersedDisk K) (side : Bool) : Set (Surface d) :=
  attachCollapse (SourceBoundary d) ⁻¹' range (fun c => (actualSurfaceEndBoundary d side c).val)

theorem actualClosedSurfaceEnd_eq_range (d : ImmersedDisk K) (side : Bool) :
    actualClosedSurfaceEnd d side =
      range (fun p : Circle × EndTime => originalEndSurfacePoint d side p.1 p.2) := by
  cases side
  · exact attachCollapse_preimage_boundary_range (SourceBoundary d) (innerSourceBoundary d)
  · exact attachCollapse_preimage_boundary_range (SourceBoundary d) (outerSourceBoundary d)

theorem actualClosedSurfaceEnd_isClosed (d : ImmersedDisk K) (side : Bool) :
    IsClosed (actualClosedSurfaceEnd d side) := by
  have hc : IsCompact (range (fun c => (actualSurfaceEndBoundary d side c).val)) :=
    isCompact_range (actualSurfaceEndBoundary_val_continuous d side)
  exact hc.isClosed.preimage (attachCollapse_continuous (SourceBoundary d))

theorem actualClosedSurfaceEnd_subset_seam (G : Geometry d) (side : Bool) :
    actualClosedSurfaceEnd d side ⊆ actualSurfaceSeamOpen G side := by
  rw [actualClosedSurfaceEnd_eq_range]
  rintro p ⟨⟨c, t⟩, rfl⟩
  exact ⟨(c, seamTimeOfEndTime d t), originalSurfaceSeam_nonnegative_time G side c t⟩

theorem actualSurfaceSeamOpen_disjoint (G : Geometry d) :
    Disjoint (actualSurfaceSeamOpen G true : Set (Surface d)) (actualSurfaceSeamOpen G false) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨a, ha⟩ ⟨b, hb⟩
  have hsame : originalSeamMap d true (endKnot (K := K) true a.1, a.2) =
      originalSeamMap d false (endKnot (K := K) false b.1, b.2) := by
    rw [← originalSurfaceSeam_surfaceMap d true a.1 a.2,
      ← originalSurfaceSeam_surfaceMap d false b.1 b.2, ha, hb]
  exact Set.disjoint_left.mp (originalSeam_ranges_disjoint d)
    ⟨(endKnot (K := K) true a.1, a.2), rfl⟩
    ⟨(endKnot (K := K) false b.1, b.2), hsame.symm⟩

/-- The cutoff keeps every original nonnegative end point, including zero,
and has closed support in the actual original whole surface seam. -/
theorem exists_actualSurfaceEndMetricCutoff (G : Geometry d) (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∃ χ : C^∞⟮𝓡 2, Surface d; 𝓘(ℝ), ℝ⟯,
      (∀ p, χ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ (c : Circle) (t : EndTime), χ (originalEndSurfacePoint d side c t) = 1) ∧
      tsupport (χ : Surface d → ℝ) ⊆ actualSurfaceSeamOpen G side := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI : LocallyCompactSpace (Surface d) := ChartedSpace.locallyCompactSpace (Model 2) (Surface d)
  letI : SigmaCompactSpace (Surface d) := inferInstance
  letI : NormalSpace (Surface d) := inferInstance
  have hd : Disjoint (actualSurfaceSeamOpen G side : Set (Surface d))ᶜ
      (actualClosedSurfaceEnd d side) := by
    exact Set.disjoint_left.mpr (fun p hp hq => hp (actualClosedSurfaceEnd_subset_seam G side hq))
  obtain ⟨χ, h0, h1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 2)
    (actualSurfaceSeamOpen G side).isOpen.isClosed_compl
    (actualClosedSurfaceEnd_isClosed d side) hd (n := (⊤ : ℕ∞))
  refine ⟨χ, hχ, ?_, ?_⟩
  · intro c t
    apply h1.self_of_nhdsSet
    rw [actualClosedSurfaceEnd_eq_range]
    exact ⟨(c, t), rfl⟩
  · intro p hp
    by_contra hn
    have hz : (χ : Surface d → ℝ) =ᶠ[𝓝 p] 0 :=
      h0.filter_mono (nhds_le_nhdsSet hn)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hp

/-- The actual time inclusion has the identity derivative in its literal
one-dimensional open-subtype chart. This does not replace the time model. -/
theorem actualSurfaceSeamTimeInclusion_mfderiv (t : SeamTime d) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : SeamTime d → ℝ) t =
      ContinuousLinearMap.id ℝ ℝ := by
  have hchart : (extChartAt 𝓘(ℝ) t : SeamTime d → ℝ) = Subtype.val := rfl
  rw [← hchart]
  exact mfderiv_extChartAt_self

def actualSurfaceSourceLongitudeForm (p : Circle × SeamTime d) :
    TangentSpace surfaceEndModel p →L[ℝ] ℝ :=
  (tubeLongitudeForm p.1).comp (ContinuousLinearMap.fst ℝ _ _)

def actualSurfaceSourceTimeForm (p : Circle × SeamTime d) :
    TangentSpace surfaceEndModel p →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ _ _

/-- The original speed-squared longitude pairing plus the literal time
pairing. Neither the source knot nor either coordinate is rescaled. -/
def actualSurfaceSourceMetricTensor (side : Bool) (p : Circle × SeamTime d) :
    TangentSpace surfaceEndModel p →L[ℝ] TangentSpace surfaceEndModel p →L[ℝ] ℝ :=
  (tubeLongitudinalSpeed (endKnot (K := K) side) p.1 ^ 2) •
    (actualSurfaceSourceLongitudeForm p).smulRight (actualSurfaceSourceLongitudeForm p) +
    (actualSurfaceSourceTimeForm p).smulRight (actualSurfaceSourceTimeForm p)

theorem actualSurfaceSourceMetricTensor_apply (side : Bool) (p : Circle × SeamTime d)
    (u v : TangentSpace surfaceEndModel p) :
    actualSurfaceSourceMetricTensor side p u v =
      tubeLongitudinalSpeed (endKnot (K := K) side) p.1 ^ 2 *
        tubeLongitudeForm p.1 u.1 * tubeLongitudeForm p.1 v.1 + u.2 * v.2 := by
  change tubeLongitudinalSpeed (endKnot (K := K) side) p.1 ^ 2 *
    (tubeLongitudeForm p.1 u.1 * tubeLongitudeForm p.1 v.1) + u.2 * v.2 = _
  ring

theorem actualSurfaceSourceMetricTensor_symmetric (side : Bool) (p : Circle × SeamTime d)
    (u v : TangentSpace surfaceEndModel p) :
    actualSurfaceSourceMetricTensor side p u v = actualSurfaceSourceMetricTensor side p v u := by
  simp only [actualSurfaceSourceMetricTensor_apply]
  ring

theorem actualSurfaceSourceMetricTensor_positive (side : Bool) (p : Circle × SeamTime d)
    (u : TangentSpace surfaceEndModel p) (hu : u ≠ 0) :
    0 < actualSurfaceSourceMetricTensor side p u u := by
  rw [actualSurfaceSourceMetricTensor_apply]
  have hs := tubeLongitudinalSpeed_pos (endKnot (K := K) side) p.1
  have hlong := mul_nonneg
    (sq_nonneg (tubeLongitudinalSpeed (endKnot (K := K) side) p.1))
    (sq_nonneg (tubeLongitudeForm p.1 u.1))
  have htime := sq_nonneg u.2
  by_contra hn
  have hz : tubeLongitudinalSpeed (endKnot (K := K) side) p.1 ^ 2 *
      (tubeLongitudeForm p.1 u.1) ^ 2 = 0 := by nlinarith
  have hl : tubeLongitudeForm p.1 u.1 = 0 := by
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hs.ne'))
  have ht : u.2 = 0 := by nlinarith
  exact hu (Prod.ext ((tubeLongitudeForm_eq_zero_iff p.1 u.1).mp hl) ht)

theorem actualSurfaceSourceLongitudeVelocity_contMDiff :
    ContMDiff surfaceEndModel.tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle surfaceEndModel (Circle × SeamTime d) =>
        tubeLongitudeForm z.proj.1 z.2.1) := by
  have hf : ContMDiff surfaceEndModel (𝓡 1) ∞
      (Prod.fst : Circle × SeamTime d → Circle) := contMDiff_fst
  have h := tubeLongitudeForm_contMDiff.comp (hf.contMDiff_tangentMap (by simp))
  convert h using 1
  funext z
  simp only [Function.comp_def, tangentMap, mfderiv_fst]
  rfl

/-- Joint smoothness of the actual time velocity is obtained from the
actual tangent map of the original time projection, not from a fiberwise
linear map alone. -/
theorem actualSurfaceSourceTimeVelocity_contMDiff :
    ContMDiff surfaceEndModel.tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle surfaceEndModel (Circle × SeamTime d) => z.2.2) := by
  let f : Circle × SeamTime d → ℝ := fun p => p.2.val
  have hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : SeamTime d → ℝ) :=
    contMDiff_subtype_val
  have hf : ContMDiff surfaceEndModel 𝓘(ℝ) ∞ f := hv.comp contMDiff_snd
  have hsnd : ContMDiff surfaceEndModel 𝓘(ℝ) ∞
      (Prod.snd : Circle × SeamTime d → SeamTime d) := contMDiff_snd
  have hd (p : Circle × SeamTime d) : mfderiv surfaceEndModel 𝓘(ℝ) f p =
      ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 1) p.1) ℝ := by
    change mfderiv surfaceEndModel 𝓘(ℝ)
      ((Subtype.val : SeamTime d → ℝ) ∘ Prod.snd) p = _
    rw [mfderiv_comp p ((hv p.2).mdifferentiableAt (by simp))
      ((hsnd p).mdifferentiableAt (by simp)),
      actualSurfaceSeamTimeInclusion_mfderiv, mfderiv_snd]
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have h := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).comp
    (hf.contMDiff_tangentMap (by simp))
  convert h using 1
  funext z
  simp only [Function.comp_def, tangentMap, hd]
  rfl

theorem actualSurfaceSourceMetricTensor_quadratic_contMDiff (side : Bool) :
    ContMDiff surfaceEndModel.tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle surfaceEndModel (Circle × SeamTime d) =>
        actualSurfaceSourceMetricTensor side z.proj z.2 z.2) := by
  have hb : ContMDiff surfaceEndModel.tangent surfaceEndModel ∞
      (fun z : TangentBundle surfaceEndModel (Circle × SeamTime d) => z.proj) :=
    contMDiff_proj _
  have hs := (tubeSpeedSquared_contMDiff (endKnot (K := K) side)).comp
    (contMDiff_fst.comp hb)
  have hl := actualSurfaceSourceLongitudeVelocity_contMDiff (d := d)
  have ht := actualSurfaceSourceTimeVelocity_contMDiff (d := d)
  have h := ((hs.mul hl).mul hl).add (ht.mul ht)
  convert h using 1
  funext z
  exact actualSurfaceSourceMetricTensor_apply side z.proj z.2 z.2

/-- Pull the actual source pairing back by the actual smooth inverse of
the same whole surface seam. -/
def actualSurfaceSeamMetricTensor (G : Geometry d) (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (q : actualSurfaceSeamOpen G side) →
      TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun q => finiteDimensionalBilinearPullback
    (actualSurfaceSourceMetricTensor side (actualSurfaceSeamCoordinates G side q))
    (mfderiv (𝓡 2) surfaceEndModel (actualSurfaceSeamCoordinates G side) q)

theorem actualSurfaceSeamMetricTensor_apply (G : Geometry d) (side : Bool)
    (q : actualSurfaceSeamOpen G side) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : TangentSpace (𝓡 2) q,
      actualSurfaceSeamMetricTensor G side q u v =
        actualSurfaceSourceMetricTensor side (actualSurfaceSeamCoordinates G side q)
          (mfderiv (𝓡 2) surfaceEndModel (actualSurfaceSeamCoordinates G side) q u)
          (mfderiv (𝓡 2) surfaceEndModel (actualSurfaceSeamCoordinates G side) q v) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  rfl

theorem actualSurfaceSeamMetricTensor_symmetric (G : Geometry d) (side : Bool)
    (q : actualSurfaceSeamOpen G side) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : TangentSpace (𝓡 2) q,
      actualSurfaceSeamMetricTensor G side q u v =
        actualSurfaceSeamMetricTensor G side q v u := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  rw [actualSurfaceSeamMetricTensor_apply, actualSurfaceSeamMetricTensor_apply]
  exact actualSurfaceSourceMetricTensor_symmetric _ _ _ _

theorem actualSurfaceSeamMetricTensor_positive (G : Geometry d) (side : Bool)
    (q : actualSurfaceSeamOpen G side) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u : TangentSpace (𝓡 2) q, u ≠ 0 → 0 < actualSurfaceSeamMetricTensor G side q u u := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u hu
  rw [actualSurfaceSeamMetricTensor_apply]
  apply actualSurfaceSourceMetricTensor_positive
  intro hz
  apply hu
  apply actualSurfaceSeamCoordinates_mfderiv_injective G side q
  simpa only [map_zero] using hz

theorem actualSurfaceSeamMetricTensor_quadratic_contMDiff (G : Geometry d) (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiff (𝓡 2).tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle (𝓡 2) (actualSurfaceSeamOpen G side) =>
        actualSurfaceSeamMetricTensor G side z.proj z.2 z.2) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let f : actualSurfaceSeamOpen G side → Circle × SeamTime d :=
    actualSurfaceSeamCoordinates G side
  let q : TangentBundle surfaceEndModel (Circle × SeamTime d) → ℝ :=
    fun z => actualSurfaceSourceMetricTensor side z.proj z.2 z.2
  have hf : ContMDiff (𝓡 2) surfaceEndModel ∞ f :=
    actualSurfaceSeamCoordinates_contMDiff G side
  have hT : ContMDiff (𝓡 2).tangent surfaceEndModel.tangent ∞
      (tangentMap (𝓡 2) surfaceEndModel f) :=
    hf.contMDiff_tangentMap (by simp)
  have hq : ContMDiff surfaceEndModel.tangent 𝓘(ℝ) ∞ q :=
    actualSurfaceSourceMetricTensor_quadratic_contMDiff (d := d) side
  have h : ContMDiff (𝓡 2).tangent 𝓘(ℝ) ∞
      (q ∘ tangentMap (𝓡 2) surfaceEndModel f) := hq.comp hT
  have he : (fun z : TangentBundle (𝓡 2) (actualSurfaceSeamOpen G side) =>
      actualSurfaceSeamMetricTensor G side z.proj z.2 z.2) =
      q ∘ tangentMap (𝓡 2) surfaceEndModel f := by
    funext z
    exact actualSurfaceSeamMetricTensor_apply G side z.proj z.2 z.2
  rw [he]
  exact h

theorem actualSurfaceSeamMetricTensor_polarization (G : Geometry d) (side : Bool)
    (q : actualSurfaceSeamOpen G side) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : TangentSpace (𝓡 2) q,
      actualSurfaceSeamMetricTensor G side q u v =
        (actualSurfaceSeamMetricTensor G side q (u + v) (u + v) -
          actualSurfaceSeamMetricTensor G side q u u -
          actualSurfaceSeamMetricTensor G side q v v) / 2 := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  have hs := actualSurfaceSeamMetricTensor_symmetric G side q u v
  simp only [map_add, add_apply]
  linarith

theorem actualSurfaceSeamMetricTensor_coefficients_smooth (G : Geometry d) (side : Bool)
    (a : actualSurfaceSeamOpen G side) (i j : Fin 2) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContDiffOn ℝ ∞
      (fun x : Model 2 => actualSurfaceSeamMetricTensor G side ((extChartAt (𝓡 2) a).symm x)
        (chartFrame a x i) (chartFrame a x j)) (extChartAt (𝓡 2) a).target := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hc (w : Model 2) : ContDiffOn ℝ ∞
      (fun x : Model 2 => actualSurfaceSeamMetricTensor G side ((extChartAt (𝓡 2) a).symm x)
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) (extChartAt (𝓡 2) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) (extChartAt (𝓡 2) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)))
      (extChartAt (𝓡 2) a).target :=
    ((actualSurfaceSeamMetricTensor_quadratic_contMDiff G side).comp_contMDiffOn
      (BoundaryConeMetric.chartPushVector_contMDiffOn a w)).contDiffOn
  have h := (((hc (EuclideanSpace.basisFun (Fin 2) ℝ i +
      EuclideanSpace.basisFun (Fin 2) ℝ j)).sub
      (hc (EuclideanSpace.basisFun (Fin 2) ℝ i))).sub
      (hc (EuclideanSpace.basisFun (Fin 2) ℝ j))).div_const 2
  apply h.congr
  intro x _
  simpa only [chartFrame, map_add, add_apply] using
    (actualSurfaceSeamMetricTensor_polarization G side ((extChartAt (𝓡 2) a).symm x)
      (chartFrame a x i) (chartFrame a x j))

def actualSurfaceSeamMetric (G : Geometry d) (side : Bool) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    SmoothMetric (n := 2) (actualSurfaceSeamOpen G side) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact
    { tensor := actualSurfaceSeamMetricTensor G side
      symmetric := actualSurfaceSeamMetricTensor_symmetric G side
      positive := actualSurfaceSeamMetricTensor_positive G side
      coefficients_smooth := actualSurfaceSeamMetricTensor_coefficients_smooth G side }

/-- The original whole-seam parametrization pulls the constructed local
metric back to the exact source tensor, with the actual derivative. -/
theorem actualSurfaceSeamMetric_pullback (G : Geometry d) (side : Bool)
    (p : Circle × SeamTime d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : TangentSpace surfaceEndModel p,
      (actualSurfaceSeamMetric G side).tensor (actualSurfaceSeamImagePoint G side p)
        (mfderiv surfaceEndModel (𝓡 2) (actualSurfaceSeamImagePoint G side) p u)
        (mfderiv surfaceEndModel (𝓡 2) (actualSurfaceSeamImagePoint G side) p v) =
        actualSurfaceSourceMetricTensor side p u v := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  have hmap : actualSurfaceSeamCoordinates G side ∘ actualSurfaceSeamImagePoint G side =
      (id : Circle × SeamTime d → Circle × SeamTime d) := by
    funext p
    exact actualSurfaceSeamCoordinates_imagePoint G side p
  have hd := mfderiv_comp p
    ((actualSurfaceSeamCoordinates_contMDiff G side
      (actualSurfaceSeamImagePoint G side p)).mdifferentiableAt (by simp))
    ((actualSurfaceSeamImagePoint_contMDiff G side p).mdifferentiableAt (by simp))
  rw [hmap, mfderiv_id] at hd
  have hu := DFunLike.congr_fun hd u
  have hv := DFunLike.congr_fun hd v
  change u = mfderiv (𝓡 2) surfaceEndModel (actualSurfaceSeamCoordinates G side)
    (actualSurfaceSeamImagePoint G side p)
    (mfderiv surfaceEndModel (𝓡 2) (actualSurfaceSeamImagePoint G side) p u) at hu
  change v = mfderiv (𝓡 2) surfaceEndModel (actualSurfaceSeamCoordinates G side)
    (actualSurfaceSeamImagePoint G side p)
    (mfderiv surfaceEndModel (𝓡 2) (actualSurfaceSeamImagePoint G side) p v) at hv
  change actualSurfaceSourceMetricTensor side
    (actualSurfaceSeamCoordinates G side (actualSurfaceSeamImagePoint G side p)) _ _ = _
  rw [← hu, ← hv, actualSurfaceSeamCoordinates_imagePoint]

/-- Constructed on the SAME original Surface d, with actual quadratic
smoothness and exact product pairing on BOTH complete original ends.
The time parameter is every EndTime, including zero. The knot speed is
the original speed and is not replaced by one. The basepoint equality
with the original surface end is the proved literal seam equality.
This is the tangential surface metric supplier; the ambient cone/product,
relative normal connection and full MetricData are separate obligations. -/
theorem exists_actualWholeSurfaceProductEndMetric (G : Geometry d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∃ g : SmoothMetric (n := 2) (Surface d),
      ContMDiff (𝓡 2).tangent 𝓘(ℝ) ∞
        (fun z : TangentBundle (𝓡 2) (Surface d) => g.tensor z.proj z.2 z.2) ∧
      ∀ (side : Bool) (c : Circle) (t : EndTime)
        (u v : TangentSpace surfaceEndModel (c, seamTimeOfEndTime d t)),
        g.tensor (originalEndSurfacePoint d side c t)
          (mfderiv surfaceEndModel (𝓡 2) (originalSurfaceSeam (d := d) side)
            (c, seamTimeOfEndTime d t) u)
          (mfderiv surfaceEndModel (𝓡 2) (originalSurfaceSeam (d := d) side)
            (c, seamTimeOfEndTime d t) v) =
          tubeLongitudinalSpeed (endKnot (K := K) side) c ^ 2 *
            tubeLongitudeForm c u.1 * tubeLongitudeForm c v.1 + u.2 * v.2 := by
  classical
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI : LocallyCompactSpace (Surface d) :=
    ChartedSpace.locallyCompactSpace (Model 2) (Surface d)
  letI : SigmaCompactSpace (Surface d) := inferInstance
  obtain ⟨rho, hrho⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ
    (fun a : Surface d => (extChartAt (𝓡 2) a).source)
    (fun a => isOpen_extChartAt_source a)
    (show (univ : Set (Surface d)) ⊆ ⋃ a : Surface d, (extChartAt (𝓡 2) a).source from by
      intro p _
      exact mem_iUnion_of_mem p (mem_extChartAt_source p))
  let bg : SmoothMetric (n := 2) (Surface d) := partitionSmoothMetric rho hrho
  have hbg : ContMDiff (𝓡 2).tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle (𝓡 2) (Surface d) => bg.tensor z.proj z.2 z.2) :=
    partitionMetricTensor_quadratic_contMDiff rho hrho
  have hc : ∀ side : Bool, ∃ χ : Surface d → ℝ,
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞ χ ∧
      (∀ p, χ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ (c : Circle) (t : EndTime), χ (originalEndSurfacePoint d side c t) = 1) ∧
      tsupport χ ⊆ actualSurfaceSeamOpen G side := by
    intro side
    obtain ⟨χ, hχ, hone, hsupp⟩ := exists_actualSurfaceEndMetricCutoff G side
    exact ⟨χ, χ.contMDiff, hχ, hone, hsupp⟩
  choose χ hχ hbound hone hsupp using hc
  let gs (side : Bool) := actualSurfaceSeamMetric G side
  have hgs (side : Bool) : ContMDiff (𝓡 2).tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle (𝓡 2) (actualSurfaceSeamOpen G side) =>
        (gs side).tensor z.proj z.2 z.2) :=
    actualSurfaceSeamMetricTensor_quadratic_contMDiff G side
  let innerMetric : SmoothMetric (n := 2) (Surface d) :=
    patchedOpenSmoothMetric (actualSurfaceSeamOpen G false) (gs false) bg
      (hgs false) hbg (χ false) (hχ false) (hbound false) (hsupp false)
  have hinner : ContMDiff (𝓡 2).tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle (𝓡 2) (Surface d) => innerMetric.tensor z.proj z.2 z.2) :=
    patchedOpenMetricTensor_quadratic_contMDiff
      (actualSurfaceSeamOpen G false) (gs false) bg
      (hgs false) hbg (χ false) (hχ false) (hsupp false)
  let g : SmoothMetric (n := 2) (Surface d) :=
    patchedOpenSmoothMetric (actualSurfaceSeamOpen G true) (gs true) innerMetric
      (hgs true) hinner (χ true) (hχ true) (hbound true) (hsupp true)
  have hg : ContMDiff (𝓡 2).tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle (𝓡 2) (Surface d) => g.tensor z.proj z.2 z.2) :=
    patchedOpenMetricTensor_quadratic_contMDiff
      (actualSurfaceSeamOpen G true) (gs true) innerMetric
      (hgs true) hinner (χ true) (hχ true) (hsupp true)
  have hrestriction (side : Bool) (q : actualSurfaceSeamOpen G side)
      (hq : χ side q.val = 1) (u v : TangentSpace (𝓡 2) q) :
      g.tensor q.val
        (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : actualSurfaceSeamOpen G side → Surface d) q u)
        (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : actualSurfaceSeamOpen G side → Surface d) q v) =
        (gs side).tensor q u v := by
    cases side with
    | false =>
        have hz : χ true q.val = 0 := by
          by_contra hn
          have htrue : q.val ∈ actualSurfaceSeamOpen G true :=
            hsupp true (subset_closure (mem_support.mpr hn))
          exact Set.disjoint_left.mp (actualSurfaceSeamOpen_disjoint G) htrue q.property
        change patchedOpenMetricTensor (actualSurfaceSeamOpen G true) (gs true)
          innerMetric (χ true) q.val _ _ = _
        rw [patchedOpenMetricTensor_apply_of_weight_zero _ _ _ _ q.val hz]
        exact patchedOpenMetricTensor_inclusion_pullback
          (actualSurfaceSeamOpen G false) (gs false) bg (χ false) q hq u v
    | true =>
        exact patchedOpenMetricTensor_inclusion_pullback
          (actualSurfaceSeamOpen G true) (gs true) innerMetric (χ true) q hq u v
  refine ⟨g, hg, ?_⟩
  intro side c t u v
  let p : Circle × SeamTime d := (c, seamTimeOfEndTime d t)
  let image := actualSurfaceSeamImagePoint G side
  have hmap : (Subtype.val : actualSurfaceSeamOpen G side → Surface d) ∘ image =
      originalSurfaceSeam (d := d) side := rfl
  have hpoint : (image p).val = originalEndSurfacePoint d side c t :=
    originalSurfaceSeam_nonnegative_time G side c t
  have hweight : χ side (image p).val = 1 := by
    rw [hpoint]
    exact hone side c t
  have hd := mfderiv_comp p
    (((contMDiff_subtype_val (I := 𝓡 2) (U := actualSurfaceSeamOpen G side)
      (n := ∞)) (image p)).mdifferentiableAt (by simp))
    ((actualSurfaceSeamImagePoint_contMDiff G side p).mdifferentiableAt (by simp))
  rw [hmap] at hd
  have hu := DFunLike.congr_fun hd u
  have hv := DFunLike.congr_fun hd v
  change mfderiv surfaceEndModel (𝓡 2) (originalSurfaceSeam (d := d) side) p u =
    mfderiv (𝓡 2) (𝓡 2) (Subtype.val : actualSurfaceSeamOpen G side → Surface d) (image p)
      (mfderiv surfaceEndModel (𝓡 2) image p u) at hu
  change mfderiv surfaceEndModel (𝓡 2) (originalSurfaceSeam (d := d) side) p v =
    mfderiv (𝓡 2) (𝓡 2) (Subtype.val : actualSurfaceSeamOpen G side → Surface d) (image p)
      (mfderiv surfaceEndModel (𝓡 2) image p v) at hv
  have h := hrestriction side (image p) hweight
    (mfderiv surfaceEndModel (𝓡 2) image p u)
    (mfderiv surfaceEndModel (𝓡 2) image p v)
  rw [← hu, ← hv, hpoint] at h
  exact h.trans ((actualSurfaceSeamMetric_pullback G side p u v).trans
    (actualSurfaceSourceMetricTensor_apply side p u v))

end KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric
end
