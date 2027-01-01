import KnotHolonomy.ContractRevision20261026.NativeActualPreferredModelExtensionBundle
import KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndFlatConnectionBundle

/- Exact original non-import body 1. -/
section

/-!
Actual local cone tensors for the SAME T-gauged realization and the actual
whole-model extensions.  Every geometric overlap premise is supplied from
the concrete charts, their full off-axis transition, the actual surface
metric, and the separately constructed actual end-corrected connection.
The frozen old a0 extension is not overwritten or identified with this new
whole-model extension of the actual corrected coefficient.

The cone integer, original geodesic normal radius, plus sign of the
connection, full base Jacobian, and actual chart derivatives are retained.
No ambient MetricData, ConeNormalForm, product-end equality, support/closure,
or global ambient extension is concluded.  In particular the full geometric
end cover is not promoted to the pure-cone region of the patched end metric.
Frozen unexecuted candidate; the 65-root model-extension and 36-root
end-flat-connection parents are still pending. Geometry52, metric74 and
surface45 have genuine local strict receipts, without a candidate PASS claim.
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
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeActualSurfaceCoordinateDerivative
open NativeActualSurfaceOrientationCoefficient NativeActualNormalQuotientCoordinates
open NativeActualNormalizedNormalCharts NativeActualNormalQuotientBundle
open NativeActualNormalBundleCore NativeActualNormalChartGauge
open NativeActualNormalConnectionCocycle NativeNormalCurvatureTensor
open NativeNormalCutoffCovariance NativeCanonicalEndChart NativePositiveNormalTransition
open NativeNormalAngularCartan NativeConeMetricNormalBounds
open NativeLiteralConePositiveTensor NativeLiteralConeLocalMetric
open KnotHolonomy.ContractRevision20261026
open NativeActualPreferredModelExtension NativeActualPreferredBaseRestrictedNormalCharts
open NativeActualRelativeAdaptedNormalCharts NativeActualRelativeAdaptedNormalFrame
open NativeActualRelativeNormalChartTransitions
open NativeActualRelativeNormalConnectionPullback NativeActualRelativeNormalMetric
open NativeActualRelativeGaugedNormalCharts NativeActualRelativeGaugedNormalFrame
open NativeActualRelativeGaugedNormalTransition
open NativeActualRelativeEndFlatLocalConnection NativeActualRelativeEndFlatConnection
open NativeActualRelativeNormalEndAgreement

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualRelativeConnectionWholeModel,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualRelativeConnectionWholeModel_contDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualRelativeConnectionWholeModel_eq,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualRelativeConnectionWholeModel_fderiv,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredRestrictedNormalChart_relativeConnection,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredRestrictedNormalChart_relativeConnection_fderiv,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredRestrictedNormalChart_originalEnd_parallel,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualRelativeConnectionWholeModel_originalEnd_center_parallel,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualNormalProjection_eq_originalSplit,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualGaugedOverlap_axis,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualGaugedNormalTransition_coordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualGaugedTransition_components,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualGaugedTransition_germs,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualGaugedBaseTransition_paramDerivative,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualRadialCoefficient_eq_inner,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeTransition,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeTransition_eq_gauged,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredCone_base_covariance,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredCone_normal_covariance,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeTensor,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeTensorCLM,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeTensorCLM_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeTensor_symmetric,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeTensor_positive,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeTensor_quadratic_contDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeTensor_overlap,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredCone_cutoff_angular_overlap,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeInverseDerivative,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeInverseDerivative_injective,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeInverseDerivative_transition,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeAmbientTensor,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeAmbientTensor_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeAmbientTensor_symmetric,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeAmbientTensor_positive,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeAmbientTensor_overlap,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap.actualPreferredConeAmbientTensor_quadratic_contMDiffAt
  ] do
    if env.contains name then
      throwError "Actual preferred relative cone declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap

variable {K : Representative} {d : ImmersedDisk K}

/-- New whole-Model2 extension of the ACTUAL corrected coefficient. The
previous frozen old coefficient and its extension remain different defs. -/
def actualRelativeConnectionWholeModel (G : Geometry d) (s : Surface d) :
    Model 2 → Model 2 →L[ℝ] ℝ :=
  fun y => actualPreferredBaseCutoff G s y • actualRelativeEndCorrectedConnection G s y

theorem actualRelativeConnectionWholeModel_contDiff (G : Geometry d) (s : Surface d) :
    ContDiff ℝ ∞ (actualRelativeConnectionWholeModel G s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact actualPreferredBaseCutoff_smul_contDiff G s (actualRelativeEndCorrectedConnection G s)
    (actualRelativeEndCorrectedConnection_contDiffOn G s)

theorem actualRelativeConnectionWholeModel_eq (G : Geometry d) (s : Surface d)
    (y : Model 2) (hy : y ∈ actualPreferredBaseCore G s) :
    actualRelativeConnectionWholeModel G s y = actualRelativeEndCorrectedConnection G s y :=
  (actualPreferredBaseCutoff_smul_eventuallyEq G s (actualRelativeEndCorrectedConnection G s)
    y hy).self_of_nhds

theorem actualRelativeConnectionWholeModel_fderiv (G : Geometry d) (s : Surface d)
    (y : Model 2) (hy : y ∈ actualPreferredBaseCore G s) :
    fderiv ℝ (actualRelativeConnectionWholeModel G s) y =
      fderiv ℝ (actualRelativeEndCorrectedConnection G s) y :=
  actualPreferredBaseCutoff_smul_fderiv G s (actualRelativeEndCorrectedConnection G s) y hy

theorem actualPreferredRestrictedNormalChart_relativeConnection (G : Geometry d)
    (s : Surface d) (z : Model 4)
    (hz : z ∈ (actualPreferredRestrictedNormalChart G s).chart.source) :
    actualRelativeConnectionWholeModel G s (baseCoordinates z) =
      actualRelativeEndCorrectedConnection G s (baseCoordinates z) :=
  actualRelativeConnectionWholeModel_eq G s (baseCoordinates z)
    (actualPreferredRestrictedNormalChart_base_mem_core G s z hz)

theorem actualPreferredRestrictedNormalChart_relativeConnection_fderiv (G : Geometry d)
    (s : Surface d) (z : Model 4)
    (hz : z ∈ (actualPreferredRestrictedNormalChart G s).chart.source) :
    fderiv ℝ (actualRelativeConnectionWholeModel G s) (baseCoordinates z) =
      fderiv ℝ (actualRelativeEndCorrectedConnection G s) (baseCoordinates z) :=
  actualRelativeConnectionWholeModel_fderiv G s (baseCoordinates z)
    (actualPreferredRestrictedNormalChart_base_mem_core G s z hz)

/-- Every restricted chart which actually sees an original end surface
point retains its full original-end parallel equation after extension. -/
theorem actualPreferredRestrictedNormalChart_originalEnd_parallel (G : Geometry d)
    (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈
      (actualPreferredRestrictedNormalChart G s).chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    let y := fixedSurfaceChart G s (originalEndSurfacePoint d side c t)
    ∀ v w : Model 2,
      (fderiv ℝ (actualRelativeSeamChartMatrix G side s) y v) w +
        actualRelativeConnectionWholeModel G s y v •
          normalQuarterTurn (actualRelativeSeamChartMatrix G side s y w) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  dsimp only
  let p := originalEndSurfacePoint d side c t
  let C := actualPreferredRestrictedNormalChart G s
  have hu : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target :=
    actualPreferredRestrictedNormalChart_target_subset G s hp
  have hparts := (actualRelativeGaugedChart_surface_target_iff G s p).mp hu
  have hcore := actualPreferredRestrictedNormalChart_base_mem_core G s
    (C.chart.symm (surfaceMap d p)) (C.chart.map_target hp)
  have hbase : baseCoordinates (C.chart.symm (surfaceMap d p)) =
      fixedSurfaceChart G s p :=
    actualRelativeGaugedChart_surface_baseCoordinates G s p hu
  rw [hbase] at hcore
  intro v w
  rw [actualRelativeConnectionWholeModel_eq G s _ hcore]
  exact actualRelativeEndCorrectedConnection_originalEnd_parallel G side s c t
    hparts.1 hparts.2 v w

/-- At EVERY literal original end point the actual chart centered there
sees the corrected full parallel equation after whole-model extension.
Time zero and all original normal-vector/tangent quantifiers are retained. -/
theorem actualRelativeConnectionWholeModel_originalEnd_center_parallel (G : Geometry d)
    (side : Bool) (c : Circle) (t : EndTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    let p := originalEndSurfacePoint d side c t
    let y := actualPreferredBaseCenter G p
    ∀ v w : Model 2,
      (fderiv ℝ (actualRelativeSeamChartMatrix G side p) y v) w +
        actualRelativeConnectionWholeModel G p y v •
          normalQuarterTurn (actualRelativeSeamChartMatrix G side p y w) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  dsimp only
  let p := originalEndSurfacePoint d side c t
  intro v w
  rw [actualRelativeConnectionWholeModel_eq G p (actualPreferredBaseCenter G p)
    (actualPreferredBaseCenter_mem_core G p)]
  have hs : p ∈ normalizedBaseSet G p := givenNormalizedNormalCharts_cover G p
  have hb : p ∈ (fixedSurfaceChart G p).source := mem_extChartAt_source p
  exact actualRelativeEndCorrectedConnection_originalEnd_parallel G side p c t hs hb v w

theorem actualNormalProjection_eq_originalSplit (z : Model 4) :
    normalProjection z = (originalFourCoordinateSplit z).2 := by
  rw [originalFourCoordinateSplit_eq_orderedSplit]
  exact normalProjection_eq_coordinateSplit_snd z

/-- An actual off-axis overlap also contains its actual zero-fiber base.
This follows from the same quotient point in both bundle charts and the
zero section in the SAME realization, not from a fiber-saturated source. -/
theorem actualGaugedOverlap_axis (G : Geometry d) (s t : Surface d) (z : Model 4)
    (hz : z ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hzt : (actualRelativeGaugedNormalChart G s).chart z ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    axisCoordinates (baseCoordinates z) ∈ (actualRelativeGaugedNormalChart G s).chart.source ∧
      (actualRelativeGaugedNormalChart G s).chart (axisCoordinates (baseCoordinates z)) ∈
        (actualRelativeGaugedNormalChart G t).chart.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let Cs := (actualRelativeGaugedNormalChart G s).chart
  let Ct := (actualRelativeGaugedNormalChart G t).chart
  let w := Ct.symm (Cs z)
  let q := actualRelativeGaugedChartNormalPoint G s z
  have hw : w ∈ Ct.source := Ct.map_target hzt
  have ht := actualRelativeGaugedChartNormalPoint_mem_sources G t w hw
  have heq : actualRelativeGaugedChartNormalPoint G t w = q :=
    actualRelativeGaugedChart_overlap_normalPoint G s t z hz hzt
  have hqt : q ∈ (actualNormalBundleExtendedChart G t).source := by
    rw [← heq]
    exact ht.1
  have hbase : q.proj = (fixedSurfaceChart G s).symm (baseCoordinates z) := by
    rw [actualBaseCoordinates_eq_originalSplit]
    exact actualBundleChart_symm_proj G s _ hz.2.1
  have hs : baseCoordinates z ∈ preferredNormalBaseDomain G s := by
    rw [actualBaseCoordinates_eq_originalSplit]
    exact actualRelativeGaugedChart_source_base_mem_preferredDomain G s z hz
  refine ⟨(actualRelativeGaugedChart_axis_source_iff_preferredDomain G s _).mpr hs, ?_⟩
  rw [actualRelativeGaugedChart_axis_point G s _ hs]
  apply (actualRelativeGaugedChart_surface_target_iff G t _).mpr
  rw [← hbase]
  exact (actualBundleChart_source_iff G t q).mp hqt

/-- The normal transition at a genuine axis overlap is the actual normalized
quotient coordinate change at its literal original surface point. -/
theorem actualGaugedNormalTransition_coordinates (G : Geometry d) (s t : Surface d)
    (x : Model 2)
    (hx : axisCoordinates x ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hxt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates x) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) (v : Model 2) :
    normalTransition G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t) x v =
      normalizedCoordChange G s t ((fixedSurfaceChart G s).symm x) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let p := (fixedSurfaceChart G s).symm x
  have hb := (actualRelativeGaugedChart_axis_source_iff_preferredDomain G s x).mp hx
  have hs : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target := by
    rw [← actualRelativeGaugedChart_axis_point G s x hb]
    exact (actualRelativeGaugedNormalChart G s).chart.map_source hx
  have ht : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G t).chart.target := by
    rwa [actualRelativeGaugedChart_axis_point G s x hb] at hxt
  have hbase : baseCoordinates (surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p) =
      x := by
    rw [actualRelativeGaugedChart_surface_baseCoordinates G s p hs]
    exact (fixedSurfaceChart G s).right_inv hb.1
  have h := chartNormalQuotientChange_eq_original G (actualRelativeGaugedNormalChart G s)
    (actualRelativeGaugedNormalChart G t) p hs ht v
  rw [actualRelativeGaugedChart_quotientChange G s t p hs ht v, hbase] at h
  exact h.symm

/-- Both components of the full transition agree with the ORIGINAL
derivative-defined base/normal transitions, at each actual overlap point. -/
theorem actualGaugedTransition_components (G : Geometry d) (s t : Surface d) (z : Model 4)
    (hz : z ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hzt : (actualRelativeGaugedNormalChart G s).chart z ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    let F := fun y : Model 4 => (actualRelativeGaugedNormalChart G t).chart.symm
      ((actualRelativeGaugedNormalChart G s).chart y)
    baseCoordinates (F z) = baseTransition G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t) (baseCoordinates z) ∧
      normalProjection (F z) = normalTransition G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t) (baseCoordinates z) (normalProjection z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  dsimp only
  have haxis := actualGaugedOverlap_axis G s t z hz hzt
  have hfull := actualRelativeGaugedNormalChart_transition_coordinates G s t z hz hzt
  constructor
  · have h := congrArg (fun q : Model 2 × Model 2 => q.1) hfull
    rw [actualRelativeGaugedChart_baseTransition_preferred G s t (baseCoordinates z)
      haxis.1 haxis.2]
    simpa only [actualBaseCoordinates_eq_originalSplit, fixedSurfaceChart] using h
  · have h := congrArg (fun q : Model 2 × Model 2 => q.2) hfull
    rw [actualGaugedNormalTransition_coordinates G s t (baseCoordinates z)
      haxis.1 haxis.2 (normalProjection z)]
    simpa only [actualBaseCoordinates_eq_originalSplit,
      actualNormalProjection_eq_originalSplit, fixedSurfaceChart] using h

/-- Genuine germs on the actual open overlap; this is stronger than the
axis derivative identity alone and supplies the entire off-axis Jacobian. -/
theorem actualGaugedTransition_germs (G : Geometry d) (s t : Surface d) (z : Model 4)
    (hz : z ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hzt : (actualRelativeGaugedNormalChart G s).chart z ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    let F := fun y : Model 4 => (actualRelativeGaugedNormalChart G t).chart.symm
      ((actualRelativeGaugedNormalChart G s).chart y)
    let b := baseTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t)
    let g := normalTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t)
    ((fun y => baseCoordinates (F y)) =ᶠ[𝓝 z] (fun y => b (baseCoordinates y))) ∧
      ((fun y => normalProjection (F y)) =ᶠ[𝓝 z]
        (fun y => g (baseCoordinates y) (normalProjection y))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  dsimp only
  have hU := ((actualRelativeGaugedNormalChart G s).chart.trans
    (actualRelativeGaugedNormalChart G t).chart.symm).open_source.mem_nhds ⟨hz, hzt⟩
  constructor
  · filter_upwards [hU] with y hy
    exact (actualGaugedTransition_components G s t y hy.1 hy.2).1
  · filter_upwards [hU] with y hy
    exact (actualGaugedTransition_components G s t y hy.1 hy.2).2

/-- Full chain rule for the actual inverse surface charts, including their
canonical Model2 source tangent identification. No metric covariance is a
premise. The target remains the literal original surface tangent. -/
theorem actualGaugedBaseTransition_paramDerivative (G : Geometry d) (s t : Surface d)
    (x : Model 2)
    (hx : axisCoordinates x ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hxt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates x) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : Model 2,
      fixedSurfaceParamDerivative G t
          (baseTransition G (actualRelativeGaugedNormalChart G s)
            (actualRelativeGaugedNormalChart G t) x)
          (fderiv ℝ (baseTransition G (actualRelativeGaugedNormalChart G s)
            (actualRelativeGaugedNormalChart G t)) x v) =
        fixedSurfaceParamDerivative G s x v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro v
  let C := actualRelativeGaugedNormalChart G s
  let D := actualRelativeGaugedNormalChart G t
  let b := baseTransition G C D
  have htarget : b x ∈ preferredNormalBaseDomain G t :=
    (actualRelativeGaugedChart_axis_source_iff_preferredDomain G t (b x)).mp
      (baseTransition_overlap_source G C D x hx hxt)
  have hf := (fixedSurfaceInverse_smoothAt G t (b x) htarget.1).mdifferentiableAt (by simp)
  have hb : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ b x :=
    contMDiffAt_iff_contDiffAt.mpr (baseTransition_smoothAt G C D x hx hxt)
  have he : ((fixedSurfaceChart G t).symm ∘ b) =ᶠ[𝓝 x]
      (fixedSurfaceChart G s).symm := by
    filter_upwards [transition_overlap_eventually G C D x hx hxt] with y hy
    exact actualGaugedBaseTransition_inverse_point G s t y hy.1 hy.2
  have h := mfderiv_comp_apply x hf (hb.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  rw [he.mfderiv_eq, mfderiv_eq_fderiv] at h
  have hnorm := h.symm
  change fixedSurfaceParamDerivative G t (b x) (fderiv ℝ b x v) =
    fixedSurfaceParamDerivative G s x v at hnorm
  exact hnorm

/-- Literal original radial coefficient expressed by the same normal
Euclidean pairing, without changing the radius. -/
theorem actualRadialCoefficient_eq_inner (z v : Model 4) :
    radialCoefficient z v = inner ℝ (normalProjection z) (normalProjection v) /
      normalRadius z := by
  have hi : inner ℝ (normalProjection z) (normalProjection v) =
      z 2 * v 2 + z 3 * v 3 := by
    rw [original_normalProjection_eq z, original_normalProjection_eq v]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change v 2 * z 2 + v 3 * z 3 = z 2 * v 2 + z 3 * v 3
    ring
  rw [hi]
  rfl

/-- Literal transition of the actual base-restricted T charts. Restriction
does not replace either actual chart function or its derivative. -/
def actualPreferredConeTransition (G : Geometry d) (s t : Surface d) :
    Model 4 → Model 4 :=
  fun z => (actualPreferredRestrictedNormalChart G t).chart.symm
    ((actualPreferredRestrictedNormalChart G s).chart z)

theorem actualPreferredConeTransition_eq_gauged (G : Geometry d) (s t : Surface d) :
    actualPreferredConeTransition G s t =
      fun z => (actualRelativeGaugedNormalChart G t).chart.symm
        ((actualRelativeGaugedNormalChart G s).chart z) := rfl

/-- Covariance of the actual surface term follows from the same global
surface metric and the full actual inverse-chart chain rule. -/
theorem actualPreferredCone_base_covariance (G : Geometry d) (s t : Surface d)
    (z : Model 4) (hz : z ∈ (actualPreferredRestrictedNormalChart G s).chart.source)
    (hzt : (actualPreferredRestrictedNormalChart G s).chart z ∈
      (actualPreferredRestrictedNormalChart G t).chart.target) (u v : Model 4) :
    coneBaseTensor (actualPreferredWholeModelMetric G t)
        (actualPreferredConeTransition G s t z)
        (fderiv ℝ (actualPreferredConeTransition G s t) z u)
        (fderiv ℝ (actualPreferredConeTransition G s t) z v) =
      coneBaseTensor (actualPreferredWholeModelMetric G s) z u v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let C := actualRelativeGaugedNormalChart G s
  let D := actualRelativeGaugedNormalChart G t
  let F := actualPreferredConeTransition G s t
  let b := baseTransition G C D
  have hzs : z ∈ C.chart.source :=
    ((actualPreferredRestrictedNormalChart_source G s z).mp hz).1
  have hyt : C.chart z ∈ D.chart.target :=
    actualPreferredRestrictedNormalChart_target_subset G t hzt
  have hw : F z ∈ (actualPreferredRestrictedNormalChart G t).chart.source :=
    (actualPreferredRestrictedNormalChart G t).chart.map_target hzt
  have haxis := actualGaugedOverlap_axis G s t z hzs hyt
  have hbase : (fun y => baseCoordinates (F y)) =ᶠ[𝓝 z]
      (fun y => b (baseCoordinates y)) :=
    (actualGaugedTransition_germs G s t z hzs hyt).1
  have hF : DifferentiableAt ℝ F z :=
    (chartTransition_smoothAt G C D z hzs hyt).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b (baseCoordinates z) :=
    (baseTransition_smoothAt G C D (baseCoordinates z)
      haxis.1 haxis.2).differentiableAt (by simp)
  have hdbu := base_derivative_of_germ F b z u hF hb hbase
  have hdbv := base_derivative_of_germ F b z v hF hb hbase
  have hpoint := actualGaugedBaseTransition_inverse_point G s t (baseCoordinates z) haxis.1 haxis.2
  have hpu := actualGaugedBaseTransition_paramDerivative G s t (baseCoordinates z)
    haxis.1 haxis.2 (baseCoordinates u)
  have hpv := actualGaugedBaseTransition_paramDerivative G s t (baseCoordinates z)
    haxis.1 haxis.2 (baseCoordinates v)
  change coneBaseTensor (actualPreferredWholeModelMetric G t) (F z)
    (fderiv ℝ F z u) (fderiv ℝ F z v) = _
  unfold coneBaseTensor
  rw [actualPreferredRestrictedNormalChart_surfaceMetric G t (F z) hw,
    actualPreferredRestrictedNormalChart_surfaceMetric G s z hz]
  rw [hbase.eq_of_nhds, hdbu, hdbv, hpu, hpv, hpoint]

/-- The concrete full Jacobian has the actual angular drift. Applying the
already qualified positive-transition algebra proves radius, radial, and
plus-sign angular covariance; the desired equalities are not premises. -/
theorem actualPreferredCone_normal_covariance (G : Geometry d) (s t : Surface d)
    (z : Model 4) (hz : z ∈ (actualPreferredRestrictedNormalChart G s).chart.source)
    (hzt : (actualPreferredRestrictedNormalChart G s).chart z ∈
      (actualPreferredRestrictedNormalChart G t).chart.target)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    let F := actualPreferredConeTransition G s t
    normalRadius (F z) = normalRadius z ∧ ∀ v : Model 4,
      radialCoefficient (F z) (fderiv ℝ F z v) = radialCoefficient z v ∧
      angularCoefficient (F z) (fderiv ℝ F z v) +
          actualRelativeConnectionWholeModel G t (baseCoordinates (F z))
            (baseCoordinates (fderiv ℝ F z v)) =
        angularCoefficient z v +
          actualRelativeConnectionWholeModel G s (baseCoordinates z) (baseCoordinates v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let C := actualRelativeGaugedNormalChart G s
  let D := actualRelativeGaugedNormalChart G t
  let F := actualPreferredConeTransition G s t
  let b := baseTransition G C D
  let g := normalTransition G C D
  have hzs : z ∈ C.chart.source :=
    ((actualPreferredRestrictedNormalChart_source G s z).mp hz).1
  have hyt : C.chart z ∈ D.chart.target :=
    actualPreferredRestrictedNormalChart_target_subset G t hzt
  have hw : F z ∈ (actualPreferredRestrictedNormalChart G t).chart.source :=
    (actualPreferredRestrictedNormalChart G t).chart.map_target hzt
  have haxis := actualGaugedOverlap_axis G s t z hzs hyt
  have hbase : (fun y => baseCoordinates (F y)) =ᶠ[𝓝 z]
      (fun y => b (baseCoordinates y)) :=
    (actualGaugedTransition_germs G s t z hzs hyt).1
  have hnormal : (fun y => normalProjection (F y)) =ᶠ[𝓝 z]
      (fun y => g (baseCoordinates y) (normalProjection y)) :=
    (actualGaugedTransition_germs G s t z hzs hyt).2
  have hF : DifferentiableAt ℝ F z :=
    (chartTransition_smoothAt G C D z hzs hyt).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b (baseCoordinates z) :=
    (baseTransition_smoothAt G C D (baseCoordinates z)
      haxis.1 haxis.2).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g (baseCoordinates z) :=
    (normalTransition_smoothAt G C D (baseCoordinates z)
      haxis.1 haxis.2).differentiableAt (by simp)
  have hlaw := actualRelativeEndCorrectedConnection_transition G s t
    (baseCoordinates z) haxis.1 haxis.2
  have hnonzero : normalProjection z ≠ 0 := by
    rw [original_normalProjection_eq]
    exact fun h => hn ((endNormalCoordinates_zero_iff z).mp h)
  have hradius : normalRadius (F z) = normalRadius z := by
    rw [normalRadius_eq_normalProjection_norm, normalRadius_eq_normalProjection_norm,
      hnormal.eq_of_nhds]
    exact positive_norm (g (baseCoordinates z)) hlaw.1 (normalProjection z)
  refine ⟨hradius, ?_⟩
  intro v
  constructor
  · have hd := normal_derivative_of_germ F g z v hF hg hnormal
    rw [actualRadialCoefficient_eq_inner, actualRadialCoefficient_eq_inner,
      hradius, hnormal.eq_of_nhds, hd]
    exact congrArg (fun a : ℝ => a / normalRadius z)
      (radial_numerator_covariance (g (baseCoordinates z)) hlaw.1
        (normalProjection z) (normalProjection v)
        ((fderiv ℝ g (baseCoordinates z) (baseCoordinates v)) (normalProjection z))
        (actualRelativeEndCorrectedConnection G s (baseCoordinates z) (baseCoordinates v))
        (actualRelativeEndCorrectedConnection G t (b (baseCoordinates z))
          (fderiv ℝ b (baseCoordinates z) (baseCoordinates v)))
        (hlaw.2 (baseCoordinates v) (normalProjection z)))
  · rw [actualPreferredRestrictedNormalChart_relativeConnection G t (F z) hw,
      actualPreferredRestrictedNormalChart_relativeConnection G s z hz]
    have h := local_cutoff_covariance (fun _ : ℝ => 1)
      (actualRelativeEndCorrectedConnection G s) (actualRelativeEndCorrectedConnection G t)
      F b g z v hnonzero hF hb hg hlaw.1 hlaw.2 hbase hnormal
    simpa only [one_mul] using h

/-- The actual literal cone formula, with concrete G-only surface metric
and whole-model connection. This is not yet a global ambient metric. -/
def actualPreferredConeTensor (G : Geometry d) (nu : ℕ) (s : Surface d)
    (z u v : Model 4) : ℝ :=
  coneTensor nu (actualPreferredWholeModelMetric G s)
    (actualRelativeConnectionWholeModel G s) z u v

def actualPreferredConeTensorCLM (G : Geometry d) (nu : ℕ) (s : Surface d)
    (z : Model 4) : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
  literalConeTensorCLM nu (actualPreferredWholeModelMetric G s)
    (actualRelativeConnectionWholeModel G s) z

theorem actualPreferredConeTensorCLM_apply (G : Geometry d) (nu : ℕ) (s : Surface d)
    (z u v : Model 4) :
    actualPreferredConeTensorCLM G nu s z u v = actualPreferredConeTensor G nu s z u v :=
  literalConeTensorCLM_apply nu (actualPreferredWholeModelMetric G s)
    (actualRelativeConnectionWholeModel G s) z u v

theorem actualPreferredConeTensor_symmetric (G : Geometry d) (nu : ℕ) (s : Surface d)
    (z u v : Model 4) :
    actualPreferredConeTensor G nu s z u v = actualPreferredConeTensor G nu s z v u := by
  rw [← actualPreferredConeTensorCLM_apply, ← actualPreferredConeTensorCLM_apply]
  exact literalConeTensorCLM_symmetric nu (actualPreferredWholeModelMetric G s)
    (actualRelativeConnectionWholeModel G s) z u v

theorem actualPreferredConeTensor_positive (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (s : Surface d) (z v : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) (hv : v ≠ 0) :
    0 < actualPreferredConeTensor G nu s z v v :=
  literal_coneTensor_positive nu hnu (actualPreferredWholeModelMetric G s)
    (actualRelativeConnectionWholeModel G s) z v hz hv

/-- Full joint base/vector quadratic smoothness on the original off-axis
locus, by the already qualified literal-cone supplier. -/
theorem actualPreferredConeTensor_quadratic_contDiffAt (G : Geometry d) (nu : ℕ)
    (s : Surface d) (z v : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 =>
      actualPreferredConeTensor G nu s p.1 p.2 p.2) (z, v) :=
  literal_cone_quadratic_contDiffAt nu (actualPreferredWholeModelMetric G s)
    (actualRelativeConnectionWholeModel G s)
    (actualRelativeConnectionWholeModel_contDiff G s) z v hz

/-- ACTUAL overlap equality for the full cone tensor. Both vectors are
transformed by the full actual Jacobian, including base and normal drift. -/
theorem actualPreferredConeTensor_overlap (G : Geometry d) (nu : ℕ) (s t : Surface d)
    (z : Model 4) (hz : z ∈ (actualPreferredRestrictedNormalChart G s).chart.source)
    (hzt : (actualPreferredRestrictedNormalChart G s).chart z ∈
      (actualPreferredRestrictedNormalChart G t).chart.target)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u v : Model 4) :
    actualPreferredConeTensor G nu t (actualPreferredConeTransition G s t z)
        (fderiv ℝ (actualPreferredConeTransition G s t) z u)
        (fderiv ℝ (actualPreferredConeTransition G s t) z v) =
      actualPreferredConeTensor G nu s z u v := by
  let F := actualPreferredConeTransition G s t
  have hb := actualPreferredCone_base_covariance G s t z hz hzt u v
  have hnrm := actualPreferredCone_normal_covariance G s t z hz hzt hn
  change coneBaseTensor (actualPreferredWholeModelMetric G t) (F z)
      (fderiv ℝ F z u) (fderiv ℝ F z v) +
      radialCoefficient (F z) (fderiv ℝ F z u) *
        radialCoefficient (F z) (fderiv ℝ F z v) +
      (normalRadius (F z)) ^ 2 / (nu : ℝ) ^ 2 *
        (angularCoefficient (F z) (fderiv ℝ F z u) +
          actualRelativeConnectionWholeModel G t (baseCoordinates (F z))
            (baseCoordinates (fderiv ℝ F z u))) *
        (angularCoefficient (F z) (fderiv ℝ F z v) +
          actualRelativeConnectionWholeModel G t (baseCoordinates (F z))
            (baseCoordinates (fderiv ℝ F z v))) =
    coneBaseTensor (actualPreferredWholeModelMetric G s) z u v +
      radialCoefficient z u * radialCoefficient z v +
      (normalRadius z) ^ 2 / (nu : ℝ) ^ 2 *
        (angularCoefficient z u +
          actualRelativeConnectionWholeModel G s (baseCoordinates z) (baseCoordinates u)) *
        (angularCoefficient z v +
          actualRelativeConnectionWholeModel G s (baseCoordinates z) (baseCoordinates v))
  rw [hb, hnrm.1, (hnrm.2 u).1, (hnrm.2 v).1, (hnrm.2 u).2, (hnrm.2 v).2]

/-- Any SAME radial cutoff is carried by the actual overlap. This local
identity does not supply support, closure, or a global zero extension. -/
theorem actualPreferredCone_cutoff_angular_overlap (G : Geometry d) (chi : ℝ → ℝ)
    (s t : Surface d) (z : Model 4)
    (hz : z ∈ (actualPreferredRestrictedNormalChart G s).chart.source)
    (hzt : (actualPreferredRestrictedNormalChart G s).chart z ∈
      (actualPreferredRestrictedNormalChart G t).chart.target)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (v : Model 4) :
    let F := actualPreferredConeTransition G s t
    chi (normalRadius (F z)) *
        (angularCoefficient (F z) (fderiv ℝ F z v) +
          actualRelativeConnectionWholeModel G t (baseCoordinates (F z))
            (baseCoordinates (fderiv ℝ F z v))) =
      chi (normalRadius z) *
        (angularCoefficient z v +
          actualRelativeConnectionWholeModel G s (baseCoordinates z) (baseCoordinates v)) := by
  dsimp only
  have h := actualPreferredCone_normal_covariance G s t z hz hzt hn
  rw [h.1, (h.2 v).2]

/-- The actual inverse normal-chart derivative, with only its Model4
target tangent canonically identified. The ambient tangent is unchanged. -/
def actualPreferredConeInverseDerivative (G : Geometry d) (s : Surface d)
    (x : Ambient d) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) x →L[ℝ] Model 4 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualPreferredRestrictedNormalChart G s
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm x)).toContinuousLinearMap.comp
    (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm x)

theorem actualPreferredConeInverseDerivative_injective (G : Geometry d) (s : Surface d)
    (x : Ambient d) (hx : x ∈ (actualPreferredRestrictedNormalChart G s).chart.target) :
    letI := G.ambientCharts
    Injective (actualPreferredConeInverseDerivative G s x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualPreferredRestrictedNormalChart G s
  have hf := (C.smooth.contMDiffAt
    (C.chart.open_source.mem_nhds (C.chart.map_target hx))).mdifferentiableAt (by simp)
  have hi := (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have he : (C.chart ∘ C.chart.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [C.chart.open_target.mem_nhds hx] with y hy
    exact C.chart.right_inv hy
  have hleft (u : TangentSpace (𝓡 4) x) :
      u = mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart (C.chart.symm x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm x)).symm
          (actualPreferredConeInverseDerivative G s x u)) := by
    have h := mfderiv_comp_apply x hf hi u
    rw [he.mfderiv_eq, mfderiv_id] at h
    change u = mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart (C.chart.symm x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm x)).symm
        (actualPreferredConeInverseDerivative G s x u)) at h
    exact h
  intro u v huv
  calc
    u = _ := hleft u
    _ = _ := by rw [huv]
    _ = v := (hleft v).symm

/-- The two inverse chart derivatives are related by the FULL actual
transition derivative, at the same original ambient point. -/
theorem actualPreferredConeInverseDerivative_transition (G : Geometry d)
    (s t : Surface d) (x : Ambient d)
    (hs : x ∈ (actualPreferredRestrictedNormalChart G s).chart.target)
    (ht : x ∈ (actualPreferredRestrictedNormalChart G t).chart.target) :
    letI := G.ambientCharts
    ∀ u : TangentSpace (𝓡 4) x,
      actualPreferredConeInverseDerivative G t x u =
        fderiv ℝ (actualPreferredConeTransition G s t)
          ((actualPreferredRestrictedNormalChart G s).chart.symm x)
          (actualPreferredConeInverseDerivative G s x u) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualPreferredRestrictedNormalChart G s
  let D := actualPreferredRestrictedNormalChart G t
  let F := actualPreferredConeTransition G s t
  let z := C.chart.symm x
  have hz : z ∈ C.chart.source := C.chart.map_target hs
  have hzt : C.chart z ∈ D.chart.target := by rwa [C.chart.right_inv hs]
  have hF : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞ F z :=
    contMDiffAt_iff_contDiffAt.mpr (chartTransition_smoothAt G C D z hz hzt)
  have hi := (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hs)).mdifferentiableAt
    (by simp)
  have he : (F ∘ C.chart.symm) =ᶠ[𝓝 x] D.chart.symm := by
    filter_upwards [C.chart.open_target.mem_nhds hs] with y hy
    change D.chart.symm (C.chart (C.chart.symm y)) = D.chart.symm y
    rw [C.chart.right_inv hy]
  intro u
  have h := mfderiv_comp_apply x (hF.mdifferentiableAt (by simp)) hi u
  rw [he.mfderiv_eq, mfderiv_eq_fderiv] at h
  change actualPreferredConeInverseDerivative G t x u =
    fderiv ℝ F z (actualPreferredConeInverseDerivative G s x u) at h
  exact h

/-- Concrete local tensor on the ORIGINAL ambient tangent, pulled back
through the actual inverse chart. No ambient global choice is made here. -/
def actualPreferredConeAmbientTensor (G : Geometry d) (nu : ℕ) (s : Surface d)
    (x : Ambient d) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ := by
  letI := G.ambientCharts
  exact finiteDimensionalBilinearPullback
    (actualPreferredConeTensorCLM G nu s ((actualPreferredRestrictedNormalChart G s).chart.symm x))
    (actualPreferredConeInverseDerivative G s x)

theorem actualPreferredConeAmbientTensor_apply (G : Geometry d) (nu : ℕ)
    (s : Surface d) (x : Ambient d) :
    letI := G.ambientCharts
    ∀ u v : TangentSpace (𝓡 4) x,
      actualPreferredConeAmbientTensor G nu s x u v =
        actualPreferredConeTensor G nu s ((actualPreferredRestrictedNormalChart G s).chart.symm x)
          (actualPreferredConeInverseDerivative G s x u)
          (actualPreferredConeInverseDerivative G s x v) := by
  letI := G.ambientCharts
  intro u v
  let C := actualPreferredRestrictedNormalChart G s
  let T : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
    actualPreferredConeTensorCLM G nu s (C.chart.symm x)
  let P : TangentSpace (𝓡 4) x →L[ℝ] Model 4 := actualPreferredConeInverseDerivative G s x
  change finiteDimensionalBilinearPullback T P u v = _
  rw [finiteDimensionalBilinearPullback_apply]
  exact actualPreferredConeTensorCLM_apply G nu s (C.chart.symm x) (P u) (P v)

theorem actualPreferredConeAmbientTensor_symmetric (G : Geometry d) (nu : ℕ)
    (s : Surface d) (x : Ambient d) :
    letI := G.ambientCharts
    ∀ u v : TangentSpace (𝓡 4) x,
      actualPreferredConeAmbientTensor G nu s x u v =
        actualPreferredConeAmbientTensor G nu s x v u := by
  letI := G.ambientCharts
  intro u v
  rw [actualPreferredConeAmbientTensor_apply, actualPreferredConeAmbientTensor_apply]
  exact actualPreferredConeTensor_symmetric G nu s _ _ _

theorem actualPreferredConeAmbientTensor_positive (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (s : Surface d) (x : Ambient d)
    (hx : x ∈ (actualPreferredRestrictedNormalChart G s).chart.target)
    (hn : x ∉ range (surfaceMap d)) :
    letI := G.ambientCharts
    ∀ u : TangentSpace (𝓡 4) x, u ≠ 0 → 0 < actualPreferredConeAmbientTensor G nu s x u u := by
  letI := G.ambientCharts
  let C := actualPreferredRestrictedNormalChart G s
  intro u hu
  have hz : ¬ (C.chart.symm x 2 = 0 ∧ C.chart.symm x 3 = 0) := by
    intro h
    have hs := (C.surface_iff (C.chart.symm x) (C.chart.map_target hx)).mpr h
    rw [C.chart.right_inv hx] at hs
    exact hn hs
  have hv : actualPreferredConeInverseDerivative G s x u ≠ 0 := by
    intro h
    apply hu
    apply actualPreferredConeInverseDerivative_injective G s x hx
    simpa only [map_zero] using h
  rw [actualPreferredConeAmbientTensor_apply]
  exact actualPreferredConeTensor_positive G nu hnu s _ _ hz hv

/-- Choice independence on every actual ambient overlap: the same two
ambient tangent vectors receive exactly the same tensor value. -/
theorem actualPreferredConeAmbientTensor_overlap (G : Geometry d) (nu : ℕ)
    (s t : Surface d) (x : Ambient d)
    (hs : x ∈ (actualPreferredRestrictedNormalChart G s).chart.target)
    (ht : x ∈ (actualPreferredRestrictedNormalChart G t).chart.target)
    (hn : x ∉ range (surfaceMap d)) :
    letI := G.ambientCharts
    ∀ u v : TangentSpace (𝓡 4) x,
      actualPreferredConeAmbientTensor G nu t x u v =
        actualPreferredConeAmbientTensor G nu s x u v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualPreferredRestrictedNormalChart G s
  let D := actualPreferredRestrictedNormalChart G t
  let F := actualPreferredConeTransition G s t
  let z := C.chart.symm x
  have hz : z ∈ C.chart.source := C.chart.map_target hs
  have hzt : C.chart z ∈ D.chart.target := by rwa [C.chart.right_inv hs]
  have hFz : F z = D.chart.symm x := by
    change D.chart.symm (C.chart (C.chart.symm x)) = D.chart.symm x
    rw [C.chart.right_inv hs]
  have hnonzero : ¬ (z 2 = 0 ∧ z 3 = 0) := by
    intro h
    have hp := (C.surface_iff z hz).mpr h
    rw [C.chart.right_inv hs] at hp
    exact hn hp
  intro u v
  rw [actualPreferredConeAmbientTensor_apply, actualPreferredConeAmbientTensor_apply,
    actualPreferredConeInverseDerivative_transition G s t x hs ht u,
    actualPreferredConeInverseDerivative_transition G s t x hs ht v, ← hFz]
  exact actualPreferredConeTensor_overlap G nu s t z hz hzt hnonzero
    (actualPreferredConeInverseDerivative G s x u) (actualPreferredConeInverseDerivative G s x v)

/-- Joint ambient point/vector smoothness, obtained from the actual
inverse-chart tangent map and the already proved model quadratic formula.
This does not infer joint smoothness from fiberwise bilinearity. -/
theorem actualPreferredConeAmbientTensor_quadratic_contMDiffAt (G : Geometry d) (nu : ℕ)
    (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : TangentBundle (𝓡 4) (Ambient d))
      (_hq : q.proj ∈ (actualPreferredRestrictedNormalChart G s).chart.target)
      (_hn : q.proj ∉ range (surfaceMap d)),
      ContMDiffAt (𝓡 4).tangent 𝓘(ℝ) ∞
        (fun v : TangentBundle (𝓡 4) (Ambient d) =>
          actualPreferredConeAmbientTensor G nu s v.proj v.2 v.2) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q hq hn
  let C := actualPreferredRestrictedNormalChart G s
  let U := C.chart.target
  let f := C.chart.symm
  have hU : IsOpen U := C.chart.open_target
  have hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ f U := C.smooth_inverse
  have hproj : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun v : TangentBundle (𝓡 4) (Ambient d) => v.proj) := contMDiff_proj _
  have hTU : IsOpen {v : TangentBundle (𝓡 4) (Ambient d) | v.proj ∈ U} :=
    hU.preimage hproj.continuous
  have hT : ContMDiffAt (𝓡 4).tangent (𝓘(ℝ, Model 4)).tangent ∞
      (tangentMap (𝓡 4) 𝓘(ℝ, Model 4) f) q := by
    have hTW := ((hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn)
      q hq).contMDiffAt (hTU.mem_nhds hq)
    apply hTW.congr_of_eventuallyEq
    filter_upwards [hTU.mem_nhds hq] with v hv
    have hfv : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 4) f v.proj :=
      ((hf v.proj hv).mdifferentiableWithinAt (by simp)).mdifferentiableAt (hU.mem_nhds hv)
    exact (tangentMapWithin_eq_tangentMap (I := 𝓡 4) (I' := 𝓘(ℝ, Model 4))
      (f := f) (s := U) (p := v) (hU.uniqueMDiffOn v.proj hv) hfv).symm
  have hx : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, Model 4) ∞
      (fun v : TangentBundle (𝓡 4) (Ambient d) => f v.proj) q :=
    (hf.contMDiffAt (hU.mem_nhds hq)).comp q (hproj q)
  have hv : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, Model 4) ∞
      (fun v : TangentBundle (𝓡 4) (Ambient d) =>
        actualPreferredConeInverseDerivative G s v.proj v.2) q :=
    (contMDiff_snd_tangentBundle_modelSpace (Model 4) 𝓘(ℝ, Model 4) (n := ∞)).contMDiffAt.comp q hT
  have hnonzero : ¬ (f q.proj 2 = 0 ∧ f q.proj 3 = 0) := by
    intro h
    have hp := (C.surface_iff (f q.proj) (C.chart.map_target hq)).mpr h
    rw [C.chart.right_inv hq] at hp
    exact hn hp
  have h := (actualPreferredConeTensor_quadratic_contDiffAt G nu s (f q.proj)
    (actualPreferredConeInverseDerivative G s q.proj q.2) hnonzero).contMDiffAt.comp q
      (hx.prodMk_space hv)
  have hfun :
      (fun v : TangentBundle (𝓡 4) (Ambient d) =>
        actualPreferredConeAmbientTensor G nu s v.proj v.2 v.2) =
      (fun v : TangentBundle (𝓡 4) (Ambient d) =>
        actualPreferredConeTensor G nu s
          ((actualPreferredRestrictedNormalChart G s).chart.symm v.proj)
          (actualPreferredConeInverseDerivative G s v.proj v.2)
          (actualPreferredConeInverseDerivative G s v.proj v.2)) := by
    funext v
    exact actualPreferredConeAmbientTensor_apply G nu s v.proj v.2 v.2
  rw [hfun]
  exact h

end KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeOverlap
end

end

/- Exact original non-import body 2. -/
section

/-!
Actual derivative-defined original end frame and scalar connection rate.
The chart center is fixed while differentiating. The full original open tube
radius and every original EndTime, including zero, are retained in the
inverse-coordinate and normal-fiber derivative formulas. The rate uses the
original positive z-time, unchanged max convention and full base Jacobian.
Candidate: the first import is a planned owner, not yet qualified at writing.
No Raw, preferred phase, end-positive orientation, patched metric or final
Euler/intersection completion is claimed.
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
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeActualSurfaceCoordinateDerivative
open NativeActualSurfaceOrientationCoefficient NativeActualNormalQuotientCoordinates
open NativeActualNormalQuotientMetric NativeActualNormalQuotientBundle
open NativeActualNormalizedNormalCharts NativeActualNormalBundleCore
open NativeActualWholeSeamTubeCoordinates NativeNormalFullSurfaceIntegrability
open NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeAdaptedNormalCharts NativeActualRelativeNormalChartTransitions
open NativeActualRelativeAdaptedNormalFrame NativeActualRelativeNormalConnectionPullback
open NativeActualRelativeNormalMetric NativeActualRelativeGaugedNormalCharts
open NativeActualRelativeGaugedNormalFrame NativeActualRelativeGaugedNormalTransition
open NativeActualRelativeNormalEndAgreement NativeActualRelativeNormalSmoothInverse
open NativeActualRelativeEndFlatLocalConnection NativeActualRelativeEndFlatConnection

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.originalCoordinateEndTime,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.originalCoordinateEndSurfacePoint_eq,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.originalCoordinateEndTube_eq,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.originalCoordinateEndTube_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.originalCoordinateEndSurfacePoint_contMDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.actualGaugedChart_originalEnd_inverse_coordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.actualGaugedChart_originalTube_inverse_coordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.actualGaugedChart_originalEndNormalTransition_eq,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.actualGaugedChart_originalEndNormalTransition_orthogonal,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.actualGaugedChart_originalEndBase_eq,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.actualGaugedChart_originalEnd_membership_eventually,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.actualGaugedChart_originalPreferredBase_contDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.actualGaugedChart_originalEnd_parallel,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.actualRelativeOriginalEndConnectionRate,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate.actualRelativeOriginalEndConnectionRate_zero
  ] do
    if env.contains name then
      throwError "Original end rate declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate

variable {K : Representative} {d : ImmersedDisk K}
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- Precisely the max convention already present in the original contract. -/
def originalCoordinateEndTime (z : Model 2) : EndTime :=
  ⟨max (z 1) 0, by
    change (0 : ℝ) ≤ max (z 1) 0
    exact le_max_right _ _⟩

theorem originalCoordinateEndSurfacePoint_eq (side : Bool) (z : Model 2) :
    surfaceEndPoint (d := d) side z =
      originalEndSurfacePoint d side (Circle.exp (z 0)) (originalCoordinateEndTime z) := by
  cases side <;> rfl

theorem originalCoordinateEndTube_eq (side : Bool) (z v : Model 2) :
    originalEndTube (d := d) side z v =
      originalEndWithZero d side
        (tubeMap (endKnot (K := K) side) (Circle.exp (z 0), v),
          originalCoordinateEndTime z) := by
  cases side <;> rfl

theorem originalCoordinateEndTube_zero (side : Bool) (z : Model 2) :
    originalEndTube (d := d) side z 0 = surfaceMap d (surfaceEndPoint (d := d) side z) := by
  rw [originalCoordinateEndTube_eq, tubeMap_zero, originalCoordinateEndSurfacePoint_eq]
  exact (originalEndSurfacePoint_surfaceMap d side (Circle.exp (z 0))
    (originalCoordinateEndTime z)).symm

/-- Reuse the qualified original seam extension; do not change the max map. -/
theorem originalCoordinateEndSurfacePoint_contMDiffAt (G : Geometry d)
    (side : Bool) (z : Model 2) (hz : 0 < z 1) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 2) ∞ (surfaceEndPoint (d := d) side) z := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have he := extendedSurfaceEndPoint_eventuallyEq_original (d := d) side z hz
  exact (extendedSurfaceEndPoint_smoothAt G side z
    (by linarith [(globalCollarWidth_properties d).1])).congr_of_eventuallyEq he.symm

/-- Exact inverse coordinates, full original open radius, all EndTime.
The actual normal-frame identity supplies both the genuine chart source
and the inverse identity; neither is a conclusion-shaped input. -/
theorem actualGaugedChart_originalEnd_inverse_coordinates (G : Geometry d)
    (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hs : originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source)
    (v : N2) (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) ∈
        (actualRelativeGaugedNormalChart G s).chart.target ∧
    (actualRelativeGaugedNormalChart G s).chart.symm
        (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t)) =
      originalFourCoordinateSplit.symm
        (fixedSurfaceChart G s (originalEndSurfacePoint d side c t),
          actualRelativeSeamChartMatrix G side s
            (fixedSurfaceChart G s (originalEndSurfacePoint d side c t)) v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  letI := actualNormalTrivialization_isLinear G s
  let p := originalEndSurfacePoint d side c t
  let y := fixedSurfaceChart G s p
  let g := actualRelativeSeamChartMatrix G side s y
  let C := (actualRelativeGaugedNormalChart G s).chart
  let B := actualNormalBundleExtendedChart G s
  let E := actualRelativeNormalHomeomorph G
  let q := originalEndQuotientParameter G side c t v
  have hy : y ∈ preferredNormalBaseDomain G s :=
    (actualRelativeSeamConnectionDomain_originalEnd G side s c t hs hb).1
  have hframe : actualRelativeNormalizedFrame G s p (g v) =
      originalEndQuotientVector G side c t v :=
    actualRelativeSeamChartMatrix_originalEnd_frame G side s c t hs hb v
  have hT : actualRelativeNormalAutomorphismTotal G (B.symm (y, g v)) = q := by
    change actualRelativeNormalAutomorphismTotal G
      ((actualNormalBundleExtendedChart G s).symm (extChartAt (𝓡 2) s p, g v)) = q
    rw [actualBundleChart_symm_fiber G s p hs hb (g v)]
    change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
        (actualRelativeNormalAutomorphism G p
          (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hs (g v))) = q
    rw [← actualOriginalNormalizedFrame_eq_chartFrame G s p hs (g v)]
    change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
      (actualRelativeNormalizedFrame G s p (g v)) = q
    exact congrArg (fun w : ActualNormalQuotient G p =>
      TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p w) hframe
  obtain ⟨hfun, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  have hq := hend side c t v hv
  have hB : (y, g v) ∈ B.target := by
    rw [actualBundleChart_target_preferredDomain]
    exact ⟨hy, mem_univ _⟩
  have hC : originalFourCoordinateSplit.symm (y, g v) ∈ C.source := by
    rw [actualRelativeGaugedNormalChart_source_iff,
      originalFourCoordinateSplit.apply_symm_apply]
    refine ⟨hB, ?_⟩
    rw [hT]
    exact hq.1
  have hvalue : C (originalFourCoordinateSplit.symm (y, g v)) =
      originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) := by
    rw [actualRelativeGaugedNormalChart_formula,
      originalFourCoordinateSplit.apply_symm_apply, hT, ← hfun]
    exact hq.2
  constructor
  · rw [← hvalue]
    exact C.map_source hC
  · rw [← hvalue]
    exact C.left_inv hC

/-- The original z-parametrized tube keeps its original max and full radius. -/
theorem actualGaugedChart_originalTube_inverse_coordinates (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2)
    (hs : surfaceEndPoint (d := d) side z ∈ normalizedBaseSet G s)
    (hb : surfaceEndPoint (d := d) side z ∈ (fixedSurfaceChart G s).source)
    (v : Model 2) (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    originalEndTube (d := d) side z v ∈ (actualRelativeGaugedNormalChart G s).chart.target ∧
      (actualRelativeGaugedNormalChart G s).chart.symm (originalEndTube (d := d) side z v) =
        originalFourCoordinateSplit.symm
          (fixedSurfaceChart G s (surfaceEndPoint (d := d) side z),
            actualRelativeSeamChartMatrix G side s
              (fixedSurfaceChart G s (surfaceEndPoint (d := d) side z)) v) := by
  rw [originalCoordinateEndTube_eq, originalCoordinateEndSurfacePoint_eq] at *
  exact actualGaugedChart_originalEnd_inverse_coordinates G side s
    (Circle.exp (z 0)) (originalCoordinateEndTime z) hs hb v hv

/-- Equality of the ACTUAL normal fderiv CLM, with the chart fixed. -/
theorem actualGaugedChart_originalEndNormalTransition_eq (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2)
    (hs : surfaceEndPoint (d := d) side z ∈ normalizedBaseSet G s)
    (hb : surfaceEndPoint (d := d) side z ∈ (fixedSurfaceChart G s).source) :
    endNormalTransitionInFrame G (actualRelativeGaugedNormalChart G s)
        (originalEndTube (d := d)) side z =
      actualRelativeSeamChartMatrix G side s
        (fixedSurfaceChart G s (surfaceEndPoint (d := d) side z)) := by
  let y := fixedSurfaceChart G s (surfaceEndPoint (d := d) side z)
  let g := actualRelativeSeamChartMatrix G side s y
  let C := (actualRelativeGaugedNormalChart G s).chart
  have he : (fun v : Model 2 => C.symm (originalEndTube (d := d) side z v)) =ᶠ[𝓝 0]
      (fun v : Model 2 => originalFourCoordinateSplit.symm (y, g v)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Model 2)
      (tubeRadius_pos (endKnot (K := K) side))] with v hv
    exact (actualGaugedChart_originalTube_inverse_coordinates G side s z hs hb v
      (by simpa only [Metric.mem_ball, dist_zero_right] using hv)).2
  have hprod : HasFDerivAt (fun v : Model 2 => (y, g v))
      ((0 : Model 2 →L[ℝ] Model 2).prod g) 0 :=
    (hasFDerivAt_const y (0 : Model 2)).prodMk g.hasFDerivAt
  have hlinear := originalFourCoordinateSplit.symm.toContinuousLinearMap.hasFDerivAt.comp
    (0 : Model 2) hprod
  have hactual := hlinear.congr_of_eventuallyEq he
  change normalProjection.comp (fderiv ℝ
    (fun v : Model 2 => C.symm (originalEndTube (d := d) side z v)) 0) = g
  rw [hactual.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change normalProjection (originalFourCoordinateSplit.symm (0, g v)) = g v
  rw [normalProjection_eq_coordinateSplit_snd, ← originalFourCoordinateSplit_eq_orderedSplit,
    originalFourCoordinateSplit.apply_symm_apply]

/-- Orthogonality of the literal derivative; no unproved determinant +1. -/
theorem actualGaugedChart_originalEndNormalTransition_orthogonal (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2)
    (hs : surfaceEndPoint (d := d) side z ∈ normalizedBaseSet G s)
    (hb : surfaceEndPoint (d := d) side z ∈ (fixedSurfaceChart G s).source) :
    ∀ v w : Model 2,
      inner ℝ
          (endNormalTransitionInFrame G (actualRelativeGaugedNormalChart G s)
            (originalEndTube (d := d)) side z v)
          (endNormalTransitionInFrame G (actualRelativeGaugedNormalChart G s)
            (originalEndTube (d := d)) side z w) = inner ℝ v w := by
  intro v w
  rw [actualGaugedChart_originalEndNormalTransition_eq G side s z hs hb]
  have hy := actualRelativeSeamConnectionDomain_originalEnd G side s
    (Circle.exp (z 0)) (originalCoordinateEndTime z)
    (by simpa only [← originalCoordinateEndSurfacePoint_eq] using hs)
    (by simpa only [← originalCoordinateEndSurfacePoint_eq] using hb)
  rw [← originalCoordinateEndSurfacePoint_eq] at hy
  exact actualRelativeSeamChartMatrix_orthogonal G side s _ hy v w

theorem actualGaugedChart_originalEndBase_eq (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2)
    (hs : surfaceEndPoint (d := d) side z ∈ normalizedBaseSet G s)
    (hb : surfaceEndPoint (d := d) side z ∈ (fixedSurfaceChart G s).source) :
    baseCoordinates ((actualRelativeGaugedNormalChart G s).chart.symm
      (originalEndTube (d := d) side z 0)) =
      fixedSurfaceChart G s (surfaceEndPoint (d := d) side z) := by
  rw [originalCoordinateEndTube_zero]
  exact actualRelativeGaugedChart_surface_baseCoordinates G s
    (surfaceEndPoint (d := d) side z)
    ((actualRelativeGaugedChart_surface_target_iff G s _).mpr ⟨hs, hb⟩)


/-- Membership persists for the SAME chart in a positive-time neighborhood. -/
theorem actualGaugedChart_originalEnd_membership_eventually (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2) (hz : 0 < z 1)
    (hs : surfaceEndPoint (d := d) side z ∈ normalizedBaseSet G s)
    (hb : surfaceEndPoint (d := d) side z ∈ (fixedSurfaceChart G s).source) :
    ∀ᶠ y : Model 2 in 𝓝 z,
      surfaceEndPoint (d := d) side y ∈ normalizedBaseSet G s ∧
      surfaceEndPoint (d := d) side y ∈ (fixedSurfaceChart G s).source := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hp := (originalCoordinateEndSurfacePoint_contMDiffAt G side z hz).continuousAt
  have hn := hp.eventually ((normalizedBaseSet_isOpen G s).mem_nhds hs)
  have hb' := hp.eventually ((isOpen_extChartAt_source (I := 𝓡 2) s).mem_nhds hb)
  exact hn.and hb'

theorem actualGaugedChart_originalPreferredBase_contDiffAt (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2) (hz : 0 < z 1)
    (hb : surfaceEndPoint (d := d) side z ∈ (fixedSurfaceChart G s).source) :
    ContDiffAt ℝ ∞ (fun y : Model 2 =>
      fixedSurfaceChart G s (surfaceEndPoint (d := d) side y)) z := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hbase : ContMDiffAt (𝓡 2) 𝓘(ℝ, Model 2) ∞
      (fixedSurfaceChart G s) (surfaceEndPoint (d := d) side z) :=
    contMDiffAt_extChartAt' (I := 𝓡 2) (by
      simpa only [fixedSurfaceChart, extChartAt_source] using hb)
  exact (hbase.comp z
    (originalCoordinateEndSurfacePoint_contMDiffAt G side z hz)).contDiffAt

/-- Full derivative equation in the two ORIGINAL functions from the rate.
Both derivatives hold the chart fixed and retain the full base Jacobian. -/
theorem actualGaugedChart_originalEnd_parallel (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2) (hz : 0 < z 1)
    (hs : surfaceEndPoint (d := d) side z ∈ normalizedBaseSet G s)
    (hb : surfaceEndPoint (d := d) side z ∈ (fixedSurfaceChart G s).source) :
    let C := actualRelativeGaugedNormalChart G s
    let g := endNormalTransitionInFrame G C (originalEndTube (d := d)) side
    let x := fun y : Model 2 => baseCoordinates (C.chart.symm (originalEndTube (d := d) side y 0))
    ∀ v w : Model 2,
      (fderiv ℝ g z v) w +
        actualRelativeEndCorrectedConnection G s (x z) (fderiv ℝ x z v) •
          normalQuarterTurn (g z w) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  dsimp only
  intro v w
  let C := actualRelativeGaugedNormalChart G s
  let g := endNormalTransitionInFrame G C (originalEndTube (d := d)) side
  let x := fun y : Model 2 => baseCoordinates (C.chart.symm (originalEndTube (d := d) side y 0))
  let b := fun y : Model 2 => fixedSurfaceChart G s (surfaceEndPoint (d := d) side y)
  let h := actualRelativeSeamChartMatrix G side s
  have hnear := actualGaugedChart_originalEnd_membership_eventually G side s z hz hs hb
  have hx : x =ᶠ[𝓝 z] b := by
    filter_upwards [hnear] with y hy
    exact actualGaugedChart_originalEndBase_eq G side s y hy.1 hy.2
  have hg : g =ᶠ[𝓝 z] (h ∘ b) := by
    filter_upwards [hnear] with y hy
    exact actualGaugedChart_originalEndNormalTransition_eq G side s y hy.1 hy.2
  have hbsm := actualGaugedChart_originalPreferredBase_contDiffAt G side s z hz hb
  have hy : b z ∈ actualRelativeSeamConnectionDomain G side s := by
    have hp := actualRelativeSeamConnectionDomain_originalEnd G side s
      (Circle.exp (z 0)) (originalCoordinateEndTime z)
      (by simpa only [← originalCoordinateEndSurfacePoint_eq] using hs)
      (by simpa only [← originalCoordinateEndSurfacePoint_eq] using hb)
    simpa only [← originalCoordinateEndSurfacePoint_eq] using hp
  have hhsm := (actualRelativeSeamChartMatrix_contDiffOn G side s).contDiffAt
    ((actualRelativeSeamConnectionDomain_isOpen G side s).mem_nhds hy)
  have hDg : fderiv ℝ g z = (fderiv ℝ h (b z)).comp (fderiv ℝ b z) := by
    rw [hg.fderiv_eq (𝕜 := ℝ)]
    exact fderiv_comp z (hhsm.differentiableAt (by simp)) (hbsm.differentiableAt (by simp))
  have hDx : fderiv ℝ x z = fderiv ℝ b z := hx.fderiv_eq
  have hparallel := actualRelativeEndCorrectedConnection_originalEnd_parallel G side s
    (Circle.exp (z 0)) (originalCoordinateEndTime z)
    (by simpa only [← originalCoordinateEndSurfacePoint_eq] using hs)
    (by simpa only [← originalCoordinateEndSurfacePoint_eq] using hb)
  rw [← originalCoordinateEndSurfacePoint_eq] at hparallel
  change (fderiv ℝ g z v) w + actualRelativeEndCorrectedConnection G s
    (x z) (fderiv ℝ x z v) • normalQuarterTurn (g z w) = 0
  rw [hDg, hDx, hx.eq_of_nhds, hg.eq_of_nhds]
  exact hparallel (fderiv ℝ b z v) w

/-- Literal original scalar expression with the actual chosen chart and
actual corrected coefficient. The original p determines the fixed chart
before g and x are differentiated, as in endConnectionRateInFrame. -/
def actualRelativeOriginalEndConnectionRate (G : Geometry d)
    (side : Bool) (z : Model 2) : ℝ :=
  let p := surfaceEndPoint (d := d) side z
  let C := actualRelativeGaugedNormalChart G p
  let g := endNormalTransitionInFrame G C (originalEndTube (d := d)) side
  let x := fun y : Model 2 => baseCoordinates (C.chart.symm (originalEndTube (d := d) side y 0))
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  inner ℝ (g z (e 1))
    ((fderiv ℝ g z (e 0)) (e 0) +
      actualRelativeEndCorrectedConnection G p (x z) (fderiv ℝ x z (e 0)) •
        normalQuarterTurn (g z (e 0)))

/-- G-only vanishing of the actual original derivative-defined scalar.
No flatness, end equality, chart coverage or rate is an input premise. -/
theorem actualRelativeOriginalEndConnectionRate_zero (G : Geometry d)
    (side : Bool) (z : Model 2) (hz : 0 < z 1) :
    actualRelativeOriginalEndConnectionRate G side z = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let p := surfaceEndPoint (d := d) side z
  have hs : p ∈ normalizedBaseSet G p := givenNormalizedNormalCharts_cover G p
  have hb : p ∈ (fixedSurfaceChart G p).source := mem_extChartAt_source (I := 𝓡 2) p
  have h := actualGaugedChart_originalEnd_parallel G side p z hz hs hb
    (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  unfold actualRelativeOriginalEndConnectionRate
  dsimp only
  rw [h, inner_zero_right]

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeOriginalEndConnectionRate
end

end

/- Exact original non-import body 3. -/
section

/-!
Actual original end-rate preservation under the constructed base restriction
and the constructed whole-Model2 corrected connection. The fixed chart and
its inverse functions are the same functions as before restriction. The
actual cutoff-one germ supplies the new coefficient and its full first jet.

The full original normal radius and all original EndTime, including zero,
remain in the inverse-coordinate statement for every fixed restricted chart
that sees the original surface point. The derivative-defined scalar uses
exactly the original positive coordinate-time convention and fixes the chart
center before differentiating. No final MetricData, phase selection, positive
native-end orientation, ambient metric or Raw is claimed.

Both direct imports are unqualified candidates at writing. This source is
unexecuted; native, all-owned/same-source strict, restore and adoption remain.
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
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeActualSurfaceCoordinateDerivative
open NativeActualSurfaceOrientationCoefficient NativeActualNormalQuotientCoordinates
open NativeActualNormalQuotientMetric NativeActualNormalQuotientBundle
open NativeActualNormalizedNormalCharts NativeActualNormalBundleCore
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeAdaptedNormalCharts NativeActualRelativeAdaptedNormalFrame
open NativeActualRelativeNormalConnectionPullback NativeActualRelativeNormalMetric
open NativeActualRelativeGaugedNormalCharts NativeActualRelativeGaugedNormalFrame
open NativeActualRelativeGaugedNormalTransition NativeActualRelativeNormalEndAgreement
open NativeActualRelativeEndFlatLocalConnection NativeActualRelativeEndFlatConnection
open NativeActualPreferredModelExtension NativeActualPreferredBaseRestrictedNormalCharts
open NativeActualPreferredConeOverlap NativeActualRelativeOriginalEndConnectionRate

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredOriginalEndConnectionRate.actualPreferredChart_originalEnd_inverse_coordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredOriginalEndConnectionRate.actualPreferredChart_originalTube_inverse_coordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredOriginalEndConnectionRate.actualPreferredChart_originalEndNormalTransition_eq,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredOriginalEndConnectionRate.actualPreferredChart_originalEndNormalTransition_orthogonal,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredOriginalEndConnectionRate.actualPreferredChart_originalEndConnection_germ,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredOriginalEndConnectionRate.actualPreferredChart_originalEndConnection_firstJet,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredOriginalEndConnectionRate.actualPreferredChart_originalEnd_parallel,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredOriginalEndConnectionRate.actualPreferredOriginalEndConnectionRate,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredOriginalEndConnectionRate.actualPreferredOriginalEndConnectionRate_zero
  ] do
    if env.contains name then
      throwError "Actual preferred original end-rate declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualPreferredOriginalEndConnectionRate

variable {K : Representative} {d : ImmersedDisk K}
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- One fixed restricted chart seeing the actual original surface point sees
its entire ORIGINAL open normal disk, for EVERY original EndTime. -/
theorem actualPreferredChart_originalEnd_inverse_coordinates (G : Geometry d)
    (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hp : surfaceMap d (originalEndSurfacePoint d side c t) ∈
      (actualPreferredRestrictedNormalChart G s).chart.target)
    (v : N2) (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) ∈
        (actualPreferredRestrictedNormalChart G s).chart.target ∧
    (actualPreferredRestrictedNormalChart G s).chart.symm
        (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t)) =
      originalFourCoordinateSplit.symm
        (fixedSurfaceChart G s (originalEndSurfacePoint d side c t),
          actualRelativeSeamChartMatrix G side s
            (fixedSurfaceChart G s (originalEndSurfacePoint d side c t)) v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let p := originalEndSurfacePoint d side c t
  let C := (actualRelativeGaugedNormalChart G s).chart
  let R := (actualPreferredRestrictedNormalChart G s).chart
  let w := originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t)
  have hpu : surfaceMap d p ∈ C.target :=
    actualPreferredRestrictedNormalChart_target_subset G s hp
  have hparts := (actualRelativeGaugedChart_surface_target_iff G s p).mp hpu
  have hcore : baseCoordinates (C.symm (surfaceMap d p)) ∈ actualPreferredBaseCore G s :=
    actualPreferredRestrictedNormalChart_base_mem_core G s
      (R.symm (surfaceMap d p)) (R.map_target hp)
  change baseCoordinates (surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p) ∈
    actualPreferredBaseCore G s at hcore
  rw [actualRelativeGaugedChart_surface_baseCoordinates G s p hpu] at hcore
  have hc := actualGaugedChart_originalEnd_inverse_coordinates G side s c t
    hparts.1 hparts.2 v hv
  have hpre : C.symm w ∈ R.source := by
    apply (actualPreferredRestrictedNormalChart_source G s (C.symm w)).mpr
    refine ⟨C.map_target hc.1, ?_⟩
    rw [hc.2, actualBaseCoordinates_eq_originalSplit,
      originalFourCoordinateSplit.apply_symm_apply]
    exact hcore
  have hvalue : R (C.symm w) = w := C.right_inv hc.1
  constructor
  · change w ∈ R.target
    rw [← hvalue]
    exact R.map_source hpre
  · exact hc.2

/-- The z-parametrized original map retains its max convention. -/
theorem actualPreferredChart_originalTube_inverse_coordinates (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2)
    (hp : surfaceMap d (surfaceEndPoint (d := d) side z) ∈
      (actualPreferredRestrictedNormalChart G s).chart.target)
    (v : Model 2) (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    originalEndTube (d := d) side z v ∈
        (actualPreferredRestrictedNormalChart G s).chart.target ∧
    (actualPreferredRestrictedNormalChart G s).chart.symm
        (originalEndTube (d := d) side z v) =
      originalFourCoordinateSplit.symm
        (fixedSurfaceChart G s (surfaceEndPoint (d := d) side z),
          actualRelativeSeamChartMatrix G side s
            (fixedSurfaceChart G s (surfaceEndPoint (d := d) side z)) v) := by
  rw [originalCoordinateEndTube_eq, originalCoordinateEndSurfacePoint_eq] at *
  exact actualPreferredChart_originalEnd_inverse_coordinates G side s
    (Circle.exp (z 0)) (originalCoordinateEndTime z) hp v hv

/-- The actual derivative-defined end matrix is unchanged because both
inverse chart functions are literally equal, on the whole model function. -/
theorem actualPreferredChart_originalEndNormalTransition_eq (G : Geometry d)
    (side : Bool) (s : Surface d) :
    endNormalTransitionInFrame G (actualPreferredRestrictedNormalChart G s)
        (originalEndTube (d := d)) side =
      endNormalTransitionInFrame G (actualRelativeGaugedNormalChart G s)
        (originalEndTube (d := d)) side := rfl

/-- Actual O(2) for the restricted chart; no native determinant +1 is assumed. -/
theorem actualPreferredChart_originalEndNormalTransition_orthogonal (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2)
    (hp : surfaceMap d (surfaceEndPoint (d := d) side z) ∈
      (actualPreferredRestrictedNormalChart G s).chart.target) :
    ∀ v w : Model 2,
      inner ℝ
        (endNormalTransitionInFrame G (actualPreferredRestrictedNormalChart G s)
          (originalEndTube (d := d)) side z v)
        (endNormalTransitionInFrame G (actualPreferredRestrictedNormalChart G s)
          (originalEndTube (d := d)) side z w) = inner ℝ v w := by
  have hpu := actualPreferredRestrictedNormalChart_target_subset G s hp
  have hparts := (actualRelativeGaugedChart_surface_target_iff G s
    (surfaceEndPoint (d := d) side z)).mp hpu
  rw [actualPreferredChart_originalEndNormalTransition_eq]
  exact actualGaugedChart_originalEndNormalTransition_orthogonal G side s z hparts.1 hparts.2

/-- The actual whole-model extension agrees on a neighborhood of the exact
base coordinate in the original rate expression. This is an actual germ,
not merely equality of coefficients at one point. -/
theorem actualPreferredChart_originalEndConnection_germ (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2)
    (hp : surfaceMap d (surfaceEndPoint (d := d) side z) ∈
      (actualPreferredRestrictedNormalChart G s).chart.target) :
    actualRelativeConnectionWholeModel G s =ᶠ[
      𝓝 (baseCoordinates ((actualPreferredRestrictedNormalChart G s).chart.symm
        (originalEndTube (d := d) side z 0)))]
      actualRelativeEndCorrectedConnection G s := by
  let R := (actualPreferredRestrictedNormalChart G s).chart
  have htarget : originalEndTube (d := d) side z 0 ∈ R.target := by
    rw [originalCoordinateEndTube_zero]
    exact hp
  have hcore := actualPreferredRestrictedNormalChart_base_mem_core G s
    (R.symm (originalEndTube (d := d) side z 0)) (R.map_target htarget)
  exact actualPreferredBaseCutoff_smul_eventuallyEq G s
    (actualRelativeEndCorrectedConnection G s) _ hcore

/-- Both the value and full coefficient derivative are preserved at that
actual fixed-chart base point by the proved cutoff-one germ. -/
theorem actualPreferredChart_originalEndConnection_firstJet (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2)
    (hp : surfaceMap d (surfaceEndPoint (d := d) side z) ∈
      (actualPreferredRestrictedNormalChart G s).chart.target) :
    let y := baseCoordinates ((actualPreferredRestrictedNormalChart G s).chart.symm
      (originalEndTube (d := d) side z 0))
    actualRelativeConnectionWholeModel G s y = actualRelativeEndCorrectedConnection G s y ∧
      fderiv ℝ (actualRelativeConnectionWholeModel G s) y =
        fderiv ℝ (actualRelativeEndCorrectedConnection G s) y := by
  have he := actualPreferredChart_originalEndConnection_germ G side s z hp
  exact ⟨he.eq_of_nhds, he.fderiv_eq (𝕜 := ℝ)⟩

/-- The original fixed-chart full derivative equation for the actual
restricted chart and actual globally smooth whole-model connection. -/
theorem actualPreferredChart_originalEnd_parallel (G : Geometry d)
    (side : Bool) (s : Surface d) (z : Model 2) (hz : 0 < z 1)
    (hp : surfaceMap d (surfaceEndPoint (d := d) side z) ∈
      (actualPreferredRestrictedNormalChart G s).chart.target) :
    let C := actualPreferredRestrictedNormalChart G s
    let g := endNormalTransitionInFrame G C (originalEndTube (d := d)) side
    let x := fun y : Model 2 => baseCoordinates (C.chart.symm (originalEndTube (d := d) side y 0))
    ∀ v w : Model 2,
      (fderiv ℝ g z v) w +
        actualRelativeConnectionWholeModel G s (x z) (fderiv ℝ x z v) •
          normalQuarterTurn (g z w) = 0 := by
  dsimp only
  intro v w
  let C := actualPreferredRestrictedNormalChart G s
  let g := endNormalTransitionInFrame G C (originalEndTube (d := d)) side
  let x := fun y : Model 2 => baseCoordinates (C.chart.symm (originalEndTube (d := d) side y 0))
  have hpu := actualPreferredRestrictedNormalChart_target_subset G s hp
  have hparts := (actualRelativeGaugedChart_surface_target_iff G s
    (surfaceEndPoint (d := d) side z)).mp hpu
  have hactual := actualGaugedChart_originalEnd_parallel G side s z hz hparts.1 hparts.2 v w
  change (fderiv ℝ g z v) w + actualRelativeEndCorrectedConnection G s
    (x z) (fderiv ℝ x z v) • normalQuarterTurn (g z w) = 0 at hactual
  change (fderiv ℝ g z v) w + actualRelativeConnectionWholeModel G s
    (x z) (fderiv ℝ x z v) • normalQuarterTurn (g z w) = 0
  rw [(actualPreferredChart_originalEndConnection_germ G side s z hp).eq_of_nhds]
  exact hactual

/-- Literal original scalar expression, now with the actual restricted
chart family and actual whole-model smooth coefficient. The center p is
chosen before differentiating g and x, exactly as in the original rate. -/
def actualPreferredOriginalEndConnectionRate (G : Geometry d)
    (side : Bool) (z : Model 2) : ℝ :=
  let p := surfaceEndPoint (d := d) side z
  let C := actualPreferredRestrictedNormalChart G p
  let g := endNormalTransitionInFrame G C (originalEndTube (d := d)) side
  let x := fun y : Model 2 => baseCoordinates (C.chart.symm (originalEndTube (d := d) side y 0))
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  inner ℝ (g z (e 1))
    ((fderiv ℝ g z (e 0)) (e 0) +
      actualRelativeConnectionWholeModel G p (x z) (fderiv ℝ x z (e 0)) •
        normalQuarterTurn (g z (e 0)))

/-- G-only zero of the actual original derivative-defined scalar after
BOTH actual chart restriction and actual whole-model coefficient extension. -/
theorem actualPreferredOriginalEndConnectionRate_zero (G : Geometry d)
    (side : Bool) (z : Model 2) (hz : 0 < z 1) :
    actualPreferredOriginalEndConnectionRate G side z = 0 := by
  let p := surfaceEndPoint (d := d) side z
  have hp : surfaceMap d p ∈ (actualPreferredRestrictedNormalChart G p).chart.target :=
    actualPreferredRestrictedNormalChart_cover_surface G p
  have h := actualPreferredChart_originalEnd_parallel G side p z hz hp
    (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  unfold actualPreferredOriginalEndConnectionRate
  dsimp only
  rw [h, inner_zero_right]

end KnotHolonomy.ContractRevision20261026.NativeActualPreferredOriginalEndConnectionRate
end

end

/- Exact original non-import body 4. -/
section

/-!
Actual original-end comparison of the SAME local cone tensor.  The original
circle, whole-seam time, original normal vector and full joint differential
are retained.  Only the metric's quadratic angular factor cancels the sign
of an actual O(2) end-frame matrix.  No positive end orientation is inferred.

The final comparison to the original patched metric is confined to its
already prescribed inner radius.  The original full open-radius end map is
unchanged, and no pure-cone claim is made on the outer patched annulus.

Frozen unexecuted candidate. The actual corrected-connection and whole-model
parents have genuine local strict receipts. The raw-rate and overlap imports
remain candidates at writing. There is no native/strict/adoption or global
ambient metric completion claim for this source.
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
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeActualSurfaceCoordinateDerivative
open NativeActualSurfaceOrientationCoefficient NativeActualNormalQuotientCoordinates
open NativeActualNormalizedNormalCharts NativeActualNormalQuotientBundle
open NativeActualNormalBundleCore NativeActualNormalQuotientMetric
open NativeActualWholeSeamTubeCoordinates NativeNormalFullSurfaceIntegrability
open NativeNormalCutoffCovariance NativeNormalAngularCartan NativeCanonicalEndChart
open NativePositiveNormalTransition NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalEndAgreement NativeActualNormalEndParameterRegularity
open NativeActualRelativeNormalEndInverseFunction
open NativeActualRelativeAdaptedNormalCharts NativeActualRelativeAdaptedNormalFrame
open NativeActualRelativeGaugedNormalCharts NativeActualRelativeGaugedNormalFrame
open NativeActualRelativeGaugedNormalTransition
open NativeActualRelativeEndFlatLocalConnection NativeActualRelativeEndFlatConnection
open NativeActualRelativeOriginalEndConnectionRate
open NativeActualPreferredModelExtension NativeActualPreferredBaseRestrictedNormalCharts
open NativeActualPreferredConeOverlap
open NativeActualRelativeNormalMetric NativeConeMetricNormalBounds
open KnotHolonomy.Dots.Development.ReferenceConnection

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.orthogonalFrame_norm,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.orthogonalFrameDet_sq,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.orthogonalFrame_area,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.orthogonalParallel_radial,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.orthogonalParallel_angular,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.normalCone_metric_coordinate_formula,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.orthogonalParallel_normalMetric,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.originalTubeSurfaceProjection,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.originalTubeSurfaceProjection_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.originalTubeSurfaceProjection_mfderiv,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndBaseCoordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndCoordinateMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndBaseDerivative,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndCoordinateDomain,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndCoordinateDomain_isOpen,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndBaseCoordinates_contMDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndBaseCoordinates_mem_seamDomain,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndCoordinateMap_contMDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndCoordinateMap_inverse,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndCoordinateMap_fullDerivative,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndBaseDerivative_inverse,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.originalFiberCoordinates_fderiv,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndCoordinateMap_mvfderiv,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndCoordinateMap_base,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndCoordinateMap_normal,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualOriginalEndCoordinateMap_restricted_source,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualPreferredCone_originalEnd_basePairing,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualPreferredConeTensor_originalEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualPreferredConeAmbientTensor_originalEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.nativeTubeWholeSourceDerivative,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.nativeTubeWholeSourceDerivative_inverse,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.nativeTubeWholeSourceDerivative_patched_inner,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualPreferredConeAmbientTensor_originalInnerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric.actualPreferredConeAmbientTensor_originalInnerEnd_center
  ] do
    if env.contains name then
      throwError "Actual original inner-end metric declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric

variable {K : Representative} {d : ImmersedDisk K}
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- An O(2) matrix preserves the ORIGINAL Euclidean radius, without a sign
assumption and without changing its norm instance. -/
theorem orthogonalFrame_norm (g : Model 2 →L[ℝ] Model 2)
    (hg : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v) (v : Model 2) :
    ‖g v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hg]

/-- The actual determinant may have either sign. Only its square is one. -/
theorem orthogonalFrameDet_sq (g : Model 2 →L[ℝ] Model 2)
    (hg : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v) :
    orthogonalFrameDet g ^ 2 = 1 := by
  have h00 : (g (e 0)) 0 * (g (e 0)) 0 + (g (e 0)) 1 * (g (e 0)) 1 = 1 := by
    rw [← inner_coordinates, hg, EuclideanSpace.basisFun_inner] <;>
      simp [EuclideanSpace.basisFun_apply]
  have h11 : (g (e 1)) 0 * (g (e 1)) 0 + (g (e 1)) 1 * (g (e 1)) 1 = 1 := by
    rw [← inner_coordinates, hg, EuclideanSpace.basisFun_inner] <;>
      simp [EuclideanSpace.basisFun_apply]
  have h01 : (g (e 0)) 0 * (g (e 1)) 0 + (g (e 0)) 1 * (g (e 1)) 1 = 0 := by
    rw [← inner_coordinates, hg, EuclideanSpace.basisFun_inner] <;>
      simp [EuclideanSpace.basisFun_apply]
  calc
    orthogonalFrameDet g ^ 2 =
        ((g (e 0)) 0 * (g (e 0)) 0 + (g (e 0)) 1 * (g (e 0)) 1) *
          ((g (e 1)) 0 * (g (e 1)) 0 + (g (e 1)) 1 * (g (e 1)) 1) -
        ((g (e 0)) 0 * (g (e 1)) 0 + (g (e 0)) 1 * (g (e 1)) 1) ^ 2 := by
      unfold orthogonalFrameDet
      ring
    _ = 1 := by rw [h00, h11, h01]; norm_num

/-- Native signed area transforms by the actual determinant. Its sign is
not changed to prove a metric statement. -/
theorem orthogonalFrame_area (g : Model 2 →L[ℝ] Model 2)
    (hg : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v) (w xi : Model 2) :
    normalArea (g w) (g xi) = orthogonalFrameDet g * normalArea w xi := by
  have h := hg (normalQuarterTurn w) xi
  rw [orthogonalQuarterTurnDet g hg w, real_inner_smul_left,
    ← normalArea_eq_quarterTurn_inner, ← normalArea_eq_quarterTurn_inner] at h
  have hsq := orthogonalFrameDet_sq g hg
  calc
    normalArea (g w) (g xi) = orthogonalFrameDet g *
        (orthogonalFrameDet g * normalArea (g w) (g xi)) := by
      rw [← mul_assoc, ← sq, hsq, one_mul]
    _ = orthogonalFrameDet g * normalArea w xi := by rw [h]

/-- The real original plus-sign parallel equation removes the entire
angular drift from the radial numerator. -/
theorem orthogonalParallel_radial (g : Model 2 →L[ℝ] Model 2)
    (hg : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v)
    (w xi drift : Model 2) (a : ℝ)
    (hparallel : drift + a • normalQuarterTurn (g w) = 0) :
    inner ℝ (g w) (drift + g xi) = inner ℝ w xi := by
  have hd : drift = -a • normalQuarterTurn (g w) := by
    simpa only [zero_sub, neg_smul] using (eq_sub_iff_add_eq.mpr hparallel)
  rw [hd]
  simp only [inner_add_right, real_inner_smul_right, quarterTurn_orthogonal,
    mul_zero, zero_add, hg]

/-- The corrected angular component retains the actual determinant.
The cancellation of its square belongs only to the subsequent metric. -/
theorem orthogonalParallel_angular (g : Model 2 →L[ℝ] Model 2)
    (hg : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v)
    (w xi drift : Model 2) (hw : w ≠ 0) (a : ℝ)
    (hparallel : drift + a • normalQuarterTurn (g w) = 0) :
    normalAngular (g w) (drift + g xi) + a =
      orthogonalFrameDet g * normalAngular w xi := by
  have hd : drift = -a • normalQuarterTurn (g w) := by
    simpa only [zero_sub, neg_smul] using (eq_sub_iff_add_eq.mpr hparallel)
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  unfold normalAngular
  rw [hd, normalArea_eq_quarterTurn_inner, inner_add_right, real_inner_smul_right,
    quarterTurn_inner, real_inner_self_eq_norm_sq, orthogonalFrame_norm g hg,
    ← normalArea_eq_quarterTurn_inner, orthogonalFrame_area g hg]
  field_simp [hn] <;> ring

/-- Literal equality between the contract's angular coefficient formula
and the already existing normal-cone tensor in the SAME E2 carrier. -/
theorem normalCone_metric_coordinate_formula (nu : ℝ) (w xi eta : N2) :
    NormalCone.metric nu w xi eta =
      (inner ℝ w xi / ‖w‖) * (inner ℝ w eta / ‖w‖) +
        ‖w‖ ^ 2 / nu ^ 2 * normalAngular w xi * normalAngular w eta := by
  have hJ (v : N2) : NormalCone.quarterTurn v = normalQuarterTurn v := by
    apply coordinate_ext <;>
      simp [NormalCone.quarterTurn, normalQuarterTurn]
  by_cases hw : w = 0
  · subst w
    simp [NormalCone.metric, NormalCone.radialForm_apply, NormalCone.coneAngularForm_apply,
      NormalCone.angularForm_apply, NormalCone.radialUnit, NormalCone.angularUnit,
      normalAngular, normalArea_eq_quarterTurn_inner, hJ]
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    by_cases hnu : nu = 0
    · subst nu
      simp only [NormalCone.metric, NormalCone.radialForm_apply, NormalCone.radialUnit,
        NormalCone.coneAngularForm_apply, real_inner_smul_left, inv_zero, zero_mul,
        zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_zero,
        mul_zero, add_zero, div_eq_mul_inv]
      ring
    · simp only [NormalCone.metric, NormalCone.radialForm_apply, NormalCone.radialUnit,
        NormalCone.coneAngularForm_apply, NormalCone.angularForm_apply, NormalCone.angularUnit,
        real_inner_smul_left, hJ, ← normalArea_eq_quarterTurn_inner, normalAngular,
        div_eq_mul_inv, inv_pow]
      field_simp [hn, hnu] <;> ring

/-- Full normal part of the actual cone pairing for two arbitrary tangent
vectors. The two determinant factors cancel as det(g)^2=1, even if det(g)<0. -/
theorem orthogonalParallel_normalMetric (g : Model 2 →L[ℝ] Model 2)
    (hg : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v)
    (nu : ℝ) (w xi eta driftXi driftEta : Model 2) (hw : w ≠ 0)
    (aXi aEta : ℝ)
    (hXi : driftXi + aXi • normalQuarterTurn (g w) = 0)
    (hEta : driftEta + aEta • normalQuarterTurn (g w) = 0) :
    (inner ℝ (g w) (driftXi + g xi) / ‖g w‖) *
        (inner ℝ (g w) (driftEta + g eta) / ‖g w‖) +
      ‖g w‖ ^ 2 / nu ^ 2 *
        (normalAngular (g w) (driftXi + g xi) + aXi) *
        (normalAngular (g w) (driftEta + g eta) + aEta) =
      NormalCone.metric nu w xi eta := by
  rw [orthogonalParallel_radial g hg w xi driftXi aXi hXi,
    orthogonalParallel_radial g hg w eta driftEta aEta hEta,
    orthogonalParallel_angular g hg w xi driftXi hw aXi hXi,
    orthogonalParallel_angular g hg w eta driftEta hw aEta hEta,
    orthogonalFrame_norm g hg, normalCone_metric_coordinate_formula]
  have hsq := orthogonalFrameDet_sq g hg
  calc
    _ = (inner ℝ w xi / ‖w‖) * (inner ℝ w eta / ‖w‖) +
        ‖w‖ ^ 2 / nu ^ 2 * (orthogonalFrameDet g ^ 2) *
          normalAngular w xi * normalAngular w eta := by ring
    _ = _ := by rw [hsq, mul_one]

/-- Literal original surface projection of the joint tube source. -/
def originalTubeSurfaceProjection (z : Source × SeamTime d) : Circle × SeamTime d :=
  (z.1.1, z.2)

theorem originalTubeSurfaceProjection_contMDiff :
    ContMDiff (wholeSeamTubeModel) surfaceEndModel ∞
      (originalTubeSurfaceProjection (d := d)) :=
  (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd

theorem originalTubeSurfaceProjection_mfderiv
    (z : Source × SeamTime d) (u : TangentSpace wholeSeamTubeModel z) :
    mfderiv wholeSeamTubeModel surfaceEndModel originalTubeSurfaceProjection z u =
      (u.1.1, u.2) := by
  have hf := (hasMFDerivAt_fst (I := 𝓡 1) (I' := 𝓘(ℝ, Model 2)) z.1).comp z
    (hasMFDerivAt_fst (I := sourceModel) (I' := 𝓘(ℝ, ℝ)) z)
  have hs := hasMFDerivAt_snd (I := sourceModel) (I' := 𝓘(ℝ, ℝ)) z
  have h := (hf.prodMk hs).mfderiv
  exact congrArg (fun L => L u) h

/-- Same original surface seam followed by its actual preferred chart. -/
def actualOriginalEndBaseCoordinates (G : Geometry d) (side : Bool) (s : Surface d)
    (z : Source × SeamTime d) : Model 2 :=
  fixedSurfaceChart G s (originalSurfaceSeam (d := d) side
    (originalTubeSurfaceProjection z))

/-- Joint coordinates formed with the actual seam unit frame, on the whole
signed seam. Its restriction to nonnegative time is the actual tube inverse. -/
def actualOriginalEndCoordinateMap (G : Geometry d) (side : Bool) (s : Surface d)
    (z : Source × SeamTime d) : Model 4 :=
  originalFourCoordinateSplit.symm
    (actualOriginalEndBaseCoordinates G side s z,
      actualRelativeSeamChartMatrix G side s (actualOriginalEndBaseCoordinates G side s z)
        z.1.2)

/-- The derivative is vector-valued only in the ORIGINAL Model2 chart;
the actual joint source tangent is never replaced. -/
def actualOriginalEndBaseDerivative (G : Geometry d) (side : Bool) (s : Surface d)
    (z : Source × SeamTime d) : TangentSpace wholeSeamTubeModel z →L[ℝ] Model 2 :=
  mvfderiv wholeSeamTubeModel (actualOriginalEndBaseCoordinates G side s) z

/-- The actual preferred-base membership region on the WHOLE signed seam.
It does not impose a smaller radius or a positive-time replacement. -/
def actualOriginalEndCoordinateDomain (G : Geometry d) (side : Bool) (s : Surface d) :
    Set (Source × SeamTime d) :=
  (fun z => originalSurfaceSeam (d := d) side (originalTubeSurfaceProjection z)) ⁻¹'
    (normalizedBaseSet G s ∩ (fixedSurfaceChart G s).source)

theorem actualOriginalEndCoordinateDomain_isOpen (G : Geometry d) (side : Bool)
    (s : Surface d) : IsOpen (actualOriginalEndCoordinateDomain G side s) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hsurf := (originalSurfaceSeam_smooth G side).comp
    (originalTubeSurfaceProjection_contMDiff (d := d))
  exact ((normalizedBaseSet_isOpen G s).inter (isOpen_extChartAt_source (I := 𝓡 2) s)).preimage
    hsurf.continuous

theorem actualOriginalEndBaseCoordinates_contMDiffAt (G : Geometry d) (side : Bool)
    (s : Surface d) (z : Source × SeamTime d)
    (hz : z ∈ actualOriginalEndCoordinateDomain G side s) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffAt wholeSeamTubeModel 𝓘(ℝ, Model 2) ∞
      (actualOriginalEndBaseCoordinates G side s) z := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (contMDiffAt_extChartAt' (I := 𝓡 2) (by
    simpa only [fixedSurfaceChart, extChartAt_source] using hz.2)).comp z
    ((originalSurfaceSeam_smooth G side).comp originalTubeSurfaceProjection_contMDiff).contMDiffAt

theorem actualOriginalEndBaseCoordinates_mem_seamDomain (G : Geometry d) (side : Bool)
    (s : Surface d) (z : Source × SeamTime d)
    (hz : z ∈ actualOriginalEndCoordinateDomain G side s) :
    actualOriginalEndBaseCoordinates G side s z ∈ actualRelativeSeamConnectionDomain G side s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let p := originalSurfaceSeam (d := d) side (originalTubeSurfaceProjection z)
  have he : (fixedSurfaceChart G s).symm (fixedSurfaceChart G s p) = p :=
    (fixedSurfaceChart G s).left_inv hz.2
  refine ⟨⟨(fixedSurfaceChart G s).map_source hz.2, ?_⟩, ?_⟩
  · change (fixedSurfaceChart G s).symm (fixedSurfaceChart G s p) ∈ normalizedBaseSet G s
    rw [he]
    exact hz.1
  · change (fixedSurfaceChart G s).symm (fixedSurfaceChart G s p) ∈
      wholeSeamSurfaceNormalDomain G side
    rw [he]
    exact originalSurfaceSeam_mem_wholeSeamTubeTarget G side z.1.1 z.2

theorem actualOriginalEndCoordinateMap_contMDiffAt (G : Geometry d) (side : Bool)
    (s : Surface d) (z : Source × SeamTime d)
    (hz : z ∈ actualOriginalEndCoordinateDomain G side s) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffAt wholeSeamTubeModel 𝓘(ℝ, Model 4) ∞
      (actualOriginalEndCoordinateMap G side s) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hb := actualOriginalEndBaseCoordinates_contMDiffAt G side s z hz
  have hy := actualOriginalEndBaseCoordinates_mem_seamDomain G side s z hz
  have hg := (actualRelativeSeamChartMatrix_contDiffOn G side s).contDiffAt
    ((actualRelativeSeamConnectionDomain_isOpen G side s).mem_nhds hy)
  have hg' := hg.contMDiffAt.comp z hb
  have hn : ContMDiffAt wholeSeamTubeModel 𝓘(ℝ, Model 2) ∞
      (fun q : Source × SeamTime d => q.1.2) z :=
    contMDiffAt_snd.comp z contMDiffAt_fst
  have hsplit : ContMDiff 𝓘(ℝ, Model 2 × Model 2) 𝓘(ℝ, Model 4) ∞
      (originalFourCoordinateSplit.symm : Model 2 × Model 2 → Model 4) :=
    originalFourCoordinateSplit.symm.contDiff.contMDiff
  exact (hsplit (actualOriginalEndBaseCoordinates G side s z,
    actualRelativeSeamChartMatrix G side s (actualOriginalEndBaseCoordinates G side s z)
      z.1.2)).comp z (hb.prodMk_space (hg'.clm_apply hn))

/-- The actual inverse equation on the original halfspace, including t=0.
The proof consumes the already constructed actual end frame and SAME F_L. -/
theorem actualOriginalEndCoordinateMap_inverse (G : Geometry d) (side : Bool)
    (s : Surface d) (z : Source × SeamTime d)
    (hz : z ∈ originalEndParameterRegion d side)
    (hs : z ∈ actualOriginalEndCoordinateDomain G side s) :
    wholeSeamTubeMap d side z ∈ (actualRelativeGaugedNormalChart G s).chart.target ∧
      (actualRelativeGaugedNormalChart G s).chart.symm (wholeSeamTubeMap d side z) =
        actualOriginalEndCoordinateMap G side s z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rcases z with ⟨⟨c, v⟩, τ⟩
  let t : EndTime := ⟨(τ : ℝ), hz.2⟩
  have ht : seamTimeOfEndTime d t = τ := Subtype.ext rfl
  have hp : originalSurfaceSeam (d := d) side (c, τ) =
      originalEndSurfacePoint d side c t := by
    simpa only [ht] using originalSurfaceSeam_nonnegative_time G side c t
  have hh : wholeSeamTubeMap d side ((c, v), τ) =
      originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) := by
    rw [← ht, wholeSeamTube_nonnegative_time]
  have hsp : originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s ∧
      originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source := by
    simpa only [actualOriginalEndCoordinateDomain, mem_preimage, mem_inter_iff,
      originalTubeSurfaceProjection, hp] using hs
  have h := actualGaugedChart_originalEnd_inverse_coordinates G side s c t
    hsp.1 hsp.2 v hz.1
  rw [hh]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp only [actualOriginalEndCoordinateMap, actualOriginalEndBaseCoordinates,
    originalTubeSurfaceProjection, hp]

/-- The full derivative of the actual inverse coordinates at every
nonnegative time. A unique halfspace differential, already qualified in
the actual end-IFT module, supplies the time-zero boundary as well. -/
theorem actualOriginalEndCoordinateMap_fullDerivative (G : Geometry d) (side : Bool)
    (s : Surface d) (z : Source × SeamTime d)
    (hz : z ∈ originalEndParameterRegion d side)
    (hs : z ∈ actualOriginalEndCoordinateDomain G side s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ u : TangentSpace wholeSeamTubeModel z,
      actualPreferredConeInverseDerivative G s (wholeSeamTubeMap d side z)
        (mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side) z u) =
      mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let C := actualRelativeGaugedNormalChart G s
  let H := wholeSeamTubeMap d side
  let W := actualOriginalEndCoordinateMap G side s
  let U := actualOriginalEndCoordinateDomain G side s
  let A := originalEndParameterRegion d side ∩ U
  have hpoint := actualOriginalEndCoordinateMap_inverse G side s z hz hs
  have hi := (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hpoint.1)).mdifferentiableAt
    (by simp)
  have hH : MDifferentiableAt wholeSeamTubeModel (𝓡 4) H z :=
    (wholeSeamTubeMap_contMDiff G side z).mdifferentiableAt (by simp)
  have hW := (actualOriginalEndCoordinateMap_contMDiffAt G side s z hs).mdifferentiableAt
    (by simp)
  have hcomp := hi.comp z hH
  have hunique : UniqueMDiffWithinAt wholeSeamTubeModel A z :=
    (originalEndParameterRegion_uniqueMDiffWithinAt d side z hz).inter
      ((actualOriginalEndCoordinateDomain_isOpen G side s).mem_nhds hs)
  have he : ∀ w ∈ A, (C.chart.symm ∘ H) w = W w :=
    fun w hw => (actualOriginalEndCoordinateMap_inverse G side s w hw.1 hw.2).2
  have hd := mfderivWithin_congr_of_mem (I := wholeSeamTubeModel) (I' := 𝓘(ℝ, Model 4))
    (s := A) he ⟨hz, hs⟩
  rw [mfderivWithin_eq_mfderiv hunique hcomp,
    mfderivWithin_eq_mfderiv hunique hW] at hd
  intro u
  have hv := congrArg (fun L => (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (C.chart.symm (H z))) (L u)) hd
  have hc := mvfderiv_comp_apply z hi hH u
  change mvfderiv wholeSeamTubeModel (C.chart.symm ∘ H) z u =
      mvfderiv wholeSeamTubeModel W z u at hv
  rw [hc] at hv
  exact hv

/-- The whole-model surface tensor sees the actual original surface
differential, after the actual preferred inverse cancels its own chart. -/
theorem actualOriginalEndBaseDerivative_inverse (G : Geometry d) (side : Bool)
    (s : Surface d) (z : Source × SeamTime d)
    (hz : z ∈ actualOriginalEndCoordinateDomain G side s) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u : TangentSpace wholeSeamTubeModel z,
      fixedSurfaceParamDerivative G s (actualOriginalEndBaseCoordinates G side s z)
        (actualOriginalEndBaseDerivative G side s z u) =
      mfderiv surfaceEndModel (𝓡 2) (originalSurfaceSeam (d := d) side)
        (originalTubeSurfaceProjection z) (u.1.1, u.2) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let b := actualOriginalEndBaseCoordinates G side s
  let P := fun q : Source × SeamTime d =>
    originalSurfaceSeam (d := d) side (originalTubeSurfaceProjection q)
  have hb := (actualOriginalEndBaseCoordinates_contMDiffAt G side s z hz).mdifferentiableAt (by simp)
  have hy := (actualOriginalEndBaseCoordinates_mem_seamDomain G side s z hz).1.1
  have hi := (fixedSurfaceInverse_smoothAt G s (b z) hy).mdifferentiableAt (by simp)
  have hproj : MDifferentiableAt wholeSeamTubeModel surfaceEndModel
      (originalTubeSurfaceProjection (d := d)) z :=
    (originalTubeSurfaceProjection_contMDiff (d := d) z).mdifferentiableAt (by simp)
  have hsurf : MDifferentiableAt surfaceEndModel (𝓡 2)
      (originalSurfaceSeam (d := d) side) (originalTubeSurfaceProjection z) :=
    (originalSurfaceSeam_smooth G side (originalTubeSurfaceProjection z)).mdifferentiableAt
      (by simp)
  have he : ((fixedSurfaceChart G s).symm ∘ b) =ᶠ[𝓝 z] P := by
    filter_upwards [(actualOriginalEndCoordinateDomain_isOpen G side s).mem_nhds hz] with q hq
    exact (fixedSurfaceChart G s).left_inv hq.2
  intro u
  have h := mfderiv_comp_apply z hi hb u
  rw [he.mfderiv_eq] at h
  change mfderiv wholeSeamTubeModel (𝓡 2) P z u =
    (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) (fixedSurfaceChart G s).symm (b z))
      ((mfderiv wholeSeamTubeModel 𝓘(ℝ, Model 2) b z) u) at h
  have hP := mfderiv_comp_apply z hsurf hproj u
  change mfderiv wholeSeamTubeModel (𝓡 2) P z u =
    mfderiv surfaceEndModel (𝓡 2) (originalSurfaceSeam (d := d) side)
      (originalTubeSurfaceProjection z)
      (mfderiv wholeSeamTubeModel surfaceEndModel originalTubeSurfaceProjection z u) at hP
  have hp := originalTubeSurfaceProjection_mfderiv z u
  have h' := h.symm.trans hP
  change fixedSurfaceParamDerivative G s (b z) (actualOriginalEndBaseDerivative G side s z u) =
    mfderiv surfaceEndModel (𝓡 2) (originalSurfaceSeam (d := d) side)
      (originalTubeSurfaceProjection z)
      (mfderiv wholeSeamTubeModel surfaceEndModel originalTubeSurfaceProjection z u) at h'
  rw [hp] at h'
  exact h'

/-- Ordinary finite-dimensional calculus for the ACTUAL full fibre-linear
coordinate map. Both the base derivative and the normal drift are present. -/
theorem originalFiberCoordinates_fderiv (g : Model 2 → Model 2 →L[ℝ] Model 2)
    (y w dy dw : Model 2) (hg : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun q : Model 2 × Model 2 =>
      originalFourCoordinateSplit.symm (q.1, g q.1 q.2)) (y, w) (dy, dw) =
      originalFourCoordinateSplit.symm (dy, (fderiv ℝ g y dy) w + g y dw) := by
  have hfst : HasFDerivAt (Prod.fst : Model 2 × Model 2 → Model 2)
      (ContinuousLinearMap.fst ℝ (Model 2) (Model 2)) (y, w) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : Model 2 × Model 2 → Model 2)
      (ContinuousLinearMap.snd ℝ (Model 2) (Model 2)) (y, w) := hasFDerivAt_snd
  have hgfst := hg.hasFDerivAt.comp (y, w) hfst
  have hn := hgfst.clm_apply hsnd
  have hp := hfst.prodMk hn
  have h := (originalFourCoordinateSplit.symm.toContinuousLinearMap.hasFDerivAt.comp
    (y, w) hp).fderiv
  have h' := congrArg (fun L : (Model 2 × Model 2) →L[ℝ] Model 4 => L (dy, dw)) h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearEquiv.coe_coe, Function.comp_def, add_comm] using h'

/-- Full joint derivative on Circle × E2 × SeamTime. The source tangent
and the original normal tangent conversion are explicit, including at time 0. -/
theorem actualOriginalEndCoordinateMap_mvfderiv (G : Geometry d) (side : Bool)
    (s : Surface d) (z : Source × SeamTime d)
    (hz : z ∈ actualOriginalEndCoordinateDomain G side s)
    (u : TangentSpace wholeSeamTubeModel z) :
    mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z u =
      originalFourCoordinateSplit.symm
        (actualOriginalEndBaseDerivative G side s z u,
          (fderiv ℝ (actualRelativeSeamChartMatrix G side s)
            (actualOriginalEndBaseCoordinates G side s z)
            (actualOriginalEndBaseDerivative G side s z u)) z.1.2 +
          actualRelativeSeamChartMatrix G side s (actualOriginalEndBaseCoordinates G side s z)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1.2) u.1.2)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let b := actualOriginalEndBaseCoordinates G side s
  let g := actualRelativeSeamChartMatrix G side s
  let q := fun z : Source × SeamTime d => (b z, z.1.2)
  let f := fun a : Model 2 × Model 2 => originalFourCoordinateSplit.symm (a.1, g a.1 a.2)
  have hb := (actualOriginalEndBaseCoordinates_contMDiffAt G side s z hz).mdifferentiableAt (by simp)
  have hn : MDifferentiableAt wholeSeamTubeModel 𝓘(ℝ, Model 2)
      (fun a : Source × SeamTime d => a.1.2) z :=
    mdifferentiableAt_snd.comp z mdifferentiableAt_fst
  have hy := actualOriginalEndBaseCoordinates_mem_seamDomain G side s z hz
  have hg : DifferentiableAt ℝ g (b z) :=
    ((actualRelativeSeamChartMatrix_contDiffOn G side s).contDiffAt
      ((actualRelativeSeamConnectionDomain_isOpen G side s).mem_nhds hy)).differentiableAt (by simp)
  have hgfst : DifferentiableAt ℝ (fun a : Model 2 × Model 2 => g a.1) (q z) := by
    change DifferentiableAt ℝ (g ∘ (Prod.fst : Model 2 × Model 2 → Model 2)) (q z)
    exact hg.comp (q z) differentiableAt_fst
  have hf : DifferentiableAt ℝ f (q z) :=
    originalFourCoordinateSplit.symm.differentiableAt.comp (q z)
      (differentiableAt_fst.prodMk (hgfst.clm_apply differentiableAt_snd))
  have hnormal : mfderiv wholeSeamTubeModel 𝓘(ℝ, Model 2)
      (fun a : Source × SeamTime d => a.1.2) z u = u.1.2 := by
    have h := mfderiv_comp_apply (I := wholeSeamTubeModel) (I' := sourceModel)
      (I'' := 𝓘(ℝ, Model 2)) z mdifferentiableAt_snd mdifferentiableAt_fst u
    simp only [Function.comp_def, mfderiv_snd, mfderiv_fst] at h
    exact h.trans (by rfl)
  have hqdiff : MDifferentiableAt wholeSeamTubeModel 𝓘(ℝ, Model 2 × Model 2) q z :=
    hb.prodMk_space hn
  have hq : mvfderiv wholeSeamTubeModel q z u =
      (actualOriginalEndBaseDerivative G side s z u,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1.2) u.1.2) := by
    apply Prod.ext
    · have hfst : MDifferentiableAt 𝓘(ℝ, Model 2 × Model 2) 𝓘(ℝ, Model 2)
          (Prod.fst : Model 2 × Model 2 → Model 2) (q z) :=
        differentiableAt_fst.mdifferentiableAt
      have hh := mvfderiv_comp_apply z hfst hqdiff u
      rw [mvfderiv_eq_fderiv, fderiv_fst] at hh
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst'] at hh
      change actualOriginalEndBaseDerivative G side s z u =
        (mvfderiv wholeSeamTubeModel q z u).1 at hh
      exact hh.symm
    · have hsnd : MDifferentiableAt 𝓘(ℝ, Model 2 × Model 2) 𝓘(ℝ, Model 2)
          (Prod.snd : Model 2 × Model 2 → Model 2) (q z) :=
        differentiableAt_snd.mdifferentiableAt
      have hh := mvfderiv_comp_apply z hsnd hqdiff u
      rw [mvfderiv_eq_fderiv, fderiv_snd] at hh
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at hh
      change (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1.2)
        (mfderiv wholeSeamTubeModel 𝓘(ℝ, Model 2)
          (fun a : Source × SeamTime d => a.1.2) z u) =
        (mvfderiv wholeSeamTubeModel q z u).2 at hh
      rw [hnormal] at hh
      exact hh.symm
  have h := mvfderiv_comp_apply z hf.mdifferentiableAt hqdiff u
  rw [mvfderiv_eq_fderiv] at h
  change mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z u =
    fderiv ℝ f (q z) (mvfderiv wholeSeamTubeModel q z u) at h
  rw [hq] at h
  exact h.trans (originalFiberCoordinates_fderiv g (b z) z.1.2
    (actualOriginalEndBaseDerivative G side s z u)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1.2) u.1.2) hg)

theorem actualOriginalEndCoordinateMap_base (G : Geometry d) (side : Bool)
    (s : Surface d) (z : Source × SeamTime d) :
    baseCoordinates (actualOriginalEndCoordinateMap G side s z) =
      actualOriginalEndBaseCoordinates G side s z := by
  rw [actualBaseCoordinates_eq_originalSplit]
  exact congrArg Prod.fst (originalFourCoordinateSplit.apply_symm_apply _)

theorem actualOriginalEndCoordinateMap_normal (G : Geometry d) (side : Bool)
    (s : Surface d) (z : Source × SeamTime d) :
    normalProjection (actualOriginalEndCoordinateMap G side s z) =
      actualRelativeSeamChartMatrix G side s (actualOriginalEndBaseCoordinates G side s z) z.1.2 := by
  rw [actualNormalProjection_eq_originalSplit]
  exact congrArg Prod.snd (originalFourCoordinateSplit.apply_symm_apply _)

/-- Every original normal vector of the ORIGINAL radius remains in the
restricted chart whenever its base is in that chart's actual chosen core. -/
theorem actualOriginalEndCoordinateMap_restricted_source (G : Geometry d) (side : Bool)
    (s : Surface d) (z : Source × SeamTime d)
    (hz : z ∈ originalEndParameterRegion d side)
    (hs : z ∈ actualOriginalEndCoordinateDomain G side s)
    (hc : actualOriginalEndBaseCoordinates G side s z ∈ actualPreferredBaseCore G s) :
    actualOriginalEndCoordinateMap G side s z ∈
      (actualPreferredRestrictedNormalChart G s).chart.source := by
  have hi := actualOriginalEndCoordinateMap_inverse G side s z hz hs
  rw [actualPreferredRestrictedNormalChart_source,
    actualOriginalEndCoordinateMap_base]
  refine ⟨?_, hc⟩
  rw [← hi.2]
  exact (actualRelativeGaugedNormalChart G s).chart.map_target hi.1

/-- Exact tangent pairing in the ACTUAL surface metric. In particular the
literal knot speed is not normalized to one. -/
theorem actualPreferredCone_originalEnd_basePairing (G : Geometry d) (side : Bool)
    (s : Surface d) (c : Circle) (t : EndTime) (w : N2)
    (hs : originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source)
    (hc : fixedSurfaceChart G s (originalEndSurfacePoint d side c t) ∈ actualPreferredBaseCore G s)
    (u v : TangentSpace wholeSeamTubeModel ((c, w), seamTimeOfEndTime d t)) :
    coneBaseTensor (actualPreferredWholeModelMetric G s)
      (actualOriginalEndCoordinateMap G side s ((c, w), seamTimeOfEndTime d t))
      (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s)
        ((c, w), seamTimeOfEndTime d t) u)
      (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s)
        ((c, w), seamTimeOfEndTime d t) v) =
    tubeLongitudinalSpeed (endKnot (K := K) side) c ^ 2 *
      tubeLongitudeForm c u.1.1 * tubeLongitudeForm c v.1.1 + u.2 * v.2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let z : Source × SeamTime d := ((c, w), seamTimeOfEndTime d t)
  let y := fixedSurfaceChart G s (originalEndSurfacePoint d side c t)
  have hz : z ∈ actualOriginalEndCoordinateDomain G side s := by
    change originalSurfaceSeam (d := d) side (c, seamTimeOfEndTime d t) ∈
      normalizedBaseSet G s ∩ (fixedSurfaceChart G s).source
    rw [originalSurfaceSeam_nonnegative_time G side c t]
    exact ⟨hs, hb⟩
  have hy : actualOriginalEndBaseCoordinates G side s z = y := by
    change fixedSurfaceChart G s (originalSurfaceSeam (d := d) side
      (c, seamTimeOfEndTime d t)) = y
    rw [originalSurfaceSeam_nonnegative_time G side c t]
  have hd (a : TangentSpace wholeSeamTubeModel z) :
      baseCoordinates (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z a) =
        actualOriginalEndBaseDerivative G side s z a := by
    rw [actualOriginalEndCoordinateMap_mvfderiv G side s z hz a,
      actualBaseCoordinates_eq_originalSplit, originalFourCoordinateSplit.apply_symm_apply]
  have hi : (fixedSurfaceChart G s).symm (actualOriginalEndBaseCoordinates G side s z) =
      originalEndSurfacePoint d side c t := by
    rw [hy]
    exact (fixedSurfaceChart G s).left_inv hb
  have hsurface := actualChosenSurfaceProductMetric_originalEnd G side c t
    (u.1.1, u.2) (v.1.1, v.2)
  have hmetric := actualPreferredWholeModelMetric_on_core G s
    (actualOriginalEndBaseCoordinates G side s z) (by rw [hy]; exact hc)
    (actualOriginalEndBaseDerivative G side s z u)
    (actualOriginalEndBaseDerivative G side s z v)
  rw [actualOriginalEndBaseDerivative_inverse G side s z hz u,
    actualOriginalEndBaseDerivative_inverse G side s z hz v, hi] at hmetric
  change coneBaseTensor (actualPreferredWholeModelMetric G s)
    (actualOriginalEndCoordinateMap G side s z)
    (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z u)
    (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z v) = _
  unfold coneBaseTensor
  rw [actualOriginalEndCoordinateMap_base, hd u, hd v]
  exact hmetric.trans hsurface

/-- G-only original-end pullback of the LITERAL local cone tensor. Every
original EndTime is retained, including zero. All three source factors are
differentiated jointly, with the original speed, radius and cone weight. -/
theorem actualPreferredConeTensor_originalEnd (G : Geometry d) (nu : ℕ) (side : Bool)
    (s : Surface d) (c : Circle) (t : EndTime) (w : N2) (hw : w ≠ 0)
    (hs : originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source)
    (hc : fixedSurfaceChart G s (originalEndSurfacePoint d side c t) ∈ actualPreferredBaseCore G s)
    (u v : TangentSpace wholeSeamTubeModel ((c, w), seamTimeOfEndTime d t)) :
    actualPreferredConeTensor G nu s
      (actualOriginalEndCoordinateMap G side s ((c, w), seamTimeOfEndTime d t))
      (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s)
        ((c, w), seamTimeOfEndTime d t) u)
      (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s)
        ((c, w), seamTimeOfEndTime d t) v) =
      u.2 * v.2 + tubeProductConeTensor (endKnot (K := K) side) (nu : ℝ) (c, w) u.1 v.1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let z : Source × SeamTime d := ((c, w), seamTimeOfEndTime d t)
  let y := actualOriginalEndBaseCoordinates G side s z
  let g := actualRelativeSeamChartMatrix G side s y
  let du := actualOriginalEndBaseDerivative G side s z u
  let dv := actualOriginalEndBaseDerivative G side s z v
  let xi := (NormedSpace.fromTangentSpace (𝕜 := ℝ) w) u.1.2
  let eta := (NormedSpace.fromTangentSpace (𝕜 := ℝ) w) v.1.2
  let driftU := (fderiv ℝ (actualRelativeSeamChartMatrix G side s) y du) w
  let driftV := (fderiv ℝ (actualRelativeSeamChartMatrix G side s) y dv) w
  have hz : z ∈ actualOriginalEndCoordinateDomain G side s := by
    change originalSurfaceSeam (d := d) side (c, seamTimeOfEndTime d t) ∈
      normalizedBaseSet G s ∩ (fixedSurfaceChart G s).source
    rw [originalSurfaceSeam_nonnegative_time G side c t]
    exact ⟨hs, hb⟩
  have hy : y = fixedSurfaceChart G s (originalEndSurfacePoint d side c t) := by
    change fixedSurfaceChart G s (originalSurfaceSeam (d := d) side
      (c, seamTimeOfEndTime d t)) = _
    rw [originalSurfaceSeam_nonnegative_time G side c t]
  have hcore : y ∈ actualPreferredBaseCore G s := by rw [hy]; exact hc
  have hg := actualRelativeSeamChartMatrix_orthogonal G side s y
    (actualOriginalEndBaseCoordinates_mem_seamDomain G side s z hz)
  have hparallel (a : Model 2) :
      (fderiv ℝ (actualRelativeSeamChartMatrix G side s) y a) w +
        actualRelativeConnectionWholeModel G s y a • normalQuarterTurn (g w) = 0 := by
    rw [actualRelativeConnectionWholeModel_eq G s y hcore]
    have h := actualRelativeEndCorrectedConnection_originalEnd_parallel G side s c t hs hb a w
    simpa only [← hy] using h
  have hnormal := orthogonalParallel_normalMetric g hg (nu : ℝ) w xi eta driftU driftV hw
    (actualRelativeConnectionWholeModel G s y du)
    (actualRelativeConnectionWholeModel G s y dv) (hparallel du) (hparallel dv)
  have hbase := actualPreferredCone_originalEnd_basePairing G side s c t w hs hb hc u v
  have hdu := actualOriginalEndCoordinateMap_mvfderiv G side s z hz u
  have hdv := actualOriginalEndCoordinateMap_mvfderiv G side s z hz v
  have hrad : normalRadius (actualOriginalEndCoordinateMap G side s z) = ‖g w‖ := by
    rw [normalRadius_eq_normalProjection_norm, actualOriginalEndCoordinateMap_normal]
  have hbcoord := actualOriginalEndCoordinateMap_base G side s z
  have hncoord := actualOriginalEndCoordinateMap_normal G side s z
  have hbu : baseCoordinates (mvfderiv wholeSeamTubeModel
      (actualOriginalEndCoordinateMap G side s) z u) = du := by
    rw [hdu, actualBaseCoordinates_eq_originalSplit, originalFourCoordinateSplit.apply_symm_apply]
  have hbv : baseCoordinates (mvfderiv wholeSeamTubeModel
      (actualOriginalEndCoordinateMap G side s) z v) = dv := by
    rw [hdv, actualBaseCoordinates_eq_originalSplit, originalFourCoordinateSplit.apply_symm_apply]
  have hnu : normalProjection (mvfderiv wholeSeamTubeModel
      (actualOriginalEndCoordinateMap G side s) z u) = driftU + g xi := by
    rw [hdu, actualNormalProjection_eq_originalSplit, originalFourCoordinateSplit.apply_symm_apply]
  have hnv : normalProjection (mvfderiv wholeSeamTubeModel
      (actualOriginalEndCoordinateMap G side s) z v) = driftV + g eta := by
    rw [hdv, actualNormalProjection_eq_originalSplit, originalFourCoordinateSplit.apply_symm_apply]
  change coneBaseTensor (actualPreferredWholeModelMetric G s)
      (actualOriginalEndCoordinateMap G side s z)
      (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z u)
      (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z v) +
    radialCoefficient (actualOriginalEndCoordinateMap G side s z)
        (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z u) *
      radialCoefficient (actualOriginalEndCoordinateMap G side s z)
        (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z v) +
    normalRadius (actualOriginalEndCoordinateMap G side s z) ^ 2 / (nu : ℝ) ^ 2 *
      (angularCoefficient (actualOriginalEndCoordinateMap G side s z)
          (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z u) +
        actualRelativeConnectionWholeModel G s (baseCoordinates (actualOriginalEndCoordinateMap G side s z))
          (baseCoordinates (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z u))) *
      (angularCoefficient (actualOriginalEndCoordinateMap G side s z)
          (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z v) +
        actualRelativeConnectionWholeModel G s (baseCoordinates (actualOriginalEndCoordinateMap G side s z))
          (baseCoordinates (mvfderiv wholeSeamTubeModel (actualOriginalEndCoordinateMap G side s) z v))) = _
  rw [hbase, actualRadialCoefficient_eq_inner, actualRadialCoefficient_eq_inner,
    angularCoefficient_eq_normalAngular, angularCoefficient_eq_normalAngular,
    hrad, hbcoord, hncoord, hbu, hbv, hnu, hnv]
  have hn := hnormal
  change (inner ℝ (g w) (driftU + g xi) / ‖g w‖) *
      (inner ℝ (g w) (driftV + g eta) / ‖g w‖) +
    ‖g w‖ ^ 2 / (nu : ℝ) ^ 2 *
      (normalAngular (g w) (driftU + g xi) + actualRelativeConnectionWholeModel G s y du) *
      (normalAngular (g w) (driftV + g eta) + actualRelativeConnectionWholeModel G s y dv) =
    NormalCone.metric (nu : ℝ) w u.1.2 v.1.2 at hn
  rw [tubeProductConeTensor_apply]
  linarith

/-- Actual ambient tensor comparison, using the actual inverse chart and
the FULL differential of the literal original tube. The original open
radius and all original EndTime are retained, including time zero. -/
theorem actualPreferredConeAmbientTensor_originalEnd (G : Geometry d) (nu : ℕ)
    (side : Bool) (s : Surface d) (c : Circle) (t : EndTime) (w : N2) (hw : w ≠ 0)
    (hr : ‖w‖ < tubeRadius (endKnot (K := K) side))
    (hs : originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source)
    (hc : fixedSurfaceChart G s (originalEndSurfacePoint d side c t) ∈ actualPreferredBaseCore G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ u v : TangentSpace wholeSeamTubeModel ((c, w), seamTimeOfEndTime d t),
      actualPreferredConeAmbientTensor G nu s
        (wholeSeamTubeMap d side ((c, w), seamTimeOfEndTime d t))
        (mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side)
          ((c, w), seamTimeOfEndTime d t) u)
        (mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side)
          ((c, w), seamTimeOfEndTime d t) v) =
      u.2 * v.2 + tubeProductConeTensor (endKnot (K := K) side) (nu : ℝ) (c, w) u.1 v.1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  let z : Source × SeamTime d := ((c, w), seamTimeOfEndTime d t)
  have hz : z ∈ originalEndParameterRegion d side := ⟨hr, t.property⟩
  have hdom : z ∈ actualOriginalEndCoordinateDomain G side s := by
    change originalSurfaceSeam (d := d) side (c, seamTimeOfEndTime d t) ∈
      normalizedBaseSet G s ∩ (fixedSurfaceChart G s).source
    rw [originalSurfaceSeam_nonnegative_time G side c t]
    exact ⟨hs, hb⟩
  have he := (actualOriginalEndCoordinateMap_inverse G side s z hz hdom).2
  rw [actualPreferredConeAmbientTensor_apply,
    actualOriginalEndCoordinateMap_fullDerivative G side s z hz hdom u,
    actualOriginalEndCoordinateMap_fullDerivative G side s z hz hdom v,
    actualPreferredRestrictedNormalChart_symm_apply, he]
  exact actualPreferredConeTensor_originalEnd G nu side s c t w hw hs hb hc u v

/-- Actual native complement tangent induced by an arbitrary original
source tangent. The known open-inclusion differential equivalence supplies
the conversion, so the source tangent is not identified by an implicit cast. -/
def nativeTubeWholeSourceDerivative (L : Representative) (x : nativeTubeSourceOpen L) :
    TangentSpace sourceModel (x : Source) →L[ℝ] TangentSpace (𝓡 3) (nativeTubeParam L x) :=
  (mfderiv sourceModel (𝓡 3) (nativeTubeParam L) x).comp
    (nativeTubeSourceDerivativeEquiv L x).symm.toContinuousLinearMap

/-- Full-vector inverse identity. This generalizes the existing basis
identities by the SAME actual inverse equation and chain rule. -/
theorem nativeTubeWholeSourceDerivative_inverse (L : Representative)
    (x : nativeTubeSourceOpen L) (u : TangentSpace sourceModel (x : Source)) :
    mfderiv (𝓡 3) sourceModel (tubeInverse L) (nativeTubeParam L x)
      (nativeTubeWholeSourceDerivative L x u) = u := by
  have he : tubeInverse L ∘ nativeTubeParam L =
      (fun y : nativeTubeSourceOpen L => (y : Source)) :=
    funext (tubeInverse_nativeTubeParam L)
  have h := mfderiv_comp x
    ((tubeInverse_contMDiffAt L (nativeTubeParam_mem_puncturedTube L x)).mdifferentiableAt (by simp))
    ((nativeTubeParam_contMDiff L x).mdifferentiableAt (by simp))
  rw [he] at h
  have hu := congrArg (fun A : TangentSpace sourceModel x →L[ℝ]
      TangentSpace sourceModel (x : Source) =>
    A ((nativeTubeSourceDerivativeEquiv L x).symm u)) h
  change nativeTubeSourceDerivativeEquiv L x ((nativeTubeSourceDerivativeEquiv L x).symm u) =
    mfderiv (𝓡 3) sourceModel (tubeInverse L) (nativeTubeParam L x)
      (nativeTubeWholeSourceDerivative L x u) at hu
  rw [ContinuousLinearEquiv.apply_symm_apply] at hu
  exact hu.symm

/-- The existing ORIGINAL patched metric, with its exact inner radius,
pulls back to the original source tensor on ALL source tangent vectors. -/
theorem nativeTubeWholeSourceDerivative_patched_inner (L : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen L)
    (hx : ‖x.val.2‖ ≤ KnotHolonomy.Dots.Development.ReferenceConnection.innerRadius L)
    (u v : TangentSpace sourceModel (x : Source)) :
    patchedConeInner L nu (nativeTubeParam L x)
      (nativeTubeWholeSourceDerivative L x u) (nativeTubeWholeSourceDerivative L x v) =
      tubeProductConeTensor L nu (x : Source) u v := by
  rw [patchedConeInner_near L nu (nativeTubeParam_mem_puncturedTube L x)
    (by simpa only [tubeInverse_nativeTubeParam] using hx)]
  unfold nativeTubeConeInner
  rw [nativeTubeWholeSourceDerivative_inverse, nativeTubeWholeSourceDerivative_inverse,
    tubeInverse_nativeTubeParam]

/-- Actual equality with the ORIGINAL patched cone pairing on its exact
prescribed inner radius r <= tubeRadius/4. The old patched outer annulus is
not modified. Both original ends and every EndTime, including zero, occur. -/
theorem actualPreferredConeAmbientTensor_originalInnerEnd (G : Geometry d) (nu : ℕ)
    (side : Bool) (s : Surface d) (t : EndTime)
    (x : nativeTubeSourceOpen (endKnot (K := K) side))
    (hx : ‖x.val.2‖ ≤ tubeRadius (endKnot (K := K) side) / 4)
    (hs : originalEndSurfacePoint d side x.val.1 t ∈ normalizedBaseSet G s)
    (hb : originalEndSurfacePoint d side x.val.1 t ∈ (fixedSurfaceChart G s).source)
    (hc : fixedSurfaceChart G s (originalEndSurfacePoint d side x.val.1 t) ∈
      actualPreferredBaseCore G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ u v : TangentSpace wholeSeamTubeModel ((x : Source), seamTimeOfEndTime d t),
      actualPreferredConeAmbientTensor G nu s
        (wholeSeamTubeMap d side ((x : Source), seamTimeOfEndTime d t))
        (mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side)
          ((x : Source), seamTimeOfEndTime d t) u)
        (mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side)
          ((x : Source), seamTimeOfEndTime d t) v) =
      u.2 * v.2 + patchedConeInner (endKnot (K := K) side) (nu : ℝ)
        (nativeTubeParam (endKnot (K := K) side) x)
        (nativeTubeWholeSourceDerivative (endKnot (K := K) side) x u.1)
        (nativeTubeWholeSourceDerivative (endKnot (K := K) side) x v.1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro u v
  rw [nativeTubeWholeSourceDerivative_patched_inner _ _ x hx]
  exact actualPreferredConeAmbientTensor_originalEnd G nu side s x.val.1 t x.val.2
    x.property.2 x.property.1 hs hb hc u v

/-- A concrete G-only chart at the literal original surface endpoint
supplies every membership premise. No local agreement or frame isometry
is an additional input; they are the actual constructions above. -/
theorem actualPreferredConeAmbientTensor_originalInnerEnd_center (G : Geometry d) (nu : ℕ)
    (side : Bool) (t : EndTime) (x : nativeTubeSourceOpen (endKnot (K := K) side))
    (hx : ‖x.val.2‖ ≤ tubeRadius (endKnot (K := K) side) / 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let s := originalEndSurfacePoint d side x.val.1 t
    ∀ u v : TangentSpace wholeSeamTubeModel ((x : Source), seamTimeOfEndTime d t),
      actualPreferredConeAmbientTensor G nu s
        (wholeSeamTubeMap d side ((x : Source), seamTimeOfEndTime d t))
        (mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side)
          ((x : Source), seamTimeOfEndTime d t) u)
        (mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side)
          ((x : Source), seamTimeOfEndTime d t) v) =
      u.2 * v.2 + patchedConeInner (endKnot (K := K) side) (nu : ℝ)
        (nativeTubeParam (endKnot (K := K) side) x)
        (nativeTubeWholeSourceDerivative (endKnot (K := K) side) x u.1)
        (nativeTubeWholeSourceDerivative (endKnot (K := K) side) x v.1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  let s := originalEndSurfacePoint d side x.val.1 t
  exact actualPreferredConeAmbientTensor_originalInnerEnd G nu side s t x hx
    (givenNormalizedNormalCharts_cover G s)
    (mem_extChartAt_source (I := 𝓡 2) s)
    (actualPreferredBaseCenter_mem_core G s)

end KnotHolonomy.ContractRevision20261026.NativeActualPreferredInnerEndMetric
end




end
