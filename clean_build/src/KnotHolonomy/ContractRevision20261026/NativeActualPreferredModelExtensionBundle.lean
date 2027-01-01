import KnotHolonomy.ContractRevision20261026.NativeActualSurfaceProductEndMetric
import KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalChartConnectionBundle
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalGeometryBundle

/- Exact original non-import body 1. -/
section

/-!
Actual whole-Model2 extensions on the existing preferred base domains.
All choices come from the same G and the actual global surface metric.
The cutoff equals one on a genuine open neighborhood of each chart center;
its compact closed support stays in the original preferred base domain.
The old preferred connection extension is explicitly labelled as such and
is not asserted to be an end-flat relative connection.

Frozen unexecuted source. Surface45 and this source require actual
native/strict/external/adoption gates; 76 is a genuine strict parent. No MetricData or
joint cone/product/Raw conclusion is asserted here.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology Metric
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025
open NativeActualSurfaceOrientationCoefficient NativeActualNormalizedNormalCharts
open NativeLiteralConePositiveTensor NativeOpenMetricPatch
open KnotHolonomy.ContractRevision20261026
open NativeActualSurfaceProductEndMetric NativeActualRelativeNormalConnectionPullback


namespace KnotHolonomy.ContractRevision20261026.NativeActualPreferredModelExtension

variable {K : Representative} {d : ImmersedDisk K}

def actualPreferredBaseCenter (G : Geometry d) (s : Surface d) : Model 2 :=
  fixedSurfaceChart G s s

theorem actualPreferredBaseCenter_mem (G : Geometry d) (s : Surface d) :
    actualPreferredBaseCenter G s ∈ preferredNormalBaseDomain G s := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hs : s ∈ (fixedSurfaceChart G s).source := mem_extChartAt_source s
  refine ⟨(fixedSurfaceChart G s).map_source hs, ?_⟩
  change surfaceMap d ((fixedSurfaceChart G s).symm (fixedSurfaceChart G s s)) ∈
    (givenNormalizedNormalCharts G s).chart.target
  rw [(fixedSurfaceChart G s).left_inv hs]
  exact givenNormalizedNormalCharts_cover G s

theorem exists_actualPreferredBaseRadius (G : Geometry d) (s : Surface d) :
    ∃ r : ℝ, 0 < r ∧ closedBall (actualPreferredBaseCenter G s) r ⊆
      preferredNormalBaseDomain G s :=
  Metric.nhds_basis_closedBall.mem_iff.mp
    ((preferredNormalBaseDomain_isOpen G s).mem_nhds (actualPreferredBaseCenter_mem G s))

def actualPreferredBaseRadius (G : Geometry d) (s : Surface d) : ℝ :=
  Classical.choose (exists_actualPreferredBaseRadius G s)

theorem actualPreferredBaseRadius_properties (G : Geometry d) (s : Surface d) :
    0 < actualPreferredBaseRadius G s ∧
      closedBall (actualPreferredBaseCenter G s) (actualPreferredBaseRadius G s) ⊆
        preferredNormalBaseDomain G s :=
  Classical.choose_spec (exists_actualPreferredBaseRadius G s)

def actualPreferredBaseCore (G : Geometry d) (s : Surface d) :
    TopologicalSpace.Opens (Model 2) :=
  ⟨ball (actualPreferredBaseCenter G s) (actualPreferredBaseRadius G s / 2), isOpen_ball⟩

theorem actualPreferredBaseCenter_mem_core (G : Geometry d) (s : Surface d) :
    actualPreferredBaseCenter G s ∈ actualPreferredBaseCore G s :=
  mem_ball_self (half_pos (actualPreferredBaseRadius_properties G s).1)

theorem actualPreferredBaseCore_closure (G : Geometry d) (s : Surface d) :
    closure (actualPreferredBaseCore G s : Set (Model 2)) =
      closedBall (actualPreferredBaseCenter G s) (actualPreferredBaseRadius G s / 2) :=
  closure_ball _ (half_pos (actualPreferredBaseRadius_properties G s).1).ne'

theorem actualPreferredBaseCore_closure_compact (G : Geometry d) (s : Surface d) :
    IsCompact (closure (actualPreferredBaseCore G s : Set (Model 2))) := by
  rw [actualPreferredBaseCore_closure]
  exact isCompact_closedBall _ _

theorem actualPreferredBaseCore_closure_subset (G : Geometry d) (s : Surface d) :
    closure (actualPreferredBaseCore G s : Set (Model 2)) ⊆ preferredNormalBaseDomain G s := by
  rw [actualPreferredBaseCore_closure]
  exact (closedBall_subset_closedBall
    (half_le_self (actualPreferredBaseRadius_properties G s).1.le)).trans
      (actualPreferredBaseRadius_properties G s).2

def actualPreferredBaseBump (G : Geometry d) (s : Surface d) :
    ContDiffBump (actualPreferredBaseCenter G s) where
  rIn := actualPreferredBaseRadius G s / 2
  rOut := actualPreferredBaseRadius G s
  rIn_pos := half_pos (actualPreferredBaseRadius_properties G s).1
  rIn_lt_rOut := half_lt_self (actualPreferredBaseRadius_properties G s).1

def actualPreferredBaseCutoff (G : Geometry d) (s : Surface d) : Model 2 → ℝ :=
  actualPreferredBaseBump G s

theorem actualPreferredBaseCutoff_contDiff (G : Geometry d) (s : Surface d) :
    ContDiff ℝ ∞ (actualPreferredBaseCutoff G s) :=
  (actualPreferredBaseBump G s).contDiff

theorem actualPreferredBaseCutoff_bounds (G : Geometry d) (s : Surface d) (y : Model 2) :
    actualPreferredBaseCutoff G s y ∈ Icc (0 : ℝ) 1 :=
  ⟨(actualPreferredBaseBump G s).nonneg, (actualPreferredBaseBump G s).le_one⟩

theorem actualPreferredBaseCutoff_one (G : Geometry d) (s : Surface d) (y : Model 2)
    (hy : y ∈ closure (actualPreferredBaseCore G s : Set (Model 2))) :
    actualPreferredBaseCutoff G s y = 1 := by
  apply (actualPreferredBaseBump G s).one_of_mem_closedBall
  rwa [actualPreferredBaseCore_closure] at hy

theorem actualPreferredBaseCutoff_tsupport (G : Geometry d) (s : Surface d) :
    tsupport (actualPreferredBaseCutoff G s) ⊆ preferredNormalBaseDomain G s := by
  rw [actualPreferredBaseCutoff, (actualPreferredBaseBump G s).tsupport_eq]
  exact (actualPreferredBaseRadius_properties G s).2

theorem actualPreferredBaseCutoff_compactSupport (G : Geometry d) (s : Surface d) :
    HasCompactSupport (actualPreferredBaseCutoff G s) :=
  (actualPreferredBaseBump G s).hasCompactSupport

/-- Technical extension by the ACTUALLY constructed cutoff. The concrete
G-only old preferred coefficient is instantiated below; a future end-flat
coefficient must supply its own actual local regularity before use. -/
theorem actualPreferredBaseCutoff_smul_contDiff (G : Geometry d) (s : Surface d)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Model 2 → F) (ha : ContDiffOn ℝ ∞ a (preferredNormalBaseDomain G s)) :
    ContDiff ℝ ∞ (fun y => actualPreferredBaseCutoff G s y • a y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ preferredNormalBaseDomain G s
  · exact (actualPreferredBaseCutoff_contDiff G s).contDiffAt.smul
      ((ha y hy).contDiffAt ((preferredNormalBaseDomain_isOpen G s).mem_nhds hy))
  · have hnot : y ∉ tsupport (actualPreferredBaseCutoff G s) :=
      fun h => hy (actualPreferredBaseCutoff_tsupport G s h)
    have hz := notMem_tsupport_iff_eventuallyEq.mp hnot
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [hz] with z hz
    simp only [hz, Pi.zero_apply, zero_smul]

theorem actualPreferredBaseCutoff_smul_eventuallyEq (G : Geometry d) (s : Surface d)
    {F : Type*} [Zero F] [MulAction ℝ F] (a : Model 2 → F)
    (y : Model 2) (hy : y ∈ actualPreferredBaseCore G s) :
    (fun z => actualPreferredBaseCutoff G s z • a z) =ᶠ[𝓝 y] a := by
  filter_upwards [(actualPreferredBaseCore G s).isOpen.mem_nhds hy] with z hz
  rw [actualPreferredBaseCutoff_one G s z (subset_closure hz), one_smul]

theorem actualPreferredBaseCutoff_smul_fderiv (G : Geometry d) (s : Surface d)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Model 2 → F) (y : Model 2) (hy : y ∈ actualPreferredBaseCore G s) :
    fderiv ℝ (fun z => actualPreferredBaseCutoff G s z • a z) y = fderiv ℝ a y :=
  (actualPreferredBaseCutoff_smul_eventuallyEq G s a y hy).fderiv_eq

/-- Explicit extension of the existing OLD preferred-base connection.
This definition is not labelled as an end-flat relative connection. -/
def actualOriginalConnectionWholeModel (G : Geometry d) (s : Surface d) :
    Model 2 → Model 2 →L[ℝ] ℝ :=
  fun y => actualPreferredBaseCutoff G s y • preferredNormalConnectionPullback G s y

theorem actualOriginalConnectionWholeModel_contDiff (G : Geometry d) (s : Surface d) :
    ContDiff ℝ ∞ (actualOriginalConnectionWholeModel G s) :=
  actualPreferredBaseCutoff_smul_contDiff G s (preferredNormalConnectionPullback G s)
    (preferredNormalConnectionPullback_contDiffOn G s)

theorem actualOriginalConnectionWholeModel_eq (G : Geometry d) (s : Surface d)
    (y : Model 2) (hy : y ∈ actualPreferredBaseCore G s) :
    actualOriginalConnectionWholeModel G s y = preferredNormalConnectionPullback G s y :=
  (actualPreferredBaseCutoff_smul_eventuallyEq G s (preferredNormalConnectionPullback G s)
    y hy).self_of_nhds

theorem actualOriginalConnectionWholeModel_fderiv (G : Geometry d) (s : Surface d)
    (y : Model 2) (hy : y ∈ actualPreferredBaseCore G s) :
    fderiv ℝ (actualOriginalConnectionWholeModel G s) y =
      fderiv ℝ (preferredNormalConnectionPullback G s) y :=
  actualPreferredBaseCutoff_smul_fderiv G s (preferredNormalConnectionPullback G s) y hy

/-- A concrete choice from the actual constructed surface metric theorem.
No metric or desired end equality is requested as an extra input. -/
def actualChosenSurfaceProductMetric (G : Geometry d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    SmoothMetric (n := 2) (Surface d) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact Classical.choose (exists_actualWholeSurfaceProductEndMetric G)

theorem actualChosenSurfaceProductMetric_quadratic_contMDiff (G : Geometry d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiff (𝓡 2).tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle (𝓡 2) (Surface d) =>
        (actualChosenSurfaceProductMetric G).tensor z.proj z.2 z.2) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (Classical.choose_spec (exists_actualWholeSurfaceProductEndMetric G)).1

theorem actualChosenSurfaceProductMetric_originalEnd (G : Geometry d)
    (side : Bool) (c : Circle) (t : EndTime) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : TangentSpace surfaceEndModel (c, KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff.seamTimeOfEndTime d t),
      (actualChosenSurfaceProductMetric G).tensor
        (NativeActualRelativeNormalEndAgreement.originalEndSurfacePoint d side c t)
        (mfderiv surfaceEndModel (𝓡 2)
          (NativeNormalFullSurfaceIntegrability.originalSurfaceSeam (d := d) side)
          (c, KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff.seamTimeOfEndTime d t) u)
        (mfderiv surfaceEndModel (𝓡 2)
          (NativeNormalFullSurfaceIntegrability.originalSurfaceSeam (d := d) side)
          (c, KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff.seamTimeOfEndTime d t) v) =
      tubeLongitudinalSpeed (endKnot (K := K) side) c ^ 2 *
        tubeLongitudeForm c u.1 * tubeLongitudeForm c v.1 + u.2 * v.2 := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (Classical.choose_spec (exists_actualWholeSurfaceProductEndMetric G)).2 side c t

def actualPreferredBaseOpen (G : Geometry d) (s : Surface d) :
    TopologicalSpace.Opens (Model 2) :=
  ⟨preferredNormalBaseDomain G s, preferredNormalBaseDomain_isOpen G s⟩

def actualPreferredSurfacePoint (G : Geometry d) (s : Surface d) :
    actualPreferredBaseOpen G s → Surface d :=
  fun y => (fixedSurfaceChart G s).symm y.val

theorem actualPreferredSurfacePoint_contMDiff (G : Geometry d) (s : Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiff (𝓡 2) (𝓡 2) ∞ (actualPreferredSurfacePoint G s) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (fixedSurfaceChart G s).symm
      (fixedSurfaceChart G s).target := contMDiffOn_extChartAt_symm s
  exact hf.comp_contMDiff
    (contMDiff_subtype_val (I := 𝓡 2) (U := actualPreferredBaseOpen G s) (n := ∞))
    (fun y => y.property.1)

/-- The actual open-model inclusion, with its original chart identity.
This is proved from the literal chart, not assumed between tangent fibers. -/
theorem actualModelOpenInclusion_mfderiv (U : TopologicalSpace.Opens (Model 2)) (y : U) :
    mfderiv (𝓡 2) (𝓡 2) (Subtype.val : U → Model 2) y =
      ContinuousLinearMap.id ℝ (Model 2) := by
  have hchart : (extChartAt (𝓡 2) y : U → Model 2) = Subtype.val := rfl
  rw [← hchart]
  exact mfderiv_extChartAt_self

theorem actualPreferredSurfacePoint_mfderiv (G : Geometry d) (s : Surface d)
    (y : actualPreferredBaseOpen G s) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    mfderiv (𝓡 2) (𝓡 2) (actualPreferredSurfacePoint G s) y =
      mfderiv (𝓡 2) (𝓡 2) (fixedSurfaceChart G s).symm y.val := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hf := (fixedSurfaceInverse_smoothAt G s y.val y.property.1).mdifferentiableAt (by simp)
  have hi := ((contMDiff_subtype_val (I := 𝓡 2) (U := actualPreferredBaseOpen G s)
    (n := ∞)) y).mdifferentiableAt (by simp)
  change mfderiv (𝓡 2) (𝓡 2)
    ((fixedSurfaceChart G s).symm ∘ (Subtype.val : actualPreferredBaseOpen G s → Model 2)) y = _
  rw [mfderiv_comp y hf hi, actualModelOpenInclusion_mfderiv]
  apply ContinuousLinearMap.ext
  intro w
  rfl

theorem actualPreferredSurfacePoint_mfderiv_injective (G : Geometry d) (s : Surface d)
    (y : actualPreferredBaseOpen G s) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Injective (mfderiv (𝓡 2) (𝓡 2) (actualPreferredSurfacePoint G s) y) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [actualPreferredSurfacePoint_mfderiv]
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := s) y.property.1
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact h.injective

def actualPreferredLocalMetricTensor (G : Geometry d) (s : Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (y : actualPreferredBaseOpen G s) →
      TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun y => finiteDimensionalBilinearPullback
    ((actualChosenSurfaceProductMetric G).tensor (actualPreferredSurfacePoint G s y))
    (mfderiv (𝓡 2) (𝓡 2) (actualPreferredSurfacePoint G s) y)

theorem actualPreferredLocalMetricTensor_apply (G : Geometry d) (s : Surface d)
    (y : actualPreferredBaseOpen G s) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : TangentSpace (𝓡 2) y,
      actualPreferredLocalMetricTensor G s y u v =
        (actualChosenSurfaceProductMetric G).tensor (actualPreferredSurfacePoint G s y)
          (mfderiv (𝓡 2) (𝓡 2) (actualPreferredSurfacePoint G s) y u)
          (mfderiv (𝓡 2) (𝓡 2) (actualPreferredSurfacePoint G s) y v) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  rfl

theorem actualPreferredLocalMetricTensor_symmetric (G : Geometry d) (s : Surface d)
    (y : actualPreferredBaseOpen G s) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : TangentSpace (𝓡 2) y,
      actualPreferredLocalMetricTensor G s y u v = actualPreferredLocalMetricTensor G s y v u := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  rw [actualPreferredLocalMetricTensor_apply, actualPreferredLocalMetricTensor_apply]
  exact (actualChosenSurfaceProductMetric G).symmetric _ _ _

theorem actualPreferredLocalMetricTensor_positive (G : Geometry d) (s : Surface d)
    (y : actualPreferredBaseOpen G s) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u : TangentSpace (𝓡 2) y, u ≠ 0 → 0 < actualPreferredLocalMetricTensor G s y u u := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u hu
  rw [actualPreferredLocalMetricTensor_apply]
  apply (actualChosenSurfaceProductMetric G).positive
  intro hz
  apply hu
  apply actualPreferredSurfacePoint_mfderiv_injective G s y
  simpa only [map_zero] using hz

theorem actualPreferredLocalMetricTensor_quadratic_contMDiff (G : Geometry d) (s : Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiff (𝓡 2).tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle (𝓡 2) (actualPreferredBaseOpen G s) =>
        actualPreferredLocalMetricTensor G s z.proj z.2 z.2) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let f := actualPreferredSurfacePoint G s
  let q : TangentBundle (𝓡 2) (Surface d) → ℝ :=
    fun z => (actualChosenSurfaceProductMetric G).tensor z.proj z.2 z.2
  have hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f := actualPreferredSurfacePoint_contMDiff G s
  have hT : ContMDiff (𝓡 2).tangent (𝓡 2).tangent ∞
      (tangentMap (𝓡 2) (𝓡 2) f) := hf.contMDiff_tangentMap (by simp)
  have hq : ContMDiff (𝓡 2).tangent 𝓘(ℝ) ∞ q :=
    actualChosenSurfaceProductMetric_quadratic_contMDiff G
  have h : ContMDiff (𝓡 2).tangent 𝓘(ℝ) ∞ (q ∘ tangentMap (𝓡 2) (𝓡 2) f) := hq.comp hT
  have he : (fun z : TangentBundle (𝓡 2) (actualPreferredBaseOpen G s) =>
      actualPreferredLocalMetricTensor G s z.proj z.2 z.2) = q ∘ tangentMap (𝓡 2) (𝓡 2) f := by
    funext z
    exact actualPreferredLocalMetricTensor_apply G s z.proj z.2 z.2
  rw [he]
  exact h

theorem actualPreferredLocalMetricTensor_polarization (G : Geometry d) (s : Surface d)
    (y : actualPreferredBaseOpen G s) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : TangentSpace (𝓡 2) y,
      actualPreferredLocalMetricTensor G s y u v =
        (actualPreferredLocalMetricTensor G s y (u + v) (u + v) -
          actualPreferredLocalMetricTensor G s y u u -
          actualPreferredLocalMetricTensor G s y v v) / 2 := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  have hs := actualPreferredLocalMetricTensor_symmetric G s y u v
  simp only [map_add, add_apply]
  linarith

theorem actualPreferredLocalMetricTensor_coefficients_smooth (G : Geometry d) (s : Surface d)
    (a : actualPreferredBaseOpen G s) (i j : Fin 2) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContDiffOn ℝ ∞
      (fun x : Model 2 => actualPreferredLocalMetricTensor G s ((extChartAt (𝓡 2) a).symm x)
        (chartFrame a x i) (chartFrame a x j)) (extChartAt (𝓡 2) a).target := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hc (w : Model 2) : ContDiffOn ℝ ∞
      (fun x : Model 2 => actualPreferredLocalMetricTensor G s ((extChartAt (𝓡 2) a).symm x)
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) (extChartAt (𝓡 2) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) (extChartAt (𝓡 2) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)))
      (extChartAt (𝓡 2) a).target :=
    ((actualPreferredLocalMetricTensor_quadratic_contMDiff G s).comp_contMDiffOn
      (BoundaryConeMetric.chartPushVector_contMDiffOn a w)).contDiffOn
  have h := (((hc (EuclideanSpace.basisFun (Fin 2) ℝ i +
      EuclideanSpace.basisFun (Fin 2) ℝ j)).sub
      (hc (EuclideanSpace.basisFun (Fin 2) ℝ i))).sub
      (hc (EuclideanSpace.basisFun (Fin 2) ℝ j))).div_const 2
  apply h.congr
  intro x _
  simpa only [chartFrame, map_add, add_apply] using
    (actualPreferredLocalMetricTensor_polarization G s ((extChartAt (𝓡 2) a).symm x)
      (chartFrame a x i) (chartFrame a x j))

def actualPreferredLocalMetric (G : Geometry d) (s : Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    SmoothMetric (n := 2) (actualPreferredBaseOpen G s) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact
    { tensor := actualPreferredLocalMetricTensor G s
      symmetric := actualPreferredLocalMetricTensor_symmetric G s
      positive := actualPreferredLocalMetricTensor_positive G s
      coefficients_smooth := actualPreferredLocalMetricTensor_coefficients_smooth G s }

/-- Literal Euclidean background, using the original model tangent conversion. -/
def actualEuclideanModelMetricTensor (x : Model 2) :
    TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ :=
  finiteDimensionalBilinearPullback (innerSL ℝ (E := Model 2))
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap

theorem actualEuclideanModelMetricTensor_apply (x : Model 2)
    (u v : TangentSpace (𝓡 2) x) :
    actualEuclideanModelMetricTensor x u v =
      inner ℝ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) v) := rfl

def actualEuclideanModelMetric : SmoothMetric (n := 2) (Model 2) where
  tensor := actualEuclideanModelMetricTensor
  symmetric := by
    intro x u v
    rw [actualEuclideanModelMetricTensor_apply, actualEuclideanModelMetricTensor_apply]
    exact real_inner_comm _ _
  positive := by
    intro x v hv
    rw [actualEuclideanModelMetricTensor_apply]
    apply real_inner_self_pos.mpr
    intro hz
    apply hv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
    simpa only [map_zero] using hz
  coefficients_smooth := by
    intro a i j
    have h : ContDiff ℝ ∞ (fun _ : Model 2 =>
        inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)
          (EuclideanSpace.basisFun (Fin 2) ℝ j)) := contDiff_const
    simpa [actualEuclideanModelMetricTensor_apply, chartFrame] using h.contDiffOn

theorem actualEuclideanModelMetric_quadratic_contMDiff :
    ContMDiff (𝓡 2).tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle (𝓡 2) (Model 2) =>
        actualEuclideanModelMetric.tensor z.proj z.2 z.2) := by
  have hv := contMDiff_snd_tangentBundle_modelSpace (Model 2) (𝓡 2) (n := ∞)
  have h := (contDiff_inner (𝕜 := ℝ) (E := Model 2)).comp_contMDiff (hv.prodMk_space hv)
  exact h

/-- The actual whole-model positive metric. Its local part is the actual
surface pullback and its exterior background is literally Euclidean. -/
def actualPreferredWholeModelMetric (G : Geometry d) (s : Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    SmoothMetric (n := 2) (Model 2) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact patchedOpenSmoothMetric (actualPreferredBaseOpen G s)
    (actualPreferredLocalMetric G s) actualEuclideanModelMetric
    (actualPreferredLocalMetricTensor_quadratic_contMDiff G s)
    actualEuclideanModelMetric_quadratic_contMDiff
    (actualPreferredBaseCutoff G s) (actualPreferredBaseCutoff_contDiff G s).contMDiff
    (actualPreferredBaseCutoff_bounds G s) (actualPreferredBaseCutoff_tsupport G s)

theorem actualPreferredWholeModelMetric_quadratic_contMDiff (G : Geometry d) (s : Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiff (𝓡 2).tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle (𝓡 2) (Model 2) =>
        (actualPreferredWholeModelMetric G s).tensor z.proj z.2 z.2) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact patchedOpenMetricTensor_quadratic_contMDiff
    (actualPreferredBaseOpen G s) (actualPreferredLocalMetric G s) actualEuclideanModelMetric
    (actualPreferredLocalMetricTensor_quadratic_contMDiff G s)
    actualEuclideanModelMetric_quadratic_contMDiff
    (actualPreferredBaseCutoff G s) (actualPreferredBaseCutoff_contDiff G s).contMDiff
    (actualPreferredBaseCutoff_tsupport G s)

/-- Exact agreement on V_s in the original preferred surface coordinates.
The actual open-inclusion derivative is explicitly eliminated first. -/
theorem actualPreferredWholeModelMetric_on_core (G : Geometry d) (s : Surface d)
    (y : Model 2) (hy : y ∈ actualPreferredBaseCore G s) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : Model 2,
      (actualPreferredWholeModelMetric G s).tensor y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) =
      (actualChosenSurfaceProductMetric G).tensor ((fixedSurfaceChart G s).symm y)
        (fixedSurfaceParamDerivative G s y u) (fixedSurfaceParamDerivative G s y v) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  let q : actualPreferredBaseOpen G s :=
    ⟨y, actualPreferredBaseCore_closure_subset G s (subset_closure hy)⟩
  have hone : actualPreferredBaseCutoff G s q.val = 1 :=
    actualPreferredBaseCutoff_one G s y (subset_closure hy)
  have h := patchedOpenMetricTensor_inclusion_pullback
    (actualPreferredBaseOpen G s) (actualPreferredLocalMetric G s) actualEuclideanModelMetric
    (actualPreferredBaseCutoff G s) q hone
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v)
  rw [actualModelOpenInclusion_mfderiv] at h
  change (actualPreferredWholeModelMetric G s).tensor y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) =
    actualPreferredLocalMetricTensor G s q
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) at h
  rw [actualPreferredLocalMetricTensor_apply, actualPreferredSurfacePoint_mfderiv] at h
  exact h

end KnotHolonomy.ContractRevision20261026.NativeActualPreferredModelExtension
end

end

/- Exact original non-import body 2. -/
section

/-!
Actual restriction of the separately constructed T-gauged normal charts
to the concrete preferred-base cores. The full normal fiber is retained;
the SAME F_L realization target and all original full-radius/end-time
points are still covered by the family. The actual whole-model metric and
the explicitly old connection extension agree with their actual local
suppliers at every restricted source point.

Frozen unexecuted source; the T-chart owner and whole-model extension are
pending native dependencies. Its full E-target cover is a geometry result;
the original patched end metric is pure cone only in its allowed inner
region, so a separate final metric-chart selection remains.
No ambient cone tensor, end-flat connection,
MetricData, positive convention or joint Raw conclusion is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeActualNormalQuotientMetric
open NativeActualNormalQuotientBundle NativeActualNormalClosedZeroSection
open NativeActualNormalQuotientCoordinates NativeActualNormalizedNormalCharts
open NativeActualNormalBundleCore NativeActualNormalChartGauge
open NativeActualSurfaceOrientationCoefficient
open NativeAdaptedChartOrientationOperations
open KnotHolonomy.ContractRevision20261026
open NativeActualPreferredModelExtension NativeActualRelativeLiftNormalMap
open NativeActualRelativeNormalSmoothInverse NativeActualRelativeNormalMetric
open NativeActualRelativeAdaptedNormalCharts NativeActualRelativeNormalChartTransitions
open NativeActualRelativeAdaptedNormalFrame NativeActualRelativeGaugedNormalCharts
open NativeActualRelativeGaugedNormalFrame NativeActualRelativeNormalConnectionPullback


namespace KnotHolonomy.ContractRevision20261026.NativeActualPreferredBaseRestrictedNormalCharts

variable {K : Representative} {d : ImmersedDisk K}
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

theorem actualBaseCoordinates_eq_originalSplit (z : Model 4) :
    baseCoordinates z = (originalFourCoordinateSplit z).1 := by
  rw [originalFourCoordinateSplit_eq_orderedSplit]
  exact baseCoordinates_eq_coordinateSplit_fst z

def actualPreferredNormalCoreSource (G : Geometry d) (s : Surface d) : Set (Model 4) :=
  (fun z => (originalFourCoordinateSplit z).1) ⁻¹' (actualPreferredBaseCore G s : Set (Model 2))

theorem actualPreferredNormalCoreSource_isOpen (G : Geometry d) (s : Surface d) :
    IsOpen (actualPreferredNormalCoreSource G s) :=
  (actualPreferredBaseCore G s).isOpen.preimage originalFourCoordinateSplit.continuous.fst

/-- Restrict only the original base coordinate. The forward and inverse
functions are literally unchanged; all normal vectors remain available
subject to the original actual F_L source condition. -/
def actualPreferredRestrictedNormalChart (G : Geometry d) (s : Surface d) :
    AdaptedNormalChart G :=
  restrictNormalChart G (actualRelativeGaugedNormalChart G s)
    (actualPreferredNormalCoreSource G s) (actualPreferredNormalCoreSource_isOpen G s)

theorem actualPreferredRestrictedNormalChart_apply (G : Geometry d) (s : Surface d)
    (z : Model 4) :
    (actualPreferredRestrictedNormalChart G s).chart z =
      (actualRelativeGaugedNormalChart G s).chart z := rfl

theorem actualPreferredRestrictedNormalChart_symm_apply (G : Geometry d) (s : Surface d)
    (x : Ambient d) :
    (actualPreferredRestrictedNormalChart G s).chart.symm x =
      (actualRelativeGaugedNormalChart G s).chart.symm x := rfl

theorem actualPreferredRestrictedNormalChart_source (G : Geometry d) (s : Surface d)
    (z : Model 4) :
    z ∈ (actualPreferredRestrictedNormalChart G s).chart.source ↔
      z ∈ (actualRelativeGaugedNormalChart G s).chart.source ∧
        baseCoordinates z ∈ actualPreferredBaseCore G s := by
  rw [actualBaseCoordinates_eq_originalSplit]
  rfl

theorem actualPreferredRestrictedNormalChart_base_mem_core (G : Geometry d) (s : Surface d)
    (z : Model 4) (hz : z ∈ (actualPreferredRestrictedNormalChart G s).chart.source) :
    baseCoordinates z ∈ actualPreferredBaseCore G s :=
  ((actualPreferredRestrictedNormalChart_source G s z).mp hz).2

theorem actualPreferredRestrictedNormalChart_target_subset (G : Geometry d) (s : Surface d) :
    (actualPreferredRestrictedNormalChart G s).chart.target ⊆
      (actualRelativeGaugedNormalChart G s).chart.target :=
  inter_subset_left

/-- The actual normal derivative of the restricted chart is the same
new T-gauged derivative, not the old ungauged chart's derivative. -/
theorem actualPreferredRestrictedNormalChart_frame (G : Geometry d) (s p : Surface d) :
    letI := G.ambientCharts
    ∀ i : Fin 2,
      chartNormalFrame G (actualPreferredRestrictedNormalChart G s) p i =
        chartNormalFrame G (actualRelativeGaugedNormalChart G s) p i := by
  letI := G.ambientCharts
  intro i
  exact restrictNormalChart_frame G (actualRelativeGaugedNormalChart G s)
    (actualPreferredNormalCoreSource G s) (actualPreferredNormalCoreSource_isOpen G s) p i

theorem actualPreferredRestrictedNormalChart_target_subset_realization (G : Geometry d)
    (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (actualPreferredRestrictedNormalChart G s).chart.target ⊆
      (actualRelativeNormalHomeomorph G).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact (actualPreferredRestrictedNormalChart_target_subset G s).trans
    (actualRelativeGaugedNormalChart_target_subset_realization G s)

/-- Every unchanged realization point is still covered. Center the bundle
chart at the actual base of T inverse E inverse x; its base coordinate is
the center y_s of the selected core, whatever its normal component is. -/
theorem actualPreferredRestrictedNormalChart_cover_realization (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ x ∈ (actualRelativeNormalHomeomorph G).target,
      ∃ s : Surface d, x ∈ (actualPreferredRestrictedNormalChart G s).chart.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro x hx
  let E := actualRelativeNormalHomeomorph G
  let T := actualRelativeNormalAutomorphismHomeomorph G
  let q := E.symm x
  let r := T.symm q
  let c := actualNormalBundleExtendedChart G r.proj
  let z := originalFourCoordinateSplit.symm (c r)
  have hrc : r ∈ c.source := (actualBundleChart_source_iff G r.proj r).mpr
    ⟨givenNormalizedNormalCharts_cover G r.proj, mem_extChartAt_source r.proj⟩
  have hTr : actualRelativeNormalAutomorphismTotal G r = q := T.apply_symm_apply q
  have hbase : baseCoordinates z = actualPreferredBaseCenter G r.proj := by
    rw [actualBaseCoordinates_eq_originalSplit]
    change (originalFourCoordinateSplit (originalFourCoordinateSplit.symm (c r))).1 = _
    rw [originalFourCoordinateSplit.apply_symm_apply, actualBundleChart_apply G r.proj r hrc]
    rfl
  have hz : z ∈ (actualRelativeGaugedNormalChart G r.proj).chart.source := by
    apply (actualRelativeGaugedNormalChart_source_iff G r.proj z).mpr
    constructor
    · change originalFourCoordinateSplit (originalFourCoordinateSplit.symm (c r)) ∈ c.target
      rw [originalFourCoordinateSplit.apply_symm_apply]
      exact c.map_source hrc
    · change actualRelativeNormalAutomorphismTotal G
        (c.symm (originalFourCoordinateSplit (originalFourCoordinateSplit.symm (c r)))) ∈ E.source
      rw [originalFourCoordinateSplit.apply_symm_apply, c.left_inv hrc, hTr]
      exact E.map_target hx
  have hzr : z ∈ (actualPreferredRestrictedNormalChart G r.proj).chart.source := by
    apply (actualPreferredRestrictedNormalChart_source G r.proj z).mpr
    refine ⟨hz, ?_⟩
    rw [hbase]
    exact actualPreferredBaseCenter_mem_core G r.proj
  have hvalue : (actualPreferredRestrictedNormalChart G r.proj).chart z = x := by
    rw [actualPreferredRestrictedNormalChart_apply]
    change E (actualRelativeNormalAutomorphismTotal G
      (c.symm (originalFourCoordinateSplit (originalFourCoordinateSplit.symm (c r))))) = x
    rw [originalFourCoordinateSplit.apply_symm_apply, c.left_inv hrc, hTr]
    exact E.right_inv hx
  refine ⟨r.proj, ?_⟩
  rw [← hvalue]
  exact (actualPreferredRestrictedNormalChart G r.proj).chart.map_source hzr

theorem actualPreferredRestrictedNormalChart_cover_surface (G : Geometry d) (p : Surface d) :
    surfaceMap d p ∈ (actualPreferredRestrictedNormalChart G p).chart.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hp := actualRelativeGaugedNormalChart_cover G p
  apply restrictNormalChart_cover G (actualRelativeGaugedNormalChart G p)
    (actualPreferredNormalCoreSource G p) (actualPreferredNormalCoreSource_isOpen G p) p hp
  change (originalFourCoordinateSplit
    (KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates G (actualRelativeGaugedNormalChart G p) p)).1 ∈ actualPreferredBaseCore G p
  rw [actualRelativeGaugedChart_surface_coordinates G p p hp,
    originalFourCoordinateSplit.apply_symm_apply]
  exact actualPreferredBaseCenter_mem_core G p

/-- Original radius and all original nonnegative times, including zero,
are retained by the restricted family. -/
theorem actualPreferredRestrictedNormalChart_cover_originalEnd (G : Geometry d)
    (side : Bool) (c : Circle) (t : EndTime) (v : N2)
    (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    ∃ s : Surface d,
      originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) ∈
        (actualPreferredRestrictedNormalChart G s).chart.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let E := actualRelativeNormalHomeomorph G
  rcases actualRelativeNormalHomeomorph_properties G with
    ⟨hfun, hS, hD, hReg, hF, hI, hsurface, hzero, hend⟩
  have he := hend side c t v hv
  apply actualPreferredRestrictedNormalChart_cover_realization G
  rw [← he.2]
  exact E.map_source he.1

/-- The whole-model metric uses the actual original surface tensor at
every restricted chart source, with the actual inverse-chart derivative. -/
theorem actualPreferredRestrictedNormalChart_surfaceMetric (G : Geometry d) (s : Surface d)
    (z : Model 4) (hz : z ∈ (actualPreferredRestrictedNormalChart G s).chart.source) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : Model 2,
      (actualPreferredWholeModelMetric G s).tensor (baseCoordinates z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm v) =
      (actualChosenSurfaceProductMetric G).tensor
        ((fixedSurfaceChart G s).symm (baseCoordinates z))
        (fixedSurfaceParamDerivative G s (baseCoordinates z) u)
        (fixedSurfaceParamDerivative G s (baseCoordinates z) v) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact actualPreferredWholeModelMetric_on_core G s (baseCoordinates z)
    (actualPreferredRestrictedNormalChart_base_mem_core G s z hz)

/-- This consumes the actual OLD preferred connection only; its end-flat
replacement has not been inferred from this equality. -/
theorem actualPreferredRestrictedNormalChart_originalConnection (G : Geometry d)
    (s : Surface d) (z : Model 4)
    (hz : z ∈ (actualPreferredRestrictedNormalChart G s).chart.source) :
    actualOriginalConnectionWholeModel G s (baseCoordinates z) =
      preferredNormalConnectionPullback G s (baseCoordinates z) :=
  actualOriginalConnectionWholeModel_eq G s (baseCoordinates z)
    (actualPreferredRestrictedNormalChart_base_mem_core G s z hz)

theorem actualPreferredRestrictedNormalChart_originalConnection_fderiv (G : Geometry d)
    (s : Surface d) (z : Model 4)
    (hz : z ∈ (actualPreferredRestrictedNormalChart G s).chart.source) :
    fderiv ℝ (actualOriginalConnectionWholeModel G s) (baseCoordinates z) =
      fderiv ℝ (preferredNormalConnectionPullback G s) (baseCoordinates z) :=
  actualOriginalConnectionWholeModel_fderiv G s (baseCoordinates z)
    (actualPreferredRestrictedNormalChart_base_mem_core G s z hz)

end KnotHolonomy.ContractRevision20261026.NativeActualPreferredBaseRestrictedNormalCharts
end

end
