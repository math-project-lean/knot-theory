import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
import KnotHolonomy.ContractRevision20261109.SourceCornerMeasureConsistency
import KnotHolonomy.ContractRevision20261109.SourceCornerCompactMeasure
import KnotHolonomy.ContractRevision20261109.SourceCornerChartNullMeasure
import KnotHolonomy.ContractRevision20261109.SourceCornerIsometryMeasure
import KnotHolonomy.ContractRevision20261109.SourceFiniteCoverQuotientMeasure

/-!
Metric volume on the SAME fixed incoming open four-ball. The actual
inherited chart at the origin covers the entire ball, so the ordinary
chart-density construction needs no false compactness assumption on this
open cap. Every chart law is the already proved density-consistency law.

This is a metric-to-measure construction. Its final SOURCE caller must
instantiate g with the internally constructed invariant matched incoming
metric; a free metric is not a replacement SOURCE assumption. The actual
fixed planar divisor is null and the literal C_n quotient keeps it null.
Finite mass of the entire open ball and physical matching are separate.
DRAFT_UNCOMPILED: no proof credit before source and exact-owner audit.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Set Function Filter Topology Manifold Bundle MeasureTheory Metric
open scoped Topology Manifold ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallDensity001
open KnotHolonomy.Dots.SharedGeometry
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261109.SourceChartMetricDensity
open KnotHolonomy.ContractRevision20261109.SourceCornerChartMeasure
open KnotHolonomy.ContractRevision20261109.SourceCornerMeasureConsistency
open KnotHolonomy.ContractRevision20261109.SourceCornerCompactMeasure
open KnotHolonomy.ContractRevision20261109.SourceCornerChartNullMeasure
open KnotHolonomy.ContractRevision20261109.SourceCornerIsometryMeasure
open KnotHolonomy.ContractRevision20261109.SourceFiniteCoverQuotientMeasure

local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩

def incomingBallCenter : incomingCapBall := ⟨0, by simp [incomingCapBall]⟩

theorem incomingBall_chart_source (p : incomingCapBall) :
    (chartAt E4 p).source = univ := by
  simp [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

theorem incomingBall_chart_apply (p q : incomingCapBall) :
    chartAt E4 p q = q.val := by
  simp [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

theorem incomingBall_chart_symm_val (p : incomingCapBall) (w : E4)
    (hw : w ∈ (chartAt E4 p).target) :
    ((chartAt E4 p).symm w).val = w := by
  simpa only [incomingBall_chart_apply] using (chartAt E4 p).right_inv hw

theorem incomingBall_cornerPoint_val (p : incomingCapBall) (w : E4)
    (hw : w ∈ cornerChartTarget (𝓡 4) p) :
    (cornerChartPoint (𝓡 4) p w).val = w := by
  obtain ⟨z, hz, rfl⟩ := hw
  change ((chartAt E4 p).symm z).val = z
  exact incomingBall_chart_symm_val p z hz

def incomingBallMetricVolume
    (g : ∀ z : incomingCapBall,
      TangentSpace (𝓡 4) z →L[ℝ] TangentSpace (𝓡 4) z →L[ℝ] ℝ) :
    Measure incomingCapBall :=
  cornerChartMeasure (𝓡 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    g incomingBallCenter

variable (g : ∀ z : incomingCapBall,
    TangentSpace (𝓡 4) z →L[ℝ] TangentSpace (𝓡 4) z →L[ℝ] ℝ)

theorem incomingBallMetricVolume_chart
    (hrho : ∀ p : incomingCapBall,
      ContinuousOn (chartMetricDensity (𝓡 4) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p)
        (chartAt E4 p).target) (p : incomingCapBall) :
    (incomingBallMetricVolume g).restrict (chartAt E4 p).source =
      cornerChartMeasure (𝓡 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p := by
  have h := cornerChartMeasure_consistent (𝓡 4) volume
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g incomingBallCenter p
    (hrho incomingBallCenter) (hrho p)
  simpa only [incomingBallMetricVolume, incomingBall_chart_source, Measure.restrict_univ] using h

theorem incomingBallMetricVolume_chart_of_positive_smooth
    (hs : ∀ z u v, g z u v = g z v u)
    (hp : ∀ z, ∀ u : TangentSpace (𝓡 4) z, u ≠ 0 → 0 < g z u u)
    (hq : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingCapBall => g z.proj z.2 z.2))
    (p : incomingCapBall) :
    (incomingBallMetricVolume g).restrict (chartAt E4 p).source =
      cornerChartMeasure (𝓡 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p :=
  incomingBallMetricVolume_chart g (fun q =>
    (chartMetricDensity_smooth (𝓡 4) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      g hs hp hq q).continuousOn) p

theorem incomingBallMetricVolume_unique (σ : Measure incomingCapBall)
    (hσ : ∀ p : incomingCapBall, σ.restrict (chartAt E4 p).source =
      cornerChartMeasure (𝓡 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p) :
    σ = incomingBallMetricVolume g := by
  simpa only [incomingBall_chart_source, Measure.restrict_univ, incomingBallMetricVolume] using
    hσ incomingBallCenter

theorem incomingBallMetricVolume_compact_lt_top
    (hrho : ContinuousOn
      (chartMetricDensity (𝓡 4) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g incomingBallCenter)
      (chartAt E4 incomingBallCenter).target)
    (K : Set incomingCapBall) (hK : IsCompact K) :
    incomingBallMetricVolume g K < (⊤ : ℝ≥0∞) := by
  apply cornerChartMeasure_compact_lt_top (𝓡 4) volume
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g incomingBallCenter hrho K hK
  rw [incomingBall_chart_source]
  exact subset_univ K

theorem incomingBallMetricVolume_map_isometry
    (f : incomingCapBall ≃ₜ incomingCapBall) (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f)
    (hg : ∀ z, ∀ u v : TangentSpace (𝓡 4) z,
      g (f z) (mfderiv (𝓡 4) (𝓡 4) f z u) (mfderiv (𝓡 4) (𝓡 4) f z v) = g z u v)
    (hrho : ContinuousOn
      (chartMetricDensity (𝓡 4) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g incomingBallCenter)
      (chartAt E4 incomingBallCenter).target) :
    Measure.map f (incomingBallMetricVolume g) = incomingBallMetricVolume g := by
  have h := cornerChartMeasure_isometry_map (𝓡 4) volume
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis f hf g hg
    incomingBallCenter incomingBallCenter hrho hrho
  simpa only [incomingBallMetricVolume, incomingBall_chart_source,
    preimage_univ, Measure.restrict_univ] using h

theorem incomingFixedNormalPlane_volume_zero :
    volume {v : E4 | incomingNormalCoordinate v = 0} = 0 := by
  let L := incomingNormalCoordinate.toLinearMap
  have hL : L ≠ 0 := by
    intro h
    have he := congrArg (fun A : E4 →ₗ[ℝ] ℂ => A (incomingNormalEmbedding 1)) h
    have h1 : (1 : ℂ) = 0 := by
      simpa only [L, ContinuousLinearMap.coe_coe, incomingNormalCoordinate_embedding,
        LinearMap.zero_apply] using he
    exact one_ne_zero h1
  exact Measure.addHaar_submodule volume (LinearMap.ker L)
    (fun h => hL (LinearMap.ker_eq_top.mp h))

theorem incomingCapDivisor_measurable : MeasurableSet incomingCapDivisor := by
  have he : incomingCapDivisor =
      (fun p : incomingCapBall => incomingNormalCoordinate p.val) ⁻¹' {0} := by
    ext p
    exact (incomingNormalCoordinate_zero_iff p.val).symm
  rw [he]
  exact (isClosed_singleton.preimage
    (incomingNormalCoordinate.continuous.comp continuous_subtype_val)).measurableSet

theorem incomingBallMetricVolume_divisor_zero :
    incomingBallMetricVolume g incomingCapDivisor = 0 := by
  apply cornerChartMeasure_zero_of_null_set (𝓡 4) volume
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g incomingBallCenter incomingCapDivisor
    incomingCapDivisor_measurable {v : E4 | incomingNormalCoordinate v = 0}
    incomingFixedNormalPlane_volume_zero
  intro w hw hd
  have h := (incomingNormalCoordinate_zero_iff
    (cornerChartPoint (𝓡 4) incomingBallCenter w).val).mpr hd
  rwa [incomingBall_cornerPoint_val incomingBallCenter w hw] at h

def incomingBallNormalizedMeasure (n : ℕ) : Measure incomingCapBall :=
  normalizedCoverMeasure n (incomingNativeBallMap n) (incomingBallMetricVolume g)

theorem incomingBallNormalizedMeasure_divisor_zero (n : ℕ) :
    incomingBallNormalizedMeasure g n incomingCapDivisor = 0 := by
  have hpre : (incomingNativeBallMap n) ⁻¹' incomingCapDivisor = incomingCapDivisor := by
    ext z
    exact incomingNativeBallMap_divisor_iff n z
  rw [incomingBallNormalizedMeasure, normalizedCoverMeasure, Measure.smul_apply,
    Measure.map_apply (incomingNativeBallMap n).continuous.measurable incomingCapDivisor_measurable,
    hpre, incomingBallMetricVolume_divisor_zero, smul_zero]

#print axioms incomingBallMetricVolume_chart_of_positive_smooth
#print axioms incomingBallMetricVolume_compact_lt_top
#print axioms incomingBallMetricVolume_map_isometry
#print axioms incomingBallMetricVolume_divisor_zero
#print axioms incomingBallNormalizedMeasure_divisor_zero
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallDensity001
