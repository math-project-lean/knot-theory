import KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomGlobalRaw
import KnotHolonomy.ContractRevision20261025.NativeNormalSurfaceCoreIntegrability

/-!
Smooth evaluation of the SAME raw ambient Thom tensor on the actual open union
of the original normal-chart targets. The inverse-chart derivatives act on
genuine ambient tangent fields. Their regularity comes from the actual tangent
trivialization lemma, and the coefficient regularity includes the normal axis.

This source does not assert smoothness at a boundary point of that open union,
the original global CutoffAngularThomRelation, or NormalEulerThomOutput. The
fresh GlobalRaw and SurfaceCore imports require their own exact qualification;
using the latter's derivative lemma adds no surface-integrability premise.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions

namespace KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomSmoothOnUnion

open KnotHolonomy.ContractRevision20261025
open NativeNormalThomLocal NativeNormalSurfaceCoreIntegrability
open NativeNormalThomGlobalRaw
open KnotHolonomy.Dots.Development.GaugeGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The actual local bilinear coefficient field is smooth, including the axis.
Finite-dimensional evaluation recovers coefficient regularity from the admitted
constant-vector evaluation theorem, with no added smoothness hypothesis. -/
theorem original_localThomBilinear_contMDiff
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) :
    ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) ∞
      (localThomBilinear S.cutoff (S.metricData.normalConnections s)) := by
  intro z
  apply contMDiffAt_clm_apply_iff.mpr
  intro v
  apply contMDiffAt_clm_apply_iff.mpr
  intro w
  exact contMDiffAt_iff_contDiffAt.mpr
    (original_localThom_evaluation_smoothAt S hS s (fun _ => v) (fun _ => w)
      z contDiffAt_const contDiffAt_const)

/-- At a point of an actual chart target, chartThom has smooth evaluation on
arbitrary genuinely smooth ambient tangent fields. The fields need only be
smooth at that point. -/
theorem chartThom_evaluation_contMDiffAt
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (q : Completion.Ambient d)
    (hq : q ∈ (S.metricData.normalCharts s).chart.target) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (X Y : (p : Completion.Ambient d) → TangentSpace (𝓡 4) p),
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (T% X) q →
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (T% Y) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞
        (fun p => chartThom S s p ![X p,Y p]) q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro X Y hX hY
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞
      (S.metricData.normalCharts s).chart.symm q :=
    (S.metricData.normalCharts s).smooth_inverse.contMDiffAt
      ((S.metricData.normalCharts s).chart.open_target.mem_nhds hq)
  have hDX := localDerivative_evaluation_smoothAt (𝓡 4)
    (S.metricData.normalCharts s).chart.symm X q hc hX
  have hDY := localDerivative_evaluation_smoothAt (𝓡 4)
    (S.metricData.normalCharts s).chart.symm Y q hc hY
  have hB : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) ∞
      (fun p => localThomBilinear S.cutoff (S.metricData.normalConnections s)
        ((S.metricData.normalCharts s).chart.symm p)) q :=
    (original_localThomBilinear_contMDiff S hS s
      ((S.metricData.normalCharts s).chart.symm q)).comp q hc
  apply ((hB.clm_apply hDX).clm_apply hDY).congr_of_eventuallyEq
  filter_upwards [] with p
  exact chartThom_apply S s p ![X p,Y p]

/-- The single raw tensor has smooth genuine tangent-field evaluation at every
point of the actual chart union. Exact neighborhood agreement, rather than
pointwise chart selection alone, transfers regularity. -/
theorem rawGlobalThom_evaluation_contMDiffAt_on_union
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (q : Completion.Ambient d) (hq : q ∈ normalChartRegion S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (X Y : (p : Completion.Ambient d) → TangentSpace (𝓡 4) p),
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (T% X) q →
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (T% Y) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞
        (fun p => rawGlobalThom S p ![X p,Y p]) q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro X Y hX hY
  obtain ⟨s, hs⟩ := mem_iUnion.mp hq
  apply (chartThom_evaluation_contMDiffAt S hS s q hs X Y hX hY).congr_of_eventuallyEq
  filter_upwards [rawGlobalThom_eventually_eq_chart S hS s q hs] with p hp
  exact congrArg
    (fun (T : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 4) p) ℝ) => T ![X p,Y p]) hp

/-- The second original SmoothAmbientTwoForm conjunct restricted to U. The
statement keeps the actual U restriction and supplies no boundary extension. -/
theorem rawGlobalThom_evaluation_contMDiffOn_union
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (X Y : (p : Completion.Ambient d) → TangentSpace (𝓡 4) p),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y) →
      ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞
        (fun p => rawGlobalThom S p ![X p,Y p]) (normalChartRegion S) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro X Y hX hY q hq
  exact (rawGlobalThom_evaluation_contMDiffAt_on_union S hS q hq
    X Y (hX q) (hY q)).contMDiffWithinAt

/-- Every actual point of the embedded surface lies in U, so the preceding
regularity includes the normal axis without an additional axis assumption. -/
theorem rawGlobalThom_evaluation_contMDiffAt_surface
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (X Y : (p : Completion.Ambient d) → TangentSpace (𝓡 4) p),
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (T% X) (Completion.surfaceMap d s) →
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (T% Y) (Completion.surfaceMap d s) →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞
        (fun p => rawGlobalThom S p ![X p,Y p]) (Completion.surfaceMap d s) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact rawGlobalThom_evaluation_contMDiffAt_on_union S hS (Completion.surfaceMap d s)
    (normalChartRegion_contains_surface S hS ⟨s,rfl⟩)

end KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomSmoothOnUnion
