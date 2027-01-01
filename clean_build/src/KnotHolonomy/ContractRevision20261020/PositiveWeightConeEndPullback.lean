import KnotHolonomy.ContractRevision20261020.PositiveWeightNormalDilationAxis

/-!
The actual cone tensor equals the actual end product pulled back through the
same normal chart's literal end inverse.  This attaches the metric equations
to the geometric time/dilation construction.  The proof uses the common
original inclusionDerivativeInverse on both sides; it does not assume a new
inverse or replace the original tangent tensors.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def actualNormalEndDerivative (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) (z : Model 4) :
    Model 4 →L[ℝ] TangentSpace Completion.ambientEndModel
      (actualNormalEndParameter G C side anchor z) :=
  (mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel
    (actualNormalEndParameter G C side anchor) z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

theorem actualNormalChart_mfderiv_eq_end_comp
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z =
      (tangentSpaceCast (𝓡 4)
        (ASDGeometry.openEndMap (d := d) side (actualNormalEndParameter G C side anchor z))
        (C.chart z)).toContinuousLinearMap.comp
        ((mfderiv Completion.ambientEndModel (𝓡 4)
          (ASDGeometry.openEndMap (d := d) side)
          (actualNormalEndParameter G C side anchor z)).comp
          (mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel
            (actualNormalEndParameter G C side anchor) z)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have he : ASDGeometry.openEndMap (d := d) side ∘
      actualNormalEndParameter G C side anchor =ᶠ[𝓝 z] C.chart := by
    filter_upwards [(actualNormalEndDomain_isOpen G C side).mem_nhds hz] with y hy
    exact actualNormalEndParameter_openEnd G C side anchor hy
  have hd := he.symm.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := (𝓡 4))
  rw [mfderiv_comp z
    ((actualOpenEnd_isImmersion G side).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((actualNormalEndParameter_contMDiffAt G C side anchor hz).mdifferentiableAt (by simp))] at hd
  exact hd

/-- The original complement metric and original inclusion inverse respect
equality of their base points.  The ambient tangent cast is retained until
the actual equality is used. -/
theorem actualComplementTensor_inclusion_cast
    (D : ASDGeometry.MetricData G) (q r : ASDGeometry.Complement G) (hqr : q = r) :
    letI := G.ambientCharts
    ∀ u v : TangentSpace (𝓡 4) r.val,
      D.metric.tensor q
        (ASDGeometry.inclusionDerivativeInverse G q ((tangentSpaceCast (𝓡 4) r.val q.val) u))
        (ASDGeometry.inclusionDerivativeInverse G q ((tangentSpaceCast (𝓡 4) r.val q.val) v)) =
      D.metric.tensor r (ASDGeometry.inclusionDerivativeInverse G r u)
        (ASDGeometry.inclusionDerivativeInverse G r v) := by
  subst r
  intro u v
  rfl

theorem actualNormalEndParameter_not_surface
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    ASDGeometry.openEndMap (d := d) side (actualNormalEndParameter G C side anchor z) ∉
      range (Completion.surfaceMap d) := by
  intro hs
  rw [actualNormalEndParameter_openEnd G C side anchor hz] at hs
  exact hn ((C.surface_iff z hz.1).mp hs)

/-- Literal equality of the original cone tensor and original product metric
under the actual end inverse, for every original tail point t > 1. -/
theorem actualConeTensor_eq_end_pullback
    {nu : ℕ} (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G nu D) (s : Completion.Surface d) (side : Bool)
    (anchor : actualNormalEndOpen G (D.normalCharts s) side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G (D.normalCharts s) side)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (ht : 1 < actualNormalChartTime G (D.normalCharts s) z) (u v : Model 4) :
    let p := actualNormalEndParameter G (D.normalCharts s) side anchor z
    let hp := actualNormalEndParameter_not_surface G (D.normalCharts s) side anchor hz hn
    let U := actualNormalEndDerivative G (D.normalCharts s) side anchor z u
    let V := actualNormalEndDerivative G (D.normalCharts s) side anchor z v
    ASDGeometry.coneTensor nu (D.surfaceMetrics s) (D.normalConnections s) z u v =
      U.2 * V.2 + KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
        (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
        (ASDGeometry.endBoundaryPoint G side p hp)
        (ASDGeometry.endSpatialVector G side p hp U)
        (ASDGeometry.endSpatialVector G side p hp V) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := D.normalCharts s
  let p := actualNormalEndParameter G C side anchor z
  let hp := actualNormalEndParameter_not_surface G C side anchor hz hn
  let U := actualNormalEndDerivative G C side anchor z u
  let V := actualNormalEndDerivative G C side anchor z v
  have htime : 1 < p.2.val := by
    rw [actualNormalEndParameter_time G C side anchor hz]
    exact ht
  have hprod := hD.2.2 side p htime hp U V
  have hcone := hD.2.1.2.2 s z hz.1 hn u v
  have hpoint : ASDGeometry.endPoint G side p hp =
      ASDGeometry.normalChartPoint G C z hz.1 hn := by
    apply Subtype.ext
    exact actualNormalEndParameter_openEnd G C side anchor hz
  have hder := actualNormalChart_mfderiv_eq_end_comp G C side anchor hz
  calc
    ASDGeometry.coneTensor nu (D.surfaceMetrics s) (D.normalConnections s) z u v =
        D.metric.tensor (ASDGeometry.normalChartPoint G C z hz.1 hn)
          (ASDGeometry.normalChartVector G C z hz.1 hn u)
          (ASDGeometry.normalChartVector G C z hz.1 hn v) := hcone.symm
    _ = D.metric.tensor (ASDGeometry.endPoint G side p hp)
          (ASDGeometry.endVector G side p hp U) (ASDGeometry.endVector G side p hp V) := by
      change D.metric.tensor (ASDGeometry.normalChartPoint G C z hz.1 hn)
          (ASDGeometry.inclusionDerivativeInverse G (ASDGeometry.normalChartPoint G C z hz.1 hn)
            (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)))
          (ASDGeometry.inclusionDerivativeInverse G (ASDGeometry.normalChartPoint G C z hz.1 hn)
            (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) = _
      rw [hder]
      exact actualComplementTensor_inclusion_cast G D _ _ hpoint.symm
        (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side) p U)
        (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side) p V)
    _ = _ := hprod

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
