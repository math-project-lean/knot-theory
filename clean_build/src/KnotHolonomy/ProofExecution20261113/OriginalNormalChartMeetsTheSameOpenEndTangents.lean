import KnotHolonomy.ProofExecution20261113.OriginalOpenEndsHaveGlobalSmoothInverseCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open ASDGeometry
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalChartMeetsTheSameOpenEndTangents

open OriginalOpenEndsHaveGlobalSmoothInverseCoordinates

variable {K : Representative} {d : ImmersedDisk K}
variable (G : Completion.Geometry d) (e : Bool) (C : AdaptedNormalChart G)

-- The inverse is defined on an open target. The chart only needs to
-- land in it near the specified point; no global containment or
-- uniform choice of end time is needed.
set_option maxHeartbeats 900000 in
private theorem transitionGerm (z : Model 4) (hz : z ∈ C.chart.source)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : C.chart z = openEndMap (d := d) e p) :
    letI := G.ambientCharts
    let E := openEndMap (d := d) e
    ∀ D : PartialDiffeomorph Completion.ambientEndModel (𝓡 4)
        (UnitS3 × Completion.PositiveTime) (Completion.Ambient d) ∞,
      D.target = range E →
      (∀ x, D.symm (E x) = x) →
      (∀ q ∈ range E, E (D.symm q) = q) →
      let Y := D.symm ∘ C.chart
      ContMDiffAt 𝓘(ℝ, Model 4) Completion.ambientEndModel ∞ Y z ∧
      Y z = p ∧ E ∘ Y =ᶠ[𝓝 z] C.chart := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro E D ht hleft hright Y
  have hq : C.chart z ∈ D.target := by
    rw [ht]
    exact ⟨p, hp.symm⟩
  have hs : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ C.chart z :=
    C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz)
  have hi : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ D.symm (C.chart z) :=
    D.symm.contMDiffOn.contMDiffAt (D.open_target.mem_nhds hq)
  refine ⟨hi.comp z hs, ?_, ?_⟩
  · exact (congrArg (fun q => D.symm q) hp).trans (hleft p)
  · have hnear : ∀ᶠ y in 𝓝 z, C.chart y ∈ D.target :=
      hs.continuousAt.preimage_mem_nhds (D.open_target.mem_nhds hq)
    filter_upwards [hnear] with y hy
    rw [ht] at hy
    exact hright _ hy

-- Off-axis membership is checked in the surface criterion of this
-- specific adapted chart. The two subtype witnesses can then differ
-- only by proof irrelevance.
private theorem sameComplementPoint (z : Model 4) (hz : z ∈ C.chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (p : UnitS3 × Completion.PositiveTime)
    (h : openEndMap (d := d) e p = C.chart z) :
    ∃ hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d),
      normalChartPoint G C z hz hn = endPoint G e p hp := by
  have hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d) := by
    rw [h]
    exact fun hs => hn ((C.surface_iff z hz).mp hs)
  exact ⟨hp, Subtype.ext h.symm⟩

-- The chart differential is an isomorphism on all four coordinates.
-- In particular, the derivative used here is not a restriction to
-- the normal plane or to the zero section.
set_option maxHeartbeats 900000 in
private theorem chartDifferential (z : Model 4) (hz : z ∈ C.chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    letI := G.ambientCharts
    let L := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
    let T := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
    Bijective (normalChartVector G C z hz hn) ∧
    ∀ u, (normalChartVector G C z hz hn u : Model 4) = L (T u) := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro L T
  have hd : C.chart.MDifferentiable 𝓘(ℝ, Model 4) (𝓡 4) :=
    ⟨C.smooth.mdifferentiableOn (by simp), C.smooth_inverse.mdifferentiableOn (by simp)⟩
  have hL : Bijective L := hd.mfderiv_bijective hz
  have he (u : Model 4) : (normalChartVector G C z hz hn u : Model 4) = L (T u) :=
    original_complement_inclusion_inverse_is_identity G
      (normalChartPoint G C z hz hn) (L (T u))
  refine ⟨⟨?_, ?_⟩, he⟩
  · intro u v huv
    apply T.injective
    apply hL.1
    exact (he u).symm.trans (huv.trans (he v))
  · intro w
    obtain ⟨v, hv⟩ := hL.2 w
    obtain ⟨u, hu⟩ := T.surjective v
    exact ⟨u, (he u).trans ((congrArg (fun x => L x) hu).trans hv)⟩

-- Work in the common ambient model to compare mfderiv at equal
-- image points. The chart velocity starts in Model 4, so we must
-- precompose the manifold derivative with the inverse tangent
-- identification in the source.
set_option maxHeartbeats 900000 in
private theorem chainAtOverlap (z : Model 4)
    (Y : Model 4 → UnitS3 × Completion.PositiveTime)
    (hY : ContMDiffAt 𝓘(ℝ, Model 4) Completion.ambientEndModel ∞ Y z)
    (he : openEndMap (d := d) e ∘ Y =ᶠ[𝓝 z] C.chart) :
    letI := G.ambientCharts
    let E := openEndMap (d := d) e
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ E →
    let T := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
    let DY := (mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y z).comp
      T.toContinuousLinearMap
    ∀ u : Model 4, (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z (T u) : Model 4) =
      mfderiv Completion.ambientEndModel (𝓡 4) E (Y z) (DY u) := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro E hE T DY u
  have houter : MDifferentiableAt Completion.ambientEndModel (𝓡 4) E (Y z) :=
    hE.mdifferentiableAt (by simp)
  have hinner : MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y z :=
    hY.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z houter hinner
  have hg : E ∘ Y =ᶠ[𝓝 z] C.chart := he
  have hd := hg.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  exact (DFunLike.congr_fun hd (T u)).symm.trans (DFunLike.congr_fun hcomp (T u))

-- The equality from the chain rule is an ambient equality. To read
-- the two contract vectors, use the inclusion formula for the end and
-- remove the inclusion in the actual induced charts.
set_option maxHeartbeats 900000 in
private theorem sameComplementVectors (z : Model 4) (hz : z ∈ C.chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (Y : Model 4 → UnitS3 × Completion.PositiveTime)
    (hY : ContMDiffAt 𝓘(ℝ, Model 4) Completion.ambientEndModel ∞ Y z)
    (he : openEndMap (d := d) e ∘ Y =ᶠ[𝓝 z] C.chart)
    (hp : openEndMap (d := d) e (Y z) ∉ range (Completion.surfaceMap d)) :
    letI := G.ambientCharts
    let E := openEndMap (d := d) e
    let ι := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ E →
    (∀ v, mfderiv (𝓡 4) (𝓡 4) ι (endPoint G e (Y z) hp)
      (endVector G e (Y z) hp v) =
      mfderiv Completion.ambientEndModel (𝓡 4) E (Y z) v) →
    let DY := (mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    ∀ u : Model 4, normalChartVector G C z hz hn u =
      endVector G e (Y z) hp (DY u) := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro E ι hE hinc DY u
  have hchart := (chartDifferential G C z hz hn).2 u
  have hchain := chainAtOverlap G e C z Y hY he hE u
  have hend := hinc (DY u)
  unfold ι at hend
  rw [original_complement_inclusion_derivative_is_identity G
    (endPoint G e (Y z) hp)] at hend
  exact (hchart.trans hchain).trans hend.symm

-- Cancel the end differential on the vector identity. Surjectivity
-- uses that every complement tangent comes from an adapted-chart
-- vector, including the two tangential directions.
private theorem transitionBijective (z : Model 4) (hz : z ∈ C.chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
    (DY : Model 4 →L[ℝ] TangentSpace Completion.ambientEndModel p)
    (hB : Bijective (endVector G e p hp))
    (hV : ∀ u, normalChartVector G C z hz hn u = endVector G e p hp (DY u)) :
    Bijective DY := by
  have hA := (chartDifferential G C z hz hn).1
  constructor
  · intro u v huv
    apply hA.1
    exact (hV u).trans ((congrArg (endVector G e p hp) huv).trans (hV v).symm)
  · intro w
    obtain ⟨u, hu⟩ := hA.2 (endVector G e p hp w)
    exact ⟨u, hB.1 ((hV u).symm.trans hu)⟩

set_option maxHeartbeats 900000 in
theorem normalChartEndTransition :
    ∀ {K : Representative} (d : ImmersedDisk K) (e : Bool),
    let G := CompletionGeometryAssembly.geometryData d
    let E := openEndMap (d := d) e
    ∀ (C : AdaptedNormalChart G) (z : Model 4) (hz : z ∈ C.chart.source)
      (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (p : UnitS3 × Completion.PositiveTime),
    C.chart z = E p →
    ∃ Y : Model 4 → UnitS3 × Completion.PositiveTime,
      ContMDiffAt 𝓘(ℝ, Model 4) Completion.ambientEndModel ∞ Y z ∧
      Y z = p ∧ E ∘ Y =ᶠ[𝓝 z] C.chart ∧
      ∃ hp : E (Y z) ∉ range (Completion.surfaceMap d),
        let DY := (mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
        Bijective DY ∧
        normalChartPoint G C z hz hn = endPoint G e (Y z) hp ∧
        ∀ u : Model 4, normalChartVector G C z hz hn u =
          endVector G e (Y z) hp (DY u) := by
  intro K d e G E C z hz hn p hp
  let := G.ambientCharts
  let := G.ambientManifold
  obtain ⟨D, _, _, ht, hE, hleft, hright, hd⟩ := openEndCoordinates d e
  let Y : Model 4 → UnitS3 × Completion.PositiveTime := D.symm ∘ C.chart
  obtain ⟨hY, hval, he⟩ := transitionGerm G e C z hz p hp D ht hleft hright
  have hg : E ∘ Y =ᶠ[𝓝 z] C.chart := he
  obtain ⟨havoid, hq⟩ := sameComplementPoint G e C z hz hn (Y z) hg.eq_of_nhds
  obtain ⟨hb, hi⟩ := (hd (Y z)).2.2.2 havoid
  have hv := sameComplementVectors G e C z hz hn Y hY hg havoid hE hi
  let DY := (mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
  have hbij := transitionBijective G e C z hz hn (Y z) havoid DY hb hv
  exact ⟨Y, hY, hval, hg, havoid, hbij, hq, hv⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (e : Bool),
    let G := CompletionGeometryAssembly.geometryData d
    let E := openEndMap (d := d) e
    ∀ (C : AdaptedNormalChart G) (z : Model 4) (hz : z ∈ C.chart.source)
      (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (p : UnitS3 × Completion.PositiveTime),
    C.chart z = E p →
    ∃ Y : Model 4 → UnitS3 × Completion.PositiveTime,
      ContMDiffAt 𝓘(ℝ, Model 4) Completion.ambientEndModel ∞ Y z ∧
      Y z = p ∧ E ∘ Y =ᶠ[𝓝 z] C.chart ∧
      ∃ hp : E (Y z) ∉ range (Completion.surfaceMap d),
        let DY := (mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel Y z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
        Bijective DY ∧
        normalChartPoint G C z hz hn = endPoint G e (Y z) hp ∧
        ∀ u : Model 4, normalChartVector G C z hz hn u =
          endVector G e (Y z) hp (DY u) := normalChartEndTransition

end KnotHolonomy.ProofExecution20261113.OriginalNormalChartMeetsTheSameOpenEndTangents
