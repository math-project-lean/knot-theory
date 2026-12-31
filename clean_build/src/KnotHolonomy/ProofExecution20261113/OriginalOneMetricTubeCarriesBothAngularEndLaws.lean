import KnotHolonomy.ProofExecution20261113.OriginalHalfRadiusNormalConvention
import KnotHolonomy.ProofExecution20261113.OriginalOnePositiveSubtubeFitsBothMetricsAndAngularForms
import KnotHolonomy.ProofExecution20261113.OriginalCompatibleTubeDataRealizeMetricAndAngularForm
import KnotHolonomy.ProofExecution20261113.OriginalPositiveMetricAndAngularFormOnOneTube

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open ASDGeometry
open OriginalOnePositiveSubtubeFitsBothMetricsAndAngularForms
open OriginalCompatibleTubeDataRealizeMetricAndAngularForm

namespace KnotHolonomy.ProofExecution20261113.OriginalOneMetricTubeCarriesBothAngularEndLaws

open private closedBuffer halfTube from
  KnotHolonomy.ProofExecution20261113.OriginalPositiveMetricAndAngularFormOnOneTube

-- Identify the full ambient open set and its trace on the complement.
-- The trace equation alone does not establish surface containment.
set_option maxHeartbeats 1200000 in
private theorem ambientTube :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ) (D' : Completion.Surface d → AdaptedNormalChart G)
      (O : Set P) (R : P → ℝ),
    (∀ a, Completion.surfaceMap d a ∈ (D' a).chart.target) →
    (⋃ a, {q : P | q.val ∈ (D' a).chart.target}) = O ∩ {q | R q < s / 2} →
    let T := ⋃ a, (D' a).chart.target
    IsOpen T ∧ range (Completion.surfaceMap d) ⊆ T ∧
    {q : P | q.val ∈ T} = O ∩ {q | R q < s / 2} ∧
    ∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      normalChartPoint G (D' a) x hx hn ∈ O := by
  intro K d G P s D' O R hcenter htrace T
  have hopen : IsOpen T := isOpen_iUnion (fun a => (D' a).chart.open_target)
  have hsurf : range (Completion.surfaceMap d) ⊆ T := by
    rintro _ ⟨a, rfl⟩
    exact Set.mem_iUnion.mpr ⟨a, hcenter a⟩
  have hpre : {q : P | q.val ∈ T} = O ∩ {q | R q < s / 2} := by
    rw [← htrace]
    apply Set.ext
    intro q
    change q.val ∈ (⋃ a, (D' a).chart.target) ↔ _
    constructor
    · intro hq
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq
      exact Set.mem_iUnion.mpr ⟨a, ha⟩
    · intro hq
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq
      exact Set.mem_iUnion.mpr ⟨a, ha⟩
  refine ⟨hopen, hsurf, hpre, ?_⟩
  intro a x hx hn
  let q := normalChartPoint G (D' a) x hx hn
  have hq : q.val ∈ T := Set.mem_iUnion.mpr ⟨a, (D' a).chart.map_source hx⟩
  have hm : q ∈ O ∩ {q | R q < s / 2} := by
    rw [← hpre]
    exact hq
  exact hm.1

-- The analytic cutoff is defined on the union of the individual traces.
-- End comparison uses the trace of the ambient union.
set_option maxHeartbeats 1000000 in
private theorem chartTrace :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∀ (D : Completion.Surface d → AdaptedNormalChart G),
    let O := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      normalChartPoint G (D a) x hx hn ∈ O) ∧
    ∀ η : (q : P) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      (∀ q, q ∉ O → η q = 0) →
      ∀ q : P, q ∉ {y : P | y.val ∈ (⋃ a, (D a).chart.target)} → η q = 0 := by
  intro K d G P D O
  constructor
  · intro a x hx hn
    exact Set.mem_iUnion.mpr ⟨a, (D a).chart.map_source hx⟩
  · intro η hoff q hq
    apply hoff q
    intro hm
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hm
    exact hq (Set.mem_iUnion.mpr ⟨a, ha⟩)

set_option maxHeartbeats 4200000 in
theorem oneMetricTubeCarriesBothAngularEndLaws :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  MetricGoal G ν ∧
  ∃ s : ℝ, 0 < s ∧
  ∃ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (H : Set (Completion.Ambient d)),
    IsClosed H ∧ H ⊆ (⋃ a, (D a).chart.target) ∧
    (∀ a, Completion.surfaceMap d a ∈ (D a).chart.target ∧ ContDiff ℝ ∞ (A a)) ∧
    (∀ (a : Completion.Surface d) (z : Model 4), z ∈ (D a).chart.source →
      normalRadius z < s / 2 → (D a).chart z ∈ H) ∧
    ∃ (g : SmoothMetric (n := 4) P) (D' : Completion.Surface d → AdaptedNormalChart G),
      (∀ a, ASDNormalConventions.PositiveNormalChartCondition G (D' a)) ∧
      ASDNormalConventions.NormalConnectionCompatibility G ⟨g, D', b, A⟩ ∧
      MetricConditions G ν ⟨g, D', b, A⟩ ∧
      (∀ a : Completion.Surface d,
        (∀ z, (D' a).chart z = (D a).chart z) ∧
        (∀ y, (D' a).chart.symm y = (D a).chart.symm y) ∧
        (D' a).chart.source = (D a).chart.source ∩ {z | normalRadius z < s / 2} ∧
        (D' a).chart.target = (D a).chart.target ∩
          (D a).chart.symm ⁻¹' {z | normalRadius z < s / 2} ∧
        (D' a).chart.target = (D a).chart.target ∩ (D a).chart.symm ⁻¹' (D' a).chart.source ∧
        (∀ z : Model 4, z 2 = 0 → z 3 = 0 →
          (z ∈ (D' a).chart.source ↔ z ∈ (D a).chart.source)) ∧
        (∀ x : Completion.Surface d,
          Completion.surfaceMap d x ∈ (D' a).chart.target ↔
            Completion.surfaceMap d x ∈ (D a).chart.target) ∧
        (∀ z ∈ (D' a).chart.source, z ∈ (D a).chart.source ∧ normalRadius z < s / 2) ∧
        ∀ (z : Model 4) (hz' : z ∈ (D' a).chart.source)
          (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          normalChartPoint G (D' a) z hz' hn = normalChartPoint G (D a) z hz hn ∧
          (∀ u : Model 4,
            (normalChartVector G (D' a) z hz' hn u : Model 4) =
              normalChartVector G (D a) z hz hn u) ∧
          (Bijective (normalChartVector G (D' a) z hz' hn) ↔
            Bijective (normalChartVector G (D a) z hz hn)) ∧
          (∀ (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
              (u v : Model 4),
            B (normalChartPoint G (D' a) z hz' hn)
              (normalChartVector G (D' a) z hz' hn u)
              (normalChartVector G (D' a) z hz' hn v) =
            B (normalChartPoint G (D a) z hz hn)
              (normalChartVector G (D a) z hz hn u)
              (normalChartVector G (D a) z hz hn v)) ∧
          (∀ (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (u : Model 4),
            η (normalChartPoint G (D' a) z hz' hn)
              (normalChartVector G (D' a) z hz' hn u) =
            η (normalChartPoint G (D a) z hz hn)
              (normalChartVector G (D a) z hz hn u)) ∧
          ∀ R : P → ℝ, R (normalChartPoint G (D' a) z hz' hn) =
            R (normalChartPoint G (D a) z hz hn)) ∧
      let O := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
      ∃ (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : P → ℝ),
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => η t.proj t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R O ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        (∀ u, η (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R (normalChartPoint G (D a) x hx hn) = normalRadius x) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        (∀ u, η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R (normalChartPoint G (D' a) x hx hn) = normalRadius x) ∧
      IsOpen O ∧ IsClosed {q : P | q.val ∈ H} ∧
      {q : P | q.val ∈ H} ⊆ O ∧
      (⋃ a, (D' a).chart.target) ⊆ H ∧
      (∀ q ∈ O, 0 < R q) ∧
      (⋃ a, {q : P | q.val ∈ (D' a).chart.target}) =
        O ∩ {q | R q < s / 2} ∧
      O ∩ {q | R q < s / 2} ⊆ {q : P | q.val ∈ H} ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        normalChartPoint G (D a) x hx hn ∈ O) ∧
      let T := ⋃ a, (D' a).chart.target
      IsOpen T ∧ range (Completion.surfaceMap d) ⊆ T ∧
      {q : P | q.val ∈ T} = O ∩ {q | R q < s / 2} ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        normalChartPoint G (D' a) x hx hn ∈ O) ∧
      ∀ e : Bool,
        let k := ASDGeometry.endKnot (K := K) e
        ∀ (χ : ℝ → ℝ) (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
          TangentSpace (𝓡 3) q →L[ℝ] ℝ),
        (∀ t, s ≤ t → χ t = 0) →
        (∀ q, q ∉ puncturedTube k → ηe q = 0) →
        (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
          nativeTubeOneFormPullback k ηe p v =
            χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) →
        ∀ η : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
          (∀ q, q ∉ O → η q = 0) →
          (∀ (a : Completion.Surface d) (z : Model 4)
            (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
            (u : Model 4),
            η (normalChartPoint G (D a) z hz hn) (normalChartVector G (D a) z hz hn u) =
              χ (normalRadius z) *
                (angularCoefficient z u + A a (baseCoordinates z) (baseCoordinates u))) →
          ∀ (p : UnitS3 × Completion.PositiveTime)
            (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
            1 < p.2.val →
            ∀ v : TangentSpace Completion.ambientEndModel p,
              η (endPoint G e p hp) (endVector G e p hp v) =
                ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := by
  intro K d ν hν G P
  obtain ⟨s, hs, b, A, D, H, horient, hconn, hclosed, hsub, hcenter, hsmall, hoverlap, hend, _hang, hext⟩ :=
    onePositiveSubtubeFitsBothMetricsAndAngularForms d ν
  obtain ⟨g, D', hmetric, hcharts, η, R, hη, hR, heval, heval'⟩ :=
    realizeFromTube d ν hν s hs b A D H hclosed hsub hcenter hsmall hoverlap hend
  obtain ⟨horient', hconn'⟩ :=
    OriginalHalfRadiusNormalConvention.halfRadiusNormalConvention d s b A D D' g
      (fun a => ⟨(hcharts a).1, (hcharts a).2.1, (hcharts a).2.2.1, (hcharts a).2.2.2.1⟩)
      horient hconn
  have htarget : ∀ a, (D' a).chart.target = (D a).chart.target ∩
      (D a).chart.symm ⁻¹' {z | normalRadius z < s / 2} := by
    intro a
    exact (hcharts a).2.2.2.1
  obtain ⟨hopen, hc, hin, hbuf⟩ :=
    closedBuffer d s D D' H hclosed hsub hsmall htarget
  obtain ⟨hpos, heq⟩ :=
    halfTube d s D D' R htarget (fun a x hx hn => (heval a x hx hn).2)
  let O := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
  obtain ⟨hpoint, hoff⟩ := chartTrace d D
  obtain ⟨hT, hsurf, hpre, hpoint'⟩ :=
    ambientTube d s D' O R hmetric.2.1.1 heq
  refine ⟨⟨⟨g, D', b, A⟩, hmetric⟩, s, hs, b, A, D, H, hclosed, hsub,
    hcenter, hsmall, g, D', horient', hconn', hmetric, hcharts, η, R, hη, hR,
    heval, heval', hopen, hc, hin, hbuf, hpos, heq, ?_, hpoint, hT, hsurf, hpre, hpoint', ?_⟩
  · rw [← heq]
    intro q hq
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq
    exact hbuf (Set.mem_iUnion.mpr ⟨a, ha⟩)
  · exact fun e χ ηe hχ hout hpull etaGlobal hGlobal hread =>
      hext e χ ηe hχ hout hpull etaGlobal (hoff etaGlobal hGlobal) hread

end KnotHolonomy.ProofExecution20261113.OriginalOneMetricTubeCarriesBothAngularEndLaws
