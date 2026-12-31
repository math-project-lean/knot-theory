import KnotHolonomy.ProofExecution20261113.OriginalHalfRadiusRestrictionPreservesAdaptedNormalCoordinates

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
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open CompletionNativeEndNormalMetric
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open CompletionRelativeNormalMetric
open CompletionOrientedNormalFrame
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open ASDGeometry

open OriginalHalfRadiusRestrictionPreservesAdaptedNormalCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalHalfRadiusChartsRealizeThePatchedMetricConditions

-- Both memberships are needed here. The old one indexes the hypothesis on
-- the larger tube, and the new one indexes the pullback being constructed.
set_option maxHeartbeats 900000 in
private theorem restrictBilinearIdentity :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ) (C E : AdaptedNormalChart G)
    (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (T : Model 4 → Model 4 → Model 4 → ℝ),
    (∀ z ∈ E.chart.source, z ∈ C.chart.source ∧ normalRadius z < s / 2) →
    (∀ (z : Model 4) (hz' : z ∈ E.chart.source) (hz : z ∈ C.chart.source)
        (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u v : Model 4),
      B (normalChartPoint G E z hz' hn)
        (normalChartVector G E z hz' hn u)
        (normalChartVector G E z hz' hn v) =
      B (normalChartPoint G C z hz hn)
        (normalChartVector G C z hz hn u)
        (normalChartVector G C z hz hn v)) →
    (∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      normalRadius z < s / 2 →
      ∀ u v : Model 4,
        B (normalChartPoint G C z hz hn)
          (normalChartVector G C z hz hn u)
          (normalChartVector G C z hz hn v) = T z u v) →
    ∀ (z : Model 4) (hz' : z ∈ E.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
      (u v : Model 4),
      B (normalChartPoint G E z hz' hn)
        (normalChartVector G E z hz' hn u)
        (normalChartVector G E z hz' hn v) = T z u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  dsimp only
  intro s C E B T hsource heval hlocal z hz' hn u v
  obtain ⟨hz, hr⟩ := hsource z hz'
  calc
    _ = B (normalChartPoint G C z hz hn)
          (normalChartVector G C z hz hn u)
          (normalChartVector G C z hz hn v) :=
      heval z hz' hz hn u v
    _ = T z u v := hlocal z hz hn hr u v

-- The center and the connection are indexed by the same surface point as
-- the larger chart. No change of frame or shift in the base is involved.
set_option maxHeartbeats 900000 in
private theorem restrictedConeNormalForm :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (ν : ℕ) (s : ℝ)
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D D' : Completion.Surface d → AdaptedNormalChart G)
    (g : SmoothMetric (n := 4) P),
    (∀ a, Completion.surfaceMap d a ∈ (D a).chart.target) →
    (∀ a, ContDiff ℝ ∞ (A a)) →
    (∀ a x : Completion.Surface d,
      Completion.surfaceMap d x ∈ (D' a).chart.target ↔
        Completion.surfaceMap d x ∈ (D a).chart.target) →
    (∀ a, ∀ z ∈ (D' a).chart.source,
      z ∈ (D a).chart.source ∧ normalRadius z < s / 2) →
    (∀ (a : Completion.Surface d) (z : Model 4)
          (hz' : z ∈ (D' a).chart.source) (hz : z ∈ (D a).chart.source)
          (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u v : Model 4),
        g.tensor (normalChartPoint G (D' a) z hz' hn)
          (normalChartVector G (D' a) z hz' hn u)
          (normalChartVector G (D' a) z hz' hn v) =
        g.tensor (normalChartPoint G (D a) z hz hn)
          (normalChartVector G (D a) z hz hn u)
          (normalChartVector G (D a) z hz hn v)) →
    (∀ (a : Completion.Surface d) (z : Model 4)
          (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        normalRadius z < s / 2 →
        ∀ u v : Model 4,
          g.tensor (normalChartPoint G (D a) z hz hn)
            (normalChartVector G (D a) z hz hn u)
            (normalChartVector G (D a) z hz hn v) =
          coneTensor ν (b a) (A a) z u v) →
    ConeNormalForm G ν ⟨g, D', b, A⟩ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  dsimp only
  intro ν s b A D D' g hcenter hA hsurface hsource heval hcone
  refine ⟨?_, hA, ?_⟩
  · intro a
    exact (hsurface a a).mpr (hcenter a)
  · intro a z hz' hn u v
    let T := fun (x w t : Model 4) => coneTensor ν (b a) (A a) x w t
    have hlocal :
        ∀ (x : Model 4) (hx : x ∈ (D' a).chart.source)
          (hm : ¬ (x 2 = 0 ∧ x 3 = 0)) (w t : Model 4),
          g.tensor (normalChartPoint G (D' a) x hx hm)
            (normalChartVector G (D' a) x hx hm w)
            (normalChartVector G (D' a) x hx hm t) =
          T x w t :=
      restrictBilinearIdentity d s (D a) (D' a)
        g.tensor T (hsource a) (heval a) (hcone a)
    exact hlocal z hz' hn u v

-- The end condition quantifies over the original time coordinate, both sides
-- and all the original velocities. Its point and vectors are independent of
-- any choice of normal chart. Specialize the actual metric record directly.
set_option maxHeartbeats 900000 in
private theorem assembleMetricConditions :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (ν : ℕ), 0 < ν →
  ∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D' : Completion.Surface d → AdaptedNormalChart G)
    (g : SmoothMetric (n := 4) P),
    ConeNormalForm G ν ⟨g, D', b, A⟩ →
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
          (ht : 1 < p.2.val)
          (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
          (v w : TangentSpace Completion.ambientEndModel p),
        g.tensor (endPoint G e p hp)
          (endVector G e p hp v) (endVector G e p hp w) =
        v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
          (endBoundaryPoint G e p hp)
          (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
    MetricConditions G ν ⟨g, D', b, A⟩ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  dsimp only
  intro ν hν b A D' g hnormal hend
  let F : MetricData G :=
    { metric := g
      normalCharts := D'
      surfaceMetrics := b
      normalConnections := A }
  have hproduct : ProductEndNormalForm G ν F := by
    intro e p ht hp v w
    exact hend e p ht hp v w
  exact ⟨hν, hnormal, hproduct⟩

set_option maxHeartbeats 900000 in
/-- Assemble the metric using the unchanged global field, surface metrics
and connections. The comparison includes arbitrary covectors and scalar
fields so the angular form and radius can be evaluated after restriction. -/
theorem realizeMetricConditions :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ), 0 < s →
  ∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (g : SmoothMetric (n := 4) P),
    (∀ a, Completion.surfaceMap d a ∈ (D a).chart.target) →
    (∀ a, ContDiff ℝ ∞ (A a)) →
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
          (ht : 1 < p.2.val)
          (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
          (v w : TangentSpace Completion.ambientEndModel p),
        g.tensor (endPoint G e p hp)
          (endVector G e p hp v) (endVector G e p hp w) =
        v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
          (endBoundaryPoint G e p hp)
          (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
    (∀ (a : Completion.Surface d) (z : Model 4)
          (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        normalRadius z < s / 2 →
        ∀ u v : Model 4,
          g.tensor (normalChartPoint G (D a) z hz hn)
            (normalChartVector G (D a) z hz hn u)
            (normalChartVector G (D a) z hz hn v) =
          coneTensor ν (b a) (A a) z u v) →
    ∃ D' : Completion.Surface d → AdaptedNormalChart G,
      MetricConditions G ν ⟨g, D', b, A⟩ ∧
      ∀ a : Completion.Surface d,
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
            R (normalChartPoint G (D a) z hz hn) := by
  intro K d ν hν
  let G := CompletionGeometryAssembly.geometryData d
  dsimp only
  intro s hs b A D g hcenter hA hend hcone
  choose D' hD using fun (a : Completion.Surface d) =>
    restrictToHalfRadius d s hs (D a)
  -- This is one simultaneous choice of the restricted charts. The same
  -- witnesses are used for the cone identity and all later comparisons.
  refine ⟨D', ?_, hD⟩
  have hsurface :
      ∀ a x : Completion.Surface d,
        Completion.surfaceMap d x ∈ (D' a).chart.target ↔
          Completion.surfaceMap d x ∈ (D a).chart.target := by
    intro a
    obtain ⟨_, _, _, _, _, _, h, _, _⟩ := hD a
    exact h
  have hsource :
      ∀ a, ∀ z ∈ (D' a).chart.source,
        z ∈ (D a).chart.source ∧ normalRadius z < s / 2 := by
    intro a
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hD a
    exact h
  have heval :
      ∀ (a : Completion.Surface d) (z : Model 4)
          (hz' : z ∈ (D' a).chart.source) (hz : z ∈ (D a).chart.source)
          (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u v : Model 4),
        g.tensor (normalChartPoint G (D' a) z hz' hn)
          (normalChartVector G (D' a) z hz' hn u)
          (normalChartVector G (D' a) z hz' hn v) =
        g.tensor (normalChartPoint G (D a) z hz hn)
          (normalChartVector G (D a) z hz hn u)
          (normalChartVector G (D a) z hz hn v) := by
    intro a z hz' hz hn u v
    obtain ⟨_, _, _, _, _, _, _, _, htransport⟩ := hD a
    obtain ⟨_, _, _, hB, _, _⟩ := htransport z hz' hz hn
    exact hB g.tensor u v
  have hnormal : ConeNormalForm G ν ⟨g, D', b, A⟩ :=
    restrictedConeNormalForm d ν s b A D D' g
      hcenter hA hsurface hsource heval hcone
  exact assembleMetricConditions d ν hν b A D' g hnormal hend

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ), 0 < s →
  ∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (g : SmoothMetric (n := 4) P),
    (∀ a, Completion.surfaceMap d a ∈ (D a).chart.target) →
    (∀ a, ContDiff ℝ ∞ (A a)) →
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
          (ht : 1 < p.2.val)
          (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
          (v w : TangentSpace Completion.ambientEndModel p),
        g.tensor (endPoint G e p hp)
          (endVector G e p hp v) (endVector G e p hp w) =
        v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
          (endBoundaryPoint G e p hp)
          (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
    (∀ (a : Completion.Surface d) (z : Model 4)
          (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        normalRadius z < s / 2 →
        ∀ u v : Model 4,
          g.tensor (normalChartPoint G (D a) z hz hn)
            (normalChartVector G (D a) z hz hn u)
            (normalChartVector G (D a) z hz hn v) =
          coneTensor ν (b a) (A a) z u v) →
    ∃ D' : Completion.Surface d → AdaptedNormalChart G,
      MetricConditions G ν ⟨g, D', b, A⟩ ∧
      ∀ a : Completion.Surface d,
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
            R (normalChartPoint G (D a) z hz hn) := realizeMetricConditions

end KnotHolonomy.ProofExecution20261113.OriginalHalfRadiusChartsRealizeThePatchedMetricConditions
