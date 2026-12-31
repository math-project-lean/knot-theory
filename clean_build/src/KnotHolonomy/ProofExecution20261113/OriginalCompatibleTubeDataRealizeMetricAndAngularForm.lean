import KnotHolonomy.ProofExecution20261113.OriginalGluedNormalFieldsAtTheActualOrder
import KnotHolonomy.ProofExecution20261113.OriginalClosedTubeAndProductTailsShareOneSmoothMetric
import KnotHolonomy.ProofExecution20261113.OriginalHalfRadiusChartsRealizeThePatchedMetricConditions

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
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open ASDGeometry
open OriginalGluedNormalFieldsAtTheActualOrder
open OriginalClosedTubeAndProductTailsShareOneSmoothMetric
open OriginalHalfRadiusChartsRealizeThePatchedMetricConditions

namespace KnotHolonomy.ProofExecution20261113.OriginalCompatibleTubeDataRealizeMetricAndAngularForm


-- Use the same coordinate change and the same proof witnesses for the
-- angular form, radius and the tensor at the prescribed cone order.
set_option maxHeartbeats 900000 in
private theorem specializeOverlap :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  ∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G),
    (∀ (a c : Completion.Surface d) (x : Model 4),
      ∀ hx : x ∈ (D c).chart.source,
      (D c).chart x ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      (f x ∈ (D a).chart.source) ∧
      (D a).chart (f x) = (D c).chart x ∧
      ContDiffAt ℝ ∞ f x ∧
      (∀ u : Model 4,
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D a).chart (f x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm (fderiv ℝ f x u)) : Model 4) =
        mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D c).chart x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) ∧
      ∀ hn : ¬ (x 2 = 0 ∧ x 3 = 0),
        ∃ (hy : f x ∈ (D a).chart.source) (hm : ¬ (f x 2 = 0 ∧ f x 3 = 0)),
          normalChartPoint G (D a) (f x) hy hm = normalChartPoint G (D c) x hx hn ∧
          (∀ u : Model 4,
            (normalChartVector G (D a) (f x) hy hm (fderiv ℝ f x u) : Model 4) =
            normalChartVector G (D c) x hx hn u) ∧
          let L := fderiv ℝ f x
          normalRadius (f x) = normalRadius x ∧
          (∀ u, radialCoefficient (f x) (L u) = radialCoefficient x u) ∧
          (∀ u, angularCoefficient (f x) (L u) + A a (baseCoordinates (f x)) (baseCoordinates (L u)) =
            angularCoefficient x u + A c (baseCoordinates x) (baseCoordinates u)) ∧
          ∀ (n : ℕ) (u v : Model 4), coneTensor n (b a) (A a) (f x) (L u) (L v) =
            coneTensor n (b c) (A c) x u v) →
    (∀ (a c : Completion.Surface d) (x : Model 4),
      ∀ hx : x ∈ (D c).chart.source,
      (D c).chart x ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      ∀ hn : ¬ (x 2 = 0 ∧ x 3 = 0),
        ∃ (hy : f x ∈ (D a).chart.source) (hm : ¬ (f x 2 = 0 ∧ f x 3 = 0)),
          normalChartPoint G (D a) (f x) hy hm = normalChartPoint G (D c) x hx hn ∧
          (∀ u : Model 4,
            (normalChartVector G (D a) (f x) hy hm (fderiv ℝ f x u) : Model 4) =
            normalChartVector G (D c) x hx hn u) ∧
          let L := fderiv ℝ f x
          normalRadius (f x) = normalRadius x ∧
          (∀ u, angularCoefficient (f x) (L u) + A a (baseCoordinates (f x)) (baseCoordinates (L u)) =
            angularCoefficient x u + A c (baseCoordinates x) (baseCoordinates u)) ∧
          ∀ (u v : Model 4), coneTensor ν (b a) (A a) (f x) (L u) (L v) =
            coneTensor ν (b c) (A c) x u v) := by
  intro K d ν G b A D hoverlap a c x hx ht f hn
  obtain ⟨_, _, _, _, hoff⟩ := hoverlap a c x hx ht
  obtain ⟨hy, hm, hp, hv, hr, _, ha, hb⟩ := hoff hn
  exact ⟨hy, hm, hp, hv, hr, ha, hb ν⟩

-- The extension agrees with B on a closed subset of the ambient space,
-- whereas the local identity is indexed by a point of the complement.
set_option maxHeartbeats 900000 in
private theorem coneOnSmallCoordinates :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ)
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (H : Set (Completion.Ambient d))
    (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ) (g : SmoothMetric (n := 4) P),
    (∀ (a : Completion.Surface d) (z : Model 4), z ∈ (D a).chart.source →
      normalRadius z < s / 2 → (D a).chart z ∈ H) →
    (∀ q : P, q.val ∈ H → ∀ u v, g.tensor q u v = B q u v) →
    (∀ (a : Completion.Surface d) (z : Model 4)
        (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      ∀ u v, B (normalChartPoint G (D a) z hz hn)
        (normalChartVector G (D a) z hz hn u)
        (normalChartVector G (D a) z hz hn v) =
          coneTensor ν (b a) (A a) z u v) →
    ∀ (a : Completion.Surface d) (z : Model 4)
        (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      normalRadius z < s / 2 →
      ∀ u v : Model 4,
        g.tensor (normalChartPoint G (D a) z hz hn)
          (normalChartVector G (D a) z hz hn u)
          (normalChartVector G (D a) z hz hn v) =
        coneTensor ν (b a) (A a) z u v := by
  intro K d ν G P s b A D H B g hsmall heq hcone a z hz hn hr u v
  have hq : (normalChartPoint G (D a) z hz hn).val ∈ H := hsmall a z hz hr
  exact (heq _ hq (normalChartVector G (D a) z hz hn u)
    (normalChartVector G (D a) z hz hn v)).trans (hcone a z hz hn u v)

-- Evaluate on the restricted chart by transport of the covector and
-- scalar evaluations. Both fields remain defined on the entire old tube.
set_option maxHeartbeats 900000 in
private theorem restrictAngularAndRadius :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D D' : Completion.Surface d → AdaptedNormalChart G)
    (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : P → ℝ),
    (∀ a, (D' a).chart.source ⊆ (D a).chart.source) →
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx' : x ∈ (D' a).chart.source) (hx : x ∈ (D a).chart.source)
        (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ u : Model 4,
        η (normalChartPoint G (D' a) x hx' hn)
          (normalChartVector G (D' a) x hx' hn u) =
        η (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u)) ∧
      R (normalChartPoint G (D' a) x hx' hn) =
        R (normalChartPoint G (D a) x hx hn)) →
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        (∀ u, η (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R (normalChartPoint G (D a) x hx hn) = normalRadius x) →
      ∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        (∀ u, η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R (normalChartPoint G (D' a) x hx hn) = normalRadius x := by
  intro K d G P A D D' η R hsub htransport hform a x hx' hn
  have hx : x ∈ (D a).chart.source := hsub a hx'
  obtain ⟨heta, hr⟩ := htransport a x hx' hx hn
  obtain ⟨ha, hxR⟩ := hform a x hx hn
  exact ⟨fun u => (heta u).trans (ha u), hr.trans hxR⟩

set_option maxHeartbeats 900000 in
theorem realizeFromTube :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ), 0 < s →
  ∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (H : Set (Completion.Ambient d)),
    IsClosed H → H ⊆ (⋃ a, (D a).chart.target) →
    (∀ a, Completion.surfaceMap d a ∈ (D a).chart.target ∧ ContDiff ℝ ∞ (A a)) →
    (∀ (a : Completion.Surface d) (z : Model 4), z ∈ (D a).chart.source →
      normalRadius z < s / 2 → (D a).chart z ∈ H) →
    (∀ (a c : Completion.Surface d) (x : Model 4),
      ∀ hx : x ∈ (D c).chart.source,
      (D c).chart x ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      (f x ∈ (D a).chart.source) ∧
      (D a).chart (f x) = (D c).chart x ∧
      ContDiffAt ℝ ∞ f x ∧
      (∀ u : Model 4,
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D a).chart (f x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm (fderiv ℝ f x u)) : Model 4) =
        mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D c).chart x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) ∧
      ∀ hn : ¬ (x 2 = 0 ∧ x 3 = 0),
        ∃ (hy : f x ∈ (D a).chart.source) (hm : ¬ (f x 2 = 0 ∧ f x 3 = 0)),
          normalChartPoint G (D a) (f x) hy hm = normalChartPoint G (D c) x hx hn ∧
          (∀ u : Model 4,
            (normalChartVector G (D a) (f x) hy hm (fderiv ℝ f x u) : Model 4) =
            normalChartVector G (D c) x hx hn u) ∧
          let L := fderiv ℝ f x
          normalRadius (f x) = normalRadius x ∧
          (∀ u, radialCoefficient (f x) (L u) = radialCoefficient x u) ∧
          (∀ u, angularCoefficient (f x) (L u) + A a (baseCoordinates (f x)) (baseCoordinates (L u)) =
            angularCoefficient x u + A c (baseCoordinates x) (baseCoordinates u)) ∧
          ∀ (n : ℕ) (u v : Model 4), coneTensor n (b a) (A a) (f x) (L u) (L v) =
            coneTensor n (b c) (A c) x u v) →
    (∀ (a : Completion.Surface d) (e : Bool)
      (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
      ∀ (z : Model 4) (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
        (p : UnitS3 × Completion.PositiveTime),
        (D a).chart z = openEndMap (d := d) e p →
        1 / 2 < p.2.val →
        ∀ u v, B (normalChartPoint G (D a) z hz hn)
          (normalChartVector G (D a) z hz hn u) (normalChartVector G (D a) z hz hn v) =
            coneTensor ν (b a) (A a) z u v) →
    ∃ (g : SmoothMetric (n := 4) P) (D' : Completion.Surface d → AdaptedNormalChart G),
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
      ∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        (∀ u, η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R (normalChartPoint G (D' a) x hx hn) = normalRadius x := by
  intro K d ν hν G P s hs b A D H hclosed hsub hcenter_and_A
    hsmall hoverlap hend
  have hcenter := fun a => (hcenter_and_A a).1
  have hA := fun a => (hcenter_and_A a).2
  have htransition := specializeOverlap d ν b A D hoverlap
  obtain ⟨B, η, R, hsym, hpos, hB, hη, hR, heval, _⟩ :=
    gluedNormalFieldsAtOrder
      d ν hν b A D hA htransition
  obtain ⟨g, heq, hprod⟩ :=
    closed_tube_and_product_tails_share_one_smooth_metric
      d ν hν b A D H hclosed hsub B hsym hpos hB
      (fun a x hx hn =>
        ⟨(heval a x hx hn).1, (heval a x hx hn).2.1⟩) hend
  have hcone := coneOnSmallCoordinates d ν s b A D H B g hsmall heq
    (fun a x hx hn => (heval a x hx hn).2.1)
  obtain ⟨D', hmetric, hcharts⟩ :=
    realizeMetricConditions d ν hν s hs b A D g hcenter hA hprod hcone
  have hform := fun a x hx hn => (heval a x hx hn).2.2
  refine ⟨g, D', hmetric, hcharts, η, R, hη, hR, hform, ?_⟩
  refine restrictAngularAndRadius d A D D' η R ?_ ?_ hform
  · intro a x hx
    obtain ⟨_, _, _, _, _, _, _, hsource, _⟩ := hcharts a
    exact (hsource x hx).1
  · intro a x hx' hx hn
    obtain ⟨_, _, _, _, _, _, _, _, htransport⟩ := hcharts a
    obtain ⟨_, _, _, _, hcov, hscalar⟩ := htransport x hx' hx hn
    exact ⟨hcov η, hscalar R⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ), 0 < s →
  ∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (H : Set (Completion.Ambient d)),
    IsClosed H → H ⊆ (⋃ a, (D a).chart.target) →
    (∀ a, Completion.surfaceMap d a ∈ (D a).chart.target ∧ ContDiff ℝ ∞ (A a)) →
    (∀ (a : Completion.Surface d) (z : Model 4), z ∈ (D a).chart.source →
      normalRadius z < s / 2 → (D a).chart z ∈ H) →
    (∀ (a c : Completion.Surface d) (x : Model 4),
      ∀ hx : x ∈ (D c).chart.source,
      (D c).chart x ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      (f x ∈ (D a).chart.source) ∧
      (D a).chart (f x) = (D c).chart x ∧
      ContDiffAt ℝ ∞ f x ∧
      (∀ u : Model 4,
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D a).chart (f x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm (fderiv ℝ f x u)) : Model 4) =
        mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D c).chart x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) ∧
      ∀ hn : ¬ (x 2 = 0 ∧ x 3 = 0),
        ∃ (hy : f x ∈ (D a).chart.source) (hm : ¬ (f x 2 = 0 ∧ f x 3 = 0)),
          normalChartPoint G (D a) (f x) hy hm = normalChartPoint G (D c) x hx hn ∧
          (∀ u : Model 4,
            (normalChartVector G (D a) (f x) hy hm (fderiv ℝ f x u) : Model 4) =
            normalChartVector G (D c) x hx hn u) ∧
          let L := fderiv ℝ f x
          normalRadius (f x) = normalRadius x ∧
          (∀ u, radialCoefficient (f x) (L u) = radialCoefficient x u) ∧
          (∀ u, angularCoefficient (f x) (L u) + A a (baseCoordinates (f x)) (baseCoordinates (L u)) =
            angularCoefficient x u + A c (baseCoordinates x) (baseCoordinates u)) ∧
          ∀ (n : ℕ) (u v : Model 4), coneTensor n (b a) (A a) (f x) (L u) (L v) =
            coneTensor n (b c) (A c) x u v) →
    (∀ (a : Completion.Surface d) (e : Bool)
      (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
      ∀ (z : Model 4) (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
        (p : UnitS3 × Completion.PositiveTime),
        (D a).chart z = openEndMap (d := d) e p →
        1 / 2 < p.2.val →
        ∀ u v, B (normalChartPoint G (D a) z hz hn)
          (normalChartVector G (D a) z hz hn u) (normalChartVector G (D a) z hz hn v) =
            coneTensor ν (b a) (A a) z u v) →
    ∃ (g : SmoothMetric (n := 4) P) (D' : Completion.Surface d → AdaptedNormalChart G),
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
      ∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        (∀ u, η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn u) =
            angularCoefficient x u + A a (baseCoordinates x) (baseCoordinates u)) ∧
        R (normalChartPoint G (D' a) x hx hn) = normalRadius x := realizeFromTube

end KnotHolonomy.ProofExecution20261113.OriginalCompatibleTubeDataRealizeMetricAndAngularForm
