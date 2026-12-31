import KnotHolonomy.ProofExecution20261113.OriginalHalfRadiusNormalConvention
import KnotHolonomy.ProofExecution20261113.OriginalOnePositiveSubtubeFitsTheConnectionAndBothEnds
import KnotHolonomy.ProofExecution20261113.OriginalCompatibleTubeDataRealizeMetricAndAngularForm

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
open OriginalOnePositiveSubtubeFitsTheConnectionAndBothEnds
open OriginalCompatibleTubeDataRealizeMetricAndAngularForm

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMetricAndAngularFormOnOneTube


-- Reading the radius at an arbitrary complement point needs the inverse
-- chart and the fact that a point of the complement is off the axis.
set_option maxHeartbeats 900000 in
private theorem radiusOnTarget :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (C : AdaptedNormalChart G) (R : P → ℝ),
    (∀ (x : Model 4) (hx : x ∈ C.chart.source)
        (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      R (normalChartPoint G C x hx hn) = normalRadius x) →
    ∀ q : P, q.val ∈ C.chart.target →
      R q = normalRadius (C.chart.symm q.val) ∧ 0 < R q := by
  intro K d G P C R heval q hq
  let x := C.chart.symm q.val
  have hx : x ∈ C.chart.source := C.chart.map_target hq
  have he : C.chart x = q.val := C.chart.right_inv hq
  have hn : ¬ (x 2 = 0 ∧ x 3 = 0) := by
    intro hz
    have hm := (C.surface_iff x hx).mpr hz
    rw [he] at hm
    exact q.property hm
  have hp : normalChartPoint G C x hx hn = q := Subtype.ext he
  have hr : R q = normalRadius x := (congrArg R hp).symm.trans (heval x hx hn)
  refine ⟨hr, ?_⟩
  rw [hr]
  apply Real.sqrt_pos.mpr
  by_cases h : x 2 = 0
  · have h' : x 3 ≠ 0 := fun hz => hn ⟨h, hz⟩
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

-- This containment holds in the ambient manifold, including the surface.
set_option maxHeartbeats 900000 in
private theorem closedBuffer :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ) (D D' : Completion.Surface d → AdaptedNormalChart G)
    (H : Set (Completion.Ambient d)),
    IsClosed H → H ⊆ (⋃ a, (D a).chart.target) →
    (∀ (a : Completion.Surface d) (z : Model 4), z ∈ (D a).chart.source →
      normalRadius z < s / 2 → (D a).chart z ∈ H) →
    (∀ a, (D' a).chart.target = (D a).chart.target ∩
      (D a).chart.symm ⁻¹' {z | normalRadius z < s / 2}) →
    let O := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
    IsOpen O ∧ IsClosed {q : P | q.val ∈ H} ∧
      {q : P | q.val ∈ H} ⊆ O ∧ (⋃ a, (D' a).chart.target) ⊆ H := by
  intro K d G P s D D' H hclosed hsub hsmall ht O
  have hi : Continuous (Subtype.val : P → Completion.Ambient d) :=
    continuous_subtype_val
  refine ⟨?_, hclosed.preimage hi, ?_, ?_⟩
  · apply isOpen_iUnion
    intro a
    exact (D a).chart.open_target.preimage hi
  · intro q hq
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hsub hq)
    exact Set.mem_iUnion.mpr ⟨a, ha⟩
  · intro y hy
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hy
    rw [ht a] at ha
    have hm := hsmall a ((D a).chart.symm y) ((D a).chart.map_target ha.1) ha.2
    rw [(D a).chart.right_inv ha.1] at hm
    exact hm

-- Both directions use the same chart index. The radius has no specified
-- value outside O, so every sublevel set is explicitly intersected with O.
set_option maxHeartbeats 900000 in
private theorem halfTube :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (s : ℝ) (D D' : Completion.Surface d → AdaptedNormalChart G)
    (R : P → ℝ),
    (∀ a, (D' a).chart.target = (D a).chart.target ∩
      (D a).chart.symm ⁻¹' {z | normalRadius z < s / 2}) →
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      R (normalChartPoint G (D a) x hx hn) = normalRadius x) →
    let O := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
    (∀ q ∈ O, 0 < R q) ∧
      (⋃ a, {q : P | q.val ∈ (D' a).chart.target}) =
        O ∩ {q | R q < s / 2} := by
  intro K d G P s D D' R ht heval O
  have hread := fun a => radiusOnTarget d (D a) R (heval a)
  constructor
  · intro q hq
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq
    exact (hread a q ha).2
  apply Set.ext
  intro q
  constructor
  · intro hq
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq
    change q.val ∈ (D' a).chart.target at ha
    rw [ht a] at ha
    refine ⟨Set.mem_iUnion.mpr ⟨a, ha.1⟩, ?_⟩
    change R q < s / 2
    rw [(hread a q ha.1).1]
    exact ha.2
  · rintro ⟨hq, hr⟩
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    change q.val ∈ (D' a).chart.target
    rw [ht a]
    refine ⟨ha, ?_⟩
    change R q < s / 2 at hr
    rw [(hread a q ha).1] at hr
    exact hr

set_option maxHeartbeats 900000 in
theorem positiveMetricAndAngularFormOnOneTube :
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
      O ∩ {q | R q < s / 2} ⊆ {q : P | q.val ∈ H} := by
  intro K d ν hν G P
  obtain ⟨s, hs, b, A, D, H, horient, hconn, hclosed, hsub, hcenter, hsmall, hoverlap, hend⟩ :=
    one_positive_subtube_fits_the_connection_and_both_ends d ν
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
  refine ⟨⟨⟨g, D', b, A⟩, hmetric⟩, s, hs, b, A, D, H, hclosed, hsub,
    hcenter, hsmall, g, D', horient', hconn', hmetric, hcharts, η, R, hη, hR,
    heval, heval', hopen, hc, hin, hbuf, hpos, heq, ?_⟩
  rw [← heq]
  intro q hq
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq
  exact hbuf (Set.mem_iUnion.mpr ⟨a, ha⟩)

private theorem checkedExpected :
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
      O ∩ {q | R q < s / 2} ⊆ {q : P | q.val ∈ H} := positiveMetricAndAngularFormOnOneTube

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMetricAndAngularFormOnOneTube
