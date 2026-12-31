import KnotHolonomy.ProofExecution20261113.OriginalSmoothCutoffForTheAngularForm
import KnotHolonomy.ProofExecution20261113.TrivialNormalReduction
import KnotHolonomy.ProofExecution20261113.OriginalOneMetricTubeCarriesBothAngularEndLaws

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
open OriginalSmoothCutoffForTheAngularForm
open OriginalOneMetricTubeCarriesBothAngularEndLaws

namespace KnotHolonomy.ProofExecution20261113.OriginalEverySmallCutoffRealizesTheMetricTubeAndBothEnds

universe u

-- Multiplication on the larger open domain determines every restricted
-- chart value without making a second choice of cutoff or form.
set_option maxHeartbeats 1200000 in
private theorem readRestrictedChart :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (O : Set P) (R : P → ℝ) (χ : ℝ → ℝ)
    (η₀ η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      normalChartPoint G (D' a) x hx hn ∈ O) →
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D' a) x hx hn)
        (normalChartVector G (D' a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D' a) x hx hn) = normalRadius x) →
    (∀ q ∈ O, η q = χ (R q) • η₀ q) →
    ∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
      η (normalChartPoint G (D' a) x hx hn)
        (normalChartVector G (D' a) x hx hn v) =
      χ (normalRadius x) *
        (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) := by
  intro K d G P D' A O R χ η₀ η hpoint heval hin a x hx hn v
  let q := normalChartPoint G (D' a) x hx hn
  let w := normalChartVector G (D' a) x hx hn v
  have hr : R q = normalRadius x := (heval a x hx hn).2
  have hv : η₀ q w =
      angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v) :=
    (heval a x hx hn).1 v
  change η q w = _
  rw [hin q (hpoint a x hx hn)]
  change χ (R q) * η₀ q w = _
  rw [hr, hv]

-- Both reductions use the same χ and η. Only containment of the open
-- sublevel is needed because the cutoff vanishes at the outer radius.
set_option maxHeartbeats 1600000 in
private theorem reductionsOnTheTube :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (g : SmoothMetric (n := 4) P) (D' : Completion.Surface d → AdaptedNormalChart G)
    (O : Set P) (R : P → ℝ) (ρ : ℝ) (χ : ℝ → ℝ)
    (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    let T := ⋃ a, (D' a).chart.target
    0 < ρ →
    (∀ q ∈ O ∩ {q | R q < ρ}, q.val ∈ T) →
    ContDiff ℝ ∞ χ →
    (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) →
    (∀ x : ℝ, ρ ≤ x → χ x = 0) →
    (∀ q ∉ O ∩ {q | R q < ρ}, η q = 0) →
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) →
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) ⊆ T →
        (∀ q ∈ O ∩ {q | R q < ρ}, q.val ∈ red.neighborhood) →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) ∧
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) = T →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) := by
  intro K d G P b A g D' O R ρ χ η T hρ hT hχ hone hzero hsupp heval
  have hsmall :
    ∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
      (red.neighborhood : Set (Completion.Ambient d)) ⊆ T →
      (∀ q ∈ O ∩ {q | R q < ρ}, q.val ∈ red.neighborhood) →
      ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η := by
    intro E red hsub hcore
    refine ⟨hsub, hχ, ⟨ρ / 2, half_pos hρ, hone⟩, ⟨ρ, hρ, hzero⟩, ?_, heval⟩
    intro q hq
    exact hsupp q (fun h => hq (hcore q h))
  refine ⟨hsmall, ?_⟩
  intro E red hred
  apply hsmall E red hred.subset
  intro q hq
  exact hred.symm.subset (hT q hq)

set_option maxHeartbeats 5200000 in
theorem everySmallCutoffRealizesTheMetricTubeAndBothEnds :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∃ s : ℝ, 0 < s ∧
  ∃ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (H : Set (Completion.Ambient d))
    (g : SmoothMetric (n := 4) P) (D' : Completion.Surface d → AdaptedNormalChart G),
    (∀ a, ASDNormalConventions.PositiveNormalChartCondition G (D' a)) ∧
    ASDNormalConventions.NormalConnectionCompatibility G ⟨g, D', b, A⟩ ∧
    MetricConditions G ν ⟨g, D', b, A⟩ ∧
    let T := ⋃ a, (D' a).chart.target
    ∃ (hT : IsOpen T) (hsurf : range (Completion.surfaceMap d) ⊆ T),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    red.neighborhood = U ∧
    ASDCharacteristicNumbers.ReductionEndCondition E red ∧
    let O := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
    IsClosed H ∧ T ⊆ H ∧ H ⊆ (⋃ a, (D a).chart.target) ∧
    ∃ (η₀ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : P → ℝ),
    IsOpen O ∧
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => η₀ t.proj t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R O ∧
    (∀ q ∈ O, 0 < R q) ∧
    {q : P | q.val ∈ T} = O ∩ {q | R q < s / 2} ∧
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D a) x hx hn)
        (normalChartVector G (D a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D a) x hx hn) = normalRadius x) ∧
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D' a) x hx hn)
        (normalChartVector G (D' a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D' a) x hx hn) = normalRadius x) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ s / 2 →
    ∃ (χ : ℝ → ℝ) (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      ContDiff ℝ ∞ χ ∧
      (∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) ∧
      (∀ x : ℝ, x < ρ → 0 < χ x) ∧
      (∀ x : ℝ, ρ ≤ x → χ x = 0) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => η t.proj t.2) ∧
      (∀ q ∈ O, η q = χ (R q) • η₀ q) ∧
      (∀ q ∉ O, η q = 0) ∧
      (∀ q ∉ O ∩ {q | R q < ρ}, η q = 0) ∧
      (∀ q ∈ O, 0 ≤ R q → R q ≤ ρ / 2 → η q = η₀ q) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ q ∈ O ∩ {q | R q < ρ}, q.val ∈ T) ∧
      (∀ q : P, q.val ∉ T → η q = 0) ∧
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) ⊆ T →
        (∀ q ∈ O ∩ {q | R q < ρ}, q.val ∈ red.neighborhood) →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) ∧
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) = T →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) ∧
      ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η ∧
      ∀ e : Bool,
        let k := ASDGeometry.endKnot (K := K) e
        ∀ (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
          TangentSpace (𝓡 3) q →L[ℝ] ℝ),
        (∀ q, q ∉ puncturedTube k → ηe q = 0) →
        (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
          nativeTubeOneFormPullback k ηe p v =
            χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) →
          ∀ (p : UnitS3 × Completion.PositiveTime)
            (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
            1 < p.2.val →
            ∀ v : TangentSpace Completion.ambientEndModel p,
              η (endPoint G e p hp) (endVector G e p hp v) =
                ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := by
  intro K d ν hν G P
  obtain ⟨_hgoal, s, hs, b, A, D, H, hclosed, hsub, _hcenter, _hsmall, g, D',
    horient, hconn, hmetric, _hcharts, η₀, R, hη₀, hR, heval, heval', hO,
    hH, hHO, htarget, hpos, _htrace, hbuf, hpoint, hopen, hsurf, hpre, hpoint', hext⟩ :=
    oneMetricTubeCarriesBothAngularEndLaws d ν hν
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let O := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
  let T := ⋃ a, (D' a).chart.target
  let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T, hopen⟩
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  let red := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
  obtain ⟨hspec, hend⟩ :=
    TrivialNormalReduction.trivialNormalReduction_spec.{u} G U hsurf
  have hred : red.neighborhood = U := hspec.1
  refine ⟨s, hs, b, A, D, H, g, D', horient, hconn, hmetric, hopen, hsurf,
    hred, hend, hclosed, htarget, hsub, η₀, R, hO, hη₀, hR, hpos, hpre, heval, heval', ?_⟩
  intro ρ hρ hρs
  obtain ⟨χ, η, hχ, hbound, hone, hpositive, hzero, hη, hin, hout, hsupp, hinner, hread⟩ :=
    smoothCutoffForTheAngularForm d s hs O {q : P | q.val ∈ H} η₀ R D A
      hO hH hHO hbuf hη₀ hR hpoint heval ρ hρ hρs
  have hread' := readRestrictedChart d D' A O R χ η₀ η hpoint' heval' hin
  have hT : ∀ q ∈ O ∩ {q | R q < ρ}, q.val ∈ T := by
    intro q hq
    have hm : q ∈ O ∩ {q | R q < s / 2} := ⟨hq.1, lt_of_lt_of_le hq.2 hρs⟩
    rw [← hpre] at hm
    exact hm
  have hvanish : ∀ q : P, q.val ∉ T → η q = 0 := by
    intro q hq
    exact hsupp q (fun h => hq (hT q h))
  obtain ⟨hsmaller, hfull⟩ :=
    reductionsOnTheTube.{u} d b A g D' O R ρ χ η hρ hT hχ hone hzero hsupp hread'
  have hcarrier : (red.neighborhood : Set (Completion.Ambient d)) = T :=
    congrArg (fun V : TopologicalSpace.Opens (Completion.Ambient d) =>
      (V : Set (Completion.Ambient d))) hred
  refine ⟨χ, η, hχ, hbound, hone, hpositive, hzero, hη, hin, hout, hsupp, hinner,
    hread, hread', hT, hvanish, hsmaller, hfull, hfull E red hcarrier, ?_⟩
  have hzero' : ∀ t, s ≤ t → χ t = 0 := by
    intro t ht
    exact hzero t (hρs.trans ((half_le_self hs.le).trans ht))
  exact fun e ηe hoff hpull => hext e χ ηe hzero' hoff hpull η hout hread

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  ∃ s : ℝ, 0 < s ∧
  ∃ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (H : Set (Completion.Ambient d))
    (g : SmoothMetric (n := 4) P) (D' : Completion.Surface d → AdaptedNormalChart G),
    (∀ a, ASDNormalConventions.PositiveNormalChartCondition G (D' a)) ∧
    ASDNormalConventions.NormalConnectionCompatibility G ⟨g, D', b, A⟩ ∧
    MetricConditions G ν ⟨g, D', b, A⟩ ∧
    let T := ⋃ a, (D' a).chart.target
    ∃ (hT : IsOpen T) (hsurf : range (Completion.surfaceMap d) ⊆ T),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    red.neighborhood = U ∧
    ASDCharacteristicNumbers.ReductionEndCondition E red ∧
    let O := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
    IsClosed H ∧ T ⊆ H ∧ H ⊆ (⋃ a, (D a).chart.target) ∧
    ∃ (η₀ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (R : P → ℝ),
    IsOpen O ∧
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => η₀ t.proj t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R O ∧
    (∀ q ∈ O, 0 < R q) ∧
    {q : P | q.val ∈ T} = O ∩ {q | R q < s / 2} ∧
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D a) x hx hn)
        (normalChartVector G (D a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D a) x hx hn) = normalRadius x) ∧
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      (∀ v, η₀ (normalChartPoint G (D' a) x hx hn)
        (normalChartVector G (D' a) x hx hn v) =
          angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v)) ∧
      R (normalChartPoint G (D' a) x hx hn) = normalRadius x) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ s / 2 →
    ∃ (χ : ℝ → ℝ) (η : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      ContDiff ℝ ∞ χ ∧
      (∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) ∧
      (∀ x : ℝ, x < ρ → 0 < χ x) ∧
      (∀ x : ℝ, ρ ≤ x → χ x = 0) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => η t.proj t.2) ∧
      (∀ q ∈ O, η q = χ (R q) • η₀ q) ∧
      (∀ q ∉ O, η q = 0) ∧
      (∀ q ∉ O ∩ {q | R q < ρ}, η q = 0) ∧
      (∀ q ∈ O, 0 ≤ R q → R q ≤ ρ / 2 → η q = η₀ q) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ (a : Completion.Surface d) (x : Model 4)
          (hx : x ∈ (D' a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
        η (normalChartPoint G (D' a) x hx hn)
          (normalChartVector G (D' a) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A a (baseCoordinates x) (baseCoordinates v))) ∧
      (∀ q ∈ O ∩ {q | R q < ρ}, q.val ∈ T) ∧
      (∀ q : P, q.val ∉ T → η q = 0) ∧
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) ⊆ T →
        (∀ q ∈ O ∩ {q | R q < ρ}, q.val ∈ red.neighborhood) →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) ∧
      (∀ (E : ASDSectors.FramedSU2Bundle.{u} d G) (red : ASDReference.NormalReduction E),
        (red.neighborhood : Set (Completion.Ambient d)) = T →
        ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η) ∧
      ASDReference.AngularModelCondition E ⟨g, D', b, A⟩ red χ η ∧
      ∀ e : Bool,
        let k := ASDGeometry.endKnot (K := K) e
        ∀ (ηe : (q : KnotHolonomy.Family.KnotComplement.Complement k) →
          TangentSpace (𝓡 3) q →L[ℝ] ℝ),
        (∀ q, q ∉ puncturedTube k → ηe q = 0) →
        (∀ (p : nativeTubeSourceOpen k) (v : TangentSpace sourceModel p),
          nativeTubeOneFormPullback k ηe p v =
            χ ‖p.1.2‖ * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v)) →
          ∀ (p : UnitS3 × Completion.PositiveTime)
            (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
            1 < p.2.val →
            ∀ v : TangentSpace Completion.ambientEndModel p,
              η (endPoint G e p hp) (endVector G e p hp v) =
                ηe (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) := everySmallCutoffRealizesTheMetricTubeAndBothEnds.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEverySmallCutoffRealizesTheMetricTubeAndBothEnds
