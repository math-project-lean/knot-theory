import KnotHolonomy.ProofExecution20261113.OriginalClosedSubtubesPreserveVerticalNormalizationAndPositiveFrames
import KnotHolonomy.ProofExecution20261113.OriginalLocalConeMetricsAgreeAcrossEveryFrameAndBothEnds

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
open OriginalRelativeNormalDisksShareOnePositiveTubularRadius
open OriginalOrderedFourCoordinatesCoverTheRelativeNormalDiskBundle
open OriginalASDLinearizationToNativeFredholm
open OriginalRelativeNormalMetricGivesASmoothSquaredRadius
open OriginalRelativeTubeCarriesAdaptedNormalChartsOfOneRadius
open OriginalUniformRelativeTubeHasClosedSmallerImages
open OriginalAdaptedChartsRestrictToPrescribedBaseWindows
open CompletionMetricCompatibleNormalConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open OriginalPlaneConeTensorsReadTheSameBaseDerivative
open OriginalWeightedSurfaceMetricAgreesWithBothEnds
open OriginalAngularFormAgreesAcrossFramesAndEnds
open ASDGeometry
open OriginalClosedSubtubesPreserveVerticalNormalizationAndPositiveFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalConeTransitionsAndPositiveSubtubesRetainTheConnection

open private compareLocalTensors compareEndTensor inLocalBase readEndSurface from
  KnotHolonomy.ProofExecution20261113.OriginalLocalConeMetricsAgreeAcrossEveryFrameAndBothEnds

-- Keep the plane connection on the precise window used to evaluate
-- angular coefficients, including the actual derivative of the base chart.
set_option maxHeartbeats 900000 in
private theorem connectionOnWindows :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  ∀ (W : Completion.Surface d → Set (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a) ∧
      (∀ y ∈ W a, ∀ u : Model 2, A a y u = α a (χ y) (J y u))) →
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      IsOpen (W a) ∧ W a ⊆ χ.source ∧
        ∀ y ∈ W a, ∀ u : Model 2, A a y u = α a (χ y) (J y u)) ∧
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro W A h
  constructor
  · intro a
    obtain ⟨ho, _, hs, _, hA⟩ := h a
    exact ⟨ho, hs, hA⟩
  · intro a
    obtain ⟨ho, hc, hs, hA, _⟩ := h a
    exact ⟨ho, hc, hs, hA⟩

-- Fix all three plane witnesses before comparing derivatives. This leaves
-- the connection identity available for subsequent changes of frame.
set_option maxHeartbeats 900000 in
private theorem transitionsForPlaneData :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  ∀ B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ (e : Bool) (t : Circle × Completion.PositiveTime)
        (u v : TangentSpace Completion.surfaceEndModel t),
      B (endSurface d e t)
        (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) t u)
        (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) t v) =
        u.2 * v.2 + tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) t.1 ^ 2 *
          tubeLongitudeForm t.1 u.1 * tubeLongitudeForm t.1 v.1) →
  ∀ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a) ∧
      (∀ y ∈ W a, ∀ u : Model 2, A a y u = α a (χ y) (J y u)) ∧
      (∀ y ∈ W a, ∀ u v : Model 2,
        (b a).tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) =
          B (χ y) (J y u) (J y v)) ∧
      ∀ (x : Model 4) (f : Model 4 → Model 4) (p : Model 4 → Completion.Surface d),
        DifferentiableAt ℝ f x → baseCoordinates (f x) ∈ W a →
        p =ᶠ[𝓝 x] χ ∘ baseCoordinates ∘ f →
        MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 2) p x ∧
        let y := baseCoordinates (f x)
        let Z := fun u => baseCoordinates (fderiv ℝ f x u)
        let X := fun u => mfderiv 𝓘(ℝ, Model 4) (𝓡 2) p x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
        (∀ u, A a y (Z u) = α a (p x) (X u)) ∧
        ∀ u v, (b a).tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (Z u))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (Z v)) =
          B (p x) (X u) (X v)) →
    ∀ ν : ℕ,
    (∀ (a c : Completion.Surface d) (x : Model 4) (f g : Model 4 → Model 4)
        (p : Model 4 → Completion.Surface d),
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      baseCoordinates (f x) ∈ W a → baseCoordinates (g x) ∈ W c →
      p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f →
      p =ᶠ[𝓝 x] surfaceChart d c ∘ baseCoordinates ∘ g →
      (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
        normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection (g y)))) →
      ¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
      let L := fderiv ℝ f x
      let R := fderiv ℝ g x
      normalRadius (f x) = normalRadius (g x) ∧
      (∀ u, radialCoefficient (f x) (L u) = radialCoefficient (g x) (R u)) ∧
      (∀ u, angularCoefficient (f x) (L u) + A a (baseCoordinates (f x)) (baseCoordinates (L u)) =
        angularCoefficient (g x) (R u) + A c (baseCoordinates (g x)) (baseCoordinates (R u))) ∧
      ∀ u v, coneTensor ν (b a) (A a) (f x) (L u) (L v) =
        coneTensor ν (b c) (A c) (g x) (R u) (R v)) ∧
    ∀ (a : Completion.Surface d) (e : Bool) (x : Model 4) (f g : Model 4 → Model 4)
        (p : Model 4 → Circle × Completion.PositiveTime),
      let s := endSurface d e ∘ p
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
      baseCoordinates (g x) ∈ W a →
      s =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ g →
      (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
        (endNormalFrame d e (p y)).symm (normalVector d a (s y) (ASDGeometry.normalProjection (g y)))) →
      ¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
      let L := fderiv ℝ f x
      let R := fderiv ℝ g x
      let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      normalRadius (f x) = normalRadius (g x) ∧
      (∀ u, radialCoefficient (f x) (L u) = radialCoefficient (g x) (R u)) ∧
      (∀ u, angularCoefficient (f x) (L u) =
        angularCoefficient (g x) (R u) + A a (baseCoordinates (g x)) (baseCoordinates (R u))) ∧
      ∀ u v, coneTensor ν (b a) (A a) (g x) (R u) (R v) =
        ((P u).2 * (P v).2 +
          tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) (p x).1 ^ 2 *
            tubeLongitudeForm (p x).1 (P u).1 * tubeLongitudeForm (p x).1 (P v).1) +
        radialCoefficient (f x) (L u) * radialCoefficient (f x) (L v) +
        normalRadius (f x) ^ 2 / (ν : ℝ) ^ 2 *
          angularCoefficient (f x) (L u) * angularCoefficient (f x) (L v) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro B hend W b A hplane
  obtain ⟨hframes, hends⟩ := angularFormAgrees d
  intro ν
  constructor
  · intro a c x f g p hf hg hy hz he₁ he₂ hn haxis
    obtain ⟨_, _, hWa, _, _, _, ha⟩ := hplane a
    obtain ⟨_, _, hWc, _, _, _, hc⟩ := hplane c
    obtain ⟨hp, hA, hb⟩ := ha x f p hf hy he₁
    obtain ⟨_, hC, hd⟩ := hc x g p hg hz he₂
    have hya := inLocalBase d a x f p (hWa hy) he₁
    have hzc := inLocalBase d c x g p (hWc hz) he₂
    obtain ⟨hr, hpolar⟩ := hframes a c x f g p hf hg hp ⟨hya, hzc⟩ hn
    let L := fderiv ℝ f x
    let R := fderiv ℝ g x
    have hrad := fun u => (hpolar u).1
    have hang : ∀ u, angularCoefficient (f x) (L u) +
        A a (baseCoordinates (f x)) (baseCoordinates (L u)) =
        angularCoefficient (g x) (R u) + A c (baseCoordinates (g x)) (baseCoordinates (R u)) := by
      intro u
      rw [hA u, hC u]
      exact (hpolar u).2 haxis
    exact ⟨hr, hrad, hang, compareLocalTensors ν (b a) (b c) (A a) (A c) (f x) (g x)
      L R hr hrad hang (fun u v => (hb u v).trans (hd u v).symm)⟩
  · intro a e x f g p hf hg hp hz he hn haxis
    let s := endSurface d e ∘ p
    obtain ⟨_, _, hWa, _, _, _, ha⟩ := hplane a
    obtain ⟨_, hA, hb⟩ := ha x g s hg hz he
    have hza := inLocalBase d a x g s (hWa hz) he
    obtain ⟨hr, hpolar⟩ := hends a e x f g p hf hg hp hza hn
    let L := fderiv ℝ f x
    let R := fderiv ℝ g x
    have hrad := fun u => (hpolar u).1
    have hang : ∀ u, angularCoefficient (f x) (L u) =
        angularCoefficient (g x) (R u) + A a (baseCoordinates (g x)) (baseCoordinates (R u)) := by
      intro u
      rw [hA u]
      exact (hpolar u).2 haxis
    let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    let H := fun u v : Model 4 => (P u).2 * (P v).2 +
      tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) (p x).1 ^ 2 *
        tubeLongitudeForm (p x).1 (P u).1 * tubeLongitudeForm (p x).1 (P v).1
    have hbase := readEndSurface d B hend e x p hp
    exact ⟨hr, hrad, hang, compareEndTensor ν (b a) (A a) (f x) (g x) L R H hr hrad hang
      (fun u v => (hb u v).trans (hbase u v))⟩

set_option maxHeartbeats 900000 in
theorem cone_transitions_and_positive_subtubes_retain_the_connection :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      IsOpen (W a) ∧ W a ⊆ χ.source ∧
        ∀ y ∈ W a, ∀ u : Model 2, A a y u = α a (χ y) (J y u)) ∧
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a)) ∧
    (∀ ν : ℕ,
    (∀ (a c : Completion.Surface d) (x : Model 4) (f g : Model 4 → Model 4)
        (p : Model 4 → Completion.Surface d),
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      baseCoordinates (f x) ∈ W a → baseCoordinates (g x) ∈ W c →
      p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f →
      p =ᶠ[𝓝 x] surfaceChart d c ∘ baseCoordinates ∘ g →
      (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
        normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection (g y)))) →
      ¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
      let L := fderiv ℝ f x
      let R := fderiv ℝ g x
      normalRadius (f x) = normalRadius (g x) ∧
      (∀ u, radialCoefficient (f x) (L u) = radialCoefficient (g x) (R u)) ∧
      (∀ u, angularCoefficient (f x) (L u) + A a (baseCoordinates (f x)) (baseCoordinates (L u)) =
        angularCoefficient (g x) (R u) + A c (baseCoordinates (g x)) (baseCoordinates (R u))) ∧
      ∀ u v, coneTensor ν (b a) (A a) (f x) (L u) (L v) =
        coneTensor ν (b c) (A c) (g x) (R u) (R v)) ∧
    ∀ (a : Completion.Surface d) (e : Bool) (x : Model 4) (f g : Model 4 → Model 4)
        (p : Model 4 → Circle × Completion.PositiveTime),
      let s := endSurface d e ∘ p
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
      baseCoordinates (g x) ∈ W a →
      s =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ g →
      (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
        (endNormalFrame d e (p y)).symm (normalVector d a (s y) (ASDGeometry.normalProjection (g y)))) →
      ¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
      let L := fderiv ℝ f x
      let R := fderiv ℝ g x
      let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      normalRadius (f x) = normalRadius (g x) ∧
      (∀ u, radialCoefficient (f x) (L u) = radialCoefficient (g x) (R u)) ∧
      (∀ u, angularCoefficient (f x) (L u) =
        angularCoefficient (g x) (R u) + A a (baseCoordinates (g x)) (baseCoordinates (R u))) ∧
      ∀ u v, coneTensor ν (b a) (A a) (g x) (R u) (R v) =
        ((P u).2 * (P v).2 +
          tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) (p x).1 ^ 2 *
            tubeLongitudeForm (p x).1 (P u).1 * tubeLongitudeForm (p x).1 (P v).1) +
        radialCoefficient (f x) (L u) * radialCoefficient (f x) (L v) +
        normalRadius (f x) ^ 2 / (ν : ℝ) ^ 2 *
          angularCoefficient (f x) (L u) * angularCoefficient (f x) (L v)) ∧
    ∃ F : NormalTotal d → Completion.Ambient d,
    ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
    ∃ r₀ : ℝ,
      (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
        let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
        fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
          ContinuousLinearMap.id ℝ (Model 2)) ∧
      0 < r₀ ∧
      (∀ e : Bool, r₀ < tubeRadius (ASDGeometry.endKnot (K := K) e)) ∧
      EqOn T F T.source ∧
      T.target = F '' T.source ∧
      range z ⊆ T.source ∧
      (∀ p, F (z p) = Completion.surfaceMap d p) ∧
      range (Completion.surfaceMap d) ⊆ T.target ∧
      (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ T.source, T.symm (F x) = x) ∧
      (∀ y ∈ T.target, F (T.symm y) = y) ∧
      (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      (∀ x : NormalTotal d, q x ≤ r₀ ^ 2 → x ∈ T.source) ∧
      (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) ∧
      ∀ s : ℝ, 0 < s → s ≤ r₀ →
        IsClosed (F '' {x | q x ≤ s ^ 2}) ∧
        (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
          q x ≤ s ^ 2 → h (F x) < 1 / 2) ∧
        ∀ W : Completion.Surface d → Set (Model 2),
          (∀ a, IsOpen (W a) ∧ (surfaceChart d a).symm a ∈ W a ∧
            W a ⊆ (surfaceChart d a).source) →
        ∃ D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G,
          (∀ a : Completion.Surface d,
            (D a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ W a ∧
              ASDGeometry.normalRadius w < s} ∧
            (D a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
              (surfaceChart d a).symm (T.symm y).proj ∈ W a ∧ q (T.symm y) < s ^ 2} ∧
            Completion.surfaceMap d a ∈ (D a).chart.target ∧
            (∀ w ∈ (D a).chart.source,
              let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
              T.symm ((D a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
              q (T.symm ((D a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
              (T.symm ((D a).chart w)).proj = p ∧
              ((D a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
            (∀ y ∈ (D a).chart.target,
              let x := T.symm y
              ASDGeometry.baseCoordinates ((D a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
              ASDGeometry.normalProjection ((D a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
              ASDGeometry.normalRadius ((D a).chart.symm y) ^ 2 = q x ∧
              (ASDGeometry.normalProjection ((D a).chart.symm y) = 0 ↔ x.snd = 0))) ∧
          (∀ a : Completion.Surface d,
            ASDNormalConventions.PositiveNormalChartCondition G (D a) ∧
            ∀ p : Completion.Surface d, Completion.surfaceMap d p ∈ (D a).chart.target →
              let w := (D a).chart.symm (Completion.surfaceMap d p)
              p ∈ localBaseSet d a ∧ ASDGeometry.baseCoordinates w = (surfaceChart d a).symm p ∧
              ASDGeometry.normalProjection w = 0 ∧
              (∀ i : Fin 2, (completedTangentImage d p).mkQ
                (ASDNormalConventions.chartNormalFrame G (D a) p i) = orientedNormalFrame d a i p)) ∧
          (⋃ a, (D a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} ∧
          {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} = F '' {x | q x < s ^ 2} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  obtain ⟨B, hsym, hpos, hsm, _, hend⟩ := weighted_surface_metric_agrees_with_both_ends d
  obtain ⟨W, b, A, hplane⟩ :=
    plane_cone_tensors_read_the_same_base_derivative d B hsym hpos hsm
  obtain ⟨hα, hW⟩ := connectionOnWindows d W A (by
    intro a
    obtain ⟨ho, hc, hs, hA, heq, _⟩ := hplane a
    exact ⟨ho, hc, hs, hA, heq⟩)
  have hcone := transitionsForPlaneData d B hend W b A hplane
  exact ⟨W, b, A, hα, hW, hcone,
    closed_subtubes_preserve_vertical_normalization_and_positive_frames d⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      IsOpen (W a) ∧ W a ⊆ χ.source ∧
        ∀ y ∈ W a, ∀ u : Model 2, A a y u = α a (χ y) (J y u)) ∧
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a)) ∧
    (∀ ν : ℕ,
    (∀ (a c : Completion.Surface d) (x : Model 4) (f g : Model 4 → Model 4)
        (p : Model 4 → Completion.Surface d),
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      baseCoordinates (f x) ∈ W a → baseCoordinates (g x) ∈ W c →
      p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f →
      p =ᶠ[𝓝 x] surfaceChart d c ∘ baseCoordinates ∘ g →
      (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
        normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection (g y)))) →
      ¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
      let L := fderiv ℝ f x
      let R := fderiv ℝ g x
      normalRadius (f x) = normalRadius (g x) ∧
      (∀ u, radialCoefficient (f x) (L u) = radialCoefficient (g x) (R u)) ∧
      (∀ u, angularCoefficient (f x) (L u) + A a (baseCoordinates (f x)) (baseCoordinates (L u)) =
        angularCoefficient (g x) (R u) + A c (baseCoordinates (g x)) (baseCoordinates (R u))) ∧
      ∀ u v, coneTensor ν (b a) (A a) (f x) (L u) (L v) =
        coneTensor ν (b c) (A c) (g x) (R u) (R v)) ∧
    ∀ (a : Completion.Surface d) (e : Bool) (x : Model 4) (f g : Model 4 → Model 4)
        (p : Model 4 → Circle × Completion.PositiveTime),
      let s := endSurface d e ∘ p
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
      baseCoordinates (g x) ∈ W a →
      s =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ g →
      (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
        (endNormalFrame d e (p y)).symm (normalVector d a (s y) (ASDGeometry.normalProjection (g y)))) →
      ¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
      let L := fderiv ℝ f x
      let R := fderiv ℝ g x
      let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      normalRadius (f x) = normalRadius (g x) ∧
      (∀ u, radialCoefficient (f x) (L u) = radialCoefficient (g x) (R u)) ∧
      (∀ u, angularCoefficient (f x) (L u) =
        angularCoefficient (g x) (R u) + A a (baseCoordinates (g x)) (baseCoordinates (R u))) ∧
      ∀ u v, coneTensor ν (b a) (A a) (g x) (R u) (R v) =
        ((P u).2 * (P v).2 +
          tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) (p x).1 ^ 2 *
            tubeLongitudeForm (p x).1 (P u).1 * tubeLongitudeForm (p x).1 (P v).1) +
        radialCoefficient (f x) (L u) * radialCoefficient (f x) (L v) +
        normalRadius (f x) ^ 2 / (ν : ℝ) ^ 2 *
          angularCoefficient (f x) (L u) * angularCoefficient (f x) (L v)) ∧
    ∃ F : NormalTotal d → Completion.Ambient d,
    ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
    ∃ r₀ : ℝ,
      (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
        let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
        fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
          ContinuousLinearMap.id ℝ (Model 2)) ∧
      0 < r₀ ∧
      (∀ e : Bool, r₀ < tubeRadius (ASDGeometry.endKnot (K := K) e)) ∧
      EqOn T F T.source ∧
      T.target = F '' T.source ∧
      range z ⊆ T.source ∧
      (∀ p, F (z p) = Completion.surfaceMap d p) ∧
      range (Completion.surfaceMap d) ⊆ T.target ∧
      (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ T.source, T.symm (F x) = x) ∧
      (∀ y ∈ T.target, F (T.symm y) = y) ∧
      (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      (∀ x : NormalTotal d, q x ≤ r₀ ^ 2 → x ∈ T.source) ∧
      (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) ∧
      ∀ s : ℝ, 0 < s → s ≤ r₀ →
        IsClosed (F '' {x | q x ≤ s ^ 2}) ∧
        (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
          q x ≤ s ^ 2 → h (F x) < 1 / 2) ∧
        ∀ W : Completion.Surface d → Set (Model 2),
          (∀ a, IsOpen (W a) ∧ (surfaceChart d a).symm a ∈ W a ∧
            W a ⊆ (surfaceChart d a).source) →
        ∃ D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G,
          (∀ a : Completion.Surface d,
            (D a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ W a ∧
              ASDGeometry.normalRadius w < s} ∧
            (D a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
              (surfaceChart d a).symm (T.symm y).proj ∈ W a ∧ q (T.symm y) < s ^ 2} ∧
            Completion.surfaceMap d a ∈ (D a).chart.target ∧
            (∀ w ∈ (D a).chart.source,
              let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
              T.symm ((D a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
              q (T.symm ((D a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
              (T.symm ((D a).chart w)).proj = p ∧
              ((D a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
            (∀ y ∈ (D a).chart.target,
              let x := T.symm y
              ASDGeometry.baseCoordinates ((D a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
              ASDGeometry.normalProjection ((D a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
              ASDGeometry.normalRadius ((D a).chart.symm y) ^ 2 = q x ∧
              (ASDGeometry.normalProjection ((D a).chart.symm y) = 0 ↔ x.snd = 0))) ∧
          (∀ a : Completion.Surface d,
            ASDNormalConventions.PositiveNormalChartCondition G (D a) ∧
            ∀ p : Completion.Surface d, Completion.surfaceMap d p ∈ (D a).chart.target →
              let w := (D a).chart.symm (Completion.surfaceMap d p)
              p ∈ localBaseSet d a ∧ ASDGeometry.baseCoordinates w = (surfaceChart d a).symm p ∧
              ASDGeometry.normalProjection w = 0 ∧
              (∀ i : Fin 2, (completedTangentImage d p).mkQ
                (ASDNormalConventions.chartNormalFrame G (D a) p i) = orientedNormalFrame d a i p)) ∧
          (⋃ a, (D a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} ∧
          {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} = F '' {x | q x < s ^ 2} := cone_transitions_and_positive_subtubes_retain_the_connection

end KnotHolonomy.ProofExecution20261113.OriginalConeTransitionsAndPositiveSubtubesRetainTheConnection
