import KnotHolonomy.ProofExecution20261113.OriginalPlaneConeTensorsReadTheSameBaseDerivative
import KnotHolonomy.ProofExecution20261113.OriginalWeightedSurfaceMetricAgreesWithBothEnds
import KnotHolonomy.ProofExecution20261113.OriginalAngularFormAgreesAcrossFramesAndEnds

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
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame CompletionRelativeNormalMetric
open CompletionMetricCompatibleNormalConnection
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open CompletionNativeEndNormalMetric CompletionNormalMetricSeam
open OriginalPlaneConeTensorsReadTheSameBaseDerivative
open OriginalWeightedSurfaceMetricAgreesWithBothEnds
open OriginalAngularFormAgreesAcrossFramesAndEnds
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalConeMetricsAgreeAcrossEveryFrameAndBothEnds

-- The overlap calculation has three parts. Keep the base contribution
-- intact, then substitute the radius, the radial covector and the
-- corrected angular covector at both arguments.
private theorem compareLocalTensors
    (ν : ℕ) (b c : SmoothMetric (n := 2) (Model 2))
    (A C : Model 2 → Model 2 →L[ℝ] ℝ)
    (y z : Model 4) (L R : Model 4 →L[ℝ] Model 4)
    (hr : normalRadius y = normalRadius z)
    (hd : ∀ u, radialCoefficient y (L u) = radialCoefficient z (R u))
    (ha : ∀ u, angularCoefficient y (L u) + A (baseCoordinates y) (baseCoordinates (L u)) =
      angularCoefficient z (R u) + C (baseCoordinates z) (baseCoordinates (R u)))
    (hb : ∀ u v,
      b.tensor (baseCoordinates y)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates y)).symm (baseCoordinates (L u)))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates y)).symm (baseCoordinates (L v))) =
      c.tensor (baseCoordinates z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates (R u)))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates (R v)))) :
    ∀ u v, coneTensor ν b A y (L u) (L v) = coneTensor ν c C z (R u) (R v) := by
  intro u v
  unfold coneTensor
  rw [hb u v, hr, hd u, hd v, ha u, ha v]

-- At an end only the second chart carries a plane metric. The first
-- chart supplies polar coefficients without any connection correction.
private theorem compareEndTensor
    (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (y z : Model 4) (L R : Model 4 →L[ℝ] Model 4)
    (H : Model 4 → Model 4 → ℝ)
    (hr : normalRadius y = normalRadius z)
    (hd : ∀ u, radialCoefficient y (L u) = radialCoefficient z (R u))
    (ha : ∀ u, angularCoefficient y (L u) =
      angularCoefficient z (R u) + A (baseCoordinates z) (baseCoordinates (R u)))
    (hb : ∀ u v,
      b.tensor (baseCoordinates z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates (R u)))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates (R v))) =
      H u v) :
    ∀ u v, coneTensor ν b A z (R u) (R v) =
      H u v + radialCoefficient y (L u) * radialCoefficient y (L v) +
        normalRadius y ^ 2 / (ν : ℝ) ^ 2 * angularCoefficient y (L u) * angularCoefficient y (L v) := by
  intro u v
  unfold coneTensor
  rw [hb u v, hr, hd u, hd v, ha u, ha v]

private theorem inLocalBase :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (a : Completion.Surface d) (x : Model 4)
      (f : Model 4 → Model 4) (p : Model 4 → Completion.Surface d),
    baseCoordinates (f x) ∈ (surfaceChart d a).source →
    p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f →
    p x ∈ localBaseSet d a := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a x f p hy he
  rw [← (surfaceChart_spec d a).1, he.eq_of_nhds]
  exact (surfaceChart d a).map_source hy

-- Evaluate the weighted surface metric on the actual derivative of
-- the common base map at an end. No additional hypothesis on s is used.
set_option maxHeartbeats 900000 in
private theorem readEndSurface :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ (e : Bool) (t : Circle × Completion.PositiveTime)
        (u v : TangentSpace Completion.surfaceEndModel t),
      B (endSurface d e t)
        (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) t u)
        (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) t v) =
        u.2 * v.2 + tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) t.1 ^ 2 *
          tubeLongitudeForm t.1 u.1 * tubeLongitudeForm t.1 v.1) →
    ∀ (e : Bool) (x : Model 4) (p : Model 4 → Circle × Completion.PositiveTime),
      MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
      let s := endSurface d e ∘ p
      let X := fun u => mfderiv 𝓘(ℝ, Model 4) (𝓡 2) s x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      ∀ u v, B (s x) (X u) (X v) =
        (P u).2 * (P v).2 +
          tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) (p x).1 ^ 2 *
            tubeLongitudeForm (p x).1 (P u).1 * tubeLongitudeForm (p x).1 (P v).1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro B hB e x p hp u v
  have he : MDifferentiableAt Completion.surfaceEndModel (𝓡 2) (endSurface d e) (p x) :=
    (endSurface_smooth d e (p x)).mdifferentiableAt (by simp)
  rw [mfderiv_comp x he hp]
  exact hB e (p x) _ _

set_option maxHeartbeats 900000 in
theorem local_cone_metrics_agree_across_every_frame_and_both_ends :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a)) ∧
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
  obtain ⟨B, hsym, hpos, hsm, _, hend⟩ := weighted_surface_metric_agrees_with_both_ends d
  obtain ⟨W, b, A, hplane⟩ :=
    plane_cone_tensors_read_the_same_base_derivative d B hsym hpos hsm
  obtain ⟨hframes, hends⟩ := angularFormAgrees d
  refine ⟨W, b, A, ?_, ?_⟩
  · intro a
    obtain ⟨ho, hc, hW, hA, _⟩ := hplane a
    exact ⟨ho, hc, hW, hA⟩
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

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  ∃ (W : Completion.Surface d → Set (Model 2))
    (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a)) ∧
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
          angularCoefficient (f x) (L u) * angularCoefficient (f x) (L v) := local_cone_metrics_agree_across_every_frame_and_both_ends

end KnotHolonomy.ProofExecution20261113.OriginalLocalConeMetricsAgreeAcrossEveryFrameAndBothEnds
