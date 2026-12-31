import KnotHolonomy.ProofExecution20261113.OriginalNativeEndTubeProjectionPreservesTheLongitudinalCovector
import KnotHolonomy.ProofExecution20261113.OriginalTheSameReplacementKeepsBothEndsAndExtendsTheCovectorAcrossTheAxis

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.ProofExecution20261113
open ASDGeometry
open OriginalNativeEndTubeProjectionPreservesTheLongitudinalCovector
open OriginalTheSameReplacementKeepsBothEndsAndExtendsTheCovectorAcrossTheAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmallMetricTubeSupportsTheSameSmoothCovectorOnBothEnds

private theorem chooseRadius {K : Representative} (s ρ : ℝ) (r : Bool → ℝ)
    (hs : 0 < s) (hρ : 0 < ρ) (hr : ∀ e, ρ < r e)
    (hi : ∀ e, r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e)) :
    ∃ a : ℝ, 0 < a ∧ a < s / 2 ∧ a < ρ / 2 ∧
      ∀ e, a < min (innerRadius (ASDGeometry.endKnot (K := K) e)) (ρ / 2) := by
  have hp : 0 < min (s / 2) (ρ / 2) := lt_min (half_pos hs) (half_pos hρ)
  obtain ⟨a, ha, hsmall⟩ := exists_between hp
  obtain ⟨has, har⟩ := lt_min_iff.mp hsmall
  refine ⟨a, ha, has, har, ?_⟩
  intro e
  have h₁ := har.trans (half_lt_self hρ)
  have h₂ := h₁.trans (hr e)
  exact lt_min (h₂.trans_le (hi e)) har

-- The two statements about tube membership and projection in the metric
-- theorem have separate existential witnesses. Use injectivity on the
-- open tube to recover the original longitude, including on the core.
private theorem centerFromWitness {K : Representative} {d : ImmersedDisk K}
    (O : Set (Completion.Ambient d)) (P : Completion.Ambient d → Completion.Ambient d)
    (a : ℝ) (e : Bool) :
    let k := ASDGeometry.endKnot (K := K) e
    a < innerRadius k →
    (∀ p : UnitS3 × Completion.PositiveTime, 1 < p.2.val →
      let y := openEndMap (d := d) e p
      (y ∈ O ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
      (y ∈ O → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
        tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
    ∀ (w : Source) (t : Completion.PositiveTime), 1 < t.val → ‖w.2‖ < a →
      let y := openEndMap (d := d) e (tubeMap k w, t)
      y ∈ O ∧ P y = openEndMap (d := d) e (k w.1, t) := by
  intro k ha hread w t ht hw y
  let p := (tubeMap k w, t)
  have hp := hread p ht
  have hy : y ∈ O := hp.1.mpr ⟨w, hw, rfl⟩
  obtain ⟨u, hu, he, hP⟩ := hp.2 hy
  have hw' : w ∈ (tubeDomainOpen k : Set Source) :=
    ((hw.trans ha).trans (innerRadius_lt_outerRadius k)).trans (outerRadius_lt_tubeRadius k)
  have heq : u = w := tubeMap_injOn k hu hw' he
  rw [heq] at hP
  exact ⟨hy, hP⟩

private theorem endCompatibility :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (ρ a : ℝ) (O : Set (Completion.Ambient d))
      (P : Completion.Ambient d → Completion.Ambient d),
    IsOpen O → ContMDiffOn (𝓡 4) (𝓡 4) ∞ P O →
    ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (F : Bool → ∀ p : UnitS3, TangentSpace (𝓡 3) p →L[ℝ] ℝ)
      (β : Bool → ∀ z : Circle, TangentSpace (𝓡 1) z →L[ℝ] ℝ),
    (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ v : TangentSpace Completion.ambientEndModel p,
        b (openEndMap (d := d) e p)
          (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
            F e p.1 v.1) →
    (∀ e, let k := ASDGeometry.endKnot (K := K) e
      ∀ w : Source, ‖w.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel w,
        F e (tubeMap k w) (mfderiv sourceModel (𝓡 3) (tubeMap k) w v) =
          β e w.1 v.1) →
    (∀ e, a < min (innerRadius (ASDGeometry.endKnot (K := K) e)) (ρ / 2)) →
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      let k := ASDGeometry.endKnot (K := K) e
      let y := openEndMap (d := d) e p
      (y ∈ O ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
      (y ∈ O → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
        tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
    let R := fun y => (b (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)
    ∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      openEndMap (d := d) e p ∈ O →
      b (openEndMap (d := d) e p) = R (openEndMap (d := d) e p) := by
  intro K d G ρ a O P hO hP b F β hb hF ha hread R e p ht hy
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let k := ASDGeometry.endKnot (K := K) e
  have hcenter := centerFromWitness O P a e (lt_min_iff.mp (ha e)).1 (hread e)
  obtain ⟨w, hw, he⟩ := (hread e p ht).1.mp hy
  have h := nativeEndTubeProjectionPreservesTheLongitudinalCovector
    G ρ a O P hO hP b F β hb hF e (ha e) hcenter w p.2 ht hw
  have hval : b (openEndMap (d := d) e (tubeMap k w, p.2)) =
      R (openEndMap (d := d) e (tubeMap k w, p.2)) := h.2.2.2
  have heq : (tubeMap k w, p.2) = p := Prod.ext he rfl
  rw [heq] at hval
  exact hval

private theorem chartsOnPlateau :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (P : Completion.Ambient d → Completion.Ambient d)
      (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (χ : Completion.Ambient d → ℝ)
      (A : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (V : Set (Completion.Ambient d)),
    let R := fun y => (b (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)
    (∀ y ∈ closure V, χ y = 1 ∧ A y = R y) →
    (∀ (L : Model 2 → Completion.Ambient d) (U : Set (Model 2)), IsOpen U →
        ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L U →
        let a := fun y : Model 2 => (b (L y)).comp
          ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
        ContDiffOn ℝ ∞ a U ∧
        ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
          ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
          (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
          (∀ w v, B w (normalInclusion v) = 0) ∧
          (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
          ∀ (ν : ℕ) (C : AdaptedNormalChart G) (z : Model 4),
            z ∈ uniformizingSource G ν C → normalProjection z = 0 →
            baseCoordinates z ∈ U →
            (∀ᶠ w in 𝓝 z, P (C.chart w) = L (baseCoordinates w)) →
            let D := uniformizingMap G ν C
            ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
              w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
              P (D w) = L (baseCoordinates w) ∧
              ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
              ContDiffAt ℝ ∞ B w ∧
              (normalProjection w ≠ 0 → ∀ u : Model 4,
                A (D w) (uniformizingDerivative G ν C w
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u)) →
    ∀ (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (W : Completion.Surface d → Set (Model 2))
      (D' : Completion.Surface d → AdaptedNormalChart G),
    (∀ t, IsOpen (W t) ∧ ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ (L₀ t) (W t) ∧
      ∀ (ν : ℕ) (z : Model 4), z ∈ uniformizingSource G ν (D' t) →
        normalProjection z = 0 → baseCoordinates z ∈ W t ∧
        (∀ᶠ w in 𝓝 z, P ((D' t).chart w) = L₀ t (baseCoordinates w))) →
    ∀ (t : Completion.Surface d),
      let U := W t
      let L := L₀ t
      let C := D' t
      let a := fun y : Model 2 => (b (L y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
      ContDiffOn ℝ ∞ a U ∧
      ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
        (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
        (∀ w v, B w (normalInclusion v) = 0) ∧
        (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
        ∀ (ν : ℕ) (z : Model 4),
          z ∈ uniformizingSource G ν C → normalProjection z = 0 →
          let D := uniformizingMap G ν C
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
            χ (D w) = 1 ∧ A (D w) = R (D w) ∧
            P (D w) = L (baseCoordinates w) ∧
            ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
            ContDiffAt ℝ ∞ B w ∧
            (normalProjection w ≠ 0 → ∀ u : Model 4,
              A (D w) (uniformizingDerivative G ν C w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u) := by
  intro K d G P b χ A V R hplateau hall L₀ W D' hcharts t U L C a
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨hop, hsmooth, haxis⟩ := hcharts t
  obtain ⟨ha, B, hB, hval, hnormal, hinv, hext⟩ := hall L U hop hsmooth
  refine ⟨ha, B, hB, hval, hnormal, hinv, ?_⟩
  intro ν z hz hn D
  obtain ⟨hbase, hgerm⟩ := haxis ν z hz hn
  obtain ⟨r, hr, hball⟩ := hext ν C z hz hn hbase hgerm
  refine ⟨r, hr, ?_⟩
  intro w hw
  obtain ⟨hsource, hV, hU, heq, hcomp, hdiff, heval⟩ := hball w hw
  obtain ⟨hone, hA⟩ := hplateau (D w) (subset_closure hV)
  exact ⟨hsource, hV, hU, hone, hA, heq, hcomp, hdiff, heval⟩

theorem oneSmallMetricTubeSupportsTheSameSmoothCovectorOnBothEnds :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (s ρ : ℝ) (r : Bool → ℝ),
    0 < s → 0 < ρ → (∀ e, ρ < r e) →
    (∀ e, r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e)) →
    ∀ (P : Completion.Ambient d → Completion.Ambient d)
      (O : ℝ → Set (Completion.Ambient d)),
    (∀ a : ℝ, 0 < a → a < s / 2 →
      IsOpen (O a) ∧ range (Completion.surfaceMap d) ⊆ O a ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ P (O a)) →
    (∀ a : ℝ, 0 < a → a < s / 2 →
      ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      let k := ASDGeometry.endKnot (K := K) e
      let y := openEndMap (d := d) e p
      (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
      (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
        tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
    ∀ (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (W : Completion.Surface d → Set (Model 2))
      (D' : Completion.Surface d → AdaptedNormalChart G),
    (∀ t, IsOpen (W t) ∧ ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ (L₀ t) (W t) ∧
      ∀ (ν : ℕ) (z : Model 4), z ∈ uniformizingSource G ν (D' t) →
        normalProjection z = 0 → baseCoordinates z ∈ W t ∧
        (∀ᶠ w in 𝓝 z, P ((D' t).chart w) = L₀ t (baseCoordinates w))) →
    ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (F : Bool → ∀ p : UnitS3, TangentSpace (𝓡 3) p →L[ℝ] ℝ)
      (β : Bool → ∀ z : Circle, TangentSpace (𝓡 1) z →L[ℝ] ℝ),
    (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ v : TangentSpace Completion.ambientEndModel p,
        b (openEndMap (d := d) e p)
          (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
            F e p.1 v.1) →
    (∀ e, let k := ASDGeometry.endKnot (K := K) e
      ∀ w : Source, ‖w.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel w,
        F e (tubeMap k w) (mfderiv sourceModel (𝓡 3) (tubeMap k) w v) =
          β e w.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let R := fun y => (b (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)
    ∃ a : ℝ, 0 < a ∧ a < s / 2 ∧ a < ρ / 2 ∧
      (∀ e, a < min (innerRadius (ASDGeometry.endKnot (K := K) e)) (ρ / 2)) ∧
      (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        openEndMap (d := d) e p ∈ O a →
        b (openEndMap (d := d) e p) = R (openEndMap (d := d) e p)) ∧
    ∃ (χ : Completion.Ambient d → ℝ)
      (A : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (V : Set (Completion.Ambient d)),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ tsupport χ ⊆ O a ∧
      IsOpen V ∧ range (Completion.surfaceMap d) ⊆ V ∧ closure V ⊆ O a ∧
      (∀ y, A y = (1 - χ y) • b y + χ y • R y) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => A t.proj t.2) ∧
      (∀ᶠ y in 𝓝ˢ (O a)ᶜ, χ y = 0 ∧ A y = b y) ∧
      (∀ y ∈ closure V, χ y = 1 ∧ A y = R y) ∧
      (∀ᶠ y in 𝓝ˢ (range (Completion.surfaceMap d)), y ∈ V ∧ χ y = 1 ∧ A y = R y) ∧
      (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        A (openEndMap (d := d) e p) = b (openEndMap (d := d) e p) ∧
        ∀ v : TangentSpace Completion.ambientEndModel p,
          A (openEndMap (d := d) e p)
            (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
              F e p.1 v.1) ∧
      (∀ (L : Model 2 → Completion.Ambient d) (U : Set (Model 2)), IsOpen U →
        ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L U →
        let a := fun y : Model 2 => (b (L y)).comp
          ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
        ContDiffOn ℝ ∞ a U ∧
        ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
          ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
          (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
          (∀ w v, B w (normalInclusion v) = 0) ∧
          (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
          ∀ (ν : ℕ) (C : AdaptedNormalChart G) (z : Model 4),
            z ∈ uniformizingSource G ν C → normalProjection z = 0 →
            baseCoordinates z ∈ U →
            (∀ᶠ w in 𝓝 z, P (C.chart w) = L (baseCoordinates w)) →
            let D := uniformizingMap G ν C
            ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
              w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
              P (D w) = L (baseCoordinates w) ∧
              ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
              ContDiffAt ℝ ∞ B w ∧
              (normalProjection w ≠ 0 → ∀ u : Model 4,
                A (D w) (uniformizingDerivative G ν C w
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u)) ∧
    ∀ (t : Completion.Surface d),
      let U := W t
      let L := L₀ t
      let C := D' t
      let a := fun y : Model 2 => (b (L y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
      ContDiffOn ℝ ∞ a U ∧
      ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
        (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
        (∀ w v, B w (normalInclusion v) = 0) ∧
        (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
        ∀ (ν : ℕ) (z : Model 4),
          z ∈ uniformizingSource G ν C → normalProjection z = 0 →
          let D := uniformizingMap G ν C
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
            χ (D w) = 1 ∧ A (D w) = R (D w) ∧
            P (D w) = L (baseCoordinates w) ∧
            ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
            ContDiffAt ℝ ∞ B w ∧
            (normalProjection w ≠ 0 → ∀ u : Model 4,
              A (D w) (uniformizingDerivative G ν C w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u) := by
  intro K d G s ρ r hs hρ hr hi P O hsmall hread L₀ W D' hcharts b F β hb hF hsmooth R
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨a, ha, has, har, hbound⟩ := chooseRadius (K := K) s ρ r hs hρ hr hi
  obtain ⟨hO, hsub, hP⟩ := hsmall a ha has
  have hcompat := endCompatibility G ρ a (O a) P hO hP b F β hb hF hbound (hread a ha has)
  obtain ⟨χ, A, V, hχ, hunit, hsupp, hop, hinc, hcl, hformula, hA,
      hfar, hplateau, hnear, hend, hcover⟩ :=
    theSameReplacementKeepsBothEndsAndExtendsTheCovectorAcrossTheAxis
      G (O a) hO hsub P hP b hsmooth F hcompat hb
  have hactual := chartsOnPlateau G P b χ A V hplateau hcover L₀ W D' hcharts
  exact ⟨a, ha, has, har, hbound, hcompat, χ, A, V, hχ, hunit, hsupp,
    hop, hinc, hcl, hformula, hA, hfar, hplateau, hnear, hend, hcover, hactual⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (s ρ : ℝ) (r : Bool → ℝ),
    0 < s → 0 < ρ → (∀ e, ρ < r e) →
    (∀ e, r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e)) →
    ∀ (P : Completion.Ambient d → Completion.Ambient d)
      (O : ℝ → Set (Completion.Ambient d)),
    (∀ a : ℝ, 0 < a → a < s / 2 →
      IsOpen (O a) ∧ range (Completion.surfaceMap d) ⊆ O a ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ P (O a)) →
    (∀ a : ℝ, 0 < a → a < s / 2 →
      ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      let k := ASDGeometry.endKnot (K := K) e
      let y := openEndMap (d := d) e p
      (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
      (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
        tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
    ∀ (L₀ : Completion.Surface d → Model 2 → Completion.Ambient d)
      (W : Completion.Surface d → Set (Model 2))
      (D' : Completion.Surface d → AdaptedNormalChart G),
    (∀ t, IsOpen (W t) ∧ ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ (L₀ t) (W t) ∧
      ∀ (ν : ℕ) (z : Model 4), z ∈ uniformizingSource G ν (D' t) →
        normalProjection z = 0 → baseCoordinates z ∈ W t ∧
        (∀ᶠ w in 𝓝 z, P ((D' t).chart w) = L₀ t (baseCoordinates w))) →
    ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (F : Bool → ∀ p : UnitS3, TangentSpace (𝓡 3) p →L[ℝ] ℝ)
      (β : Bool → ∀ z : Circle, TangentSpace (𝓡 1) z →L[ℝ] ℝ),
    (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ v : TangentSpace Completion.ambientEndModel p,
        b (openEndMap (d := d) e p)
          (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
            F e p.1 v.1) →
    (∀ e, let k := ASDGeometry.endKnot (K := K) e
      ∀ w : Source, ‖w.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel w,
        F e (tubeMap k w) (mfderiv sourceModel (𝓡 3) (tubeMap k) w v) =
          β e w.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let R := fun y => (b (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)
    ∃ a : ℝ, 0 < a ∧ a < s / 2 ∧ a < ρ / 2 ∧
      (∀ e, a < min (innerRadius (ASDGeometry.endKnot (K := K) e)) (ρ / 2)) ∧
      (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        openEndMap (d := d) e p ∈ O a →
        b (openEndMap (d := d) e p) = R (openEndMap (d := d) e p)) ∧
    ∃ (χ : Completion.Ambient d → ℝ)
      (A : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (V : Set (Completion.Ambient d)),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ tsupport χ ⊆ O a ∧
      IsOpen V ∧ range (Completion.surfaceMap d) ⊆ V ∧ closure V ⊆ O a ∧
      (∀ y, A y = (1 - χ y) • b y + χ y • R y) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => A t.proj t.2) ∧
      (∀ᶠ y in 𝓝ˢ (O a)ᶜ, χ y = 0 ∧ A y = b y) ∧
      (∀ y ∈ closure V, χ y = 1 ∧ A y = R y) ∧
      (∀ᶠ y in 𝓝ˢ (range (Completion.surfaceMap d)), y ∈ V ∧ χ y = 1 ∧ A y = R y) ∧
      (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        A (openEndMap (d := d) e p) = b (openEndMap (d := d) e p) ∧
        ∀ v : TangentSpace Completion.ambientEndModel p,
          A (openEndMap (d := d) e p)
            (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
              F e p.1 v.1) ∧
      (∀ (L : Model 2 → Completion.Ambient d) (U : Set (Model 2)), IsOpen U →
        ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L U →
        let a := fun y : Model 2 => (b (L y)).comp
          ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
        ContDiffOn ℝ ∞ a U ∧
        ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
          ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
          (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
          (∀ w v, B w (normalInclusion v) = 0) ∧
          (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
          ∀ (ν : ℕ) (C : AdaptedNormalChart G) (z : Model 4),
            z ∈ uniformizingSource G ν C → normalProjection z = 0 →
            baseCoordinates z ∈ U →
            (∀ᶠ w in 𝓝 z, P (C.chart w) = L (baseCoordinates w)) →
            let D := uniformizingMap G ν C
            ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
              w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
              P (D w) = L (baseCoordinates w) ∧
              ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
              ContDiffAt ℝ ∞ B w ∧
              (normalProjection w ≠ 0 → ∀ u : Model 4,
                A (D w) (uniformizingDerivative G ν C w
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u)) ∧
    ∀ (t : Completion.Surface d),
      let U := W t
      let L := L₀ t
      let C := D' t
      let a := fun y : Model 2 => (b (L y)).comp
        ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
      ContDiffOn ℝ ∞ a U ∧
      ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
        (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
        (∀ w v, B w (normalInclusion v) = 0) ∧
        (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
        ∀ (ν : ℕ) (z : Model 4),
          z ∈ uniformizingSource G ν C → normalProjection z = 0 →
          let D := uniformizingMap G ν C
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
            χ (D w) = 1 ∧ A (D w) = R (D w) ∧
            P (D w) = L (baseCoordinates w) ∧
            ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
            ContDiffAt ℝ ∞ B w ∧
            (normalProjection w ≠ 0 → ∀ u : Model 4,
              A (D w) (uniformizingDerivative G ν C w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u) := oneSmallMetricTubeSupportsTheSameSmoothCovectorOnBothEnds

end KnotHolonomy.ProofExecution20261113.OriginalOneSmallMetricTubeSupportsTheSameSmoothCovectorOnBothEnds
