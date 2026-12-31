import KnotHolonomy.ProofExecution20261113.OriginalBothRawChartsGiveTheActualInvertibleDerivativeAndOneAffineGram
import KnotHolonomy.ProofExecution20261113.OriginalTheShiftedClockReadsTheIdenticalNativeFrameOnEveryRegularWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheSameFrameMatrixIsContinuousOnTheActualTestWindow

noncomputable section

open Set Filter Function Bundle Manifold
open scoped _root_.Topology ContDiff Manifold EuclideanSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open scoped Matrix BigOperators
open OriginalBothRawChartsGiveTheActualInvertibleDerivativeAndOneAffineGram
open OriginalTheShiftedClockReadsTheIdenticalNativeFrameOnEveryRegularWindow
open OriginalTheSameFrameMatrixIsContinuousOnTheActualTestWindow

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 24000
set_option maxHeartbeats 28000000
set_option synthInstance.maxHeartbeats 950000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualGramMatrixReadsBothTangentMapsThroughTheEndShift

universe u

/-- Read the actual bilinear form on a pair of source vectors. Both
arguments pass through exactly the same tangent identification. -/
private def pulledForm
    (T : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (A : Model 4 →L[ℝ] Model 4) :
    Model 4 →ₗ[ℝ] Model 4 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u w => T (A u) (A w))
    (by intro x y w; simp only [map_add, add_apply])
    (by intro c x w; simp only [map_smul, smul_apply])
    (by intro x y z; simp only [map_add])
    (by intro x c y; simp only [map_smul])

/-- Transport the expansion twice. No inverse of the shift is needed and
the coefficient of a given column stays fixed under the second map. -/
private theorem sendColumn
    (A B : Model 4 →L[ℝ] Model 4)
    (x : Model 4) (w y y' : Fin 4 → Model 4) (m : Fin 4 → ℝ)
    (hx : x = ∑ k, m k • w k)
    (hy : ∀ k, A (w k) = y k ∧ B (A (w k)) = y' k) :
    A x = ∑ k, m k • y k ∧ B (A x) = ∑ k, m k • y' k := by
  constructor
  · calc
      A x = A (∑ k, m k • w k) := congrArg A hx
      _ = ∑ k, m k • A (w k) := by simp only [map_sum, map_smul]
      _ = ∑ k, m k • y k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [(hy k).1]
  · calc
      B (A x) = B (A (∑ k, m k • w k)) := congrArg (fun u => B (A u)) hx
      _ = ∑ k, m k • B (A (w k)) := by simp only [map_sum, map_smul]
      _ = ∑ k, m k • y' k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [(hy k).2]

theorem one_actual_gram_matrix_reads_both_tangent_maps_through_the_end_shift :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    ∀ hGeom : S.GeometryConditions,
    let Γ := S.completion
    letI := Γ.ambientCharts
    letI := Γ.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let _Λ := fun p : B => (p.2.val, σ p.1)
    let _D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap Γ e
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion Γ e
    let χ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    let dχ : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) I χ q
    let Fₖ := fun q i => (dχ q).inverse (E i (θ q).2)
    ∀ (a : ℝ) (ha : 0 ≤ a) (f : NativeP S → NativeP S),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U →
      (∀ (p : B) (hp : 1 < p.2.val),
        f (j p) = j (p.1, ⟨p.2.val + a, by
          change 0 < p.2.val + a
          exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hp) ha⟩)) →
      let χa := fun q : NativeP S => ((θ q).1 + a, σ (θ q).2)
      let V := Model 4
      let P := NativeP S
      let J := 𝓡 4
      let I₀ := 𝓘(ℝ, V)
      let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      ∀ (q : V → P) (D : Set V) (g : V → Matrix (Fin 4) (Fin 4) ℝ),
      ((∃ a : P, q = (extChartAt J a).symm ∧ D = (extChartAt J a).target ∧
        g = ASDGeometry.chartMetricGram S.completion S.metricData.metric a) ∨
       (∃ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s);
        D = ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
          q z.val = ASDAdjoint.coverPoint ν C.chart z) ∧
        g = CovariantSobolev.metricGram gc)) →
      ∀ (b : V) (t : ℝ) (L : V ≃L[ℝ] V), 0 < t →
        let α := fun z => b + t • L z
        let Q := q ∘ α
        let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
        let G := fun z => P₀ᵀ * g (α z) * P₀
        let d := fun y => (mfderiv I₀ J q y).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
        let dQ := fun z => (mfderiv I₀ J Q z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
        ∀ (O : Set (Model 4)) (K₀ : ℝ),
          IsOpen O → O ⊆ α ⁻¹' D → MapsTo Q O U → 0 ≤ K₀ →
          (∀ i j, ContinuousOn (fun z => G z i j) O) →
          (∀ z ∈ O, ∀ i, t ^ 2 * G z i i ≤ K₀ ^ 2) →
          let D' := fun z => (dχ (Q z)).comp (dQ z)
          let Bₖ := fun k z => E k (θ (Q z)).2
          let v := fun z k => (D' z).inverse (Bₖ k z)
          let R : V → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.of (fun i k => v z k i)
          let H := fun z => (t ^ 2) • G z
          let M := fun z => (R z)ᵀ * H z
          ContDiffOn ℝ ∞ (χa ∘ Q) O ∧ ContinuousOn D' O ∧
          (∀ x ∈ O, ∀ y ∈ O, χa (Q x) = χa (Q y) ↔ Q x = Q y) ∧
          (∀ k i, ContinuousOn (fun z => M z k i) O) ∧
          ∀ z ∈ O, D' z = fderiv ℝ (χa ∘ Q) z ∧ (D' z).IsInvertible ∧
            f (Q z) ∈ U ∧ θ (f (Q z)) = ((θ (Q z)).1 + a, (θ (Q z)).2) ∧
            χ (f (Q z)) = χa (Q z) ∧ (M z)ᵀ * M z = t ^ 2 • G z ∧
            (∀ i k, |M z k i| ≤ K₀) ∧
            (∀ G' : Matrix (Fin 4) (Fin 4) ℝ, G' * G z = 1 →
              R z = (t ^ 2)⁻¹ • (G' * (M z)ᵀ)) ∧
            ∀ i, dQ z (eᵢ i) = t • ∑ k, P₀ k i • d (α z) (eᵢ k) ∧
              dQ z (eᵢ i) = ∑ k, M z k i • Fₖ (Q z) k ∧
              mfderiv (𝓡 4) (𝓡 4) f (Q z) (dQ z (eᵢ i)) =
                ∑ k, M z k i • Fₖ (f (Q z)) k := by
  intro K disk ν omega S hν e c hc θ hθ hGeom Γ
  letI := Γ.ambientCharts
  letI := Γ.ambientManifold
  intro Y T F I B σ _Λ _D j E U χ dχ Fₖ a ha f hf hshift χa V P J I₀ eᵢ
    q D g hcase b t L ht α Q P₀ G d dQ O K₀ hO hsub hmap hK hG hdiag D' Bₖ v R H M
  obtain ⟨_, _, _, haffine⟩ :=
    both_raw_charts_give_the_actual_invertible_derivative_and_one_affine_gram
      S hGeom q D g hcase
  obtain ⟨hsmooth, hphysical⟩ := haffine b t L ht
  have hQ : ContMDiffOn I₀ J ∞ Q O := hsmooth.mono hsub
  have hregular (z : V) (hz : z ∈ O) : (dQ z).IsInvertible :=
    (hphysical z (hsub hz)).1
  obtain ⟨hchart, hD, hB, hinj, hpoint⟩ :=
    the_shifted_clock_reads_the_identical_native_frame_on_every_regular_window
      S hν e c hc θ hθ hGeom a ha f hf hshift O Q hO hmap hQ hregular
  let metric : V → V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    fun z => pulledForm (S.metricData.metric.tensor (Q z)) (dQ z)
  have haxes (z : V) (hz : z ∈ O) (i j : Fin 4) :
      metric z (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j) = H z i j := by
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
    exact (hphysical z (hsub hz)).2.2 i j
  have horth (z : V) (hz : z ∈ O) (k l : Fin 4) :
      metric z (v z k) (v z l) = if k = l then 1 else 0 := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := hpoint z hz
    exact h k l
  obtain ⟨hM, hrows⟩ :=
    the_same_frame_matrix_is_continuous_on_the_actual_test_window
      t K₀ ht hK O G D' Bₖ metric hD hB hG
      (fun z hz => ⟨(hpoint z hz).2.1, haxes z hz, horth z hz, hdiag z hz⟩)
  refine ⟨hchart, hD, hinj, hM, ?_⟩
  intro z hz
  obtain ⟨hder, hi, hU, htime, hχ, _, hframe, _⟩ := hpoint z hz
  obtain ⟨_, _, hgram, hbound, hcol, _, hinverse⟩ := hrows z hz
  refine ⟨hder, hi, hU, htime, hχ, hgram, hbound, hinverse, ?_⟩
  intro i
  have he : eᵢ i = ∑ k, M z k i • v z k := by
    have h := hcol i
    rw [EuclideanSpace.basisFun_apply] at h
    exact h
  exact ⟨(hphysical z (hsub hz)).2.1 i,
    sendColumn (dQ z) (mfderiv J J f (Q z)) (eᵢ i) (v z)
      (Fₖ (Q z)) (Fₖ (f (Q z))) (fun k => M z k i) he hframe⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    ∀ hGeom : S.GeometryConditions,
    let Γ := S.completion
    letI := Γ.ambientCharts
    letI := Γ.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let _Λ := fun p : B => (p.2.val, σ p.1)
    let _D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap Γ e
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion Γ e
    let χ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    let dχ : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) I χ q
    let Fₖ := fun q i => (dχ q).inverse (E i (θ q).2)
    ∀ (a : ℝ) (ha : 0 ≤ a) (f : NativeP S → NativeP S),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U →
      (∀ (p : B) (hp : 1 < p.2.val),
        f (j p) = j (p.1, ⟨p.2.val + a, by
          change 0 < p.2.val + a
          exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hp) ha⟩)) →
      let χa := fun q : NativeP S => ((θ q).1 + a, σ (θ q).2)
      let V := Model 4
      let P := NativeP S
      let J := 𝓡 4
      let I₀ := 𝓘(ℝ, V)
      let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      ∀ (q : V → P) (D : Set V) (g : V → Matrix (Fin 4) (Fin 4) ℝ),
      ((∃ a : P, q = (extChartAt J a).symm ∧ D = (extChartAt J a).target ∧
        g = ASDGeometry.chartMetricGram S.completion S.metricData.metric a) ∨
       (∃ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s);
        D = ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
          q z.val = ASDAdjoint.coverPoint ν C.chart z) ∧
        g = CovariantSobolev.metricGram gc)) →
      ∀ (b : V) (t : ℝ) (L : V ≃L[ℝ] V), 0 < t →
        let α := fun z => b + t • L z
        let Q := q ∘ α
        let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
        let G := fun z => P₀ᵀ * g (α z) * P₀
        let d := fun y => (mfderiv I₀ J q y).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
        let dQ := fun z => (mfderiv I₀ J Q z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
        ∀ (O : Set (Model 4)) (K₀ : ℝ),
          IsOpen O → O ⊆ α ⁻¹' D → MapsTo Q O U → 0 ≤ K₀ →
          (∀ i j, ContinuousOn (fun z => G z i j) O) →
          (∀ z ∈ O, ∀ i, t ^ 2 * G z i i ≤ K₀ ^ 2) →
          let D' := fun z => (dχ (Q z)).comp (dQ z)
          let Bₖ := fun k z => E k (θ (Q z)).2
          let v := fun z k => (D' z).inverse (Bₖ k z)
          let R : V → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.of (fun i k => v z k i)
          let H := fun z => (t ^ 2) • G z
          let M := fun z => (R z)ᵀ * H z
          ContDiffOn ℝ ∞ (χa ∘ Q) O ∧ ContinuousOn D' O ∧
          (∀ x ∈ O, ∀ y ∈ O, χa (Q x) = χa (Q y) ↔ Q x = Q y) ∧
          (∀ k i, ContinuousOn (fun z => M z k i) O) ∧
          ∀ z ∈ O, D' z = fderiv ℝ (χa ∘ Q) z ∧ (D' z).IsInvertible ∧
            f (Q z) ∈ U ∧ θ (f (Q z)) = ((θ (Q z)).1 + a, (θ (Q z)).2) ∧
            χ (f (Q z)) = χa (Q z) ∧ (M z)ᵀ * M z = t ^ 2 • G z ∧
            (∀ i k, |M z k i| ≤ K₀) ∧
            (∀ G' : Matrix (Fin 4) (Fin 4) ℝ, G' * G z = 1 →
              R z = (t ^ 2)⁻¹ • (G' * (M z)ᵀ)) ∧
            ∀ i, dQ z (eᵢ i) = t • ∑ k, P₀ k i • d (α z) (eᵢ k) ∧
              dQ z (eᵢ i) = ∑ k, M z k i • Fₖ (Q z) k ∧
              mfderiv (𝓡 4) (𝓡 4) f (Q z) (dQ z (eᵢ i)) =
                ∑ k, M z k i • Fₖ (f (Q z)) k := one_actual_gram_matrix_reads_both_tangent_maps_through_the_end_shift.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualGramMatrixReadsBothTangentMapsThroughTheEndShift
