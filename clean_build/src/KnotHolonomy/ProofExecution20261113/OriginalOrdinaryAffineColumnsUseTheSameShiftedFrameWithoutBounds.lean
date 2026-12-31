import KnotHolonomy.ProofExecution20261113.OriginalBothRawChartsGiveTheActualInvertibleDerivativeAndOneAffineGram
import KnotHolonomy.ProofExecution20261113.OriginalTheActualShiftedFrameNeedsNoSeparateGramBounds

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
open OriginalTheActualShiftedFrameNeedsNoSeparateGramBounds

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryAffineColumnsUseTheSameShiftedFrameWithoutBounds

universe u

theorem ordinary_affine_columns_use_the_same_shifted_frame_without_bounds :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    S.GeometryConditions →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let j := actualEndMap G e
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion G e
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
      ∀ (p : NativeP S) (t : ℝ) (L : Model 4 ≃L[ℝ] Model 4), 0 < t →
        let c₀ := extChartAt (𝓡 4) p
        let α := fun z => c₀ p + t • L z
        let Q := c₀.symm ∘ α
        let d := fun y => (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c₀.symm y).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
        ∀ O : Set (Model 4), IsOpen O → α '' O ⊆ c₀.target → MapsTo Q O U →
          let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
          ContDiffOn ℝ ∞ (χa ∘ Q) O ∧
          ∃ M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ, ∀ z ∈ O,
            (fderiv ℝ (χa ∘ Q) z).IsInvertible ∧ f (Q z) ∈ U ∧
            θ (f (Q z)) = ((θ (Q z)).1 + a, (θ (Q z)).2) ∧
            (∀ i, fderiv ℝ (χa ∘ Q) z (eᵢ i) =
              ∑ k, M z k i • E k (θ (Q z)).2) ∧
            (∀ i, d (α z) (t • L (eᵢ i)) = ∑ k, M z k i • Fₖ (Q z) k) ∧
            (∀ i, mfderiv (𝓡 4) (𝓡 4) f (Q z) (d (α z) (t • L (eᵢ i))) =
              ∑ k, M z k i • Fₖ (f (Q z)) k) ∧
            ∃ (t' : ℝ) (g' h : Matrix (Fin 4) (Fin 4) ℝ),
              0 < t' ∧ (M z)ᵀ * M z = (t' ^ 2) • g' ∧ h * g' = 1 := by
  intro K disk ν omega S hν e c hc θ hθ hG G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro Y T F I B σ j E U χ dχ Fₖ a ha f hf hshift χa p t L ht c₀ α Q d O hO hsub hmap eᵢ
  have hpre : O ⊆ α ⁻¹' c₀.target := by
    intro z hz
    exact hsub ⟨z, hz, rfl⟩
  obtain ⟨_, _, _, haff⟩ :=
    both_raw_charts_give_the_actual_invertible_derivative_and_one_affine_gram
      S hG c₀.symm c₀.target (ASDGeometry.chartMetricGram G S.metricData.metric p)
      (Or.inl ⟨p, rfl, rfl, rfl⟩)
  obtain ⟨hs, hphys⟩ := haff (c₀ p) t L ht
  let dQ : Model 4 → Model 4 →L[ℝ] Model 4 := fun z =>
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) Q z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
  have hi (z : Model 4) (hz : z ∈ O) : (dQ z).IsInvertible :=
    (hphys z (hpre hz)).1
  obtain ⟨hχa, M, hM⟩ :=
    the_actual_shifted_frame_needs_no_separate_gram_bounds
      S hν e c hc θ hθ hG a ha f hf hshift O Q hO hmap (hs.mono hpre) hi
  refine ⟨hχa, M, ?_⟩
  intro z hz
  have he (i : Fin 4) : dQ z (eᵢ i) = d (α z) (t • L (eᵢ i)) := by
    have hrep : (∑ k, (L (eᵢ i)) k • eᵢ k) = L (eᵢ i) := by
      simpa only [eᵢ, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (L (eᵢ i))
    have hcol := congrArg (d (α z)) hrep
    simp only [map_sum, map_smul] at hcol
    rw [map_smul, ← hcol]
    exact (hphys z (hpre hz)).2.1 i
  obtain ⟨hreg, hu, htime, hclock, hsrc, hdst, hgram⟩ := hM z hz
  refine ⟨hreg, hu, htime, hclock, ?_, ?_, hgram⟩
  · intro i
    rw [← he i]
    exact hsrc i
  · intro i
    rw [← he i]
    exact hdst i

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    S.GeometryConditions →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let j := actualEndMap G e
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion G e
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
      ∀ (p : NativeP S) (t : ℝ) (L : Model 4 ≃L[ℝ] Model 4), 0 < t →
        let c₀ := extChartAt (𝓡 4) p
        let α := fun z => c₀ p + t • L z
        let Q := c₀.symm ∘ α
        let d := fun y => (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c₀.symm y).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
        ∀ O : Set (Model 4), IsOpen O → α '' O ⊆ c₀.target → MapsTo Q O U →
          let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
          ContDiffOn ℝ ∞ (χa ∘ Q) O ∧
          ∃ M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ, ∀ z ∈ O,
            (fderiv ℝ (χa ∘ Q) z).IsInvertible ∧ f (Q z) ∈ U ∧
            θ (f (Q z)) = ((θ (Q z)).1 + a, (θ (Q z)).2) ∧
            (∀ i, fderiv ℝ (χa ∘ Q) z (eᵢ i) =
              ∑ k, M z k i • E k (θ (Q z)).2) ∧
            (∀ i, d (α z) (t • L (eᵢ i)) = ∑ k, M z k i • Fₖ (Q z) k) ∧
            (∀ i, mfderiv (𝓡 4) (𝓡 4) f (Q z) (d (α z) (t • L (eᵢ i))) =
              ∑ k, M z k i • Fₖ (f (Q z)) k) ∧
            ∃ (t' : ℝ) (g' h : Matrix (Fin 4) (Fin 4) ℝ),
              0 < t' ∧ (M z)ᵀ * M z = (t' ^ 2) • g' ∧ h * g' = 1 := ordinary_affine_columns_use_the_same_shifted_frame_without_bounds.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryAffineColumnsUseTheSameShiftedFrameWithoutBounds
