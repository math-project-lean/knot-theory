import KnotHolonomy.ProofExecution20261113.OriginalBothRawChartsGiveTheActualInvertibleDerivativeAndOneAffineGram
import KnotHolonomy.ProofExecution20261113.OriginalTheShiftedClockReadsTheIdenticalNativeFrameOnEveryRegularWindow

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualShiftedFrameNeedsNoSeparateGramBounds

universe u

/-- Multiplication by the frame matrix computes every coordinate of the
synthesized vector, in the order dictated by the column convention. -/
private theorem synthesis
    (v : Fin 4 → Model 4) (c : Fin 4 → ℝ) (j : Fin 4) :
    (∑ k, c k • v k : Model 4) j =
      (Matrix.of (fun i k : Fin 4 => v k i)).mulVec c j := by
  change EuclideanSpace.proj (𝕜 := ℝ) j (∑ k, c k • v k) = _
  rw [map_sum]
  change (∑ k, EuclideanSpace.proj (𝕜 := ℝ) j (c k • v k)) =
    ∑ k, v k j * c k
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  exact mul_comm (c k) (v k j)

/-- The physical metric recovers the coefficients even when no estimate
on its coordinate entries is available. -/
private theorem frameUnit
    (v : Fin 4 → Model 4)
    (T : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (A : Model 4 →L[ℝ] Model 4)
    (h : ∀ k l, T (A (v k)) (A (v l)) = if k = l then 1 else 0) :
    IsUnit (Matrix.of (fun i k : Fin 4 => v k i)) := by
  have read (c : Fin 4 → ℝ) (l : Fin 4) :
      T (A (v l)) (A (∑ k, c k • v k)) = c l := by
    simp only [map_sum, map_smul, h, smul_eq_mul]
    simp [mul_ite]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro c b he
  have hs : (∑ k, c k • v k) = ∑ k, b k • v k := by
    apply PiLp.ext
    intro j
    exact (synthesis v c j).trans ((congrFun he j).trans (synthesis v b j).symm)
  funext l
  exact (read c l).symm.trans
    ((congrArg (fun x => T (A (v l)) (A x)) hs).trans (read b l))

/-- The same right inverse supplies both the coordinate expansion and
the inverse of its Gram matrix. -/
private theorem inverseColumns
    (v : Fin 4 → Model 4)
    (hu : IsUnit (Matrix.of (fun i k : Fin 4 => v k i))) :
    let R := Matrix.of (fun i k : Fin 4 => v k i)
    (∀ i : Fin 4, EuclideanSpace.single i (1 : ℝ) =
      ∑ k, R⁻¹ k i • v k) ∧
    (R * Rᵀ) * ((R⁻¹)ᵀ * R⁻¹) = 1 := by
  intro R
  have hr : R * R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hu)
  have hl : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul R (R.isUnit_iff_isUnit_det.mp hu)
  constructor
  · intro i
    apply PiLp.ext
    intro j
    have hji : (R * R⁻¹) j i = (1 : Matrix (Fin 4) (Fin 4) ℝ) j i :=
      congrArg (fun P : Matrix (Fin 4) (Fin 4) ℝ => P j i) hr
    rw [Matrix.one_apply] at hji
    change (PiLp.single 2 i (1 : ℝ) : Model 4) j = _
    rw [PiLp.single_apply]
    exact hji.symm.trans (synthesis v (fun k => R⁻¹ k i) j).symm
  · have ht : Rᵀ * (R⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hl, Matrix.transpose_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, ht, Matrix.one_mul, hr]

/-- Applying a linear readout preserves the entries of each column. -/
private theorem readColumns
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : Fin 4 → Model 4) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hc : ∀ i : Fin 4, EuclideanSpace.single i (1 : ℝ) =
      ∑ k, M k i • v k)
    (A : Model 4 →L[ℝ] W) (w : Fin 4 → W)
    (h : ∀ k, A (v k) = w k) :
    ∀ i : Fin 4, A (EuclideanSpace.single i (1 : ℝ)) = ∑ k, M k i • w k := by
  intro i
  rw [hc i]
  simp only [map_sum, map_smul, h]

theorem the_actual_shifted_frame_needs_no_separate_gram_bounds :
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
      ∀ (O : Set (Model 4)) (Q : Model 4 → NativeP S),
        IsOpen O → MapsTo Q O U → ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ Q O →
        let dQ : Model 4 → Model 4 →L[ℝ] Model 4 := fun z =>
          (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) Q z).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
        (∀ z ∈ O, (dQ z).IsInvertible) →
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ContDiffOn ℝ ∞ (χa ∘ Q) O ∧
        ∃ M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ, ∀ z ∈ O,
          (fderiv ℝ (χa ∘ Q) z).IsInvertible ∧ f (Q z) ∈ U ∧
          θ (f (Q z)) = ((θ (Q z)).1 + a, (θ (Q z)).2) ∧
          (∀ i, fderiv ℝ (χa ∘ Q) z (eᵢ i) =
            ∑ k, M z k i • E k (θ (Q z)).2) ∧
          (∀ i, dQ z (eᵢ i) = ∑ k, M z k i • Fₖ (Q z) k) ∧
          (∀ i, mfderiv (𝓡 4) (𝓡 4) f (Q z) (dQ z (eᵢ i)) =
            ∑ k, M z k i • Fₖ (f (Q z)) k) ∧
          ∃ (t' : ℝ) (g' h : Matrix (Fin 4) (Fin 4) ℝ),
            0 < t' ∧ (M z)ᵀ * M z = (t' ^ 2) • g' ∧ h * g' = 1 := by
  intro K disk ν omega S hν e c hc θ hθ hG G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro Y T F I B σ j E U χ dχ Fₖ a ha f hf hshift χa O Q hO hmap hQ dQ hdQ eᵢ
  obtain ⟨hs, _, _, _, hp⟩ :=
    the_shifted_clock_reads_the_identical_native_frame_on_every_regular_window
      S hν e c hc θ hθ hG a ha f hf hshift O Q hO hmap hQ hdQ
  let D := fun z => (dχ (Q z)).comp (dQ z)
  let v := fun z k => (D z).inverse (E k (θ (Q z)).2)
  let R := fun z => Matrix.of (fun i k : Fin 4 => v z k i)
  refine ⟨hs, fun z => (R z)⁻¹, ?_⟩
  intro z hz
  obtain ⟨he, hi, hu, ht, _, _, hfₖ, ho⟩ := hp z hz
  have hunit : IsUnit (R z) :=
    frameUnit (v z) (S.metricData.metric.tensor (Q z)) (dQ z) ho
  obtain ⟨hcol, hinv⟩ := inverseColumns (v z) hunit
  have hclock (k : Fin 4) : D z (v z k) = E k (θ (Q z)).2 :=
    Eq.symm (hi.inverse_apply_eq.mp rfl)
  refine ⟨?_, hu, ht, ?_, ?_, ?_, ?_⟩
  · rw [← he]
    exact hi
  · rw [← he]
    exact readColumns (v z) (R z)⁻¹ hcol (D z) (fun k => E k (θ (Q z)).2) hclock
  · exact readColumns (v z) (R z)⁻¹ hcol (dQ z) (Fₖ (Q z)) (fun k => (hfₖ k).1)
  · exact readColumns (v z) (R z)⁻¹ hcol
      ((mfderiv (𝓡 4) (𝓡 4) f (Q z)).comp (dQ z)) (Fₖ (f (Q z)))
      (fun k => (hfₖ k).2)
  · exact ⟨1, ((R z)⁻¹)ᵀ * (R z)⁻¹, R z * (R z)ᵀ, zero_lt_one, by simp, hinv⟩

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
      ∀ (O : Set (Model 4)) (Q : Model 4 → NativeP S),
        IsOpen O → MapsTo Q O U → ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ Q O →
        let dQ : Model 4 → Model 4 →L[ℝ] Model 4 := fun z =>
          (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) Q z).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
        (∀ z ∈ O, (dQ z).IsInvertible) →
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ContDiffOn ℝ ∞ (χa ∘ Q) O ∧
        ∃ M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ, ∀ z ∈ O,
          (fderiv ℝ (χa ∘ Q) z).IsInvertible ∧ f (Q z) ∈ U ∧
          θ (f (Q z)) = ((θ (Q z)).1 + a, (θ (Q z)).2) ∧
          (∀ i, fderiv ℝ (χa ∘ Q) z (eᵢ i) =
            ∑ k, M z k i • E k (θ (Q z)).2) ∧
          (∀ i, dQ z (eᵢ i) = ∑ k, M z k i • Fₖ (Q z) k) ∧
          (∀ i, mfderiv (𝓡 4) (𝓡 4) f (Q z) (dQ z (eᵢ i)) =
            ∑ k, M z k i • Fₖ (f (Q z)) k) ∧
          ∃ (t' : ℝ) (g' h : Matrix (Fin 4) (Fin 4) ℝ),
            0 < t' ∧ (M z)ᵀ * M z = (t' ^ 2) • g' ∧ h * g' = 1 := the_actual_shifted_frame_needs_no_separate_gram_bounds.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualShiftedFrameNeedsNoSeparateGramBounds
