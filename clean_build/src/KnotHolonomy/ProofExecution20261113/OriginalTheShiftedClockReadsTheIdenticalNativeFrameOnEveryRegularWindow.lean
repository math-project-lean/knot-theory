import KnotHolonomy.ProofExecution20261113.OriginalEveryActualShiftUsesTheSameFourClockDifferentials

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
open OriginalEveryActualShiftUsesTheSameFourClockDifferentials

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheShiftedClockReadsTheIdenticalNativeFrameOnEveryRegularWindow

universe u

/-- The source tangent identification is on the right of the
differential. The target is already the fixed vector space F. -/
private theorem readOnWindow
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Model 4) X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : X → F} {Q : Model 4 → X} {z : Model 4}
    (hχ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) χ (Q z))
    (hQ : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) Q z) (b : F) :
    let dQ := (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) Q z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    let dχ : Model 4 →L[ℝ] F := mfderiv (𝓡 4) 𝓘(ℝ, F) χ (Q z)
    dχ.comp dQ = fderiv ℝ (fun x => (χ ∘ Q) x + b) z := by
  intro dQ dχ
  rw [fderiv_add_const]
  have h := mfderiv_comp z hχ hQ
  rw [mfderiv_eq_fderiv] at h
  apply ContinuousLinearMap.ext
  intro v
  exact (DFunLike.congr_fun h ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)).symm

/-- A single inverse in coordinates suffices to read the physical
frame. There is no separate choice of frame on each window. -/
private theorem readInverse
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Model 4 →L[ℝ] F) (L : Model 4 →L[ℝ] Model 4)
    (ha : A.IsInvertible) (hl : L.IsInvertible) (w : F) :
    L ((A.comp L).inverse w) = A.inverse w := by
  have hinv := ha.comp hl
  apply Eq.symm
  apply ha.inverse_apply_eq.mpr
  exact hinv.inverse_apply_eq.mp rfl

theorem the_shifted_clock_reads_the_identical_native_frame_on_every_regular_window :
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
    let _Λ := fun p : B => (p.2.val, σ p.1)
    let _D := Ioi (1 : ℝ) ×ˢ range σ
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
        let D := fun z => (dχ (Q z)).comp (dQ z)
        let Bₖ := fun k z => E k (θ (Q z)).2
        let v := fun z k => (D z).inverse (Bₖ k z)
        ContDiffOn ℝ ∞ (χa ∘ Q) O ∧ ContinuousOn D O ∧
        (∀ k, ContinuousOn (Bₖ k) O) ∧
        (∀ x ∈ O, ∀ y ∈ O, χa (Q x) = χa (Q y) ↔ Q x = Q y) ∧
        ∀ z ∈ O, D z = fderiv ℝ (χa ∘ Q) z ∧ (D z).IsInvertible ∧
          f (Q z) ∈ U ∧ θ (f (Q z)) = ((θ (Q z)).1 + a, (θ (Q z)).2) ∧
          χ (f (Q z)) = χa (Q z) ∧
          (dχ (f (Q z))).comp (mfderiv (𝓡 4) (𝓡 4) f (Q z)) = dχ (Q z) ∧
          (∀ k, dQ z (v z k) = Fₖ (Q z) k ∧
            mfderiv (𝓡 4) (𝓡 4) f (Q z) (dQ z (v z k)) = Fₖ (f (Q z)) k) ∧
          ∀ k l, S.metricData.metric.tensor (Q z) (dQ z (v z k)) (dQ z (v z l)) =
            if k = l then 1 else 0 := by
  intro K disk ν omega S hν e c hc θ hθ hG G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y T F I B σ _Λ _D j E U χ dχ Fₖ a ha f hf hshift χa O Q hO hmap hQ dQ hdQ D Bₖ v
  obtain ⟨_, hU, hχ, hE, hframe, hshifted⟩ :=
    every_actual_shift_uses_the_same_four_clock_differentials
      S hν e c hc θ hθ hG
  obtain ⟨hi, hχa, hmove⟩ := hshifted a ha f hf hshift
  have hs : ContDiffOn ℝ ∞ (χa ∘ Q) O :=
    contMDiffOn_iff_contDiffOn.mp (hχa.comp hQ hmap)
  have htranslate : χa ∘ Q = fun x => (χ ∘ Q) x + ((a, 0) : F) := by
    funext x
    apply Prod.ext
    · rfl
    · exact (add_zero (σ (θ (Q x)).2)).symm
  have hd : EqOn D (fderiv ℝ (χa ∘ Q)) O := by
    intro z hz
    have hχ' : MDifferentiableAt (𝓡 4) I χ (Q z) :=
      (hχ.mdifferentiableOn (by simp)).mdifferentiableAt (hU.mem_nhds (hmap hz))
    have hQ' : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) Q z :=
      (hQ.mdifferentiableOn (by simp)).mdifferentiableAt (hO.mem_nhds hz)
    rw [htranslate]
    exact readOnWindow hχ' hQ' (a, 0)
  have hcD : ContinuousOn D O :=
    (hs.continuousOn_fderiv_of_isOpen hO (by simp)).congr hd
  have hbase : ContinuousOn (fun q => (θ q).2) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : U.domRestrict (fun q => (θ q).2) = Prod.fst ∘ c.symm := by
      funext q
      let x := c.symm q
      calc
        (θ q.val).2 = (θ (c x).val).2 :=
          (congrArg (fun p : ↥U => (θ p.val).2) (c.apply_symm_apply q)).symm
        _ = x.1 := congrArg Prod.snd (hθ x)
    rw [heq]
    exact continuous_fst.comp c.symm.continuous
  refine ⟨hs, hcD, ?_, ?_, ?_⟩
  · intro k
    exact (hE k).comp_continuousOn (hbase.comp hQ.continuousOn hmap)
  · intro x hx y hy
    exact ⟨fun h => hi (hmap hx) (hmap hy) h, congrArg χa⟩
  intro z hz
  have hu := hmap hz
  obtain ⟨_, _, _, hiχ, hon, _⟩ := hframe (Q z) hu
  obtain ⟨hmem, hclock, hread, hcomp, hpush⟩ := hmove (Q z) hu
  have hiD : (D z).IsInvertible := hiχ.comp (hdQ z hz)
  have heq : ∀ k, dQ z (v z k) = Fₖ (Q z) k := by
    intro k
    exact readInverse (dχ (Q z)) (dQ z) hiχ (hdQ z hz) (Bₖ k z)
  refine ⟨hd hz, hiD, hmem, hclock, hread, hcomp, ?_, ?_⟩
  · intro k
    refine ⟨heq k, ?_⟩
    rw [heq k]
    exact hpush k
  intro k l
  rw [heq k, heq l]
  exact hon k l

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
    let _Λ := fun p : B => (p.2.val, σ p.1)
    let _D := Ioi (1 : ℝ) ×ˢ range σ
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
        let D := fun z => (dχ (Q z)).comp (dQ z)
        let Bₖ := fun k z => E k (θ (Q z)).2
        let v := fun z k => (D z).inverse (Bₖ k z)
        ContDiffOn ℝ ∞ (χa ∘ Q) O ∧ ContinuousOn D O ∧
        (∀ k, ContinuousOn (Bₖ k) O) ∧
        (∀ x ∈ O, ∀ y ∈ O, χa (Q x) = χa (Q y) ↔ Q x = Q y) ∧
        ∀ z ∈ O, D z = fderiv ℝ (χa ∘ Q) z ∧ (D z).IsInvertible ∧
          f (Q z) ∈ U ∧ θ (f (Q z)) = ((θ (Q z)).1 + a, (θ (Q z)).2) ∧
          χ (f (Q z)) = χa (Q z) ∧
          (dχ (f (Q z))).comp (mfderiv (𝓡 4) (𝓡 4) f (Q z)) = dχ (Q z) ∧
          (∀ k, dQ z (v z k) = Fₖ (Q z) k ∧
            mfderiv (𝓡 4) (𝓡 4) f (Q z) (dQ z (v z k)) = Fₖ (f (Q z)) k) ∧
          ∀ k l, S.metricData.metric.tensor (Q z) (dQ z (v z k)) (dQ z (v z l)) =
            if k = l then 1 else 0 := the_shifted_clock_reads_the_identical_native_frame_on_every_regular_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheShiftedClockReadsTheIdenticalNativeFrameOnEveryRegularWindow
