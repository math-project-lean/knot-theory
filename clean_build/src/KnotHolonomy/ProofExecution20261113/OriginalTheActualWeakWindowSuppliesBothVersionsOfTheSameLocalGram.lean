import KnotHolonomy.ProofExecution20261113.OriginalOneMeasuredExtensionKeepsTheExactGramAndTheWholeShiftedDerivative
import KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint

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
open OriginalOneMeasuredExtensionKeepsTheExactGramAndTheWholeShiftedDerivative
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakWindowSuppliesBothVersionsOfTheSameLocalGram

universe u

theorem the_actual_weak_window_supplies_both_versions_of_the_same_local_gram :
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
      let _χa := fun q : NativeP S => ((θ q).1 + a, σ (θ q).2)
      let V := Model 4
      let P := NativeP S
      let J := 𝓡 4
      let I₀ := 𝓘(ℝ, V)
      let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      ∀ (x : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
        (i : P ⊕ Completion.Surface disk) (R sgn : ℝ)
        (g : V → Matrix (Fin 4) (Fin 4) ℝ)
        (A : ℕ → Fin 4 → V → ASDAdjoint.AdjointModel)
        (D₀ : ℕ → Fin 4 → Fin 4 → V → ASDAdjoint.AdjointModel),
      SameFullPhysicalInput S x Fraw hGeom i R sgn g A D₀ →
      let D := Sum.elim (fun p : P => (extChartAt J p).target)
        (fun s => ASDAdjoint.OffAxisSource (G := Γ) ν (S.atlas.charts s).chart) i
      ∀ q₀ q : V → P,
      (Sum.elim (fun p : P => q₀ = (extChartAt J p).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := Γ) ν (S.atlas.charts s).chart,
          q₀ z.val = ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) i) →
      Set.EqOn q q₀ D →
      ∀ (b : V) (t : ℝ) (L : V ≃L[ℝ] V), 0 < t →
        let α := fun z => b + t • L z
        let Q := q ∘ α
        let Q₀ := q₀ ∘ α
        let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
        let G := fun z => P₀ᵀ * (g (α z) * P₀)
        let d := fun y => (mfderiv I₀ J q₀ y).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
        let dQ₀ := fun z => (mfderiv I₀ J Q₀ z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
        ∀ (O : Set (Model 4)) (K₀ : ℝ),
          IsOpen O → O ⊆ α ⁻¹' D → MapsTo Q O U → 0 ≤ K₀ →
          (∀ i j, ContinuousOn (fun z => G z i j) O) →
          (∀ z ∈ O, ∀ i, t ^ 2 * G z i i ≤ K₀ ^ 2) →
          ∀ endRead : V → ℝ × Y,
          (∀ z ∈ O, endRead z = ((θ (Q z)).1 + a, (θ (Q z)).2)) →
          let χπ := fun z => ((endRead z).1, σ (endRead z).2)
          ∃ M : V → Matrix (Fin 4) (Fin 4) ℝ,
            Set.EqOn Q Q₀ O ∧ ContDiffOn ℝ ∞ χπ O ∧
            (∀ x ∈ O, ∀ y ∈ O, χπ x = χπ y ↔ Q x = Q y) ∧
            (∀ k i, ContinuousOn (fun z => M z k i) O) ∧
            ∀ z ∈ O,
              let D' := fderiv ℝ χπ z
              D' = (dχ (Q₀ z)).comp (dQ₀ z) ∧ D'.IsInvertible ∧
              f (Q₀ z) ∈ U ∧ θ (f (Q₀ z)) = endRead z ∧
              (M z)ᵀ * M z = t ^ 2 • G z ∧
              (∀ i, ∑ k, (M z k i) ^ 2 ≤ K₀ ^ 2) ∧
              (∀ i, dQ₀ z (eᵢ i) = t • ∑ k, P₀ k i • d (α z) (eᵢ k) ∧
                dQ₀ z (eᵢ i) = ∑ k, M z k i • Fₖ (Q₀ z) k) ∧
              (∀ G' : Matrix (Fin 4) (Fin 4) ℝ, G' * G z = 1 →
                let R := Matrix.of (fun i k => (D'.inverse (E k (endRead z).2)) i)
                R = (t ^ 2)⁻¹ • (G' * (M z)ᵀ) ∧ R * M z = 1 ∧
                ∀ i, D' (eᵢ i) = ∑ k, M z k i • E k (endRead z).2) ∧
              let p := Q₀ z
              let R' := originalActualAdjointEndCoefficientLinear S.bundle e
              ∀ (A : ASDAdjoint.CovariantTensor S.bundle 1) (r : ℝ) (i : Fin 4),
                R' p (A p ![dQ₀ z (eᵢ i)]) =
                  ∑ k, M z k i • R' p (A p ![Fₖ p k]) ∧
                R' p (r • originalActualAdjointTensorPullback S.bundle S.adjoint e f A p
                  ![dQ₀ z (eᵢ i)]) =
                  r • ∑ k, M z k i • R' (f p) (A (f p) ![Fₖ (f p) k]) := by
  intro K disk ν omega S hν e c hc θ hθ hGeom Γ
  letI := Γ.ambientCharts
  letI := Γ.ambientManifold
  intro Y T F I B σ _Λ _D j E U χ dχ Fₖ a ha f hf hshift _χa V P J I₀ eᵢ
    x Fraw i R sgn g A D₀ hraw D q₀ q hread heq
  cases i with
  | inl p =>
    let g₀ := ASDGeometry.chartMetricGram Γ S.metricData.metric p
    have hg : Set.EqOn g g₀ D := by
      refine Exists.elim hraw (fun _ρ h₁ => ?_)
      refine Exists.elim h₁ (fun _ε h₂ => ?_)
      refine Exists.elim h₂ (fun gram h₃ => ?_)
      refine Exists.elim h₃ (fun _r h₄ => ?_)
      refine Exists.elim h₄ (fun _h h₅ => ?_)
      refine Exists.elim h₅ (fun _k h₆ => ?_)
      refine Exists.elim h₆ (fun _Fref ordinary => ?_)
      have metric := ordinary.2.2.2
      have fixed := metric.2.2.2.2.2.2.2
      have hgg : g = gram := fixed.2.2.1
      intro z hz
      exact (congrFun hgg z).trans (metric.2.2.2.1 z hz)
    exact one_measured_extension_keeps_the_exact_gram_and_the_whole_shifted_derivative
      S hν e c hc θ hθ hGeom a ha f hf hshift q₀ D g₀
      (.inl ⟨p, hread, rfl, rfl⟩) q heq g hg
  | inr s =>
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    have hg : g = CovariantSobolev.metricGram gc := by
      refine Exists.elim hraw (fun _ρ data => ?_)
      refine Exists.elim data.2.2.2.2 (fun _ε h₁ => ?_)
      refine Exists.elim h₁ (fun _rows h₂ => ?_)
      refine Exists.elim h₂ (fun _derivatives fixed => ?_)
      exact fixed.2.2.2.2.1
    exact one_measured_extension_keeps_the_exact_gram_and_the_whole_shifted_derivative
      S hν e c hc θ hθ hGeom a ha f hf hshift q₀ D g
      (.inr ⟨s, rfl, hread, hg⟩) q heq g (fun _ _ => rfl)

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
      let _χa := fun q : NativeP S => ((θ q).1 + a, σ (θ q).2)
      let V := Model 4
      let P := NativeP S
      let J := 𝓡 4
      let I₀ := 𝓘(ℝ, V)
      let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      ∀ (x : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
        (i : P ⊕ Completion.Surface disk) (R sgn : ℝ)
        (g : V → Matrix (Fin 4) (Fin 4) ℝ)
        (A : ℕ → Fin 4 → V → ASDAdjoint.AdjointModel)
        (D₀ : ℕ → Fin 4 → Fin 4 → V → ASDAdjoint.AdjointModel),
      SameFullPhysicalInput S x Fraw hGeom i R sgn g A D₀ →
      let D := Sum.elim (fun p : P => (extChartAt J p).target)
        (fun s => ASDAdjoint.OffAxisSource (G := Γ) ν (S.atlas.charts s).chart) i
      ∀ q₀ q : V → P,
      (Sum.elim (fun p : P => q₀ = (extChartAt J p).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := Γ) ν (S.atlas.charts s).chart,
          q₀ z.val = ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) i) →
      Set.EqOn q q₀ D →
      ∀ (b : V) (t : ℝ) (L : V ≃L[ℝ] V), 0 < t →
        let α := fun z => b + t • L z
        let Q := q ∘ α
        let Q₀ := q₀ ∘ α
        let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
        let G := fun z => P₀ᵀ * (g (α z) * P₀)
        let d := fun y => (mfderiv I₀ J q₀ y).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
        let dQ₀ := fun z => (mfderiv I₀ J Q₀ z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
        ∀ (O : Set (Model 4)) (K₀ : ℝ),
          IsOpen O → O ⊆ α ⁻¹' D → MapsTo Q O U → 0 ≤ K₀ →
          (∀ i j, ContinuousOn (fun z => G z i j) O) →
          (∀ z ∈ O, ∀ i, t ^ 2 * G z i i ≤ K₀ ^ 2) →
          ∀ endRead : V → ℝ × Y,
          (∀ z ∈ O, endRead z = ((θ (Q z)).1 + a, (θ (Q z)).2)) →
          let χπ := fun z => ((endRead z).1, σ (endRead z).2)
          ∃ M : V → Matrix (Fin 4) (Fin 4) ℝ,
            Set.EqOn Q Q₀ O ∧ ContDiffOn ℝ ∞ χπ O ∧
            (∀ x ∈ O, ∀ y ∈ O, χπ x = χπ y ↔ Q x = Q y) ∧
            (∀ k i, ContinuousOn (fun z => M z k i) O) ∧
            ∀ z ∈ O,
              let D' := fderiv ℝ χπ z
              D' = (dχ (Q₀ z)).comp (dQ₀ z) ∧ D'.IsInvertible ∧
              f (Q₀ z) ∈ U ∧ θ (f (Q₀ z)) = endRead z ∧
              (M z)ᵀ * M z = t ^ 2 • G z ∧
              (∀ i, ∑ k, (M z k i) ^ 2 ≤ K₀ ^ 2) ∧
              (∀ i, dQ₀ z (eᵢ i) = t • ∑ k, P₀ k i • d (α z) (eᵢ k) ∧
                dQ₀ z (eᵢ i) = ∑ k, M z k i • Fₖ (Q₀ z) k) ∧
              (∀ G' : Matrix (Fin 4) (Fin 4) ℝ, G' * G z = 1 →
                let R := Matrix.of (fun i k => (D'.inverse (E k (endRead z).2)) i)
                R = (t ^ 2)⁻¹ • (G' * (M z)ᵀ) ∧ R * M z = 1 ∧
                ∀ i, D' (eᵢ i) = ∑ k, M z k i • E k (endRead z).2) ∧
              let p := Q₀ z
              let R' := originalActualAdjointEndCoefficientLinear S.bundle e
              ∀ (A : ASDAdjoint.CovariantTensor S.bundle 1) (r : ℝ) (i : Fin 4),
                R' p (A p ![dQ₀ z (eᵢ i)]) =
                  ∑ k, M z k i • R' p (A p ![Fₖ p k]) ∧
                R' p (r • originalActualAdjointTensorPullback S.bundle S.adjoint e f A p
                  ![dQ₀ z (eᵢ i)]) =
                  r • ∑ k, M z k i • R' (f p) (A (f p) ![Fₖ (f p) k]) := the_actual_weak_window_supplies_both_versions_of_the_same_local_gram.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakWindowSuppliesBothVersionsOfTheSameLocalGram
