import KnotHolonomy.ProofExecution20261113.OriginalOneActualGramMatrixReadsBothTangentMapsThroughTheEndShift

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
open OriginalOneActualGramMatrixReadsBothTangentMapsThroughTheEndShift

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalEndTensorUsesOneGramMatrixBeforeAndAfterPullback

universe u

/-- Evaluation in the unique slot commutes with a full column expansion
in the fiber at p. The coefficient map is applied in that same fiber. -/
private theorem readColumn
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool) (p : NativeP S)
    (A : ASDAdjoint.CovariantTensor S.bundle 1)
    (x : Model 4) (w : Fin 4 → Model 4) (m : Fin 4 → ℝ)
    (hx : x = ∑ k, m k • w k) :
    let C := originalActualAdjointEndCoefficientLinear S.bundle e p
    C (A p ![x]) = ∑ k, m k • C (A p ![w k]) := by
  intro C
  let L : Model 4 →L[ℝ] ASDAdjoint.Fiber S.bundle p :=
    (A p).toContinuousLinearMap (fun _ => 0) 0
  have hv (v : Model 4) : A p ![v] = L v := by
    change A p ![v] = A p (Function.update (fun _ : Fin 1 => (0 : Model 4)) 0 v)
    apply congrArg (A p)
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  simp only [hv, hx, map_sum, map_smul]

/-- Invert the coefficient only at a genuine end point. Its witness
comes from membership in the open end image at the source. -/
private theorem coefficientInvertible
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool) (p : NativeP S)
    (hp : p ∈ nativeEndRegion S.completion e) :
    (originalActualAdjointEndCoefficientLinear S.bundle e p).IsInvertible := by
  obtain ⟨z, _, he⟩ := hp
  have hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk) :=
    fun h => p.property (he ▸ h)
  have hz' : ASDGeometry.endPoint S.completion e z hz = p := Subtype.ext he
  rw [← hz']
  exact original_actual_adjoint_end_coefficient_linear_isInvertible S.bundle e z hz

theorem the_same_physical_end_tensor_uses_one_gram_matrix_before_and_after_pullback :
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
          (ContDiffOn ℝ ∞ (χa ∘ Q) O ∧ ContinuousOn D' O ∧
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
                ∑ k, M z k i • Fₖ (f (Q z)) k) ∧
          ∀ z ∈ O,
            let p := Q z
            let R' := originalActualAdjointEndCoefficientLinear S.bundle e
            ∀ (A : ASDAdjoint.CovariantTensor S.bundle 1) (r : ℝ) (i : Fin 4),
              R' p (A p ![dQ z (eᵢ i)]) =
                ∑ k, M z k i • R' p (A p ![Fₖ p k]) ∧
              R' p (r • originalActualAdjointTensorPullback S.bundle S.adjoint e f A p
                ![dQ z (eᵢ i)]) =
                r • ∑ k, M z k i • R' (f p) (A (f p) ![Fₖ (f p) k]) := by
  intro K disk ν omega S hν e c hc θ hθ hGeom Γ
  letI := Γ.ambientCharts
  letI := Γ.ambientManifold
  intro Y T F I B σ _Λ _D j E U χ dχ Fₖ a ha f hf hshift χa V P J I₀ eᵢ
    q D g hcase b t L ht α Q P₀ G d dQ O K₀ hO hsub hmap hK hG hdiag D' Bₖ v R H M
  have h := one_actual_gram_matrix_reads_both_tangent_maps_through_the_end_shift
    S hν e c hc θ hθ hGeom a ha f hf hshift q D g hcase b t L ht
    O K₀ hO hsub hmap hK hG hdiag
  refine ⟨h, ?_⟩
  intro z hz p R' A r i
  obtain ⟨_, _, _, _, _, _, _, _, hcolumns⟩ := h.2.2.2.2 z hz
  obtain ⟨_, hleft, hright⟩ := hcolumns i
  let x := dQ z (eᵢ i)
  let df : V →L[ℝ] V := mfderiv J J f p
  have hInv : (R' p).IsInvertible := coefficientInvertible S e p (hmap hz)
  have harg :
      (fun l : Fin 1 => mfderiv J J f p (![x] l)) = ![df x] := by
    funext l
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    rfl
  constructor
  · exact readColumn S e p A x (Fₖ p) (fun k => M z k i) hleft
  · change R' p (r • originalActualAdjointTensorPullback S.bundle S.adjoint e f A p
      ![x]) = _
    rw [map_smul, original_actual_adjoint_tensor_pullback_full_value]
    change r • R' p ((R' p).inverse
      (originalActualAdjointEndCoefficient S.bundle e (f p)
        (A (f p) (fun l : Fin 1 => mfderiv J J f p (![x] l))))) = _
    rw [hInv.self_apply_inverse, harg,
      ← original_actual_adjoint_end_coefficient_linear_full_value]
    exact congrArg (fun y : ASDAdjoint.AdjointModel => r • y)
      (readColumn S e (f p) A (df x) (Fₖ (f p)) (fun k => M z k i) hright)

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
          (ContDiffOn ℝ ∞ (χa ∘ Q) O ∧ ContinuousOn D' O ∧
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
                ∑ k, M z k i • Fₖ (f (Q z)) k) ∧
          ∀ z ∈ O,
            let p := Q z
            let R' := originalActualAdjointEndCoefficientLinear S.bundle e
            ∀ (A : ASDAdjoint.CovariantTensor S.bundle 1) (r : ℝ) (i : Fin 4),
              R' p (A p ![dQ z (eᵢ i)]) =
                ∑ k, M z k i • R' p (A p ![Fₖ p k]) ∧
              R' p (r • originalActualAdjointTensorPullback S.bundle S.adjoint e f A p
                ![dQ z (eᵢ i)]) =
                r • ∑ k, M z k i • R' (f p) (A (f p) ![Fₖ (f p) k]) := the_same_physical_end_tensor_uses_one_gram_matrix_before_and_after_pullback.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalEndTensorUsesOneGramMatrixBeforeAndAfterPullback
