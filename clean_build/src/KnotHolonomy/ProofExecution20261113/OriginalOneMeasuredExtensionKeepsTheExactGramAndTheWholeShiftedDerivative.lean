import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalEndTensorUsesOneGramMatrixBeforeAndAfterPullback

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
open OriginalTheSamePhysicalEndTensorUsesOneGramMatrixBeforeAndAfterPullback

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneMeasuredExtensionKeepsTheExactGramAndTheWholeShiftedDerivative

universe u

/-- Restriction to the affine preimage suffices even if the two global
metrics have different continuations. The rotated metric in the physical
window is written with the right product evaluated first. -/
private theorem compareGrams
    (α : Model 4 → Model 4) (D O : Set (Model 4)) (hsub : O ⊆ α ⁻¹' D)
    (P : Matrix (Fin 4) (Fin 4) ℝ)
    (g g₀ : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hg : Set.EqOn g g₀ D) (t K : ℝ) :
    let G := fun z => Pᵀ * (g (α z) * P)
    let G₀ := fun z => Pᵀ * g₀ (α z) * P
    (∀ i j, ContinuousOn (fun z => G z i j) O) →
    (∀ z ∈ O, ∀ i, t ^ 2 * G z i i ≤ K ^ 2) →
    Set.EqOn G₀ G O ∧
      (∀ i j, ContinuousOn (fun z => G₀ z i j) O) ∧
      (∀ z ∈ O, ∀ i, t ^ 2 * G₀ z i i ≤ K ^ 2) := by
  intro G G₀ hc hd
  have he : Set.EqOn G₀ G O := by
    intro z hz
    have heq : g (α z) = g₀ (α z) := hg (hsub hz)
    change Pᵀ * g₀ (α z) * P = Pᵀ * (g (α z) * P)
    rw [heq, mul_assoc]
  refine ⟨he, ?_, ?_⟩
  · intro i j
    apply (hc i j).congr
    intro z hz
    exact congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) (he hz)
  · intro z hz i
    rw [he hz]
    exact hd z hz i

/-- On the open set the derivative of an arbitrary continuation is fixed
by its values. The equivalence of fibers uses the same restriction. -/
private theorem restrictReading
    {P : Type u} (Q Q₀ : Model 4 → P)
    (χ : P → ℝ × Model 3) (w : Model 4 → ℝ × Model 3)
    (O : Set (Model 4)) (hO : IsOpen O)
    (he : Set.EqOn Q Q₀ O) (hw : ∀ z ∈ O, w z = χ (Q₀ z))
    (hc : ContDiffOn ℝ ∞ (χ ∘ Q₀) O)
    (hf : ∀ x ∈ O, ∀ y ∈ O, χ (Q₀ x) = χ (Q₀ y) ↔ Q₀ x = Q₀ y) :
    ContDiffOn ℝ ∞ w O ∧
      (∀ x ∈ O, ∀ y ∈ O, w x = w y ↔ Q x = Q y) ∧
      ∀ z ∈ O, fderiv ℝ w z = fderiv ℝ (χ ∘ Q₀) z := by
  refine ⟨hc.congr hw, ?_, ?_⟩
  · intro x hx y hy
    rw [hw x hx, hw y hy, he hx, he hy]
    exact hf x hx y hy
  · intro z hz
    have germ : w =ᶠ[𝓝 z] χ ∘ Q₀ := by
      filter_upwards [hO.mem_nhds hz] with y hy
      exact hw y hy
    exact germ.fderiv_eq (𝕜 := ℝ)

/-- Control a whole column using the diagonal entry of its exact Gram. -/
private theorem squareColumn
    (M G : Matrix (Fin 4) (Fin 4) ℝ) (t K : ℝ)
    (hM : Mᵀ * M = t ^ 2 • G)
    (hd : ∀ i, t ^ 2 * G i i ≤ K ^ 2) (i : Fin 4) :
    ∑ k, (M k i) ^ 2 ≤ K ^ 2 := by
  calc
    ∑ k, (M k i) ^ 2 = (Mᵀ * M) i i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
    _ = t ^ 2 * G i i := by rw [hM, Matrix.smul_apply, smul_eq_mul]
    _ ≤ K ^ 2 := hd i

/-- A left inverse of the unscaled metric already suffices. -/
private theorem inverseColumns
    (R M G G' : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) (ht : 0 < t)
    (hG : G' * G = 1) (hM : Mᵀ * M = t ^ 2 • G)
    (hR : R = (t ^ 2)⁻¹ • (G' * Mᵀ)) :
    R * M = 1 := by
  have hne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  calc
    R * M = (t ^ 2)⁻¹ • (G' * (Mᵀ * M)) := by
      rw [hR, Matrix.smul_mul, mul_assoc]
    _ = (t ^ 2)⁻¹ • (t ^ 2 • (G' * G)) := by
      rw [hM, Matrix.mul_smul]
    _ = 1 := by rw [inv_smul_smul₀ hne, hG]

/-- Convert the matrix identity into an identity in the Euclidean model
before applying the derivative. -/
private theorem recoverBasis
    (v : Fin 4 → Model 4) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h : Matrix.of (fun j k => v k j) * M = 1) (i : Fin 4) :
    EuclideanSpace.single i (1 : ℝ) = ∑ k, M k i • v k := by
  ext j
  let p : Model 4 →L[ℝ] ℝ := EuclideanSpace.proj j
  have hij := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A j i) h
  change (Matrix.of (fun a k => v k a) * M) j i = (1 : Matrix (Fin 4) (Fin 4) ℝ) j i at hij
  rw [Matrix.mul_apply, Matrix.one_apply] at hij
  calc
    (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by
      simp only [PiLp.single_apply]
    _ = ∑ k, v k j * M k i := hij.symm
    _ = p (∑ k, M k i • v k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [map_smul, smul_eq_mul]
      exact mul_comm _ _

/-- Push the recovered basis through the actual derivative. This step
uses the inverse on the entire target, including its time coordinate. -/
private theorem readDerivative
    (D : Model 4 →L[ℝ] ℝ × Model 3) (hD : D.IsInvertible)
    (E : Fin 4 → ℝ × Model 3) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h : Matrix.of (fun j k => (D.inverse (E k)) j) * M = 1)
    (i : Fin 4) :
    D (EuclideanSpace.single i (1 : ℝ)) = ∑ k, M k i • E k := by
  have he := recoverBasis (fun k => D.inverse (E k)) M h i
  rw [he, map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [map_smul, hD.self_apply_inverse]

/-- The extension only enters through values on the physical domain.
The derivative of the chart continuation and both tensor evaluations
therefore use the very same coefficient matrix. -/
theorem one_measured_extension_keeps_the_exact_gram_and_the_whole_shifted_derivative :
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
      ∀ (q₀ : V → P) (D : Set V) (g₀ : V → Matrix (Fin 4) (Fin 4) ℝ),
      ((∃ a : P, q₀ = (extChartAt J a).symm ∧ D = (extChartAt J a).target ∧
        g₀ = ASDGeometry.chartMetricGram S.completion S.metricData.metric a) ∨
       (∃ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s);
        D = ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
          q₀ z.val = ASDAdjoint.coverPoint ν C.chart z) ∧
        g₀ = CovariantSobolev.metricGram gc)) →
      ∀ q : V → P, Set.EqOn q q₀ D →
      ∀ g : V → Matrix (Fin 4) (Fin 4) ℝ, Set.EqOn g g₀ D →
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
  intro Y T F I B σ _Λ _D j E U χ dχ Fₖ a ha f hf hshift χa V P J I₀ eᵢ
    q₀ D g₀ hcase q hq g hg b t L ht α Q Q₀ P₀ G d dQ₀
    O K₀ hO hsub hmap hK hG hdiag endRead hπ χπ
  have hQ : Set.EqOn Q Q₀ O := by
    intro z hz
    change q (α z) = q₀ (α z)
    exact hq (show α z ∈ D from hsub hz)
  have hmap₀ : MapsTo Q₀ O U := by
    intro z hz
    rw [← hQ hz]
    exact hmap hz
  have hπ₀ : ∀ z ∈ O, endRead z = ((θ (Q₀ z)).1 + a, (θ (Q₀ z)).2) := by
    intro z hz
    rw [hπ z hz, hQ hz]
  have hχ : ∀ z ∈ O, χπ z = χa (Q₀ z) := by
    intro z hz
    exact congrArg (fun p : ℝ × Y => (p.1, σ p.2)) (hπ₀ z hz)
  let G₀ := fun z => P₀ᵀ * g₀ (α z) * P₀
  obtain ⟨hGG, hcG, hdG⟩ :=
    compareGrams α D O hsub P₀ g g₀ hg t K₀ hG hdiag
  have hGG₀ : Set.EqOn G₀ G O := hGG
  obtain ⟨hchart, htensors⟩ :=
    the_same_physical_end_tensor_uses_one_gram_matrix_before_and_after_pullback
      S hν e c hc θ hθ hGeom a ha f hf hshift q₀ D g₀ hcase b t L ht
      O K₀ hO hsub hmap₀ hK hcG hdG
  obtain ⟨hreg, _, hfibers, hcoef, hpoint⟩ := hchart
  obtain ⟨hsmooth, hsame, hderiv⟩ :=
    restrictReading Q Q₀ χa χπ O hO hQ hχ hreg hfibers
  let W := fun z => (dχ (Q₀ z)).comp (dQ₀ z)
  let R₀ : V → Matrix (Fin 4) (Fin 4) ℝ := fun z =>
    Matrix.of (fun i k => ((W z).inverse (E k (θ (Q₀ z)).2)) i)
  let M := fun z => (R₀ z)ᵀ * (t ^ 2 • G₀ z)
  refine ⟨M, hQ, hsmooth, hsame, hcoef, ?_⟩
  intro z hz D'
  obtain ⟨hd, hinv, hU, hθf, _, hgram₀, _, hR₀, hcol⟩ := hpoint z hz
  have hD : D' = W z := (hderiv z hz).trans hd.symm
  have hI : D'.IsInvertible := by
    rw [hD]
    exact hinv
  have hshifted : θ (f (Q₀ z)) = endRead z := by
    calc
      θ (f (Q₀ z)) = ((θ (Q₀ z)).1 + a, (θ (Q₀ z)).2) := hθf
      _ = endRead z := (hπ₀ z hz).symm
  have hgram : (M z)ᵀ * M z = t ^ 2 • G z := by
    rw [← hGG₀ hz]
    exact hgram₀
  refine ⟨hD, hI, hU, hshifted, hgram,
    squareColumn (M z) (G z) t K₀ hgram (hdiag z hz), ?_, ?_, htensors z hz⟩
  · intro i
    obtain ⟨hscaled, hframe, _⟩ := hcol i
    exact ⟨hscaled, hframe⟩
  · intro G' hg' R
    have hbase : G' * G₀ z = 1 := by
      rw [hGG₀ hz]
      exact hg'
    have hR : R = R₀ z := by
      have hsnd := congrArg Prod.snd (hπ₀ z hz)
      exact congrArg₂ (fun (A : V →L[ℝ] F) (y : Y) =>
        Matrix.of (fun i k => (A.inverse (E k y)) i))
        hD hsnd
    have hr : R = (t ^ 2)⁻¹ • (G' * (M z)ᵀ) := hR.trans (hR₀ G' hbase)
    have hm := inverseColumns R (M z) (G z) G' t ht hg' hgram hr
    refine ⟨hr, hm, ?_⟩
    exact readDerivative D' hI (fun k => E k (endRead z).2) (M z) hm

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
      ∀ (q₀ : V → P) (D : Set V) (g₀ : V → Matrix (Fin 4) (Fin 4) ℝ),
      ((∃ a : P, q₀ = (extChartAt J a).symm ∧ D = (extChartAt J a).target ∧
        g₀ = ASDGeometry.chartMetricGram S.completion S.metricData.metric a) ∨
       (∃ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s);
        D = ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
          q₀ z.val = ASDAdjoint.coverPoint ν C.chart z) ∧
        g₀ = CovariantSobolev.metricGram gc)) →
      ∀ q : V → P, Set.EqOn q q₀ D →
      ∀ g : V → Matrix (Fin 4) (Fin 4) ℝ, Set.EqOn g g₀ D →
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
                  r • ∑ k, M z k i • R' (f p) (A (f p) ![Fₖ (f p) k]) := one_measured_extension_keeps_the_exact_gram_and_the_whole_shifted_derivative.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneMeasuredExtensionKeepsTheExactGramAndTheWholeShiftedDerivative
