import KnotHolonomy.ProofExecution20261113.OriginalOnTheActualIdentityTailTheFullQuaternionReadIsAutomatic
import KnotHolonomy.ProofExecution20261113.OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 132000
set_option maxHeartbeats 1000000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
open Set Function Bundle Manifold
open scoped Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Filter MeasureTheory
open OriginalASDEndHigherGraphAndPhysicalDecay
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection
open private high_end from KnotHolonomy.ProofExecution20261113.OriginalOnTheActualIdentityTailTheFullQuaternionReadIsAutomatic

namespace KnotHolonomy.ProofExecution20261113.OriginalOneHighGaugeReadingCoversTheWholeTailAndEveryLandingStrip

universe u

private theorem tail_bound (a n N : ℕ) (ha : a ≤ n)
    (hN : n + (n+1) + 12 + (n+1)^6 ≤ N) (s : ℝ)
    (hs : (N : ℝ) - 29 / 8 < s) :
    1 < s ∧ (a : ℝ) + 1 ≤ s := by
  have hsmall : a + 12 ≤ N := by omega
  have hcast : (a : ℝ) + 12 ≤ (N : ℝ) := by exact_mod_cast hsmall
  have hnonneg : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  constructor
  · linarith only [hcast, hs, hnonneg]
  · linarith only [hcast, hs]

private theorem complex_pair (x y : ℝ) :
    (x : ℂ) + (y : ℂ) * Complex.I = ⟨x, y⟩ := by
  apply Complex.ext <;> simp

theorem one_high_gauge_reading_covers_the_whole_tail_and_every_landing_strip :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    let R' := fun e => originalActualAdjointEndCoefficientLinear E e
    S.GeometryConditions →
    ∀ (aBase : ℕ) (N Φ : ℕ → ℕ), (∀ i, aBase ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
    ∀ (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ w : Bool → ℕ → P → Quaternion ℝ,
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    let Y := fun (e : Bool) (i : ℕ) (p : P) =>
      let t := q (Φ i) (h p)
      let v := (1 - t) • w e i p + t • (1 : Quaternion ℝ)
      ‖v‖⁻¹ • v
    let Fits := fun (e : Bool) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (δ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (R' e p (δ p)) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (δ p) v)
    (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
      ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e i p)) (F s) = F (g i p s)) →
    (∀ e, ∀ p ∈ U e, ∃ F, Fits e p F ∧ ∀ s, F s = ASDReference.endCoefficient E e p s) ∧
      (∀ i : ℕ,
        let j₀ := N (Φ i) - L (Φ i) - 3
        let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
        let q := fun s : ℝ =>
          (∑ l ∈ Finset.range (L (Φ i)), θ (s - ((j₀ : ℝ) + (l : ℝ)) + 3)) / (L (Φ i) : ℝ)
        let h := fun p : P => actualCompletedHeight disk p.val
        let c := (N (Φ i) : ℝ) - 29 / 8
        ∀ p : P, c < h p →
          ∃ (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (w : Quaternion ℝ) (Y : Matrix2),
            let v := (1 - q (h p)) • w + q (h p) • (1 : Quaternion ℝ)
            let y := ‖v‖⁻¹ • v
            (∀ s, F (g i p s) = op Y (F s)) ∧
            Y 0 0 = ⟨y.re, y.imI⟩ ∧ Y 0 1 = ⟨y.imJ, y.imK⟩ ∧
            Y 1 0 = -star (Y 0 1) ∧ Y 1 1 = star (Y 0 0)) ∧
    ∀ (e : Bool) (ι t₀ : ℕ → ℕ), (∀ n, aBase + 2 ≤ t₀ n) →
      ∀ n, ∀ p ∈ U e, (t₀ n : ℝ) - 1 < h p → h p < (t₀ n : ℝ) + 2 →
        ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e (ι n) p)) (F s) = F (g (ι n) p s) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel P
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro op h U R' hG aBase N Φ hΦ hN g ρ₀ hρ
    w L j₀ θcut q Y Fits hread
  have frames : ∀ e, ∀ p ∈ U e, ∃ F, Fits e p F ∧
      ∀ s, F s = ASDReference.endCoefficient E e p s := by
    intro e p hp
    obtain ⟨z, ht, hz⟩ := hp
    have hoff : ASDGeometry.openEndMap (d := disk) e z ∉
        Set.range (Completion.surfaceMap disk) := by
      rw [hz]
      exact p.property
    have heq : ASDGeometry.endPoint G e z hoff = p := Subtype.ext hz
    obtain ⟨F, hF, hA⟩ :=
      (the_end_reading_is_onto_in_the_same_unitary_frame_and_every_actual_direction
        S hG e z ht hoff).2.2
    rw [← heq]
    exact ⟨F, hA, hF⟩
  refine ⟨frames, ?_, ?_⟩
  · intro i j θ₁ q₁ h₁ c p hp
    obtain ⟨hhigh, hbase⟩ :=
      tail_bound aBase (Φ i) (N (Φ i)) (hΦ i) (hN (Φ i)) (h p) hp
    obtain ⟨e, z, ht, hz⟩ := high_end G p hhigh
    have hu : p ∈ U e := ⟨z, ht, hz⟩
    obtain ⟨F, hfit, _⟩ := frames e p hu
    obtain ⟨h00, h01, h10, h11⟩ := hρ (Y e i p)
    refine ⟨F, w e i p, ρ₀ (Y e i p), ?_⟩
    intro v y
    exact ⟨fun s => (hread e i p hu hbase F hfit s).symm,
      h00.trans (complex_pair _ _), h01.trans (complex_pair _ _), h10, h11⟩
  · intro e ι t₀ ht n p hp hlo _hhi
    have hcast : (aBase : ℝ) + 2 ≤ (t₀ n : ℝ) := by exact_mod_cast ht n
    exact hread e (ι n) p hp (by linarith only [hcast, hlo])

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    let R' := fun e => originalActualAdjointEndCoefficientLinear E e
    S.GeometryConditions →
    ∀ (aBase : ℕ) (N Φ : ℕ → ℕ), (∀ i, aBase ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
    ∀ (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ w : Bool → ℕ → P → Quaternion ℝ,
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    let Y := fun (e : Bool) (i : ℕ) (p : P) =>
      let t := q (Φ i) (h p)
      let v := (1 - t) • w e i p + t • (1 : Quaternion ℝ)
      ‖v‖⁻¹ • v
    let Fits := fun (e : Bool) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (δ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (R' e p (δ p)) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (δ p) v)
    (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
      ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e i p)) (F s) = F (g i p s)) →
    (∀ e, ∀ p ∈ U e, ∃ F, Fits e p F ∧ ∀ s, F s = ASDReference.endCoefficient E e p s) ∧
      (∀ i : ℕ,
        let j₀ := N (Φ i) - L (Φ i) - 3
        let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
        let q := fun s : ℝ =>
          (∑ l ∈ Finset.range (L (Φ i)), θ (s - ((j₀ : ℝ) + (l : ℝ)) + 3)) / (L (Φ i) : ℝ)
        let h := fun p : P => actualCompletedHeight disk p.val
        let c := (N (Φ i) : ℝ) - 29 / 8
        ∀ p : P, c < h p →
          ∃ (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (w : Quaternion ℝ) (Y : Matrix2),
            let v := (1 - q (h p)) • w + q (h p) • (1 : Quaternion ℝ)
            let y := ‖v‖⁻¹ • v
            (∀ s, F (g i p s) = op Y (F s)) ∧
            Y 0 0 = ⟨y.re, y.imI⟩ ∧ Y 0 1 = ⟨y.imJ, y.imK⟩ ∧
            Y 1 0 = -star (Y 0 1) ∧ Y 1 1 = star (Y 0 0)) ∧
    ∀ (e : Bool) (ι t₀ : ℕ → ℕ), (∀ n, aBase + 2 ≤ t₀ n) →
      ∀ n, ∀ p ∈ U e, (t₀ n : ℝ) - 1 < h p → h p < (t₀ n : ℝ) + 2 →
        ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e (ι n) p)) (F s) = F (g (ι n) p s) := one_high_gauge_reading_covers_the_whole_tail_and_every_landing_strip.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneHighGaugeReadingCoversTheWholeTailAndEveryLandingStrip
