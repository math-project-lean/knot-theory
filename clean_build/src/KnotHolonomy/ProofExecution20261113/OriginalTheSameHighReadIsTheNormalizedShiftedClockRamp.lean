import KnotHolonomy.ProofExecution20261113.OriginalOneHighGaugeReadingCoversTheWholeTailAndEveryLandingStrip
import KnotHolonomy.ProofExecution20261113.OriginalEveryActualShiftUsesTheSameFourClockDifferentials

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
open scoped EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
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
open OriginalOneHighGaugeReadingCoversTheWholeTailAndEveryLandingStrip OriginalEveryActualShiftUsesTheSameFourClockDifferentials
open Pro002Resume.OriginalEndMapDerivative Pro002Resume.OriginalEndJointNativeDirections

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameHighReadIsTheNormalizedShiftedClockRamp

universe u

theorem the_same_high_read_is_the_normalized_shifted_clock_ramp :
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
    0 < (ν : ℝ) →
    ∀ c : ∀ e, NativeEndCylinder Knot e ≃ₜ ↥(U e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : ∀ e, P → ℝ × EndBase Knot e,
    (∀ e x, θ e (c e x).val = endTimeProduct Knot e x) →
    let σ := fun (e : Bool) (y : EndBase Knot e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
    let χend := fun (e : Bool) (p : P) => ((θ e p).1, σ e (θ e p).2)
    ∀ (aBase : ℕ) (N Φ : ℕ → ℕ), (∀ i, aBase ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
    ∀ (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ (ε : Bool → ℝ) (g' : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (J₀ : Model 4 ≃L[ℝ] (ℝ × Model 3)),
    let w := fun (e : Bool) (i : ℕ) (p : P) =>
      ε e • g' e (aBase, Φ i) (J₀.symm (χend e p))
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θcut := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θcut (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    let Y := fun (e : Bool) (i : ℕ) (p : P) =>
      let t := q (Φ i) (χend e p).1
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
  intro op h U R' hG hν c hc θ hθ σ χend aBase N Φ hΦ hN g ρ₀ hρ
    ε g' J₀ w L j₀ θcut q Y Fits hread
  have hclock : ∀ e, ∀ p ∈ U e, h p = (χend e p).1 := by
    intro e p hp
    have hpoints :=
      (every_actual_shift_uses_the_same_four_clock_differentials
        S hν e (c e) (hc e) (θ e) (hθ e) hG).2.2.2.2.1
    obtain ⟨_, ht, hq, _⟩ := hpoints p hp
    exact (congrArg h hq).trans (actualCompletedHeight_openEnd disk e
      ((θ e p).2.val, ⟨(θ e p).1, ht⟩))
  let Yh := fun (e : Bool) (i : ℕ) (p : P) =>
    let t := q (Φ i) (h p)
    let v := (1 - t) • w e i p + t • (1 : Quaternion ℝ)
    ‖v‖⁻¹ • v
  have hy : ∀ e i, ∀ p ∈ U e, Yh e i p = Y e i p := by
    intro e i p hp
    let normalize := fun (s : ℝ) =>
      let t := q (Φ i) s
      let v := (1 - t) • w e i p + t • (1 : Quaternion ℝ)
      ‖v‖⁻¹ • v
    exact congrArg normalize (hclock e p hp)
  have hphysical : ∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
      ∀ F, Fits e p F → ∀ s, op (ρ₀ (Yh e i p)) (F s) = F (g i p s) := by
    intro e i p hp hb F hF s
    rw [hy e i p hp]
    exact hread e i p hp hb F hF s
  obtain ⟨frames, tail, land⟩ :=
    one_high_gauge_reading_covers_the_whole_tail_and_every_landing_strip
      S hG aBase N Φ hΦ hN g ρ₀ hρ w hphysical
  refine ⟨frames, tail, ?_⟩
  intro e ι t₀ ht n p hp hlo hhi F hF s
  rw [← hy e (ι n) p hp]
  exact land e ι t₀ ht n p hp hlo hhi F hF s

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
    0 < (ν : ℝ) →
    ∀ c : ∀ e, NativeEndCylinder Knot e ≃ₜ ↥(U e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : ∀ e, P → ℝ × EndBase Knot e,
    (∀ e x, θ e (c e x).val = endTimeProduct Knot e x) →
    let σ := fun (e : Bool) (y : EndBase Knot e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
    let χend := fun (e : Bool) (p : P) => ((θ e p).1, σ e (θ e p).2)
    ∀ (aBase : ℕ) (N Φ : ℕ → ℕ), (∀ i, aBase ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
    ∀ (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ (ε : Bool → ℝ) (g' : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (J₀ : Model 4 ≃L[ℝ] (ℝ × Model 3)),
    let w := fun (e : Bool) (i : ℕ) (p : P) =>
      ε e • g' e (aBase, Φ i) (J₀.symm (χend e p))
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θcut := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θcut (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    let Y := fun (e : Bool) (i : ℕ) (p : P) =>
      let t := q (Φ i) (χend e p).1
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
        ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e (ι n) p)) (F s) = F (g (ι n) p s) := the_same_high_read_is_the_normalized_shifted_clock_ramp.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameHighReadIsTheNormalizedShiftedClockRamp
