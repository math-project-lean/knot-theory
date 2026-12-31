import KnotHolonomy.ProofExecution20261113.OriginalTheSameHighReadIsTheNormalizedShiftedClockRamp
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
open OriginalTheSameHighReadIsTheNormalizedShiftedClockRamp OriginalEveryActualShiftUsesTheSameFourClockDifferentials
open Pro002Resume.OriginalEndMapDerivative Pro002Resume.OriginalEndJointNativeDirections

open private high_end from KnotHolonomy.ProofExecution20261113.OriginalOnTheActualIdentityTailTheFullQuaternionReadIsAutomatic

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryBoundedBandEventuallyReadsOnlyTheUncutUnitRow

universe u


private theorem eventually_past_band (N Φ : ℕ → ℕ)
    (hN : ∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n)
    (hmono : StrictMono Φ) (b : ℝ) :
    ∀ᶠ i in atTop, b ≤ ((N (Φ i) - (Φ i + 1) - 3 : ℕ) : ℝ) + 1/8 := by
  obtain ⟨m, hm⟩ := exists_nat_gt b
  filter_upwards [hmono.tendsto_atTop.eventually (eventually_ge_atTop m)] with i hi
  have hj : m ≤ N (Φ i) - (Φ i + 1) - 3 := by
    have hlarge := hN (Φ i)
    omega
  have hcast : (m : ℝ) ≤ ((N (Φ i) - (Φ i + 1) - 3 : ℕ) : ℝ) := by
    exact_mod_cast hj
  linarith only [hcast, hm]

private theorem uncut_value (w : Quaternion ℝ) (t : ℝ) (ht : t = 0) :
    let v := (1 - t) • w + t • (1 : Quaternion ℝ)
    ‖v‖⁻¹ • v = ‖w‖⁻¹ • w := by
  subst t
  simp

theorem every_bounded_band_eventually_reads_only_the_uncut_unit_row :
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
    1 ≤ aBase → StrictMono Φ →
    (∀ i t, t ≤ (j₀ (Φ i) : ℝ) + 1/8 → q (Φ i) t = 0) →
    let W := fun (e : Bool) (i : ℕ) (p : P) => ‖w e i p‖⁻¹ • w e i p
    let Reads := fun (g₀ : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
        (i : ℕ) (e : Bool) (p : P) =>
      ∀ s, op (ρ₀ (W e i p)) (ASDReference.endCoefficient E e p s) =
        ASDReference.endCoefficient E e p (g₀ i p s)
    (∀ p : P, (aBase : ℝ) + 1 ≤ h p → ∃ e, p ∈ U e) ∧
    ∀ b : ℝ, ∀ᶠ i in atTop, b ≤ (j₀ (Φ i) : ℝ) + 1/8 ∧
      ∀ e, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p → h p < b →
        Y e i p = W e i p ∧ Reads g i e p ∧
        ∀ g₀, Reads g₀ i e p ↔ g₀ i p = g i p := by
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
    ε g' J₀ w L j₀ θcut q Y Fits hread ha hmono hzero W Reads
  have hclock : ∀ e, ∀ p ∈ U e, h p = (χend e p).1 := by
    intro e p hp
    have hpoints :=
      (every_actual_shift_uses_the_same_four_clock_differentials
        S hν e (c e) (hc e) (θ e) (hθ e) hG).2.2.2.2.1
    obtain ⟨_, ht, hq, _⟩ := hpoints p hp
    exact (congrArg h hq).trans (actualCompletedHeight_openEnd disk e
      ((θ e p).2.val, ⟨(θ e p).1, ht⟩))

  have frames :=
    (the_same_high_read_is_the_normalized_shifted_clock_ramp
      S hG hν c hc θ hθ aBase N Φ hΦ hN g ρ₀ hρ ε g' J₀ hread).1
  constructor
  · intro p hp
    have ha' : (1 : ℝ) ≤ (aBase : ℝ) := by exact_mod_cast ha
    have hhigh : 1 < h p := by linarith only [ha', hp]
    obtain ⟨e, z, ht, hz⟩ := high_end G p hhigh
    exact ⟨e, z, ht, hz⟩
  intro b
  filter_upwards [eventually_past_band N Φ hN hmono b] with i hb
  refine ⟨hb, ?_⟩
  intro e p hp hlo hhi
  have ht : (χend e p).1 ≤ (j₀ (Φ i) : ℝ) + 1/8 :=
    (hclock e p hp).symm.le.trans (hhi.le.trans hb)
  have hy : Y e i p = W e i p :=
    uncut_value (w e i p) _ (hzero i _ ht)
  obtain ⟨F, hfit, hcoeff⟩ := frames e p hp
  have hg : Reads g i e p := by
    intro s
    rw [← hcoeff s, ← hcoeff (g i p s), ← hy]
    exact hread e i p hp hlo F hfit s
  refine ⟨hy, hg, ?_⟩
  intro g₀
  constructor
  · intro hg₀
    apply ContinuousLinearEquiv.ext
    funext s
    apply F.injective
    rw [hcoeff, hcoeff]
    exact (hg₀ s).symm.trans (hg s)
  · intro heq s
    rw [heq]
    exact hg s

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
    1 ≤ aBase → StrictMono Φ →
    (∀ i t, t ≤ (j₀ (Φ i) : ℝ) + 1/8 → q (Φ i) t = 0) →
    let W := fun (e : Bool) (i : ℕ) (p : P) => ‖w e i p‖⁻¹ • w e i p
    let Reads := fun (g₀ : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
        (i : ℕ) (e : Bool) (p : P) =>
      ∀ s, op (ρ₀ (W e i p)) (ASDReference.endCoefficient E e p s) =
        ASDReference.endCoefficient E e p (g₀ i p s)
    (∀ p : P, (aBase : ℝ) + 1 ≤ h p → ∃ e, p ∈ U e) ∧
    ∀ b : ℝ, ∀ᶠ i in atTop, b ≤ (j₀ (Φ i) : ℝ) + 1/8 ∧
      ∀ e, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p → h p < b →
        Y e i p = W e i p ∧ Reads g i e p ∧
        ∀ g₀, Reads g₀ i e p ↔ g₀ i p = g i p := every_bounded_band_eventually_reads_only_the_uncut_unit_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryBoundedBandEventuallyReadsOnlyTheUncutUnitRow
