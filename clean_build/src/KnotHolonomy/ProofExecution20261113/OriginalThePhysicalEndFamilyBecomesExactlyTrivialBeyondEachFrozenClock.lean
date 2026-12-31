import KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreMapAndBothHighUnitRowsHaveOneFiberAction
import KnotHolonomy.ProofExecution20261113.OriginalTheSameHighReadIsTheNormalizedShiftedClockRamp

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
open OriginalASDEndHigherGraphAndPhysicalDecay
open scoped EuclideanSpace
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalEveryActualShiftUsesTheSameFourClockDifferentials
open TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
open OriginalTheSameCoreMapAndBothHighUnitRowsHaveOneFiberAction
open OriginalTheSameHighReadIsTheNormalizedShiftedClockRamp

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalEndFamilyBecomesExactlyTrivialBeyondEachFrozenClock

universe u

private theorem frozen_ramp (n b : ℕ)
    (hb : n + (n+1) + 12 + (n+1)^6 ≤ b)
    (t : ℝ) (ht : (b : ℝ) + 1 ≤ t) :
    let L := n + 1
    let j := b - L - 3
    (∑ k ∈ Finset.range L,
      tailCutoff (25 / 2) (4 * (t - ((j : ℝ) + (k : ℝ)) + 3))) / (L : ℝ) = 1 := by
  intro L j
  have hsum :
      (∑ k ∈ Finset.range L,
        tailCutoff (25 / 2) (4 * (t - ((j : ℝ) + (k : ℝ)) + 3))) =
      ∑ _k ∈ Finset.range L, (1 : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkL : k < L := Finset.mem_range.mp hk
    have hj : j + k ≤ b := by
      change n + 1 > k at hkL
      change b - (n + 1) - 3 + k ≤ b
      omega
    have hj' : (j : ℝ) + (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hj
    apply tailCutoff_one
    linarith only [ht, hj']
  have hL : 0 < (L : ℝ) := by
    have hpos : 0 < L := Nat.succ_pos n
    exact_mod_cast hpos
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    div_self hL.ne']

private theorem frozen_matrix (t : ℝ) (ht : t = 1)
    (w : Quaternion ℝ) (A : Matrix2) :
    let v := (1 - t) • w + t • (1 : Quaternion ℝ)
    let y := ‖v‖⁻¹ • v
    (A 0 0 = ⟨y.re, y.imI⟩ ∧ A 0 1 = ⟨y.imJ, y.imK⟩ ∧
      A 1 0 = -star (A 0 1) ∧ A 1 1 = star (A 0 0)) → A = 1 := by
  intro v y h
  have hy : y = 1 := by simp [y, v, ht]
  rw [hy] at h
  obtain ⟨h00, h01, h10, h11⟩ := h
  have a : A 0 0 = 1 := h00
  have b : A 0 1 = 0 := h01
  have c : A 1 0 = 0 := by rw [h10, b, star_zero, neg_zero]
  have d : A 1 1 = 1 := by rw [h11, a, star_one]
  ext i j : 1
  fin_cases i <;> fin_cases j
  · exact a
  · exact b
  · exact c
  · exact d

theorem the_physical_end_family_becomes_exactly_trivial_beyond_each_frozen_clock :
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
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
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
    (∀ (e : Bool) (i : ℕ),
      let Q := q (Φ i)
      let V := fun (t : ℝ) (y : EndBase Knot e) =>
        (1 - Q t) • (ε e • g' e (aBase, Φ i) (J₀.symm (t, σ e y))) + Q t • (1 : Quaternion ℝ)
      let p := fun t y => ‖V t y‖⁻¹ • V t y
      ∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : EndBase Knot e, ‖p t y‖ = 1) →
    ∀ gcore : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
    (∀ i p v w, E.Hermitian p (gcore i p v) (gcore i p w) = E.Hermitian p v w) →
    (∀ i p v w, E.Determinant p (gcore i p v) (gcore i p w) = E.Determinant p v w) →
    ∃ g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e i p)) (F s) = F (g i p s)) ∧
      (∀ i p, h p < (aBase : ℝ) + 1 ∨ (p ∉ U true ∧ p ∉ U false) →
        g i p = gcore i p) ∧
      (∀ i p v w, E.Hermitian p (g i p v) (g i p w) = E.Hermitian p v w) ∧
      (∀ i p v w, E.Determinant p (g i p v) (g i p w) = E.Determinant p v w) ∧
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ∀ F, Fits e p F → ∀ s, op (star (ρ₀ (Y e i p))) (F s) = F ((g i p).symm s)) ∧
      (∀ m p, (N (Φ m) : ℝ) + 1 ≤ h p → (aBase : ℝ) + 1 ≤ h p →
        g m p = ContinuousLinearEquiv.refl ℂ _) := by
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
  intro op h U R' hG hν c hc θ hθ σ χend aBase N Φ hΦ hN ρ₀ hρ ψ₀ hψ
    ε g' J₀ w L j₀ θcut q Y Fits hunit gcore hcoreHerm hcoreDet
  obtain ⟨g, hread, hbelow, hHerm, hDet, hsymm, _⟩ :=
    the_same_core_map_and_both_high_unit_rows_have_one_fiber_action
      S hG hν c hc θ hθ aBase N Φ hΦ hN ρ₀ hρ ψ₀ hψ ε g' J₀ hunit gcore
  have preserve (i : ℕ) (p : P) :
      (∀ v w, E.Hermitian p (g i p v) (g i p w) = E.Hermitian p v w) ∧
      (∀ v w, E.Determinant p (g i p v) (g i p w) = E.Determinant p v w) := by
    by_cases hb : (aBase : ℝ) + 1 ≤ h p
    · by_cases hu : ∃ e, p ∈ U e
      · obtain ⟨e, hp⟩ := hu
        exact ⟨hHerm e i p hp hb, hDet e i p hp hb⟩
      · have hoff : p ∉ U true ∧ p ∉ U false :=
          ⟨fun ht => hu ⟨true, ht⟩, fun hf => hu ⟨false, hf⟩⟩
        rw [hbelow i p (.inr hoff)]
        exact ⟨hcoreHerm i p, hcoreDet i p⟩
    · rw [hbelow i p (.inl (lt_of_not_ge hb))]
      exact ⟨hcoreHerm i p, hcoreDet i p⟩
  refine ⟨g, hread, hbelow, fun i p => (preserve i p).1,
    fun i p => (preserve i p).2, hsymm, ?_⟩
  intro m p hp _hb
  have tail :=
    (the_same_high_read_is_the_normalized_shifted_clock_ramp
      S hG hν c hc θ hθ aBase N Φ hΦ hN g ρ₀ hρ ε g' J₀ hread).2.1
  have hstrip : (N (Φ m) : ℝ) - 29 / 8 < h p := by linarith only [hp]
  obtain ⟨F, z, A, hact, hentries⟩ := tail m p hstrip
  have hone : q (Φ m) (h p) = 1 :=
    frozen_ramp (Φ m) (N (Φ m)) (hN (Φ m)) (h p) hp
  have hA := frozen_matrix (q (Φ m) (h p)) hone z A hentries
  apply ContinuousLinearEquiv.ext
  funext s
  apply F.injective
  calc
    F (g m p s) = op A (F s) := hact s
    _ = F s := by
      rw [hA]
      exact congrArg (fun T : SU2Model →L[ℂ] SU2Model => T (F s)) (map_one op)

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
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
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
    (∀ (e : Bool) (i : ℕ),
      let Q := q (Φ i)
      let V := fun (t : ℝ) (y : EndBase Knot e) =>
        (1 - Q t) • (ε e • g' e (aBase, Φ i) (J₀.symm (t, σ e y))) + Q t • (1 : Quaternion ℝ)
      let p := fun t y => ‖V t y‖⁻¹ • V t y
      ∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : EndBase Knot e, ‖p t y‖ = 1) →
    ∀ gcore : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
    (∀ i p v w, E.Hermitian p (gcore i p v) (gcore i p w) = E.Hermitian p v w) →
    (∀ i p v w, E.Determinant p (gcore i p v) (gcore i p w) = E.Determinant p v w) →
    ∃ g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e i p)) (F s) = F (g i p s)) ∧
      (∀ i p, h p < (aBase : ℝ) + 1 ∨ (p ∉ U true ∧ p ∉ U false) →
        g i p = gcore i p) ∧
      (∀ i p v w, E.Hermitian p (g i p v) (g i p w) = E.Hermitian p v w) ∧
      (∀ i p v w, E.Determinant p (g i p v) (g i p w) = E.Determinant p v w) ∧
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ∀ F, Fits e p F → ∀ s, op (star (ρ₀ (Y e i p))) (F s) = F ((g i p).symm s)) ∧
      (∀ m p, (N (Φ m) : ℝ) + 1 ≤ h p → (aBase : ℝ) + 1 ≤ h p →
        g m p = ContinuousLinearEquiv.refl ℂ _) := the_physical_end_family_becomes_exactly_trivial_beyond_each_frozen_clock.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalEndFamilyBecomesExactlyTrivialBeyondEachFrozenClock
