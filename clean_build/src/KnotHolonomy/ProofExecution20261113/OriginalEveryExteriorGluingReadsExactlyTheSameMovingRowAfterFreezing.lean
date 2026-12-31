import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalEndFamilyBecomesExactlyTrivialBeyondEachFrozenClock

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
open OriginalThePhysicalEndFamilyBecomesExactlyTrivialBeyondEachFrozenClock

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryExteriorGluingReadsExactlyTheSameMovingRowAfterFreezing

universe u

theorem every_exterior_gluing_reads_exactly_the_same_moving_row_after_freezing :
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
        g m p = ContinuousLinearEquiv.refl ℂ _) ∧
      ∀ (b m : ℕ) (H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
        (∀ n p, (b : ℝ) ≤ h p → H n p = (g (m+n) p).trans (g m p).symm) →
        let aRead := max (max aBase b) (N (Φ m)) + 1
        aBase ≤ aRead ∧
        (∀ n p, (aRead : ℝ) ≤ h p → H n p = g (m+n) p) ∧
        (∀ e n, ∀ p ∈ U e, (aRead : ℝ) + 1 ≤ h p →
          ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e (m+n) p)) (F s) = F (H n p s)) := by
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
  obtain ⟨g, hread, hbelow, hHerm, hDet, hsymm, htriv⟩ :=
    the_physical_end_family_becomes_exactly_trivial_beyond_each_frozen_clock
      S hG hν c hc θ hθ aBase N Φ hΦ hN ρ₀ hρ ψ₀ hψ ε g' J₀ hunit gcore
      hcoreHerm hcoreDet
  refine ⟨g, hread, hbelow, hHerm, hDet, hsymm, htriv, ?_⟩
  intro b m H hH aRead
  have ha : aBase + 1 ≤ aRead :=
    Nat.add_le_add_right ((le_max_left aBase b).trans (le_max_left (max aBase b) (N (Φ m)))) 1
  have hb : b + 1 ≤ aRead :=
    Nat.add_le_add_right ((le_max_right aBase b).trans (le_max_left (max aBase b) (N (Φ m)))) 1
  have hcN : N (Φ m) + 1 ≤ aRead :=
    Nat.add_le_add_right (le_max_right (max aBase b) (N (Φ m))) 1
  have ha' : (aBase : ℝ) + 1 ≤ (aRead : ℝ) := by exact_mod_cast ha
  have hb' : (b : ℝ) + 1 ≤ (aRead : ℝ) := by exact_mod_cast hb
  have hcN' : (N (Φ m) : ℝ) + 1 ≤ (aRead : ℝ) := by exact_mod_cast hcN
  have heq (n : ℕ) (p : P) (hp : (aRead : ℝ) ≤ h p) :
      H n p = g (m+n) p := by
    have hbp : (b : ℝ) ≤ h p := by linarith only [hb', hp]
    apply ContinuousLinearEquiv.ext
    funext s
    simp only [hH n p hbp, htriv m p (hcN'.trans hp) (ha'.trans hp),
      ContinuousLinearEquiv.trans_apply]
    rfl
  refine ⟨(Nat.le_succ aBase).trans ha, heq, ?_⟩
  intro e n p hu hp F hF s
  have hreadp : (aRead : ℝ) ≤ h p := by linarith only [hp]
  rw [heq n p hreadp]
  exact hread e (m+n) p hu (ha'.trans hreadp) F hF s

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
        g m p = ContinuousLinearEquiv.refl ℂ _) ∧
      ∀ (b m : ℕ) (H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
        (∀ n p, (b : ℝ) ≤ h p → H n p = (g (m+n) p).trans (g m p).symm) →
        let aRead := max (max aBase b) (N (Φ m)) + 1
        aBase ≤ aRead ∧
        (∀ n p, (aRead : ℝ) ≤ h p → H n p = g (m+n) p) ∧
        (∀ e n, ∀ p ∈ U e, (aRead : ℝ) + 1 ≤ h p →
          ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e (m+n) p)) (F s) = F (H n p s)) := every_exterior_gluing_reads_exactly_the_same_moving_row_after_freezing.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryExteriorGluingReadsExactlyTheSameMovingRowAfterFreezing
