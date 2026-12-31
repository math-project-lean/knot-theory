import KnotHolonomy.ProofExecution20261113.OriginalTheEndRowsActInEveryCompatibleReadingOnTheOriginalFiber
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
open OriginalTheEndRowsActInEveryCompatibleReadingOnTheOriginalFiber
open private actual_open_end_ranges_disjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreMapAndBothHighUnitRowsHaveOneFiberAction

universe u

theorem the_same_core_map_and_both_high_unit_rows_have_one_fiber_action :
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
    ∃ g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e i p)) (F s) = F (g i p s)) ∧
      (∀ i p, h p < (aBase : ℝ) + 1 ∨ (p ∉ U true ∧ p ∉ U false) →
        g i p = gcore i p) ∧
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ∀ v w, E.Hermitian p (g i p v) (g i p w) = E.Hermitian p v w) ∧
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ∀ v w, E.Determinant p (g i p v) (g i p w) = E.Determinant p v w) ∧
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ∀ F, Fits e p F → ∀ s, op (star (ρ₀ (Y e i p))) (F s) = F ((g i p).symm s)) ∧
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ρ₀ (Y e i p) = 1 → g i p = ContinuousLinearEquiv.refl ℂ _) := by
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
  intro op h U R' hG hν c hc θ hθ σ χend aBase N Φ _hΦ _hN ρ₀ hρ ψ₀ hψ
    ε g' J₀ w L j₀ θcut q Y Fits hunit gcore
  classical
  have hclock : ∀ e, ∀ p ∈ U e, h p = (χend e p).1 := by
    intro e p hp
    have hpoints :=
      (every_actual_shift_uses_the_same_four_clock_differentials
        S hν e (c e) (hc e) (θ e) (hθ e) hG).2.2.2.2.1
    obtain ⟨_, ht, hq, _⟩ := hpoints p hp
    exact (congrArg h hq).trans (actualCompletedHeight_openEnd disk e
      ((θ e p).2.val, ⟨(θ e p).1, ht⟩))
  have normalized (e : Bool) (i : ℕ) (p : P) (hp : p ∈ U e)
      (hb : (aBase : ℝ) + 1 ≤ h p) : ‖Y e i p‖ = 1 := by
    have ht := hb.trans_eq (hclock e p hp)
    exact hunit e i (χend e p).1 ht (θ e p).2
  obtain ⟨_, _, _, _, _, groupRead, _⟩ :=
    the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ₀ ψ₀ hρ hψ
  let V := fun (e : Bool) (i : ℕ) (p : P) =>
    if (aBase : ℝ) + 1 ≤ h p then ρ₀ (Y e i p) else 1
  have highRow (e : Bool) (i : ℕ) (p : P) (hb : (aBase : ℝ) + 1 ≤ h p) :
      V e i p = ρ₀ (Y e i p) := ite_eq_left hb
  have special (e : Bool) (i : ℕ) (p : P) (hp : p ∈ U e) :
      V e i p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    by_cases hb : (aBase : ℝ) + 1 ≤ h p
    · rw [highRow e i p hb]
      apply (groupRead (Y e i p)).mpr
      rw [Quaternion.normSq_eq_norm_mul_self, normalized e i p hp hb, one_mul]
    · have hlow : V e i p = 1 := ite_eq_right hb
      rw [hlow]
      exact (Matrix.specialUnitaryGroup (Fin 2) ℂ).one_mem
  have action := fun e =>
    the_end_rows_act_in_every_compatible_reading_on_the_original_fiber S hG e (V e) (special e)
  let f := fun e => Classical.choose (action e)
  have spec := fun e => Classical.choose_spec (action e)
  have separate (p : P) (hf : p ∈ U false) : p ∉ U true := by
    intro ht
    obtain ⟨z, _, hz⟩ := hf
    obtain ⟨w, _, hw⟩ := ht
    have hd : Disjoint (Set.range (ASDGeometry.openEndMap (d := disk) false))
        (Set.range (ASDGeometry.openEndMap (d := disk) true)) :=
      actual_open_end_ranges_disjoint disk
    have hz' : p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) false) := ⟨z, hz⟩
    exact Set.disjoint_left.mp hd hz' ⟨w, hw⟩
  let g := fun (i : ℕ) (p : P) =>
    if (aBase : ℝ) + 1 ≤ h p then
      if p ∈ U true then f true i p else
      if p ∈ U false then f false i p else gcore i p
    else gcore i p
  have high (e : Bool) (i : ℕ) (p : P) (hp : p ∈ U e)
      (hb : (aBase : ℝ) + 1 ≤ h p) : g i p = f e i p := by
    cases e
    · simp only [g, ite_eq_left hb, ite_eq_right (separate p hp), ite_eq_left hp]
    · simp only [g, ite_eq_left hb, ite_eq_left hp]
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i p hp hb F hF s
    rw [high e i p hp hb, ← highRow e i p hb]
    exact (spec e).2.2.2.1 i p hp F hF s
  · intro i p hcore
    rcases hcore with hlo | ⟨ht, hf⟩
    · exact ite_eq_right (not_le.mpr hlo)
    · by_cases hb : (aBase : ℝ) + 1 ≤ h p
      · simp only [g, ite_eq_left hb, ite_eq_right ht, ite_eq_right hf]
      · exact ite_eq_right hb
  · intro e i p hp hb
    rw [high e i p hp hb]
    exact (spec e).1 i p
  · intro e i p hp hb
    rw [high e i p hp hb]
    exact (spec e).2.1 i p
  · intro e i p hp hb F hF s
    rw [high e i p hp hb, ← highRow e i p hb]
    exact (spec e).2.2.2.2.2 i p hp F hF s
  · intro e i p hp hb hone
    rw [high e i p hp hb]
    exact (spec e).2.2.2.2.1 i p hp ((highRow e i p hb).trans hone)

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
    ∃ g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e i p)) (F s) = F (g i p s)) ∧
      (∀ i p, h p < (aBase : ℝ) + 1 ∨ (p ∉ U true ∧ p ∉ U false) →
        g i p = gcore i p) ∧
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ∀ v w, E.Hermitian p (g i p v) (g i p w) = E.Hermitian p v w) ∧
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ∀ v w, E.Determinant p (g i p v) (g i p w) = E.Determinant p v w) ∧
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ∀ F, Fits e p F → ∀ s, op (star (ρ₀ (Y e i p))) (F s) = F ((g i p).symm s)) ∧
      (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
        ρ₀ (Y e i p) = 1 → g i p = ContinuousLinearEquiv.refl ℂ _) := the_same_core_map_and_both_high_unit_rows_have_one_fiber_action.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreMapAndBothHighUnitRowsHaveOneFiberAction
