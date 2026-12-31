import KnotHolonomy.ProofExecution20261113.OriginalTheUncutUnitRowForcesSpecialUnitarityOnTheWholeChosenWindow
import KnotHolonomy.ProofExecution20261113.OriginalOneBoundedSeamNeverSeesTheMovingClockInTheLimit

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 195000
set_option maxHeartbeats 1950000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter MeasureTheory Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open CovariantSobolev CobordismPerturbations
open OriginalASDEndHigherGraphAndPhysicalDecay
open KnotHolonomy.Family.KnotComplement
open OriginalTheUncutUnitRowForcesSpecialUnitarityOnTheWholeChosenWindow
open private cutoffAverageVanishes from
  KnotHolonomy.ProofExecution20261113.OriginalOneBoundedSeamNeverSeesTheMovingClockInTheLimit

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryLateMovingRowIsSpecialUnitaryOnTheSameBoundedSeam

universe u

theorem every_late_moving_row_is_special_unitary_on_the_same_bounded_seam :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    let X := Model 4
    S.GeometryConditions → 0 < ν →
    ∀ c₀ : ∀ e, NativeEndCylinder Knot e ≃ₜ ↥(U e),
    (∀ e, ActualUncutEndRead S e (c₀ e)) →
    ∀ θ : ∀ e, P → ℝ × EndBase Knot e,
    (∀ e x, θ e (c₀ e x).val = endTimeProduct Knot e x) →
    let σ := fun (e : Bool) (y : EndBase Knot e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
    let χend := fun (e : Bool) (p : P) => ((θ e p).1, σ e (θ e p).2)
    ∀ (aBase : ℕ) (N Φ : ℕ → ℕ), 1 ≤ aBase → (∀ i, aBase ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
    StrictMono Φ →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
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
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let W := fun (e : Bool) (i : ℕ) (p : P) => ‖w e i p‖⁻¹ • w e i p
    let enc := fun e (p : ℝ × EndBase Knot e) => J₀.symm (p.1, σ e p.2)
    (∀ e, ∀ i,
      let Q := q (Φ i)
      let H := fun t y => (1 - Q t) • (ε e • g' e (aBase, Φ i) (enc e (t, y))) + Q t • (1 : Quaternion ℝ)
      let p := fun t y => ‖H t y‖⁻¹ • H t y
      ContDiff ℝ ∞ Q ∧
      (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : EndBase Knot e,
        5 / 32 ≤ ‖H t y‖ ^ 2 ∧ ‖H t y‖ ≤ 2 ∧ ‖p t y‖ = 1)) →
    ∀ O : Set X, IsOpen O → O ⊆ Metric.ball (0 : X) 1 →
    ∀ (Z : ℕ → X → Matrix2) (c : ℕ → ℕ), StrictMono c →
    (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z n)) →
    ∀ Rel : X → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop,
    (∀ᵐ z ∂(volume : Measure X).restrict O, ∃ p F, Rel z p F) →
    ∀ B : ℝ,
    (∀ n, ∀ z ∈ O, ∀ p F, Rel z p F →
      ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧ h p < B ∧
        ∀ s, ASDReference.endCoefficient E e p (F.symm (op (Z n z) (F s))) =
          op (ρ₀ (W e (c n) p)) (ASDReference.endCoefficient E e p s)) →
    ∀ᶠ n in atTop, ∀ z ∈ O, Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P E op h U X hg hν c₀ hc₀ θ hθ σ χend aBase N Φ _ha _hΦ hN hmono
    ρ₀ hρ ε g' J₀ w L j₀ θcut q ψ₀ hψ W enc hsafe O ho hb Z c hc hZ Rel hae B hraw
  have hνR : 0 < (ν : ℝ) := by exact_mod_cast hν
  have hclock : ∀ e, ∀ p ∈ U e, h p = (χend e p).1 := by
    intro e p hp
    have hpoints :=
      (OriginalEveryActualShiftUsesTheSameFourClockDifferentials.every_actual_shift_uses_the_same_four_clock_differentials
        S hνR e (c₀ e) (hc₀ e) (θ e) (hθ e) hg).2.2.2.2.1
    obtain ⟨_, ht, hq, _⟩ := hpoints p hp
    exact (congrArg h hq).trans (actualCompletedHeight_openEnd disk e
      ((θ e p).2.val, ⟨(θ e p).1, ht⟩))

  obtain ⟨r₀, hr₀⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop r₀] with n hn
  refine the_uncut_unit_row_forces_special_unitarity_on_the_whole_chosen_window
    S hg ρ₀ hρ ψ₀ hψ O ho hb (Z n) (hZ n) Rel hae aBase (fun e p => w e (c n) p) ?_
  intro z hz p F hf
  obtain ⟨e, hp, hh, hB, hs⟩ := hraw n z hz p F hf
  refine ⟨e, hp, hh, ?_, hs⟩
  have hidx : r₀ ≤ j₀ (Φ (c n)) := by
    refine Nat.le_trans hn (Nat.le_trans (hc.id_le n) (Nat.le_trans (hmono.id_le (c n)) ?_))
    have hbound := hN (Φ (c n))
    change Φ (c n) ≤ N (Φ (c n)) - (Φ (c n) + 1) - 3
    omega
  have hreal : (r₀ : ℝ) ≤ (j₀ (Φ (c n)) : ℝ) := by exact_mod_cast hidx
  have ht : (χend e p).1 ≤ (j₀ (Φ (c n)) : ℝ) + 1/8 := by
    rw [← hclock e p hp]
    linarith only [hB, hr₀, hreal]
  have hq : q (Φ (c n)) (χend e p).1 = 0 :=
    cutoffAverageVanishes (L (Φ (c n))) (j₀ (Φ (c n))) _ ht
  have ht₀ : (aBase : ℝ) + 1 ≤ (θ e p).1 := hh.trans_eq (hclock e p hp)
  have hlow : 5 / 32 ≤ ‖(1 - q (Φ (c n)) (χend e p).1) • w e (c n) p +
      q (Φ (c n)) (χend e p).1 • (1 : Quaternion ℝ)‖ ^ 2 :=
    ((hsafe e (c n)).2 (θ e p).1 ht₀ (θ e p).2).1
  rw [hq, sub_zero, one_smul, zero_smul, add_zero] at hlow
  exact lt_of_le_of_ne (norm_nonneg _) (by
    intro he
    rw [← he] at hlow
    norm_num at hlow)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    let X := Model 4
    S.GeometryConditions → 0 < ν →
    ∀ c₀ : ∀ e, NativeEndCylinder Knot e ≃ₜ ↥(U e),
    (∀ e, ActualUncutEndRead S e (c₀ e)) →
    ∀ θ : ∀ e, P → ℝ × EndBase Knot e,
    (∀ e x, θ e (c₀ e x).val = endTimeProduct Knot e x) →
    let σ := fun (e : Bool) (y : EndBase Knot e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
    let χend := fun (e : Bool) (p : P) => ((θ e p).1, σ e (θ e p).2)
    ∀ (aBase : ℕ) (N Φ : ℕ → ℕ), 1 ≤ aBase → (∀ i, aBase ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
    StrictMono Φ →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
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
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let W := fun (e : Bool) (i : ℕ) (p : P) => ‖w e i p‖⁻¹ • w e i p
    let enc := fun e (p : ℝ × EndBase Knot e) => J₀.symm (p.1, σ e p.2)
    (∀ e, ∀ i,
      let Q := q (Φ i)
      let H := fun t y => (1 - Q t) • (ε e • g' e (aBase, Φ i) (enc e (t, y))) + Q t • (1 : Quaternion ℝ)
      let p := fun t y => ‖H t y‖⁻¹ • H t y
      ContDiff ℝ ∞ Q ∧
      (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : EndBase Knot e,
        5 / 32 ≤ ‖H t y‖ ^ 2 ∧ ‖H t y‖ ≤ 2 ∧ ‖p t y‖ = 1)) →
    ∀ O : Set X, IsOpen O → O ⊆ Metric.ball (0 : X) 1 →
    ∀ (Z : ℕ → X → Matrix2) (c : ℕ → ℕ), StrictMono c →
    (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z n)) →
    ∀ Rel : X → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop,
    (∀ᵐ z ∂(volume : Measure X).restrict O, ∃ p F, Rel z p F) →
    ∀ B : ℝ,
    (∀ n, ∀ z ∈ O, ∀ p F, Rel z p F →
      ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧ h p < B ∧
        ∀ s, ASDReference.endCoefficient E e p (F.symm (op (Z n z) (F s))) =
          op (ρ₀ (W e (c n) p)) (ASDReference.endCoefficient E e p s)) →
    ∀ᶠ n in atTop, ∀ z ∈ O, Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := every_late_moving_row_is_special_unitary_on_the_same_bounded_seam.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryLateMovingRowIsSpecialUnitaryOnTheSameBoundedSeam
