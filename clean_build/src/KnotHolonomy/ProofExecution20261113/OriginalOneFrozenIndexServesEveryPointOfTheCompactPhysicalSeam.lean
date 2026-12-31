import KnotHolonomy.ProofExecution20261113.OriginalOneGlobalFiberMapReadsBothLateGaugeRatiosOnEveryMovingWindow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 176000
set_option maxHeartbeats 1060000000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000

open Set Filter
open scoped _root_.Topology ContDiff Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open scoped Manifold InnerProductSpace
open OriginalOneGlobalFiberMapReadsBothLateGaugeRatiosOnEveryMovingWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFrozenIndexServesEveryPointOfTheCompactPhysicalSeam

universe u

theorem one_frozen_index_serves_every_point_of_the_compact_physical_seam :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G),
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    ∀ (F G₁ : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p x y, E.Hermitian p (F n p x) (F n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (F n p x) (F n p y) = E.Determinant p x y) →
    (∀ n p x y, E.Hermitian p (G₁ n p x) (G₁ n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (G₁ n p x) (G₁ n p y) = E.Determinant p x y) →
    ∀ a : P → ℝ,
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let f := fun (m n : ℕ) (p : P) => (F (m+n) p).trans (F m p).symm
    let h := fun (m n : ℕ) (p : P) => (G₁ (m+n) p).trans (G₁ m p).symm
    ∃ H : ℕ → ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ m n p v w, E.Hermitian p (H m n p v) (H m n p w) = E.Hermitian p v w) ∧
      (∀ m n p v w, E.Determinant p (H m n p v) (H m n p w) = E.Determinant p v w) ∧
      (∀ m n p, a p = 0 → H m n p = f m n p) ∧
      (∀ m n p, a p = 1 → H m n p = h m n p) ∧
      (∀ m p, H m 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
      let Ambient := Completion.Ambient disk
      ∀ C : Set Ambient, IsCompact C →
      ∀ good : (ℕ → ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) → ℕ → Ambient → Prop,
      (∀ x ∈ C, ∃ D : Set Ambient, IsOpen D ∧ x ∈ D ∧
        ∃ (O : Set V) (Y Z : ℕ → V → Matrix2) (w : V → ℝ)
          (Rel : V → (p : P) → (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop),
          IsOpen O ∧ O ⊆ Metric.ball (0 : V) 1 ∧
          (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
            Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          let T := fun n z => Z n z * star (Y n z)
          (∀ z ∈ O, StrongWithRowsAt 3 z T) ∧
          ContDiffOn ℝ ∞ w O ∧ (∀ z ∈ O, w z ∈ Icc (0 : ℝ) 1) ∧
          (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ O,
            ‖T n z * star (T m z) - 1‖ < ε) ∧
          (∀ z ∈ O, ∀ p A, Rel z p A → w z = a p ∧
            ∀ n v, op (Y n z) (A v) = A (F n p v) ∧
              op (Z n z) (A v) = A (G₁ n p v)) ∧
          ∀ m : ℕ,
            let Q := fun n z => (1 - w z) • (star (Y m z) * Y (m+n) z) +
              w z • (star (Z m z) * Z (m+n) z)
            let G := fun n z => (Real.sqrt (Q n z).det.re)⁻¹ • Q n z
            let B := fun n z => G n z * star (Y (m+n) z)
            ((∀ z ∈ O, StrongWithRowsAt 3 z B) ∧
              (∀ n, ∀ z ∈ O, B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
              (∀ n, ∀ z ∈ O, ∀ p A, Rel z p A → ∀ v,
                op (B n z) (A (F (m+n) p v)) = A (H m n p v))) →
            ∀ y ∈ D, good H m y) →
      ∃ N : ℕ, ∀ m ≥ N, ∀ p ∈ C, good H m p := by
  intro Knot disk G E
  let _ := G.ambientCharts
  intro P F G₁ hF₁ hF₂ hG₁ hG₂ a op f h
  obtain ⟨H, hherm, hdet, hleft, hright, hid, windows⟩ :=
    one_global_fiber_map_reads_both_late_gauge_ratios_on_every_moving_window
      E F G₁ hF₁ hF₂ hG₁ hG₂ a
  refine ⟨H, hherm, hdet, hleft, hright, hid, ?_⟩
  intro Ambient C hC good hlocal
  have near : ∀ x ∈ C, ∀ᶠ t : ℕ × Ambient in atTop ×ˢ 𝓝 x, good H t.1 t.2 := by
    intro x hx
    obtain ⟨D, hd, hxd, O, Y, Z, w, Rel, ho, hball, hu, hy,
      hs, hw, hi, hc, hrel, consume⟩ := hlocal x hx
    obtain ⟨N, _, _, late⟩ :=
      windows O ho hball Y Z w hu hy hs hw hi hc Rel hrel
    have hD : ∀ᶠ y in 𝓝 x, y ∈ D := hd.mem_nhds hxd
    refine ((eventually_ge_atTop N).prod_mk hD).mono ?_
    intro t ht
    obtain ⟨_, hgroup, hrows, _, hread, _⟩ := late t.1 ht.1
    exact consume t.1
      ⟨hrows, fun n z hz => (hgroup n z hz).2.1,
        fun n z hz p A hr v => (hread n z hz p A hr v).2.1⟩ t.2 ht.2
  have uniform : ∀ᶠ t : ℕ × Ambient in atTop ×ˢ 𝓝ˢ C, good H t.1 t.2 :=
    hC.mem_prod_nhdsSet_of_forall (l := (atTop : Filter ℕ))
      (s := {t : ℕ × Ambient | good H t.1 t.2}) near
  have tail : ∀ᶠ m in atTop, ∀ p ∈ C, good H m p :=
    uniform.curry.mono fun _ hp => hp.self_of_nhdsSet
  exact eventually_atTop.1 tail

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G),
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    ∀ (F G₁ : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p x y, E.Hermitian p (F n p x) (F n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (F n p x) (F n p y) = E.Determinant p x y) →
    (∀ n p x y, E.Hermitian p (G₁ n p x) (G₁ n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (G₁ n p x) (G₁ n p y) = E.Determinant p x y) →
    ∀ a : P → ℝ,
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let f := fun (m n : ℕ) (p : P) => (F (m+n) p).trans (F m p).symm
    let h := fun (m n : ℕ) (p : P) => (G₁ (m+n) p).trans (G₁ m p).symm
    ∃ H : ℕ → ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ m n p v w, E.Hermitian p (H m n p v) (H m n p w) = E.Hermitian p v w) ∧
      (∀ m n p v w, E.Determinant p (H m n p v) (H m n p w) = E.Determinant p v w) ∧
      (∀ m n p, a p = 0 → H m n p = f m n p) ∧
      (∀ m n p, a p = 1 → H m n p = h m n p) ∧
      (∀ m p, H m 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
      let Ambient := Completion.Ambient disk
      ∀ C : Set Ambient, IsCompact C →
      ∀ good : (ℕ → ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) → ℕ → Ambient → Prop,
      (∀ x ∈ C, ∃ D : Set Ambient, IsOpen D ∧ x ∈ D ∧
        ∃ (O : Set V) (Y Z : ℕ → V → Matrix2) (w : V → ℝ)
          (Rel : V → (p : P) → (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop),
          IsOpen O ∧ O ⊆ Metric.ball (0 : V) 1 ∧
          (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
            Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          let T := fun n z => Z n z * star (Y n z)
          (∀ z ∈ O, StrongWithRowsAt 3 z T) ∧
          ContDiffOn ℝ ∞ w O ∧ (∀ z ∈ O, w z ∈ Icc (0 : ℝ) 1) ∧
          (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ O,
            ‖T n z * star (T m z) - 1‖ < ε) ∧
          (∀ z ∈ O, ∀ p A, Rel z p A → w z = a p ∧
            ∀ n v, op (Y n z) (A v) = A (F n p v) ∧
              op (Z n z) (A v) = A (G₁ n p v)) ∧
          ∀ m : ℕ,
            let Q := fun n z => (1 - w z) • (star (Y m z) * Y (m+n) z) +
              w z • (star (Z m z) * Z (m+n) z)
            let G := fun n z => (Real.sqrt (Q n z).det.re)⁻¹ • Q n z
            let B := fun n z => G n z * star (Y (m+n) z)
            ((∀ z ∈ O, StrongWithRowsAt 3 z B) ∧
              (∀ n, ∀ z ∈ O, B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
              (∀ n, ∀ z ∈ O, ∀ p A, Rel z p A → ∀ v,
                op (B n z) (A (F (m+n) p v)) = A (H m n p v))) →
            ∀ y ∈ D, good H m y) →
      ∃ N : ℕ, ∀ m ≥ N, ∀ p ∈ C, good H m p := one_frozen_index_serves_every_point_of_the_compact_physical_seam.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFrozenIndexServesEveryPointOfTheCompactPhysicalSeam
