import KnotHolonomy.ProofExecution20261113.OriginalOneInterpolatedFiberMapHasEveryNormalizedTwoFrameReading
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalReferenceNormalizesBothGaugeFamilies
import KnotHolonomy.ProofExecution20261113.OriginalAllLateFrozenPairsGiveOneStrongRatioSeamWithoutExtendingAnEndGauge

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
open OriginalOneInterpolatedFiberMapHasEveryNormalizedTwoFrameReading
open OriginalTheSamePhysicalReferenceNormalizesBothGaugeFamilies
open private corrected_form corrected_identity corrected_reading from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalReferenceNormalizesBothGaugeFamilies
open OriginalAllLateFrozenPairsGiveOneStrongRatioSeamWithoutExtendingAnEndGauge

namespace KnotHolonomy.ProofExecution20261113.OriginalOneGlobalFiberMapReadsBothLateGaugeRatiosOnEveryMovingWindow

universe u

/-- Cancel the actual reference sample on the left. Both matrix inputs
are raw readings, so membership is used to form the group product. -/
private theorem ratio_reading
    {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (A : U ≃ₗᵢ[ℂ] SU2Model) (X Y : Matrix2)
    (hx : X ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hy : Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (g k : U ≃L[ℂ] U)
    (hg : ∀ v, op X (A v) = A (g v))
    (hk : ∀ v, op Y (A v) = A (k v)) :
    ∃ R : SU2, (R : Matrix2) = star X * Y ∧
      ∀ v, op (R : Matrix2) (A v) = A ((k.trans g.symm) v) := by
  let x : SU2 := ⟨X, hx⟩
  let y : SU2 := ⟨Y, hy⟩
  exact ⟨x⁻¹ * y, rfl, corrected_reading op A x y g k hg hk⟩

/-- The same physical equivalence works for all readings. No frame,
weight bound, or nondegeneracy hypothesis is used to choose it. -/
private theorem select_pair :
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
    ∀ m n : ℕ, ∃ L : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ p v w, E.Hermitian p (L p v) (L p w) = E.Hermitian p v w) ∧
      (∀ p v w, E.Determinant p (L p v) (L p w) = E.Determinant p v w) ∧
      (∀ p, a p = 0 → L p = f m n p) ∧
      (∀ p, a p = 1 → L p = h m n p) ∧
      (n = 0 → ∀ p, L p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
      ∀ (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (X Y : SU2),
        (∀ v, op (X : Matrix2) (A v) = A (f m n p v)) →
        (∀ v, op (Y : Matrix2) (A v) = A (h m n p v)) →
        let Q := (1 - a p) • (X : Matrix2) + a p • (Y : Matrix2)
        let W := (Real.sqrt Q.det.re)⁻¹ • Q
        0 < Q.det.re → W ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
        (∀ v, op W (A v) = A (L p v)) ∧
        (∀ v, op (star W) (A v) = A ((L p).symm v)) ∧
        ∀ (A' : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (R : Matrix2),
          (∀ v, op R (A' v) = A' (L p v)) ↔
            ∀ y, op R (A' (A.symm y)) = A' (A.symm (op W y)) := by
  intro Knot disk G E
  let _ := G.ambientCharts
  intro P F G₁ hF₁ hF₂ hG₁ hG₂ a op f h
    m n
  have hf₁ : ∀ p x y, E.Hermitian p (f m n p x) (f m n p y) =
      E.Hermitian p x y := by
    intro p
    exact corrected_form (fun x y => E.Hermitian p x y)
      (F m p) (F (m+n) p) (hF₁ m p) (hF₁ (m+n) p)
  have hf₂ : ∀ p x y, E.Determinant p (f m n p x) (f m n p y) =
      E.Determinant p x y := by
    intro p
    exact corrected_form (fun x y => E.Determinant p x y)
      (F m p) (F (m+n) p) (hF₂ m p) (hF₂ (m+n) p)
  have hh₁ : ∀ p x y, E.Hermitian p (h m n p x) (h m n p y) =
      E.Hermitian p x y := by
    intro p
    exact corrected_form (fun x y => E.Hermitian p x y)
      (G₁ m p) (G₁ (m+n) p) (hG₁ m p) (hG₁ (m+n) p)
  have hh₂ : ∀ p x y, E.Determinant p (h m n p x) (h m n p y) =
      E.Determinant p x y := by
    intro p
    exact corrected_form (fun x y => E.Determinant p x y)
      (G₁ m p) (G₁ (m+n) p) (hG₂ m p) (hG₂ (m+n) p)
  obtain ⟨L, hL₁, hL₂, hleft, hright, hsame, _, _, hread⟩ :=
    one_interpolated_fiber_map_has_every_normalized_two_frame_reading
      E (f m n) (h m n) a hf₁ hf₂ hh₁ hh₂
  refine ⟨L, hL₁, hL₂, hleft, hright, ?_, ?_⟩
  · intro hn p
    subst n
    have hf : f m 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p) :=
      (corrected_identity (F m p) (F (m+0) p)).mpr rfl
    have hh : h m 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p) :=
      (corrected_identity (G₁ m p) (G₁ (m+0) p)).mpr rfl
    exact (hsame p (hf.trans hh.symm)).trans hf
  · intro p A X Y hx hy Q W hpos hsu
    obtain ⟨_, _, _, _, _, hforw, hinv, hframe, _⟩ :=
      hread p A X Y hx hy hpos hsu
    exact ⟨hforw, hinv, hframe⟩

/-- Read the residual matrix on the original moving sample. -/
private theorem residual_reading
    {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (A : U ≃ₗᵢ[ℂ] SU2Model) (B Y W : Matrix2)
    (g k : U ≃L[ℂ] U)
    (hb : B * Y = W)
    (hy : ∀ v, op Y (A v) = A (g v))
    (hw : ∀ v, op W (A v) = A (k v)) :
    ∀ v, op B (A (g v)) = A (k v) := by
  intro v
  rw [← hy]
  change (op B * op Y) (A v) = _
  rw [← map_mul, hb]
  exact hw v

theorem one_global_fiber_map_reads_both_late_gauge_ratios_on_every_moving_window :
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
      ∀ (O : Set V), IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (Y Z : ℕ → V → Matrix2) (w : V → ℝ),
    (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) →
    let T := fun n z => Z n z * star (Y n z)
    (∀ z ∈ O, StrongWithRowsAt 3 z T) →
    ContDiffOn ℝ ∞ w O → (∀ z ∈ O, w z ∈ Icc (0 : ℝ) 1) →
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ O,
      ‖T n z * star (T m z) - 1‖ < ε) →
    ∀ Rel : V → (p : P) → (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop,
    (∀ z ∈ O, ∀ p A, Rel z p A → w z = a p ∧
      ∀ n v, op (Y n z) (A v) = A (F n p v) ∧
        op (Z n z) (A v) = A (G₁ n p v)) →
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ m ≥ N,
      let Q := fun n z => (1 - w z) • (star (Y m z) * Y (m+n) z) +
        w z • (star (Z m z) * Z (m+n) z)
      let G := fun n z => (Real.sqrt (Q n z).det.re)⁻¹ • Q n z
      let B := fun n z => G n z * star (Y (m+n) z)
      (∀ n, ∀ z ∈ O, δ ≤ (Q n z).det.re) ∧
      (∀ n, ∀ z ∈ O, G n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ B n z * Y (m+n) z = G n z) ∧
      (∀ z ∈ O, StrongWithRowsAt 3 z B) ∧
      (∀ n, ∀ z ∈ O, (w z = 0 → G n z = star (Y m z) * Y (m+n) z) ∧
        (w z = 1 → G n z = star (Z m z) * Z (m+n) z)) ∧
      (∀ n, ∀ z ∈ O, ∀ p A, Rel z p A → ∀ v,
        op (G n z) (A v) = A (H m n p v) ∧
        op (B n z) (A (F (m+n) p v)) = A (H m n p v) ∧
        op (star (G n z)) (A v) = A ((H m n p).symm v)) ∧
      (∀ n, ∀ z ∈ O, ∀ p A, Rel z p A →
        ∀ (A' : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (Q' : Matrix2),
          (∀ v, op Q' (A' v) = A' (H m n p v)) ↔
            ∀ y, op Q' (A' (A.symm y)) = A' (A.symm (op (G n z) y))) := by
  intro Knot disk G E
  let _ := G.ambientCharts
  intro P F G₁ hF₁ hF₂ hG₁ hG₂ a op f h
  have pairs := select_pair E F G₁ hF₁ hF₂ hG₁ hG₂ a
  let H := fun m n => Classical.choose (pairs m n)
  have specs (m n : ℕ) := Classical.choose_spec (pairs m n)
  refine ⟨H, fun m n => (specs m n).1,
    fun m n => (specs m n).2.1, fun m n => (specs m n).2.2.1,
    fun m n => (specs m n).2.2.2.1,
    fun m => (specs m 0).2.2.2.2.1 rfl, ?_⟩
  intro O ho hball Y Z w hu hy T hs hw hi hc Rel hrel
  obtain ⟨N, δ, hd, late⟩ :=
    all_late_frozen_pairs_give_one_strong_ratio_seam_without_extending_an_end_gauge
      O ho hball Y Z w hu hy hs hw hi hc
  refine ⟨N, δ, hd, ?_⟩
  intro m hm Q W B
  obtain ⟨hlower, hgroup, hrows, hends⟩ := late m hm
  have readAt (n : ℕ) (z : V) (hz : z ∈ O) (p : P)
      (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (hr : Rel z p A) :
      (∀ v, op (W n z) (A v) = A (H m n p v)) ∧
      (∀ v, op (star (W n z)) (A v) = A ((H m n p).symm v)) ∧
      ∀ (A' : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (R : Matrix2),
        (∀ v, op R (A' v) = A' (H m n p v)) ↔
          ∀ y, op R (A' (A.symm y)) = A' (A.symm (op (W n z) y)) := by
    obtain ⟨ha, hframes⟩ := hrel z hz p A hr
    obtain ⟨X, hx, hreadX⟩ :=
      ratio_reading op A (Y m z) (Y (m+n) z)
        (hu m z hz).1 (hu (m+n) z hz).1
        (F m p) (F (m+n) p)
        (fun v => (hframes m v).1) (fun v => (hframes (m+n) v).1)
    obtain ⟨R, hr', hreadR⟩ :=
      ratio_reading op A (Z m z) (Z (m+n) z)
        (hu m z hz).2 (hu (m+n) z hz).2
        (G₁ m p) (G₁ (m+n) p)
        (fun v => (hframes m v).2) (fun v => (hframes (m+n) v).2)
    have hq : (1 - a p) • (X : Matrix2) + a p • (R : Matrix2) = Q n z := by
      simp only [Q, hx, hr', ha]
    have hpos : 0 < (Q n z).det.re := lt_of_lt_of_le hd (hlower n z hz)
    have hsu : W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      (hgroup n z hz).1
    have read := (specs m n).2.2.2.2.2 p A X R hreadX hreadR
    simp only [hq] at read
    exact read hpos hsu
  refine ⟨hlower, hgroup, hrows, hends, ?_, ?_⟩
  · intro n z hz p A hr v
    obtain ⟨hf, hinv, _⟩ := readAt n z hz p A hr
    have hb := residual_reading op A (B n z) (Y (m+n) z) (W n z)
      (F (m+n) p) (H m n p) (hgroup n z hz).2.2
      (fun x => ((hrel z hz p A hr).2 (m+n) x).1) hf
    exact ⟨hf v, hb v, hinv v⟩
  · intro n z hz p A hr
    exact (readAt n z hz p A hr).2.2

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
      ∀ (O : Set V), IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (Y Z : ℕ → V → Matrix2) (w : V → ℝ),
    (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) →
    let T := fun n z => Z n z * star (Y n z)
    (∀ z ∈ O, StrongWithRowsAt 3 z T) →
    ContDiffOn ℝ ∞ w O → (∀ z ∈ O, w z ∈ Icc (0 : ℝ) 1) →
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ O,
      ‖T n z * star (T m z) - 1‖ < ε) →
    ∀ Rel : V → (p : P) → (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop,
    (∀ z ∈ O, ∀ p A, Rel z p A → w z = a p ∧
      ∀ n v, op (Y n z) (A v) = A (F n p v) ∧
        op (Z n z) (A v) = A (G₁ n p v)) →
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ m ≥ N,
      let Q := fun n z => (1 - w z) • (star (Y m z) * Y (m+n) z) +
        w z • (star (Z m z) * Z (m+n) z)
      let G := fun n z => (Real.sqrt (Q n z).det.re)⁻¹ • Q n z
      let B := fun n z => G n z * star (Y (m+n) z)
      (∀ n, ∀ z ∈ O, δ ≤ (Q n z).det.re) ∧
      (∀ n, ∀ z ∈ O, G n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ B n z * Y (m+n) z = G n z) ∧
      (∀ z ∈ O, StrongWithRowsAt 3 z B) ∧
      (∀ n, ∀ z ∈ O, (w z = 0 → G n z = star (Y m z) * Y (m+n) z) ∧
        (w z = 1 → G n z = star (Z m z) * Z (m+n) z)) ∧
      (∀ n, ∀ z ∈ O, ∀ p A, Rel z p A → ∀ v,
        op (G n z) (A v) = A (H m n p v) ∧
        op (B n z) (A (F (m+n) p v)) = A (H m n p v) ∧
        op (star (G n z)) (A v) = A ((H m n p).symm v)) ∧
      (∀ n, ∀ z ∈ O, ∀ p A, Rel z p A →
        ∀ (A' : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (Q' : Matrix2),
          (∀ v, op Q' (A' v) = A' (H m n p v)) ↔
            ∀ y, op Q' (A' (A.symm y)) = A' (A.symm (op (G n z) y))) := one_global_fiber_map_reads_both_late_gauge_ratios_on_every_moving_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneGlobalFiberMapReadsBothLateGaugeRatiosOnEveryMovingWindow
