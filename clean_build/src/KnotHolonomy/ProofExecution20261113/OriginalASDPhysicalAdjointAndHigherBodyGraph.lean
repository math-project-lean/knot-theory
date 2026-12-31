import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect
import KnotHolonomy.ProofExecution20261113.FourTorusExactFourierModeProjection
import KnotHolonomy.ProofExecution20261113.FourTorusFourierTailFromActualDerivatives
import KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013
open scoped Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

universe u v w

def original_weighted_moving_body_hessian_has_its_exact_change_of_variables_adjointExpected : Prop :=
  ∀ (M : Type u) [MeasurableSpace M] (μ : Measure M) [SigmaFinite μ],
  ∀ (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F],
    let L := Lp F 2 μ
    ∀ (B K Kback : Set M), MeasurableSet B → MeasurableSet K → MeasurableSet Kback →
    ∀ (φ : M → ℝ), Measurable φ → (∀ x, 0 < φ x) →
    ∀ (d e dback : ℝ), 0 < d → 0 < e → 0 < dback →
      (∀ x ∈ B, d ≤ φ x) → (∀ x ∈ K, φ x ≤ e) → (∀ x ∈ Kback, dback ≤ φ x) →
    ∀ (S : Type w) [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν],
    ∀ (f : S → M ≃ᵐ M) (A : S → M → F →L[ℝ] F) (jac : S → M → ℝ),
      Measurable (fun tx : S × M => f tx.1 tx.2) →
      Measurable (fun tx : S × M => (f tx.1).symm tx.2) →
      AEStronglyMeasurable (fun tx : S × M => A tx.1 tx.2) (ν.prod μ) →
      (∀ t, Measurable (jac t)) →
      (∀ t x, x ∈ B → f t x ∈ K) →
      (∀ t x, x ∈ K → (f t).symm x ∈ Kback) →
      ∀ (q qback b jmax : ℝ), 0 ≤ q → 0 ≤ qback → 0 ≤ b → 0 ≤ jmax →
      (∀ t x, x ∈ B → ‖A t x‖ ≤ b) →
      (∀ t x, x ∈ K → 0 ≤ jac t x ∧ jac t x ≤ jmax) →
      (∀ t, Measure.map (f t) (μ.restrict B) ≤ ENNReal.ofReal (q ^ 2) • μ.restrict K) →
      (∀ t, Measure.map (f t).symm (μ.restrict K) ≤ ENNReal.ofReal (qback ^ 2) • μ.restrict Kback) →
      (∀ t, Measure.map (f t) (μ.restrict B) =
        (μ.restrict K).withDensity (fun x => ENNReal.ofReal (jac t x))) →
      let Arev := fun (t : S) (y : M) =>
        B.indicator (fun x => jac t y • (A t x).adjoint) ((f t).symm y)
      AEStronglyMeasurable (fun ty : S × M => Arev ty.1 ty.2) (ν.prod μ) →
      let val := fun (u : L) (x : M) =>
        ∫ t, B.indicator (fun x => (φ (f t x) / φ x) • A t x (u (f t x))) x ∂ν
      let valt := fun (v : L) (y : M) =>
        ∫ t, K.indicator (fun y => (φ y / φ ((f t).symm y)) •
          Arev t y (v ((f t).symm y))) y ∂ν
      ∃ (KΩ KΩadj : L →L[ℝ] L),
        (∀ u : L, (fun x => KΩ u x) =ᵐ[μ] val u) ∧
        (∀ v : L, (fun y => KΩadj v y) =ᵐ[μ] valt v) ∧
        ‖KΩ‖ ≤ (ν Set.univ).toReal * q * b * (e / d) ∧
        ‖KΩadj‖ ≤ (ν Set.univ).toReal * qback * (jmax * b) * (e / dback) ∧
        (∀ u v : L, inner ℝ (KΩ u) v = inner ℝ u (KΩadj v)) ∧
        KΩadj = KΩ.adjoint

def original_physical_density_and_weight_give_the_exact_formal_dual_and_target_gramExpected : Prop :=
    let E := EuclideanSpace ℝ (Fin 4)
    let I := Fin 3 × Fin 4
    let F := EuclideanSpace ℝ I
    let M := F →L[ℝ] F
    let e := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)
    let gram : M :=
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (Matrix.diagonal (fun i : I => if i.2 = 0 then (1 : ℝ) else 2))
    ∀ (U : Set E) (ρ φ : E → ℝ) (A : Fin 4 → E → M) (C : E → M),
      IsOpen U → ContDiffOn ℝ ∞ ρ U → ContDiffOn ℝ ∞ φ U →
      (∀ x ∈ U, 0 < ρ x ∧ 0 < φ x) →
      (∀ j, ContDiffOn ℝ ∞ (A j) U) → ContDiffOn ℝ ∞ C U →
      let P := fun (u : E → F) (x : E) =>
        (∑ j : Fin 4, A j x (fderiv ℝ u x (e j))) + C x (u x)
      let Pstar := fun (v : E → F) (x : E) =>
        (-(∑ j : Fin 4, (A j x).adjoint
          (fderiv ℝ v x (e j) + (fderiv ℝ ρ x (e j) / ρ x) • v x))) +
        ((C x).adjoint - ∑ j : Fin 4, (fderiv ℝ (A j) x (e j)).adjoint) (v x)
      let Q := fun (u : E → F) (x : E) =>
        (φ x)⁻¹ • P (fun y => φ y • u y) x
      let Qstar := fun (v : E → F) (x : E) =>
        φ x • Pstar (fun y => (φ y)⁻¹ • v y) x
      (∀ z : F, ∀ i : I, (gram z) i = (if i.2 = 0 then (1 : ℝ) else 2) * z i) ∧
      (∀ (u : E → F), ContDiff ℝ ∞ u → ∀ x ∈ U,
        Q u x = P u x + ∑ j : Fin 4,
          (fderiv ℝ φ x (e j) / φ x) • A j x (u x)) ∧
      ∀ (u v : E → F), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
        HasCompactSupport u → HasCompactSupport v → tsupport u ⊆ U → tsupport v ⊆ U →
        IntegrableOn (fun x => ρ x * inner ℝ (Q u x) (v x)) U ∧
        IntegrableOn (fun x => ρ x * inner ℝ (u x) (Qstar v x)) U ∧
        (∫ x in U, ρ x * inner ℝ (Q u x) (v x)) =
          ∫ x in U, ρ x * inner ℝ (u x) (Qstar v x) ∧
        (∫ x in U, ρ x * inner ℝ (Q u x) (gram (v x))) =
          ∫ x in U, ρ x * inner ℝ (u x) (Qstar (fun y => gram (v y)) x)

def original_periodic_body_primal_and_adjoint_have_every_finite_weak_graph_orderExpected : Prop :=
    let E := EuclideanSpace ℝ (Fin 4)
    let I := Fin 3 × Fin 4
    let C := EuclideanSpace ℝ I
    let M := C →L[ℝ] C
    let G4 := Matrix (Fin 4) (Fin 4) ℝ
    let d := fun (j : Fin 4) => EuclideanSpace.single j (1 : ℝ)
    let w := 2 * Real.pi
    let box := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi}
    let closedBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Icc (-Real.pi) Real.pi}
    let haarBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let b := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let raw := fun (g : G4) (r j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
        ∑ k : Fin 6, ((if k = b q then 1 else 0) + Hodge g (b q) k) *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
    let a := fun (g : G4) (j : Fin 4) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (fun (r s : I) => if r.1 = s.1 then
          Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw g r.2 j s.2 else 0)
    let a0 := a (1 : G4)
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    let T := UnitAddTorus (Fin 4)
    let ν : Measure T := volume
    let readBox := fun (z : T) =>
      (WithLp.toLp 2 (w • (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : E)
    let toT := fun (x : E) (j : Fin 4) => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle)
    let H := Lp C 2 ν
    let W1 := PiLp 2 (fun _ : Option (Fin 4) => H)
    let W2 := PiLp 2 (fun _ : Option (Fin 4 × Option (Fin 4)) => H)
    let fc := fun (f : H) (r : I) (k : Fin 4 → ℤ) =>
      UnitAddTorus.mFourierCoeff (fun z : T => (WithLp.ofLp (f z) r : ℂ)) k
    let mult := fun (j : Fin 4) (k : Fin 4 → ℤ) => Complex.I * (k j : ℂ)
    let jet1 := fun (u : W1) => ∀ (r : I) (j : Fin 4) (k : Fin 4 → ℤ),
      fc (WithLp.ofLp u (some j)) r k = mult j k * fc (WithLp.ofLp u none) r k
    let jet2 := fun (u : W2) =>
      (∀ (r : I) (i : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, none))) r k = mult i k * fc (WithLp.ofLp u none) r k) ∧
      (∀ (r : I) (i j : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, some j))) r k =
          mult j k * fc (WithLp.ofLp u (some (i, none))) r k)
    ∀ (κ : Fin 3 → Fin 3 → Fin 3 → ℝ),
    ∃ δ > 0, ∀ (U K : Set E) (g : E → G4)
      (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : E → Fin 3 → Fin 4 → ℝ) (φ : E → ℝ),
    IsOpen U → IsCompact K → K ⊆ U → U ⊆ box →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U →
    ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ φ U →
    (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x) →
    let Aphys := fun (j : Fin 4) (x : E) => a (g x) j
    let cov := fun (j : Fin 4) (x : E) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
        (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
        (if r.1 = s.1 then Γ x j r.2 s.2 else 0))
    let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
      (cov j x + (fderiv ℝ φ x (d j) / φ x) • ContinuousLinearMap.id ℝ C)
    ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x : E | θ x = 1} ∧
    ∃ (Aper : Fin 4 → E → M) (Bper : E → M),
      (∀ j, ContDiff ℝ ∞ (Aper j)) ∧ ContDiff ℝ ∞ Bper ∧
      (∀ (n : Fin 4 → ℤ) x,
        let t : E := WithLp.toLp 2 (fun i => w * (n i : ℝ))
        (∀ j, Aper j (x + t) = Aper j x) ∧ Bper (x + t) = Bper x) ∧
      (∀ x ∈ closedBox, (∀ j, Aper j x = a0 j + θ x • (Aphys j x - a0 j)) ∧
        Bper x = θ x • lower x) ∧
      (∀ j x, ‖Aper j x - a0 j‖ ≤ (1 / 16 : ℝ)) ∧
      MeasurePreserving readBox ν (ENNReal.ofReal ((w ^ 4)⁻¹) • (volume : Measure E).restrict haarBox) ∧
      (∀ x ∈ haarBox, readBox (toT x) = x) ∧
    ∃ (S1 : Submodule ℝ W1) (S2 : Submodule ℝ W2),
      IsClosed (S1 : Set W1) ∧ IsClosed (S2 : Set W2) ∧
      (∀ u : W1, u ∈ S1 ↔ jet1 u) ∧ (∀ u : W2, u ∈ S2 ↔ jet2 u) ∧
    ∃ (J : S1 →L[ℝ] H) (I21 : S2 →L[ℝ] S1) (P Pstar : S1 →L[ℝ] H),
      Function.Injective J ∧
      (∀ u : S1, J u = WithLp.ofLp (u : W1) none) ∧
      (∀ z : S2, J (I21 z) = WithLp.ofLp (z : W2) none ∧ ∀ j : Fin 4,
        WithLp.ofLp (I21 z : W1) (some j) = WithLp.ofLp (z : W2) (some (j, none))) ∧
      (∀ u : S1, (fun z => P u z) =ᵐ[ν] fun z =>
        (∑ j : Fin 4, Aper j (readBox z) (WithLp.ofLp (u : W1) (some j) z)) +
          Bper (readBox z) (J u z)) ∧
      (∀ v : S1, (fun z => Pstar v z) =ᵐ[ν] fun z =>
        -(∑ j : Fin 4, (Aper j (readBox z)).adjoint (WithLp.ofLp (v : W1) (some j) z)) +
          ((Bper (readBox z)).adjoint -
            ∑ j : Fin 4, (fderiv ℝ (Aper j) (readBox z) (d j)).adjoint) (J v z)) ∧
      (∀ u v : S1, inner ℝ (P u) (J v) = inner ℝ (J u) (Pstar v)) ∧
      (∀ f : E → C, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ interior {x : E | θ x = 1} ∩ U →
        ∃ u : S1, (fun z => J u z) =ᵐ[ν] f ∘ readBox ∧
        (∀ j : Fin 4, (fun z => WithLp.ofLp (u : W1) (some j) z) =ᵐ[ν]
          fun z => fderiv ℝ f (readBox z) (d j)) ∧
        (fun z => P u z) =ᵐ[ν] fun z =>
          (∑ j : Fin 4, Aphys j (readBox z) (fderiv ℝ f (readBox z) (d j))) +
            lower (readBox z) (f (readBox z))) ∧
      (∃ c > 0, ∀ u : S1, ‖u‖ ≤ c * (‖P u‖ + ‖J u‖) ∧
        ‖u‖ ≤ c * (‖Pstar u‖ + ‖J u‖)) ∧
      (∀ u f : H,
        ((∀ v : S1, inner ℝ u (Pstar v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ P x = f) ∧
        ((∀ v : S1, inner ℝ u (P v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ Pstar x = f)) ∧
      let Words := fun r : ℕ => Σ k : Fin (r + 1), Fin k.val → Fin 4
      let G := fun (r : ℕ) => PiLp 2 (fun _ : Words r => H)
      let zword := fun r : ℕ => (⟨⟨0, Nat.succ_pos r⟩, fun i : Fin 0 => Fin.elim0 i⟩ : Words r)
      let mword := fun (r : ℕ) (a : Words r) (k : Fin 4 → ℤ) =>
        ∏ i : Fin a.1.val, mult (a.2 i) k
      let jeth := fun (r : ℕ) (z : G r) =>
        ∀ (a : Words r) (i : I) (k : Fin 4 → ℤ),
          fc (WithLp.ofLp z a) i k = mword r a k * fc (WithLp.ofLp z (zword r)) i k
      ∃ (S : ∀ r : ℕ, Submodule ℝ (G r)),
        (∀ r, IsClosed (S r : Set (G r))) ∧
        (∀ r z, z ∈ S r ↔ jeth r z) ∧
        ∃ (Jr : ∀ r : ℕ, S r →L[ℝ] H),
          (∀ r, Function.Injective (Jr r)) ∧
          (∀ r (z : S r), Jr r z = WithLp.ofLp (z : G r) (zword r)) ∧
          (∀ r, ∃ Idown : S (r + 1) →L[ℝ] S r,
            Function.Injective Idown ∧ (Jr r).comp Idown = Jr (r + 1) ∧
            ∀ (z : S (r + 1)) (a : Words r),
              WithLp.ofLp (Idown z : G r) a =
                WithLp.ofLp (z : G (r + 1)) ⟨Fin.castLE (Nat.le_succ (r + 1)) a.1, a.2⟩) ∧
          ∀ r : ℕ, ∃ c > 0, ∀ (u : H) (f : S r),
            ((∀ v : S1, inner ℝ u (Pstar v) = inner ℝ (Jr r f) (J v)) →
              ∃ z : S (r + 1), Jr (r + 1) z = u ∧ ‖z‖ ≤ c * (‖f‖ + ‖u‖)) ∧
            ((∀ v : S1, inner ℝ u (P v) = inner ℝ (Jr r f) (J v)) →
              ∃ z : S (r + 1), Jr (r + 1) z = u ∧ ‖z‖ ≤ c * (‖f‖ + ‖u‖))


theorem weighted_moving_forward_and_backward_bounds :
  ∀ (M : Type u) [MeasurableSpace M] (μ : Measure M) [SigmaFinite μ],
  ∀ (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F],
    let L := Lp F 2 μ
    ∀ (B K Kback : Set M), MeasurableSet B → MeasurableSet K → MeasurableSet Kback →
    ∀ (φ : M → ℝ), Measurable φ → (∀ x, 0 < φ x) →
    ∀ (d e dback : ℝ), 0 < d → 0 < e → 0 < dback →
      (∀ x ∈ B, d ≤ φ x) → (∀ x ∈ K, φ x ≤ e) → (∀ x ∈ Kback, dback ≤ φ x) →
    ∀ (S : Type w) [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν],
    ∀ (f : S → M ≃ᵐ M) (A : S → M → F →L[ℝ] F) (jac : S → M → ℝ),
      Measurable (fun tx : S × M => f tx.1 tx.2) →
      Measurable (fun tx : S × M => (f tx.1).symm tx.2) →
      AEStronglyMeasurable (fun tx : S × M => A tx.1 tx.2) (ν.prod μ) →
      (∀ t, Measurable (jac t)) →
      (∀ t x, x ∈ B → f t x ∈ K) →
      (∀ t x, x ∈ K → (f t).symm x ∈ Kback) →
      ∀ (q qback b jmax : ℝ), 0 ≤ q → 0 ≤ qback → 0 ≤ b → 0 ≤ jmax →
      (∀ t x, x ∈ B → ‖A t x‖ ≤ b) →
      (∀ t x, x ∈ K → 0 ≤ jac t x ∧ jac t x ≤ jmax) →
      (∀ t, Measure.map (f t) (μ.restrict B) ≤ ENNReal.ofReal (q ^ 2) • μ.restrict K) →
      (∀ t, Measure.map (f t).symm (μ.restrict K) ≤ ENNReal.ofReal (qback ^ 2) • μ.restrict Kback) →
      (∀ t, Measure.map (f t) (μ.restrict B) =
        (μ.restrict K).withDensity (fun x => ENNReal.ofReal (jac t x))) →
      let Arev := fun (t : S) (y : M) =>
        B.indicator (fun x => jac t y • (A t x).adjoint) ((f t).symm y)
      AEStronglyMeasurable (fun ty : S × M => Arev ty.1 ty.2) (ν.prod μ) →
      let val := fun (u : L) (x : M) =>
        ∫ t, B.indicator (fun x => (φ (f t x) / φ x) • A t x (u (f t x))) x ∂ν
      let valt := fun (v : L) (y : M) =>
        ∫ t, K.indicator (fun y => (φ y / φ ((f t).symm y)) •
          Arev t y (v ((f t).symm y))) y ∂ν
      ∃ (KΩ KΩadj : L →L[ℝ] L),
        (∀ u : L, (fun x => KΩ u x) =ᵐ[μ] val u) ∧
        (∀ v : L, (fun y => KΩadj v y) =ᵐ[μ] valt v) ∧
        ‖KΩ‖ ≤ (ν Set.univ).toReal * q * b * (e / d) ∧
        ‖KΩadj‖ ≤ (ν Set.univ).toReal * qback * (jmax * b) * (e / dback)
 := by
  intro M _ μ _ F _ _ _ L B K Kback hB hK hKback φ hφ hφpos
  intro d e dback hd he hdback hdB heK hdbackK S _ ν _ f A jac
  intro hf hfinv hA hjac hfBK hfinvKK q qback b jmax hq hqback hb hjmax hAb hjb hdom hdomback hchange
  intro Arev hArev val valt
  obtain ⟨KΩ,hKΩ,hKΩnorm,_⟩ :=
    OriginalASDNativeCompactModelDefect.native_weighted_moving_base_body_hessian_has_actual_bounded_localized_extension.{u,v,w,0}
      M μ F K B hK hB φ hφ hφpos d e hd he hdB heK S ν
      (fun t x => f t x) A (fun t => (f t).measurable) hfBK q b hq hb hdom hAb hA hf
  have hArevb (t : S) (y : M) (hy : y ∈ K) : ‖Arev t y‖ ≤ jmax * b := by
    dsimp only [Arev]
    by_cases hpre : (f t).symm y ∈ B
    · rw [Set.indicator_of_mem hpre, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hjb t y hy).1, ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul (hjb t y hy).2 (hAb t _ hpre) (norm_nonneg _) hjmax
    · rw [Set.indicator_of_notMem hpre, norm_zero]
      exact mul_nonneg hjmax hb
  have hψ : Measurable (fun x => (φ x)⁻¹) := hφ.inv
  have hψpos : ∀ x, 0 < (φ x)⁻¹ := fun x => inv_pos.mpr (hφpos x)
  have hψK : ∀ x ∈ K, e⁻¹ ≤ (φ x)⁻¹ := fun x hx =>
    (inv_le_inv₀ he (hφpos x)).mpr (heK x hx)
  have hψback : ∀ x ∈ Kback, (φ x)⁻¹ ≤ dback⁻¹ := fun x hx =>
    (inv_le_inv₀ (hφpos x) hdback).mpr (hdbackK x hx)
  obtain ⟨KΩadj,hKΩadj,hKΩadjnorm,_⟩ :=
    OriginalASDNativeCompactModelDefect.native_weighted_moving_base_body_hessian_has_actual_bounded_localized_extension.{u,v,w,0}
      M μ F Kback K hKback hK (fun x => (φ x)⁻¹) hψ hψpos
      e⁻¹ dback⁻¹ (inv_pos.mpr he) (inv_pos.mpr hdback) hψK hψback S ν
      (fun t y => (f t).symm y) Arev (fun t => (f t).symm.measurable) hfinvKK
      qback (jmax*b) hqback (mul_nonneg hjmax hb) hdomback hArevb hArev hfinv
  refine ⟨KΩ,KΩadj,hKΩ,?_,hKΩnorm,?_⟩
  · simpa only [inv_div_inv] using hKΩadj
  · simpa only [inv_div_inv] using hKΩadjnorm

-- The exact declarations below are part of the hash-pinned, already checked AGY19 parent.
-- Reusing them does not re-elaborate or rebuild that parent.
elab "bodyProductEstimate" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    ((Lean.Name.str (Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect 0)
      "KnotHolonomy").str "ProofExecution20261113" |>.str "OriginalASDNativeCompactModelDefect" |>.str "moving_base_product_estimate")
elab "bodyMeanEstimate" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    ((Lean.Name.str (Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect 0)
      "KnotHolonomy").str "ProofExecution20261113" |>.str "OriginalASDNativeCompactModelDefect" |>.str "mean_l2_of_product_bound")

private theorem integral_change_of_variables_density
    {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (B K : Set M) (hK : MeasurableSet K) (f : M ≃ᵐ M) (jac : M → ℝ)
    (hj : Measurable jac) (hjp : ∀ y ∈ K, 0 ≤ jac y)
    (hc : Measure.map f (μ.restrict B) =
      (μ.restrict K).withDensity (fun y => ENNReal.ofReal (jac y)))
    (h : M → ℝ) :
    (∫ x in B, h (f x) ∂μ) = ∫ y in K, jac y * h y ∂μ := by
  rw [← integral_map_equiv f, hc]
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun y => ENNReal.ofReal (jac y)) from ENNReal.measurable_ofReal.comp hj)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK] with y hy
  rw [ENNReal.toReal_ofReal (hjp y hy), smul_eq_mul]

private theorem memLp_inner_integrable
    {X F : Type*} [MeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f g : X → F) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  apply hi.congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

private theorem inner_integral_mean
    {S M F : Type*} [MeasurableSpace S] [MeasurableSpace M]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure M) [SigmaFinite μ] (ν : Measure S) [IsFiniteMeasure ν]
    (U : S × M → F) (hU : MemLp U 2 (ν.prod μ))
    (v : Lp F 2 μ)
    (hsections : ∀ᵐ x ∂μ, Integrable (fun t => U (t,x)) ν) :
    (∫ x, inner ℝ (∫ t, U (t,x) ∂ν) (v x) ∂μ) =
      ∫ t, ∫ x, inner ℝ (U (t,x)) (v x) ∂μ ∂ν := by
  have hv : MemLp (fun tx : S × M => v tx.2) 2 (ν.prod μ) :=
    (Lp.memLp v).comp_snd ν
  have hi := memLp_inner_integrable (ν.prod μ) U (fun tx => v tx.2) hU hv
  calc
    _ = ∫ x, ∫ t, inner ℝ (U (t,x)) (v x) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hsections] with x hx
      calc
        _ = inner ℝ (v x) (∫ t, U (t,x) ∂ν) := real_inner_comm _ _
        _ = ∫ t, inner ℝ (v x) (U (t,x)) ∂ν := (integral_inner hx (v x)).symm
        _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun t => real_inner_comm _ _))
    _ = ∫ tx : S × M, inner ℝ (U tx) (v tx.2) ∂ν.prod μ :=
      (integral_prod_symm _ hi).symm
    _ = _ := integral_prod _ hi


private theorem one_moving_pairing
    {M F : Type*} [MeasurableSpace M]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure M) (B K : Set M) (hB : MeasurableSet B) (hK : MeasurableSet K)
    (f : M ≃ᵐ M) (jac : M → ℝ) (hj : Measurable jac)
    (hjp : ∀ y ∈ K, 0 ≤ jac y)
    (hc : Measure.map f (μ.restrict B) =
      (μ.restrict K).withDensity (fun y => ENNReal.ofReal (jac y)))
    (φ : M → ℝ) (A : M → F →L[ℝ] F) (u v : M → F) :
    (∫ x, inner ℝ (B.indicator (fun x =>
      (φ (f x) / φ x) • A x (u (f x))) x) (v x) ∂μ) =
    ∫ y, inner ℝ (u y) (K.indicator (fun y =>
      (φ y / φ (f.symm y)) •
        (B.indicator (fun x => jac y • (A x).adjoint) (f.symm y)) (v (f.symm y))) y) ∂μ := by
  classical
  let h := fun y => B.indicator (fun x =>
    inner ℝ ((φ y / φ x) • A x (u y)) (v x)) (f.symm y)
  calc
    _ = ∫ x in B, h (f x) ∂μ := by
      rw [← integral_indicator hB]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ B <;> simp [h,hx]
    _ = ∫ y in K, jac y * h y ∂μ :=
      integral_change_of_variables_density μ B K hK f jac hj hjp hc h
    _ = _ := by
      rw [← integral_indicator hK]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        by_cases hy : y ∈ K
        · by_cases hb : f.symm y ∈ B
          · simp only [Set.indicator_of_mem hy, h, Set.indicator_of_mem hb,
              ContinuousLinearMap.smul_apply, inner_smul_right, real_inner_smul_left,
              ContinuousLinearMap.adjoint_inner_right]
            ring
          · simp [h,hy,hb]
        · simp [hy]


run_cmd do
  let out ← IO.getStderr
  out.putStrLn "AGY20:FORWARD_BACKWARD_AND_PAIRING_HELPERS:NOT_PASS"
  out.flush

theorem original_weighted_moving_body_hessian_has_its_exact_change_of_variables_adjoint :
    original_weighted_moving_body_hessian_has_its_exact_change_of_variables_adjointExpected.{u,v,w} := by
  intro M _ μ _ F _ _ _ L B K Kback hB hK hKback φ hφ hφpos
  intro d e dback hd he hdback hdB heK hdbackK S _ ν _ f A jac
  intro hf hfinv hA hjac hfBK hfinvKK q qback b jmax hq hqback hb hjmax hAb hjb hdom hdomback hchange
  intro Arev hArev val valt
  obtain ⟨KΩ,KΩadj,hKΩ,hKΩadj,hnorm,hnormback⟩ := weighted_moving_forward_and_backward_bounds
    M μ F B K Kback hB hK hKback φ hφ hφpos d e dback hd he hdback hdB heK hdbackK
    S ν f A jac hf hfinv hA hjac hfBK hfinvKK q qback b jmax hq hqback hb hjmax hAb hjb
    hdom hdomback hchange hArev
  let U := fun (u : L) (tx : S × M) => B.indicator
    (fun x => (φ (f tx.1 x) / φ x) • A tx.1 x (u (f tx.1 x))) tx.2
  let V := fun (v : L) (ty : S × M) => K.indicator
    (fun y => ((φ ((f ty.1).symm y))⁻¹ / (φ y)⁻¹) •
      Arev ty.1 y (v ((f ty.1).symm y))) ty.2
  have hpU (u : L) := bodyProductEstimate μ ν K B hB φ hφ hφpos d e hd he hdB heK
    (fun t x => f t x) A hfBK q b hq hb hdom hAb hA hf u
  have hArevb (t : S) (y : M) (hy : y ∈ K) : ‖Arev t y‖ ≤ jmax * b := by
    dsimp only [Arev]
    by_cases hpre : (f t).symm y ∈ B
    · rw [Set.indicator_of_mem hpre, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hjb t y hy).1, ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul (hjb t y hy).2 (hAb t _ hpre) (norm_nonneg _) hjmax
    · rw [Set.indicator_of_notMem hpre, norm_zero]
      exact mul_nonneg hjmax hb
  have hψK : ∀ x ∈ K, e⁻¹ ≤ (φ x)⁻¹ := fun x hx =>
    (inv_le_inv₀ he (hφpos x)).mpr (heK x hx)
  have hψback : ∀ x ∈ Kback, (φ x)⁻¹ ≤ dback⁻¹ := fun x hx =>
    (inv_le_inv₀ (hφpos x) hdback).mpr (hdbackK x hx)
  have hpV (v : L) := bodyProductEstimate μ ν Kback K hK (fun x => (φ x)⁻¹) hφ.inv
    (fun x => inv_pos.mpr (hφpos x)) e⁻¹ dback⁻¹ (inv_pos.mpr he) (inv_pos.mpr hdback)
    hψK hψback (fun t y => (f t).symm y) Arev hfinvKK qback (jmax*b)
    hqback (mul_nonneg hjmax hb) hdomback hArevb hArev hfinv v
  have hmemU (u : L) : MemLp (U u) 2 (ν.prod μ) := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top (hpU u).1).mpr
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using (hpU u).2.trans_lt (by finiteness)
  have hmemV (v : L) : MemLp (V v) 2 (ν.prod μ) := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top (hpV v).1).mpr
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using (hpV v).2.trans_lt (by finiteness)
  have hsectionsU (u : L) : ∀ᵐ x ∂μ, Integrable (fun t => U u (t,x)) ν :=
    (bodyMeanEstimate μ ν (U u) (hpU u).1 _ (by finiteness) (hpU u).2).2.2
  have hsectionsV (v : L) : ∀ᵐ y ∂μ, Integrable (fun t => V v (t,y)) ν :=
    (bodyMeanEstimate μ ν (V v) (hpV v).1 _ (by finiteness) (hpV v).2).2.2
  have hpair (u v : L) : inner ℝ (KΩ u) v = inner ℝ u (KΩadj v) := by
    calc
      _ = ∫ x, inner ℝ (∫ t, U u (t,x) ∂ν) (v x) ∂μ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hKΩ u] with x hx
        exact congrArg (fun a => inner ℝ a (v x)) hx
      _ = ∫ t, ∫ x, inner ℝ (U u (t,x)) (v x) ∂μ ∂ν :=
        inner_integral_mean μ ν (U u) (hmemU u) v (hsectionsU u)
      _ = ∫ t, ∫ y, inner ℝ (u y) (V v (t,y)) ∂μ ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by
          simpa only [U,V,inv_div_inv] using
            one_moving_pairing μ B K hB hK (f t) (jac t) (hjac t)
              (fun y hy => (hjb t y hy).1) (hchange t) φ (A t) u v
      _ = ∫ y, inner ℝ (u y) (∫ t, V v (t,y) ∂ν) ∂μ := by
        have hmean := inner_integral_mean μ ν (V v) (hmemV v) u (hsectionsV v)
        simpa only [real_inner_comm] using hmean.symm
      _ = _ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hKΩadj v] with y hy
        simpa only [V,inv_div_inv] using congrArg (fun a => inner ℝ (u y) a) hy.symm
  refine ⟨KΩ,KΩadj,hKΩ,hKΩadj,hnorm,hnormback,hpair,?_⟩
  apply (ContinuousLinearMap.eq_adjoint_iff KΩadj KΩ).mpr
  intro v u
  simpa only [real_inner_comm] using (hpair u v).symm

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "AGY20:EXACT_MOVING_ADJOINT_DECLARATION_END:NOT_PASS"
  out.flush


private theorem weighted_first_order_formula
    {E F J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]
    (φ : E → ℝ) (u : E → F) (x : E) (hφ : DifferentiableAt ℝ φ x)
    (hu : DifferentiableAt ℝ u x) (hn : φ x ≠ 0)
    (d : J → E) (A : J → E → F →L[ℝ] F) (C : E → F →L[ℝ] F) :
    (φ x)⁻¹ • ((∑ j, A j x (fderiv ℝ (fun y => φ y • u y) x (d j))) +
        C x (φ x • u x)) =
      ((∑ j, A j x (fderiv ℝ u x (d j))) + C x (u x)) +
        ∑ j, (fderiv ℝ φ x (d j) / φ x) • A j x (u x) := by
  rw [fderiv_fun_smul hφ hu]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, Finset.sum_add_distrib,
    smul_add, Finset.smul_sum, smul_smul, inv_mul_cancel₀ hn, one_smul]
  simp only [div_eq_mul_inv, mul_comm (φ x)⁻¹]
  abel

private theorem physical_target_gram_value
    (z : EuclideanSpace ℝ (Fin 3 × Fin 4)) (i : Fin 3 × Fin 4) :
    (Matrix.toEuclideanCLM (n := Fin 3 × Fin 4) (𝕜 := ℝ)
      (Matrix.diagonal (fun i : Fin 3 × Fin 4 => if i.2 = 0 then (1 : ℝ) else 2)) z) i =
        (if i.2 = 0 then (1 : ℝ) else 2) * z i := by
  classical
  change Matrix.mulVec (Matrix.diagonal (fun i : Fin 3 × Fin 4 => if i.2 = 0 then (1 : ℝ) else 2))
    (WithLp.ofLp z) i = _
  simp [Matrix.mulVec, Matrix.diagonal, dotProduct]


private theorem local_bilinear_test
    {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U : Set E) (hU : IsOpen U) (c : E → G) (hc : ContDiffOn ℝ ∞ c U)
    (f : E → F) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U) (B : G →L[ℝ] F →L[ℝ] H) :
    ContDiff ℝ ∞ (fun x => B (c x) (f x)) ∧
      HasCompactSupport (fun x => B (c x) (f x)) ∧
      tsupport (fun x => B (c x) (f x)) ⊆ tsupport f := by
  have hs : tsupport (fun x => B (c x) (f x)) ⊆ tsupport f := by
    apply closure_mono
    intro x hx
    contrapose! hx
    simp only [Function.mem_support, not_not] at hx ⊢
    simp [hx]
  refine ⟨?_,hfc.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (B.contDiff.contDiffAt.comp x (hc.contDiffAt (hU.mem_nhds (hfs hx)))).clm_apply hf.contDiffAt
  · apply (show ContDiffAt ℝ ∞ (fun _ : E => (0 : H)) x from contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [hy]



private theorem compact_inner_integration_by_parts
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (f g : E → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (d : E) :
    (∫ x, inner ℝ (fderiv ℝ f x d) (g x) ∂μ) =
      -(∫ x, inner ℝ (f x) (fderiv ℝ g x d) ∂μ) := by
  have hdf : ContDiff ℝ ∞ (fun x => fderiv ℝ f x d) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hdg : ContDiff ℝ ∞ (fun x => fderiv ℝ g x d) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hi1 : Integrable (fun x => inner ℝ (fderiv ℝ f x d) (g x)) μ := by
    exact (hdf.continuous.inner hg.continuous).integrable_of_hasCompactSupport
      (hfc.fderiv_apply ℝ d |>.of_isClosed_subset (isClosed_tsupport _)
        (by apply closure_mono; intro x hx; contrapose! hx; simp_all [Function.mem_support]))
  have hi2 : Integrable (fun x => inner ℝ (f x) (fderiv ℝ g x d)) μ := by
    exact (hf.continuous.inner hdg.continuous).integrable_of_hasCompactSupport
      (hfc.of_isClosed_subset (isClosed_tsupport _)
        (by apply closure_mono; intro x hx; contrapose! hx; simp_all [Function.mem_support]))
  have hi0 : Integrable (fun x => inner ℝ (f x) (g x)) μ := by
    exact (hf.continuous.inner hg.continuous).integrable_of_hasCompactSupport
      (hfc.of_isClosed_subset (isClosed_tsupport _)
        (by apply closure_mono; intro x hx; contrapose! hx; simp_all [Function.mem_support]))
  have hh := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (μ := μ) (v := d) hi1 hi2 hi0
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)
  change (∫ x, inner ℝ (f x) (fderiv ℝ g x d) ∂μ) =
    -(∫ x, inner ℝ (fderiv ℝ f x d) (g x) ∂μ) at hh
  linarith


private theorem density_adjoint_flux_derivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    (ρ : E → ℝ) (A : E → F →L[ℝ] F) (z : E → F) (x d : E)
    (hρ : DifferentiableAt ℝ ρ x) (hA : DifferentiableAt ℝ A x)
    (hz : DifferentiableAt ℝ z x) :
    fderiv ℝ (fun y => ρ y • (A y).adjoint (z y)) x d =
      fderiv ℝ ρ x d • (A x).adjoint (z x) +
        ρ x • ((fderiv ℝ A x d).adjoint (z x) + (A x).adjoint (fderiv ℝ z x d)) := by
  let ad : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
    ContinuousLinearMap.adjoint.toContinuousLinearMap
  have hs := ad.hasFDerivAt.comp x hA.hasFDerivAt
  have hp := hρ.hasFDerivAt.smul (hs.clm_apply hz.hasFDerivAt)
  change fderiv ℝ (ρ • fun y => ((ad : (F →L[ℝ] F) → (F →L[ℝ] F)) ∘ A) y (z y)) x d = _
  rw [hp.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  change ρ x • ((A x).adjoint (fderiv ℝ z x d) + (fderiv ℝ A x d).adjoint (z x)) +
    fderiv ℝ ρ x d • (A x).adjoint (z x) = _
  abel


private theorem local_density_one_green
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (U : Set E) (hU : IsOpen U) (ρ : E → ℝ) (A : E → F →L[ℝ] F)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hρpos : ∀ x ∈ U, 0 < ρ x)
    (hA : ContDiffOn ℝ ∞ A U) (w z : E → F)
    (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z)
    (hwc : HasCompactSupport w) (hzc : HasCompactSupport z)
    (hws : tsupport w ⊆ U) (hzs : tsupport z ⊆ U) (d : E) :
    let left := fun x => ρ x * inner ℝ (A x (fderiv ℝ w x d)) (z x)
    let right := fun x => ρ x * inner ℝ (w x)
      (-(A x).adjoint (fderiv ℝ z x d + (fderiv ℝ ρ x d / ρ x) • z x) -
        (fderiv ℝ A x d).adjoint (z x))
    IntegrableOn left U μ ∧ IntegrableOn right U μ ∧
      (∫ x in U, left x ∂μ) = ∫ x in U, right x ∂μ := by
  intro left right
  let ad : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) := ContinuousLinearMap.adjoint.toContinuousLinearMap
  let η := fun x => ρ x • (A x).adjoint (z x)
  have hcoeff : ContDiffOn ℝ ∞ (fun x => ρ x • (A x).adjoint) U :=
    hρ.smul (ad.contDiff.comp_contDiffOn hA)
  obtain ⟨hη,hηc,hηs⟩ := local_bilinear_test U hU _ hcoeff z hz hzc hzs
    (ContinuousLinearMap.id ℝ (F →L[ℝ] F))
  change ContDiff ℝ ∞ η at hη
  change HasCompactSupport η at hηc
  have hdw : ContDiff ℝ ∞ (fun x => fderiv ℝ w x d) :=
    (hw.fderiv_right (by simp)).clm_apply contDiff_const
  have hdη : ContDiff ℝ ∞ (fun x => fderiv ℝ η x d) :=
    (hη.fderiv_right (by simp)).clm_apply contDiff_const
  let L := fun x => inner ℝ (fderiv ℝ w x d) (η x)
  let R := fun x => - inner ℝ (w x) (fderiv ℝ η x d)
  have hLc : HasCompactSupport L := by
    apply (hwc.fderiv_apply ℝ d).of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro x hx
    contrapose! hx
    simp_all [L,Function.mem_support]
  have hRc : HasCompactSupport R := by
    apply hwc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro x hx
    contrapose! hx
    simp_all [R,Function.mem_support]
  have hLi : Integrable L μ := (hdw.continuous.inner hη.continuous).integrable_of_hasCompactSupport hLc
  have hRi : Integrable R μ := (hw.continuous.inner hdη.continuous).neg.integrable_of_hasCompactSupport hRc
  have hLeq : ∀ x, left x = L x := by
    intro x
    simp only [left,L,η,inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  have hReq : ∀ x ∈ U, right x = R x := by
    intro x hx
    have hd := density_adjoint_flux_derivative ρ A z x d
      ((hρ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      ((hA.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      (hz.differentiable (by simp) x)
    change right x = -inner ℝ (w x) (fderiv ℝ (fun x => ρ x • (A x).adjoint (z x)) x d)
    rw [hd]
    dsimp only [right]
    simp only [map_add,map_smul,inner_sub_right,inner_neg_right,inner_add_right,
      inner_smul_right]
    field_simp [ne_of_gt (hρpos x hx)]
    <;> ring
  have hlefti : IntegrableOn left U μ := (hLi.integrableOn).congr
    (Filter.Eventually.of_forall (fun x => (hLeq x).symm))
  have hrighti : IntegrableOn right U μ := (hRi.integrableOn).congr
    (by filter_upwards [ae_restrict_mem hU.measurableSet] with x hx; exact (hReq x hx).symm)
  refine ⟨hlefti,hrighti,?_⟩
  calc
    _ = ∫ x in U, L x ∂μ := integral_congr_ae (Filter.Eventually.of_forall hLeq)
    _ = ∫ x, L x ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hn : x ∉ tsupport w := fun h => hx (hws h)
      simp [L,fderiv_of_notMem_tsupport ℝ hn]
    _ = ∫ x, R x ∂μ := by
      simpa only [L,R,integral_neg] using compact_inner_integration_by_parts μ w η hw hη hwc hηc d
    _ = ∫ x in U, R x ∂μ := (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hn : x ∉ tsupport w := fun h => hx (hws h)
      simp [R,image_eq_zero_of_notMem_tsupport hn]).symm
    _ = _ := integral_congr_ae (by
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      exact (hReq x hx).symm)


private theorem compact_inner_integrable
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f g : E → F)
    (hf : Continuous f) (hg : Continuous g) (hfc : HasCompactSupport f) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  apply (hf.inner hg).integrable_of_hasCompactSupport
  apply hfc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  intro x hx
  contrapose! hx
  simp_all [Function.mem_support]

private theorem local_density_green
    {E F J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [Fintype J]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (U : Set E) (hU : IsOpen U) (ρ : E → ℝ)
    (A : J → E → F →L[ℝ] F) (C : E → F →L[ℝ] F) (d : J → E)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hρpos : ∀ x ∈ U, 0 < ρ x)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hC : ContDiffOn ℝ ∞ C U)
    (w z : E → F) (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z)
    (hwc : HasCompactSupport w) (hzc : HasCompactSupport z)
    (hws : tsupport w ⊆ U) (hzs : tsupport z ⊆ U) :
    let P := fun x => (∑ j, A j x (fderiv ℝ w x (d j))) + C x (w x)
    let Pstar := fun x => -(∑ j, (A j x).adjoint
        (fderiv ℝ z x (d j) + (fderiv ℝ ρ x (d j) / ρ x) • z x)) +
      ((C x).adjoint - ∑ j, (fderiv ℝ (A j) x (d j)).adjoint) (z x)
    IntegrableOn (fun x => ρ x * inner ℝ (P x) (z x)) U μ ∧
    IntegrableOn (fun x => ρ x * inner ℝ (w x) (Pstar x)) U μ ∧
      (∫ x in U, ρ x * inner ℝ (P x) (z x) ∂μ) =
        ∫ x in U, ρ x * inner ℝ (w x) (Pstar x) ∂μ := by
  intro P Pstar
  classical
  let Lj := fun j x => ρ x * inner ℝ (A j x (fderiv ℝ w x (d j))) (z x)
  let Rj := fun j x => ρ x * inner ℝ (w x)
    (-(A j x).adjoint (fderiv ℝ z x (d j) + (fderiv ℝ ρ x (d j) / ρ x) • z x) -
      (fderiv ℝ (A j) x (d j)).adjoint (z x))
  have hj (j : J) := local_density_one_green μ U hU ρ (A j) hρ hρpos (hA j)
    w z hw hz hwc hzc hws hzs (d j)
  let Z := fun x => ρ x * inner ℝ (C x (w x)) (z x)
  obtain ⟨hD,hDc,_⟩ := local_bilinear_test U hU (fun x => ρ x • C x) (hρ.smul hC)
    w hw hwc hws (ContinuousLinearMap.id ℝ (F →L[ℝ] F))
  have hZi : IntegrableOn Z U μ := by
    have hi := compact_inner_integrable μ _ z hD.continuous hz.continuous hDc
    apply hi.integrableOn.congr
    exact Filter.Eventually.of_forall fun x => by simp [Z,real_inner_smul_left]
  have hle (x : E) : ρ x * inner ℝ (P x) (z x) = (∑ j, Lj j x) + Z x := by
    simp [P,Lj,Z,sum_inner,inner_add_left,Finset.mul_sum,mul_add]
  have hre (x : E) : ρ x * inner ℝ (w x) (Pstar x) = (∑ j, Rj j x) + Z x := by
    simp only [Pstar,Rj,Z,inner_add_right,inner_neg_right,inner_sub_right,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
      inner_sum,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub,mul_add,
      mul_neg,Finset.sum_neg_distrib,ContinuousLinearMap.adjoint_inner_right]
    ring
  have hLi : IntegrableOn (fun x => (∑ j, Lj j x) + Z x) U μ :=
    (integrable_finset_sum _ (fun j _ => (hj j).1)).add hZi
  have hRi : IntegrableOn (fun x => (∑ j, Rj j x) + Z x) U μ :=
    (integrable_finset_sum _ (fun j _ => (hj j).2.1)).add hZi
  refine ⟨hLi.congr (Filter.Eventually.of_forall fun x => (hle x).symm),
    hRi.congr (Filter.Eventually.of_forall fun x => (hre x).symm),?_⟩
  simp_rw [hle,hre]
  rw [integral_add (integrable_finset_sum _ (fun j _ => (hj j).1)) hZi,
    integral_add (integrable_finset_sum _ (fun j _ => (hj j).2.1)) hZi,
    integral_finset_sum _ (fun j _ => (hj j).1),
    integral_finset_sum _ (fun j _ => (hj j).2.1)]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => (hj j).2.2)


private theorem weighted_local_density_green
    {E F J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [Fintype J]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (U : Set E) (hU : IsOpen U) (ρ φ : E → ℝ)
    (A : J → E → F →L[ℝ] F) (C : E → F →L[ℝ] F) (d : J → E)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hpos : ∀ x ∈ U, 0 < ρ x ∧ 0 < φ x)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hC : ContDiffOn ℝ ∞ C U)
    (u v : E → F) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v)
    (hus : tsupport u ⊆ U) (hvs : tsupport v ⊆ U) :
    let P := fun (w : E → F) x => (∑ j, A j x (fderiv ℝ w x (d j))) + C x (w x)
    let Pstar := fun (z : E → F) x => -(∑ j, (A j x).adjoint
        (fderiv ℝ z x (d j) + (fderiv ℝ ρ x (d j) / ρ x) • z x)) +
      ((C x).adjoint - ∑ j, (fderiv ℝ (A j) x (d j)).adjoint) (z x)
    let Q := fun (w : E → F) x => (φ x)⁻¹ • P (fun y => φ y • w y) x
    let Qstar := fun (z : E → F) x => φ x • Pstar (fun y => (φ y)⁻¹ • z y) x
    IntegrableOn (fun x => ρ x * inner ℝ (Q u x) (v x)) U μ ∧
    IntegrableOn (fun x => ρ x * inner ℝ (u x) (Qstar v x)) U μ ∧
      (∫ x in U, ρ x * inner ℝ (Q u x) (v x) ∂μ) =
        ∫ x in U, ρ x * inner ℝ (u x) (Qstar v x) ∂μ := by
  intro P Pstar Q Qstar
  let w := fun x => φ x • u x
  let z := fun x => (φ x)⁻¹ • v x
  obtain ⟨hw,hwc,hws⟩ := local_bilinear_test U hU φ hφ u hu huc hus
    (ContinuousLinearMap.lsmul ℝ ℝ)
  have hφinv : ContDiffOn ℝ ∞ (fun x => (φ x)⁻¹) U :=
    hφ.inv (fun x hx => ne_of_gt (hpos x hx).2)
  obtain ⟨hz,hzc,hzs⟩ := local_bilinear_test U hU _ hφinv v hv hvc hvs
    (ContinuousLinearMap.lsmul ℝ ℝ)
  have hg := local_density_green μ U hU ρ A C d hρ (fun x hx => (hpos x hx).1) hA hC
    w z hw hz hwc hzc (hws.trans hus) (hzs.trans hvs)
  have hleft (x : E) : ρ x * inner ℝ (Q u x) (v x) = ρ x * inner ℝ (P w x) (z x) := by
    simp only [Q,w,z,real_inner_smul_left,inner_smul_right]
  have hright (x : E) : ρ x * inner ℝ (u x) (Qstar v x) = ρ x * inner ℝ (w x) (Pstar z x) := by
    simp only [Qstar,w,z,real_inner_smul_left,inner_smul_right]
  refine ⟨hg.1.congr (Filter.Eventually.of_forall fun x => (hleft x).symm),
    hg.2.1.congr (Filter.Eventually.of_forall fun x => (hright x).symm),?_⟩
  simp_rw [hleft,hright]
  exact hg.2.2

theorem original_physical_density_and_weight_give_the_exact_formal_dual_and_target_gram :
let E := EuclideanSpace ℝ (Fin 4)
    let I := Fin 3 × Fin 4
    let F := EuclideanSpace ℝ I
    let M := F →L[ℝ] F
    let e := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)
    let gram : M :=
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (Matrix.diagonal (fun i : I => if i.2 = 0 then (1 : ℝ) else 2))
    ∀ (U : Set E) (ρ φ : E → ℝ) (A : Fin 4 → E → M) (C : E → M),
      IsOpen U → ContDiffOn ℝ ∞ ρ U → ContDiffOn ℝ ∞ φ U →
      (∀ x ∈ U, 0 < ρ x ∧ 0 < φ x) →
      (∀ j, ContDiffOn ℝ ∞ (A j) U) → ContDiffOn ℝ ∞ C U →
      let P := fun (u : E → F) (x : E) =>
        (∑ j : Fin 4, A j x (fderiv ℝ u x (e j))) + C x (u x)
      let Pstar := fun (v : E → F) (x : E) =>
        (-(∑ j : Fin 4, (A j x).adjoint
          (fderiv ℝ v x (e j) + (fderiv ℝ ρ x (e j) / ρ x) • v x))) +
        ((C x).adjoint - ∑ j : Fin 4, (fderiv ℝ (A j) x (e j)).adjoint) (v x)
      let Q := fun (u : E → F) (x : E) =>
        (φ x)⁻¹ • P (fun y => φ y • u y) x
      let Qstar := fun (v : E → F) (x : E) =>
        φ x • Pstar (fun y => (φ y)⁻¹ • v y) x
      (∀ z : F, ∀ i : I, (gram z) i = (if i.2 = 0 then (1 : ℝ) else 2) * z i) ∧
      (∀ (u : E → F), ContDiff ℝ ∞ u → ∀ x ∈ U,
        Q u x = P u x + ∑ j : Fin 4,
          (fderiv ℝ φ x (e j) / φ x) • A j x (u x)) ∧
      ∀ (u v : E → F), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
        HasCompactSupport u → HasCompactSupport v → tsupport u ⊆ U → tsupport v ⊆ U →
        IntegrableOn (fun x => ρ x * inner ℝ (Q u x) (v x)) U ∧
        IntegrableOn (fun x => ρ x * inner ℝ (u x) (Qstar v x)) U ∧
        (∫ x in U, ρ x * inner ℝ (Q u x) (v x)) =
          ∫ x in U, ρ x * inner ℝ (u x) (Qstar v x) ∧
        (∫ x in U, ρ x * inner ℝ (Q u x) (gram (v x))) =
          ∫ x in U, ρ x * inner ℝ (u x) (Qstar (fun y => gram (v y)) x)
 := by
  intro E I F M e gram U ρ φ A C hU hρ hφ hpos hA hC P Pstar Q Qstar
  refine ⟨physical_target_gram_value,?_,?_⟩
  · intro u hu x hx
    exact weighted_first_order_formula φ u x
      ((hφ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      (hu.differentiable (by simp) x) (ne_of_gt (hpos x hx).2) e A C
  · intro u v hu hv huc hvc hus hvs
    have hgreen := weighted_local_density_green (volume : Measure E) U hU ρ φ A C e hρ hφ hpos hA hC
      u v hu hv huc hvc hus hvs
    have hgv : ContDiff ℝ ∞ (fun y => gram (v y)) := gram.contDiff.comp hv
    have hgs : tsupport (fun y => gram (v y)) ⊆ tsupport v :=
      tsupport_comp_subset gram.map_zero v
    have hgc : HasCompactSupport (fun y => gram (v y)) :=
      hvc.of_isClosed_subset (isClosed_tsupport _) hgs
    have hgram := weighted_local_density_green (volume : Measure E) U hU ρ φ A C e hρ hφ hpos hA hC
      u (fun y => gram (v y)) hu hgv huc hgc hus (hgs.trans hvs)
    exact ⟨hgreen.1,hgreen.2.1,hgreen.2.2,hgram.2.2⟩

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "AGY20:PHYSICAL_DENSITY_WEIGHT_AND_GRAM_GREEN_END:NOT_PASS"
  out.flush


-- Every reference is to the immutable AGY17 .olean pinned in PARENTS.json.
elab "body17% " key:str : term => do
  let root := Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str "OriginalASDBodyChartParametrix"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

section HigherFourierGraphs
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private abbrev BodyE := EuclideanSpace ℝ (Fin 4)
private abbrev BodyI := Fin 3 × Fin 4
private abbrev BodyF := EuclideanSpace ℝ BodyI
private abbrev BodyM := BodyF →L[ℝ] BodyF
private abbrev BodyT := UnitAddTorus (Fin 4)
private abbrev BodyH := Lp BodyF 2 (volume : Measure BodyT)
private theorem body_frequency_value (j : Fin 4) (k : Fin 4 → ℤ) :
    (body17% "frequency") j k = Complex.I * (k j : ℂ) := rfl
private abbrev Words (r : ℕ) := Σ k : Fin (r + 1), Fin k.val → Fin 4
private abbrev WordSpace (r : ℕ) := PiLp 2 (fun _ : Words r => BodyH)
private def emptyWord (r : ℕ) : Words r := ⟨⟨0,Nat.succ_pos r⟩,fun i => Fin.elim0 i⟩
private def wordFrequency (r : ℕ) (a : Words r) (k : Fin 4 → ℤ) : ℂ :=
  ∏ i : Fin a.1.val, Complex.I * (k (a.2 i) : ℂ)
private theorem emptyWord_frequency (r : ℕ) (k : Fin 4 → ℤ) : wordFrequency r (emptyWord r) k = 1 := by
  change (∏ i : Fin 0, Complex.I * (k (Fin.elim0 i) : ℂ)) = 1
  simp
private theorem wordFrequency_zero (r : ℕ) (a : Words r) (ha : a.1.val = 0) (k : Fin 4 → ℤ) :
    wordFrequency r a k = 1 := by
  haveI : IsEmpty (Fin a.1.val) := by rw [ha]; infer_instance
  simp [wordFrequency]
private def wordProj (r : ℕ) (a : Words r) : WordSpace r →L[ℝ] BodyH :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Words r => BodyH) a
private def bodyFc (i : BodyI) (k : Fin 4 → ℤ) : BodyH →L[ℝ] ℂ := (body17% "fcRead") i k
private theorem bodyFc_apply (i : BodyI) (k : Fin 4 → ℤ) (u : BodyH) :
    bodyFc i k u = UnitAddTorus.mFourierCoeff (fun z : BodyT => (WithLp.ofLp (u z) i : ℂ)) k :=
  (body17% "fcRead_apply") i k u
private theorem bodyFc_separates (u : BodyH) (hu : ∀ i k, bodyFc i k u = 0) : u = 0 :=
  (body17% "fcRead_separates") u hu
private def wordConstraint (r : ℕ) (a : Words r) (i : BodyI) (k : Fin 4 → ℤ) :
    WordSpace r →L[ℝ] ℂ :=
  (bodyFc i k).comp (wordProj r a) -
    wordFrequency r a k • (bodyFc i k).comp (wordProj r (emptyWord r))
private def wordGraph (r : ℕ) : Submodule ℝ (WordSpace r) :=
  ⨅ a, ⨅ i, ⨅ k, (wordConstraint r a i k).ker
private theorem wordGraph_closed (r : ℕ) : IsClosed (wordGraph r : Set (WordSpace r)) := by
  simp only [wordGraph,Submodule.coe_iInf]
  exact isClosed_iInter fun a => isClosed_iInter fun i => isClosed_iInter fun k =>
    (wordConstraint r a i k).isClosed_ker
private theorem wordGraph_mem (r : ℕ) (z : WordSpace r) : z ∈ wordGraph r ↔
    ∀ (a : Words r) (i : BodyI) (k : Fin 4 → ℤ),
      bodyFc i k (WithLp.ofLp z a) = wordFrequency r a k *
        bodyFc i k (WithLp.ofLp z (emptyWord r)) := by
  simp only [wordGraph,Submodule.mem_iInf,LinearMap.mem_ker]
  change (∀ a i k, bodyFc i k (WithLp.ofLp z a) - wordFrequency r a k *
    bodyFc i k (WithLp.ofLp z (emptyWord r)) = 0) ↔ _
  simp only [sub_eq_zero]
private def wordRead (r : ℕ) : wordGraph r →L[ℝ] BodyH :=
  (wordProj r (emptyWord r)).comp (wordGraph r).subtypeL
private theorem wordRead_value (r : ℕ) (z : wordGraph r) :
    wordRead r z = WithLp.ofLp (z : WordSpace r) (emptyWord r) := rfl
private theorem wordRead_injective (r : ℕ) : Function.Injective (wordRead r) := by
  intro u v he
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext a
  apply sub_eq_zero.mp
  apply bodyFc_separates
  intro i k
  rw [map_sub,(wordGraph_mem r u.val).mp u.property a i k,
    (wordGraph_mem r v.val).mp v.property a i k]
  change wordFrequency r a k * bodyFc i k (wordRead r u) -
    wordFrequency r a k * bodyFc i k (wordRead r v) = 0
  rw [he,sub_self]
private def liftWord (r : ℕ) (a : Words r) : Words (r+1) :=
  ⟨Fin.castLE (Nat.le_succ (r+1)) a.1,a.2⟩
private theorem liftWord_empty (r : ℕ) : liftWord r (emptyWord r) = emptyWord (r+1) := rfl
private def lowerWordSlots (r : ℕ) : WordSpace (r+1) →L[ℝ] WordSpace r :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Words r => BodyH)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun a => wordProj (r+1) (liftWord r a)))
private theorem lowerWordSlots_mem (r : ℕ) (z : wordGraph (r+1)) :
    lowerWordSlots r z.val ∈ wordGraph r := by
  apply (wordGraph_mem r _).mpr
  intro a i k
  exact (wordGraph_mem (r+1) z.val).mp z.property (liftWord r a) i k
private def wordDown (r : ℕ) : wordGraph (r+1) →L[ℝ] wordGraph r :=
  ((lowerWordSlots r).comp (wordGraph (r+1)).subtypeL).codRestrict (wordGraph r) (lowerWordSlots_mem r)
private theorem wordDown_values (r : ℕ) (z : wordGraph (r+1)) (a : Words r) :
    WithLp.ofLp (wordDown r z : WordSpace r) a =
      WithLp.ofLp (z : WordSpace (r+1)) (liftWord r a) := rfl
private theorem wordDown_read (r : ℕ) :
    (wordRead r).comp (wordDown r) = wordRead (r+1) := by
  ext z
  rfl
private theorem wordDown_injective (r : ℕ) : Function.Injective (wordDown r) := by
  intro u v he
  apply wordRead_injective (r+1)
  exact congrArg (wordRead r) he

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "AGY20:FINITE_WORD_GRAPH_READ_AND_LOWER_END:NOT_PASS"
  out.flush

private abbrev FirstGraph := (body17% "graph1")
private abbrev FirstSpace := (body17% "W1")
private abbrev firstRead : FirstGraph →L[ℝ] BodyH := (body17% "read0")
private abbrev firstDeriv (j : Fin 4) : FirstGraph →L[ℝ] BodyH := (body17% "graphDerivative") j
private instance wordGraph_complete (r : ℕ) : CompleteSpace (wordGraph r) :=
  (wordGraph_closed r).completeSpace_coe

private def prependWord (r : ℕ) (j : Fin 4) (a : Words r) : Words (r+1) :=
  ⟨⟨a.1.val+1,Nat.succ_lt_succ a.1.isLt⟩,Fin.cases j a.2⟩
private theorem prependWord_frequency (r : ℕ) (j : Fin 4) (a : Words r) (k : Fin 4 → ℤ) :
    wordFrequency (r+1) (prependWord r j a) k =
      (Complex.I * (k j : ℂ)) * wordFrequency r a k := by
  change (∏ i : Fin (a.1.val+1), Complex.I * (k (Fin.cases j a.2 i) : ℂ)) = _
  rw [Fin.prod_univ_succ]
  rfl
private def derivativeWordSlots (r : ℕ) (j : Fin 4) : WordSpace (r+1) →L[ℝ] WordSpace r :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Words r => BodyH)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun a => wordProj (r+1) (prependWord r j a)))
private theorem derivativeWordSlots_mem (r : ℕ) (j : Fin 4) (z : wordGraph (r+1)) :
    derivativeWordSlots r j z.val ∈ wordGraph r := by
  apply (wordGraph_mem r _).mpr
  intro a i k
  change bodyFc i k (WithLp.ofLp z.val (prependWord r j a)) =
    wordFrequency r a k * bodyFc i k (WithLp.ofLp z.val (prependWord r j (emptyWord r)))
  rw [(wordGraph_mem (r+1) z.val).mp z.property (prependWord r j a) i k,
    (wordGraph_mem (r+1) z.val).mp z.property (prependWord r j (emptyWord r)) i k,
    prependWord_frequency,prependWord_frequency]
  simp only [emptyWord_frequency,mul_one]
  ring
private def wordDerivative (r : ℕ) (j : Fin 4) : wordGraph (r+1) →L[ℝ] wordGraph r :=
  ((derivativeWordSlots r j).comp (wordGraph (r+1)).subtypeL).codRestrict (wordGraph r)
    (derivativeWordSlots_mem r j)
private def firstWordSlots (r : ℕ) : WordSpace (r+1) →L[ℝ] FirstSpace :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin 4) => BodyH)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun s : Option (Fin 4) => s.elim
      (wordProj (r+1) (emptyWord (r+1)))
      (fun j => wordProj (r+1) (prependWord r j (emptyWord r)))))
private theorem firstWordSlots_mem (r : ℕ) (z : wordGraph (r+1)) : firstWordSlots r z.val ∈ FirstGraph := by
  apply ((body17% "graph1_mem") _).mpr
  intro i j k
  have hh := (wordGraph_mem (r+1) z.val).mp z.property (prependWord r j (emptyWord r)) i k
  change bodyFc i k (WithLp.ofLp z.val (prependWord r j (emptyWord r))) =
    (Complex.I * (k j : ℂ)) * bodyFc i k (WithLp.ofLp z.val (emptyWord (r+1)))
  rw [prependWord_frequency,emptyWord_frequency,mul_one] at hh
  exact hh
private def wordFirst (r : ℕ) : wordGraph (r+1) →L[ℝ] FirstGraph :=
  ((firstWordSlots r).comp (wordGraph (r+1)).subtypeL).codRestrict FirstGraph (firstWordSlots_mem r)
private theorem wordFirst_read (r : ℕ) (z : wordGraph (r+1)) :
    firstRead (wordFirst r z) = wordRead (r+1) z := rfl
private theorem wordFirst_derivative (r : ℕ) (j : Fin 4) (z : wordGraph (r+1)) :
    firstDeriv j (wordFirst r z) = wordRead r (wordDerivative r j z) := rfl

private def zeroWordSlots : BodyH →L[ℝ] WordSpace 0 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Words 0 => BodyH)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ BodyH))
private theorem zeroWordSlots_mem (u : BodyH) : zeroWordSlots u ∈ wordGraph 0 := by
  apply (wordGraph_mem 0 _).mpr
  intro a i k
  have h0 : a.1.val = 0 := Nat.lt_one_iff.mp a.1.isLt
  simp [wordFrequency,h0,zeroWordSlots,wordProj]
private def wordZero : BodyH →L[ℝ] wordGraph 0 :=
  zeroWordSlots.codRestrict (wordGraph 0) zeroWordSlots_mem
private theorem wordZero_read (u : BodyH) : wordRead 0 (wordZero u) = u := rfl

private def tailWord (r : ℕ) (a : Words (r+1)) (ha : a.1.val ≠ 0) : Words r :=
  ⟨⟨a.1.val-1,by omega⟩,fun i => a.2 ⟨i.val+1,by
    have hi : i.val < a.1.val-1 := i.isLt
    omega⟩⟩
private def headWord (r : ℕ) (a : Words (r+1)) (ha : a.1.val ≠ 0) : Fin 4 :=
  a.2 ⟨0,Nat.pos_of_ne_zero ha⟩
private theorem splitWord_frequency (r : ℕ) (a : Words (r+1)) (ha : a.1.val ≠ 0) (k : Fin 4 → ℤ) :
    wordFrequency (r+1) a k = (Complex.I * (k (headWord r a ha) : ℂ)) *
      wordFrequency r (tailWord r a ha) k := by
  rcases a with ⟨⟨n,hn⟩,a⟩
  cases n with
  | zero => exact (ha rfl).elim
  | succ n =>
    change (∏ i : Fin (n+1), Complex.I * (k (a i) : ℂ)) = _
    rw [Fin.prod_univ_succ]
    rfl
private def packWordSlots (r : ℕ) (u : BodyH) (d : Fin 4 → wordGraph r) : WordSpace (r+1) :=
  WithLp.toLp 2 (fun a => if ha : a.1.val = 0 then u else
    WithLp.ofLp (d (headWord r a ha) : WordSpace r) (tailWord r a ha))
private theorem packWordSlots_read (r : ℕ) (u : BodyH) (d : Fin 4 → wordGraph r) :
    WithLp.ofLp (packWordSlots r u d) (emptyWord (r+1)) = u := by
  simp [packWordSlots,emptyWord]
private theorem packWordSlots_mem (r : ℕ) (u : FirstGraph) (d : Fin 4 → wordGraph r)
    (hd : ∀ j, wordRead r (d j) = firstDeriv j u) :
    packWordSlots r (firstRead u) d ∈ wordGraph (r+1) := by
  apply (wordGraph_mem (r+1) _).mpr
  intro a i k
  rw [packWordSlots_read]
  by_cases ha : a.1.val = 0
  · change bodyFc i k (if h : a.1.val = 0 then firstRead u else
        WithLp.ofLp (d (headWord r a h) : WordSpace r) (tailWord r a h)) = _
    rw [dif_pos ha]
    rw [wordFrequency_zero (r+1) a ha,one_mul]
  · change bodyFc i k (if h : a.1.val = 0 then firstRead u else
        WithLp.ofLp (d (headWord r a h) : WordSpace r) (tailWord r a h)) = _
    rw [dif_neg ha]
    rw [(wordGraph_mem r _).mp (d (headWord r a ha)).property,splitWord_frequency r a ha]
    change wordFrequency r (tailWord r a ha) k * bodyFc i k (wordRead r (d (headWord r a ha))) = _
    rw [hd]
    have hh := ((body17% "graph1_mem") u.val).mp u.property i (headWord r a ha) k
    change bodyFc i k (firstDeriv (headWord r a ha) u) =
      (Complex.I * (k (headWord r a ha) : ℂ)) * bodyFc i k (firstRead u) at hh
    rw [hh]
    ring
private theorem word_lift_of_first_derivatives (r : ℕ) (u : FirstGraph) (d : Fin 4 → wordGraph r)
    (hd : ∀ j, wordRead r (d j) = firstDeriv j u) :
    ∃ z : wordGraph (r+1), wordRead (r+1) z = firstRead u := by
  exact ⟨⟨packWordSlots r (firstRead u) d,packWordSlots_mem r u d hd⟩,packWordSlots_read r _ d⟩


private theorem continuous_unique_lift
    {E V H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : V →L[ℝ] H) (hJ : Function.Injective J) (K : E →L[ℝ] H)
    (hex : ∀ x : E, ∃ y : V, J y = K x) :
    ∃ L : E →L[ℝ] V, J.comp L = K := by
  choose lift hlift using hex
  let l : E →ₗ[ℝ] V := {
    toFun := lift
    map_add' := by
      intro x y
      apply hJ
      simp only [map_add,hlift]
    map_smul' := by
      intro c x
      apply hJ
      simp only [map_smul,hlift,RingHom.id_apply] }
  have hc : Continuous l := by
    apply l.continuous_of_seq_closed_graph
    intro xs x y hx hy
    apply hJ
    have h1 := (J.continuous.tendsto y).comp hy
    have h2 := (K.continuous.tendsto x).comp hx
    have heq : J ∘ (l ∘ xs) = K ∘ xs := by
      funext n
      exact hlift (xs n)
    rw [heq] at h1
    exact (tendsto_nhds_unique h1 h2).trans (hlift x).symm
  exact ⟨⟨l,hc⟩,ContinuousLinearMap.ext hlift⟩


private abbrev bodyMultiplier (a : BodyE → BodyM) (ha : Continuous a) : BodyH →L[ℝ] BodyH :=
  (body17% "coefficientMultiplier") a ha
private abbrev bodyLattice : (Fin 4 → ℤ) → BodyE := (body17% "lattice")
private abbrev bodyDirection (j : Fin 4) : BodyE := EuclideanSpace.single j 1
private abbrev coeffDerivative (a : BodyE → BodyM) (j : Fin 4) : BodyE → BodyM :=
  fun x => fderiv ℝ a x (bodyDirection j)
private theorem coeffDerivative_smooth (a : BodyE → BodyM) (ha : ContDiff ℝ ∞ a) (j : Fin 4) :
    ContDiff ℝ ∞ (coeffDerivative a j) := (body17% "derivative_smooth") a ha j
private theorem coeffDerivative_periodic (a : BodyE → BodyM) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ n x, a (x+bodyLattice n) = a x) (j : Fin 4) :
    ∀ n x, coeffDerivative a j (x+bodyLattice n) = coeffDerivative a j x :=
  (body17% "derivative_periodic") a ha hp j

private theorem word_multiplier_lift : ∀ (r : ℕ) (a : BodyE → BodyM)
    (ha : ContDiff ℝ ∞ a) (hp : ∀ n x, a (x+bodyLattice n) = a x)
    (u : wordGraph r), ∃ v : wordGraph r,
      wordRead r v = bodyMultiplier a ha.continuous (wordRead r u) := by
  intro r
  induction r with
  | zero =>
    intro a ha hp u
    exact ⟨wordZero _,rfl⟩
  | succ r ih =>
    intro a ha hp u
    let u1 : FirstGraph := wordFirst r u
    let v1 : FirstGraph := (body17% "graphMultiplier") a ha hp u1
    have hv1 := (body17% "graphMultiplier_values") a ha hp u1
    have hd (j : Fin 4) := ih a ha hp (wordDerivative r j u)
    have hs (j : Fin 4) := ih (coeffDerivative a j) (coeffDerivative_smooth a ha j)
      (coeffDerivative_periodic a ha hp j) (wordDown r u)
    choose du hdu using hd
    choose su hsu using hs
    let d : Fin 4 → wordGraph r := fun j => du j + su j
    have hread (j : Fin 4) : wordRead r (d j) = firstDeriv j v1 := by
      rw [show wordRead r (d j) = wordRead r (du j) + wordRead r (su j) from map_add _ _ _,hdu,hsu]
      exact (hv1.2 j).symm
    obtain ⟨v,hv⟩ := word_lift_of_first_derivatives r v1 d hread
    refine ⟨v,hv.trans ?_⟩
    exact hv1.1

private theorem word_differential_lift (r : ℕ)
    (A : Fin 4 → BodyE → BodyM) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hpA : ∀ j n x, A j (x+bodyLattice n) = A j x)
    (B : BodyE → BodyM) (hB : ContDiff ℝ ∞ B)
    (hpB : ∀ n x, B (x+bodyLattice n) = B x) (u : wordGraph (r+1)) :
    ∃ v : wordGraph r, wordRead r v =
      (body17% "periodicDifferential") A (fun j => (hA j).continuous) B hB.continuous (wordFirst r u) := by
  have hd (j : Fin 4) := word_multiplier_lift r (A j) (hA j) (hpA j) (wordDerivative r j u)
  obtain ⟨zB,hzB⟩ := word_multiplier_lift r B hB hpB (wordDown r u)
  choose zA hzA using hd
  refine ⟨(∑ j, zA j)+zB,?_⟩
  rw [map_add,map_sum,hzB]
  simp_rw [hzA]
  rfl


private abbrev bodyDifferential (A : Fin 4 → BodyE → BodyM) (hA : ∀ j, Continuous (A j))
    (B : BodyE → BodyM) (hB : Continuous B) : FirstGraph →L[ℝ] BodyH :=
  (body17% "periodicDifferential") A hA B hB
private abbrev bodyFormalAdjoint (A : Fin 4 → BodyE → BodyM) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (B : BodyE → BodyM) (hB : Continuous B) : FirstGraph →L[ℝ] BodyH :=
  (body17% "periodicFormalAdjoint") A hA B hB

private theorem word_regularity_from_maximal
    (A : Fin 4 → BodyE → BodyM) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hpA : ∀ j n x, A j (x+bodyLattice n) = A j x)
    (B : BodyE → BodyM) (hB : ContDiff ℝ ∞ B)
    (hpB : ∀ n x, B (x+bodyLattice n) = B x)
    (hmax : ∀ u f : BodyH,
      (∀ v : FirstGraph, inner ℝ u (bodyFormalAdjoint A hA B hB.continuous v) =
        inner ℝ f (firstRead v)) ↔ ∃ x : FirstGraph, firstRead x = u ∧
          bodyDifferential A (fun i => (hA i).continuous) B hB.continuous x = f) :
    ∀ (r : ℕ) (u : FirstGraph) (f : wordGraph r),
      bodyDifferential A (fun i => (hA i).continuous) B hB.continuous u = wordRead r f →
        ∃ z : wordGraph (r+1), wordRead (r+1) z = firstRead u := by
  intro r
  induction r with
  | zero =>
    intro u f he
    exact word_lift_of_first_derivatives 0 u (fun j => wordZero (firstDeriv j u)) (fun _ => rfl)
  | succ r ih =>
    intro u f he
    obtain ⟨z,hz⟩ := ih u (wordDown r f) he
    have hzu : wordFirst r z = u := (body17% "read0_injective") hz
    have hc (j : Fin 4) := word_differential_lift r
      (fun i => coeffDerivative (A i) j) (fun i => coeffDerivative_smooth (A i) (hA i) j)
      (fun i => coeffDerivative_periodic (A i) (hA i) (hpA i) j)
      (coeffDerivative B j) (coeffDerivative_smooth B hB j) (coeffDerivative_periodic B hB hpB j) z
    choose c hcval using hc
    let rhs : Fin 4 → wordGraph r := fun j => wordDerivative r j f - c j
    have hrhs (j : Fin 4) : wordRead r (rhs j) =
        firstDeriv j (wordFirst r f) - (body17% "directionalOperator") A hA B hB j u := by
      rw [show wordRead r (rhs j) = wordRead r (wordDerivative r j f) - wordRead r (c j) from map_sub _ _ _,hcval]
      rw [hzu]
      rfl
    have hweak (j : Fin 4) := (body17% "weak_derivative_equation") A hA hpA B hB hpB
      u (wordFirst r f) he j
    have hxlift (j : Fin 4) := (hmax (firstDeriv j u) (wordRead r (rhs j))).mp
      (by rw [hrhs]; exact hweak j)
    choose x hx hPx using hxlift
    have hdlift (j : Fin 4) := ih (x j) (rhs j) (hPx j)
    choose d hd using hdlift
    exact word_lift_of_first_derivatives (r+1) u d (fun j => (hd j).trans (hx j))


private def weakWordData (Q : FirstGraph →L[ℝ] BodyH) (r : ℕ) : Submodule ℝ (BodyH × wordGraph r) where
  carrier := {p | ∀ v : FirstGraph, inner ℝ p.1 (Q v) = inner ℝ (wordRead r p.2) (firstRead v)}
  zero_mem' := by intro v; simp
  add_mem' := by
    intro p q hp hq v
    change inner ℝ (p.1+q.1) (Q v) = inner ℝ (wordRead r (p.2+q.2)) (firstRead v)
    rw [map_add,inner_add_left,inner_add_left,hp v,hq v]
  smul_mem' := by
    intro c p hp v
    change inner ℝ (c • p.1) (Q v) = inner ℝ (wordRead r (c • p.2)) (firstRead v)
    simp only [map_smul,real_inner_smul_left,hp v]
private theorem weakWordData_closed (Q : FirstGraph →L[ℝ] BodyH) (r : ℕ) :
    IsClosed (weakWordData Q r : Set (BodyH × wordGraph r)) := by
  change IsClosed {p : BodyH × wordGraph r | ∀ v : FirstGraph,
    inner ℝ p.1 (Q v) = inner ℝ (wordRead r p.2) (firstRead v)}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun v => isClosed_eq (continuous_fst.inner continuous_const)
    (((wordRead r).continuous.comp continuous_snd).inner continuous_const)
set_option backward.isDefEq.respectTransparency false in
private theorem weak_word_bound (Q : FirstGraph →L[ℝ] BodyH) (r : ℕ)
    (hex : ∀ (u : BodyH) (f : wordGraph r),
      (∀ v : FirstGraph, inner ℝ u (Q v) = inner ℝ (wordRead r f) (firstRead v)) →
        ∃ z : wordGraph (r+1), wordRead (r+1) z = u) :
    ∃ c > 0, ∀ (u : BodyH) (f : wordGraph r),
      (∀ v : FirstGraph, inner ℝ u (Q v) = inner ℝ (wordRead r f) (firstRead v)) →
        ∃ z : wordGraph (r+1), wordRead (r+1) z = u ∧ ‖z‖ ≤ c*(‖f‖+‖u‖) := by
  let D := weakWordData Q r
  letI : NormedSpace ℝ D := by dsimp only [D]; infer_instance
  letI : CompleteSpace D := (weakWordData_closed Q r).completeSpace_coe
  let K : D →L[ℝ] BodyH := (ContinuousLinearMap.fst ℝ BodyH (wordGraph r)).comp D.subtypeL
  obtain ⟨L,hL⟩ := continuous_unique_lift (E := D) (V := wordGraph (r+1)) (H := BodyH)
    (wordRead (r+1)) (wordRead_injective (r+1)) K
    (fun p => hex p.val.1 p.val.2 p.property)
  refine ⟨‖L‖+1,by positivity,?_⟩
  intro u f hw
  let p : D := ⟨(u,f),hw⟩
  refine ⟨L p,?_,?_⟩
  · exact DFunLike.congr_fun hL p
  · have hp : ‖p‖ ≤ ‖f‖+‖u‖ := by
      change max ‖u‖ ‖f‖ ≤ ‖f‖+‖u‖
      exact max_le (le_add_of_nonneg_left (norm_nonneg f)) (le_add_of_nonneg_right (norm_nonneg u))
    calc
      ‖L p‖ ≤ ‖L‖*‖p‖ := L.le_opNorm p
      _ ≤ ‖L‖*(‖f‖+‖u‖) := mul_le_mul_of_nonneg_left hp (norm_nonneg L)
      _ ≤ (‖L‖+1)*(‖f‖+‖u‖) := by nlinarith [norm_nonneg f,norm_nonneg u]

private theorem actual_all_finite_weak_bounds
    (A : Fin 4 → BodyE → BodyM) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hpA : ∀ j n x, A j (x+bodyLattice n) = A j x)
    (hsmall : ∀ i x, ‖A i x-(body17% "principalCoefficient") 1 i‖ ≤ (1/16:ℝ))
    (B : BodyE → BodyM) (hB : ContDiff ℝ ∞ B)
    (hpB : ∀ n x, B (x+bodyLattice n) = B x) :
    let P := bodyDifferential A (fun i => (hA i).continuous) B hB.continuous
    let Q := bodyFormalAdjoint A hA B hB.continuous
    ∀ r : ℕ, ∃ c > 0, ∀ (u : BodyH) (f : wordGraph r),
      ((∀ v : FirstGraph, inner ℝ u (Q v) = inner ℝ (wordRead r f) (firstRead v)) →
        ∃ z : wordGraph (r+1), wordRead (r+1) z = u ∧ ‖z‖ ≤ c*(‖f‖+‖u‖)) ∧
      ((∀ v : FirstGraph, inner ℝ u (P v) = inner ℝ (wordRead r f) (firstRead v)) →
        ∃ z : wordGraph (r+1), wordRead (r+1) z = u ∧ ‖z‖ ≤ c*(‖f‖+‖u‖)) := by
  intro P Q
  have hmax := (body17% "actual_maximal_domains") A hA hpA hsmall B hB.continuous
  have hmaxP := fun u f => (hmax u f).1
  let Ast := fun (i : Fin 4) (x : BodyE) => -(A i x).adjoint
  let ad : BodyM →L[ℝ] BodyM := ContinuousLinearMap.adjoint.toContinuousLinearMap
  have hast (i : Fin 4) : ContDiff ℝ ∞ (Ast i) := (ad.contDiff.comp (hA i)).neg
  have hpast : ∀ i n x, Ast i (x+bodyLattice n) = Ast i x := by
    intro i n x
    dsimp only [Ast]
    rw [hpA]
  let Bst := (body17% "adjointLower") A B
  have hbst : ContDiff ℝ ∞ Bst := (body17% "adjointLower_smooth") A hA B hB
  have hpbst : ∀ n x, Bst (x+bodyLattice n) = Bst x :=
    (body17% "adjointLower_periodic") A hA hpA B hpB
  have hQ : bodyDifferential Ast (fun i => (hast i).continuous) Bst hbst.continuous = Q := rfl
  let Qstar := bodyFormalAdjoint Ast hast Bst hbst.continuous
  have hpair := (body17% "periodicDifferential_integration_by_parts") A hA hpA B hB.continuous
  have hpairQ := (body17% "periodicDifferential_integration_by_parts") Ast hast hpast Bst hbst.continuous
  have hstar : Qstar = P := by
    apply ContinuousLinearMap.ext
    intro u
    apply sub_eq_zero.mp
    apply (body17% "read0_inner_separates")
    intro v
    rw [inner_sub_left]
    apply sub_eq_zero.mpr
    have hp := hpair u v
    have hq := hpairQ v u
    change inner ℝ (bodyDifferential Ast (fun i => (hast i).continuous) Bst hbst.continuous v)
      (firstRead u) = inner ℝ (firstRead v) (Qstar u) at hq
    rw [hQ] at hq
    calc
      inner ℝ (Qstar u) (firstRead v) = inner ℝ (firstRead v) (Qstar u) := real_inner_comm _ _
      _ = inner ℝ (Q v) (firstRead u) := hq.symm
      _ = inner ℝ (firstRead u) (Q v) := real_inner_comm _ _
      _ = inner ℝ (P u) (firstRead v) := hp.symm
  have hmaxQ : ∀ u f : BodyH,
      (∀ v : FirstGraph, inner ℝ u (Qstar v) = inner ℝ f (firstRead v)) ↔
        ∃ x : FirstGraph, firstRead x = u ∧
          bodyDifferential Ast (fun i => (hast i).continuous) Bst hbst.continuous x = f := by
    intro u f
    rw [hstar,hQ]
    exact (hmax u f).2
  intro r
  obtain ⟨Cp,hCp,hregP⟩ := weak_word_bound Q r (by
    intro u f hw
    obtain ⟨x,hx,hPx⟩ := (hmaxP u (wordRead r f)).mp hw
    obtain ⟨z,hz⟩ := word_regularity_from_maximal A hA hpA B hB hpB hmaxP r x f hPx
    exact ⟨z,hz.trans hx⟩)
  obtain ⟨Cq,hCq,hregQ⟩ := weak_word_bound P r (by
    intro u f hw
    have hw' : ∀ v : FirstGraph, inner ℝ u (Qstar v) = inner ℝ (wordRead r f) (firstRead v) := by
      rw [hstar]
      exact hw
    obtain ⟨x,hx,hQx⟩ := (hmaxQ u (wordRead r f)).mp hw'
    obtain ⟨z,hz⟩ := word_regularity_from_maximal Ast hast hpast Bst hbst hpbst hmaxQ r x f hQx
    exact ⟨z,hz.trans hx⟩)
  refine ⟨max Cp Cq,hCp.trans_le (le_max_left _ _),?_⟩
  intro u f
  constructor
  · intro hw
    obtain ⟨z,hz,hbound⟩ := hregP u f hw
    exact ⟨z,hz,hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · intro hw
    obtain ⟨z,hz,hbound⟩ := hregQ u f hw
    exact ⟨z,hz,hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩


theorem original_periodic_body_primal_and_adjoint_have_every_finite_weak_graph_order :
let E := EuclideanSpace ℝ (Fin 4)
    let I := Fin 3 × Fin 4
    let C := EuclideanSpace ℝ I
    let M := C →L[ℝ] C
    let G4 := Matrix (Fin 4) (Fin 4) ℝ
    let d := fun (j : Fin 4) => EuclideanSpace.single j (1 : ℝ)
    let w := 2 * Real.pi
    let box := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi}
    let closedBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Icc (-Real.pi) Real.pi}
    let haarBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let b := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let raw := fun (g : G4) (r j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
        ∑ k : Fin 6, ((if k = b q then 1 else 0) + Hodge g (b q) k) *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
    let a := fun (g : G4) (j : Fin 4) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (fun (r s : I) => if r.1 = s.1 then
          Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw g r.2 j s.2 else 0)
    let a0 := a (1 : G4)
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    let T := UnitAddTorus (Fin 4)
    let ν : Measure T := volume
    let readBox := fun (z : T) =>
      (WithLp.toLp 2 (w • (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : E)
    let toT := fun (x : E) (j : Fin 4) => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle)
    let H := Lp C 2 ν
    let W1 := PiLp 2 (fun _ : Option (Fin 4) => H)
    let W2 := PiLp 2 (fun _ : Option (Fin 4 × Option (Fin 4)) => H)
    let fc := fun (f : H) (r : I) (k : Fin 4 → ℤ) =>
      UnitAddTorus.mFourierCoeff (fun z : T => (WithLp.ofLp (f z) r : ℂ)) k
    let mult := fun (j : Fin 4) (k : Fin 4 → ℤ) => Complex.I * (k j : ℂ)
    let jet1 := fun (u : W1) => ∀ (r : I) (j : Fin 4) (k : Fin 4 → ℤ),
      fc (WithLp.ofLp u (some j)) r k = mult j k * fc (WithLp.ofLp u none) r k
    let jet2 := fun (u : W2) =>
      (∀ (r : I) (i : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, none))) r k = mult i k * fc (WithLp.ofLp u none) r k) ∧
      (∀ (r : I) (i j : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, some j))) r k =
          mult j k * fc (WithLp.ofLp u (some (i, none))) r k)
    ∀ (κ : Fin 3 → Fin 3 → Fin 3 → ℝ),
    ∃ δ > 0, ∀ (U K : Set E) (g : E → G4)
      (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : E → Fin 3 → Fin 4 → ℝ) (φ : E → ℝ),
    IsOpen U → IsCompact K → K ⊆ U → U ⊆ box →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U →
    ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ φ U →
    (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x) →
    let Aphys := fun (j : Fin 4) (x : E) => a (g x) j
    let cov := fun (j : Fin 4) (x : E) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
        (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
        (if r.1 = s.1 then Γ x j r.2 s.2 else 0))
    let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
      (cov j x + (fderiv ℝ φ x (d j) / φ x) • ContinuousLinearMap.id ℝ C)
    ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x : E | θ x = 1} ∧
    ∃ (Aper : Fin 4 → E → M) (Bper : E → M),
      (∀ j, ContDiff ℝ ∞ (Aper j)) ∧ ContDiff ℝ ∞ Bper ∧
      (∀ (n : Fin 4 → ℤ) x,
        let t : E := WithLp.toLp 2 (fun i => w * (n i : ℝ))
        (∀ j, Aper j (x + t) = Aper j x) ∧ Bper (x + t) = Bper x) ∧
      (∀ x ∈ closedBox, (∀ j, Aper j x = a0 j + θ x • (Aphys j x - a0 j)) ∧
        Bper x = θ x • lower x) ∧
      (∀ j x, ‖Aper j x - a0 j‖ ≤ (1 / 16 : ℝ)) ∧
      MeasurePreserving readBox ν (ENNReal.ofReal ((w ^ 4)⁻¹) • (volume : Measure E).restrict haarBox) ∧
      (∀ x ∈ haarBox, readBox (toT x) = x) ∧
    ∃ (S1 : Submodule ℝ W1) (S2 : Submodule ℝ W2),
      IsClosed (S1 : Set W1) ∧ IsClosed (S2 : Set W2) ∧
      (∀ u : W1, u ∈ S1 ↔ jet1 u) ∧ (∀ u : W2, u ∈ S2 ↔ jet2 u) ∧
    ∃ (J : S1 →L[ℝ] H) (I21 : S2 →L[ℝ] S1) (P Pstar : S1 →L[ℝ] H),
      Function.Injective J ∧
      (∀ u : S1, J u = WithLp.ofLp (u : W1) none) ∧
      (∀ z : S2, J (I21 z) = WithLp.ofLp (z : W2) none ∧ ∀ j : Fin 4,
        WithLp.ofLp (I21 z : W1) (some j) = WithLp.ofLp (z : W2) (some (j, none))) ∧
      (∀ u : S1, (fun z => P u z) =ᵐ[ν] fun z =>
        (∑ j : Fin 4, Aper j (readBox z) (WithLp.ofLp (u : W1) (some j) z)) +
          Bper (readBox z) (J u z)) ∧
      (∀ v : S1, (fun z => Pstar v z) =ᵐ[ν] fun z =>
        -(∑ j : Fin 4, (Aper j (readBox z)).adjoint (WithLp.ofLp (v : W1) (some j) z)) +
          ((Bper (readBox z)).adjoint -
            ∑ j : Fin 4, (fderiv ℝ (Aper j) (readBox z) (d j)).adjoint) (J v z)) ∧
      (∀ u v : S1, inner ℝ (P u) (J v) = inner ℝ (J u) (Pstar v)) ∧
      (∀ f : E → C, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ interior {x : E | θ x = 1} ∩ U →
        ∃ u : S1, (fun z => J u z) =ᵐ[ν] f ∘ readBox ∧
        (∀ j : Fin 4, (fun z => WithLp.ofLp (u : W1) (some j) z) =ᵐ[ν]
          fun z => fderiv ℝ f (readBox z) (d j)) ∧
        (fun z => P u z) =ᵐ[ν] fun z =>
          (∑ j : Fin 4, Aphys j (readBox z) (fderiv ℝ f (readBox z) (d j))) +
            lower (readBox z) (f (readBox z))) ∧
      (∃ c > 0, ∀ u : S1, ‖u‖ ≤ c * (‖P u‖ + ‖J u‖) ∧
        ‖u‖ ≤ c * (‖Pstar u‖ + ‖J u‖)) ∧
      (∀ u f : H,
        ((∀ v : S1, inner ℝ u (Pstar v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ P x = f) ∧
        ((∀ v : S1, inner ℝ u (P v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ Pstar x = f)) ∧
      let Words := fun r : ℕ => Σ k : Fin (r + 1), Fin k.val → Fin 4
      let G := fun (r : ℕ) => PiLp 2 (fun _ : Words r => H)
      let zword := fun r : ℕ => (⟨⟨0, Nat.succ_pos r⟩, fun i : Fin 0 => Fin.elim0 i⟩ : Words r)
      let mword := fun (r : ℕ) (a : Words r) (k : Fin 4 → ℤ) =>
        ∏ i : Fin a.1.val, mult (a.2 i) k
      let jeth := fun (r : ℕ) (z : G r) =>
        ∀ (a : Words r) (i : I) (k : Fin 4 → ℤ),
          fc (WithLp.ofLp z a) i k = mword r a k * fc (WithLp.ofLp z (zword r)) i k
      ∃ (S : ∀ r : ℕ, Submodule ℝ (G r)),
        (∀ r, IsClosed (S r : Set (G r))) ∧
        (∀ r z, z ∈ S r ↔ jeth r z) ∧
        ∃ (Jr : ∀ r : ℕ, S r →L[ℝ] H),
          (∀ r, Function.Injective (Jr r)) ∧
          (∀ r (z : S r), Jr r z = WithLp.ofLp (z : G r) (zword r)) ∧
          (∀ r, ∃ Idown : S (r + 1) →L[ℝ] S r,
            Function.Injective Idown ∧ (Jr r).comp Idown = Jr (r + 1) ∧
            ∀ (z : S (r + 1)) (a : Words r),
              WithLp.ofLp (Idown z : G r) a =
                WithLp.ofLp (z : G (r + 1)) ⟨Fin.castLE (Nat.le_succ (r + 1)) a.1, a.2⟩) ∧
          ∀ r : ℕ, ∃ c > 0, ∀ (u : H) (f : S r),
            ((∀ v : S1, inner ℝ u (Pstar v) = inner ℝ (Jr r f) (J v)) →
              ∃ z : S (r + 1), Jr (r + 1) z = u ∧ ‖z‖ ≤ c * (‖f‖ + ‖u‖)) ∧
            ((∀ v : S1, inner ℝ u (P v) = inner ℝ (Jr r f) (J v)) →
              ∃ z : S (r + 1), Jr (r + 1) z = u ∧ ‖z‖ ≤ c * (‖f‖ + ‖u‖))
 := by
  intro E I C M G4 d w box closedBox haarBox Hodge b raw a a0
  intro T ν readBox toT H W1 W2 fc mult jet1 jet2 κ
  obtain ⟨δ,hδ,hstage⟩ := (body17% "coefficient_stage") κ
  refine ⟨δ,hδ,?_⟩
  intro U K g Γ Aref φ hU hK hKU hUbox hg hΓ hAref hφ hdata
  intro Aphys cov lower
  obtain ⟨θ,hθ,hθc,hθs,hθ01,hθ1,A,B,hA,hB,hper,hmatch,hsmall⟩ :=
    hstage U K g Γ Aref φ hU hK hKU hUbox hg hΓ hAref hφ hdata
  refine ⟨θ,hθ,hθc,hθs,hθ01,hθ1,A,B,hA,hB,?_,hmatch,hsmall,?_,?_,?_⟩
  · intro n x
    exact hper n x
  · exact FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.1
  · exact FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.2.2.1
  · refine ⟨(body17% "graph1"),(body17% "graph2"),(body17% "graph1_closed"),(body17% "graph2_closed"),?_,?_,?_⟩
    · intro u
      simpa only [jet1,fc,mult,(body17% "fcRead_apply"),body_frequency_value] using (body17% "graph1_mem") u
    · intro u
      simpa only [jet2,fc,mult,(body17% "fcRead_apply"),body_frequency_value] using (body17% "graph2_mem") u
    · let P := bodyDifferential A (fun j => (hA j).continuous) B hB.continuous
      let Q := bodyFormalAdjoint A hA B hB.continuous
      have hAp : ∀ j n x, A j (x+bodyLattice n) = A j x := fun j n x => (hper n x).1 j
      have hBp : ∀ n x, B (x+bodyLattice n) = B x := fun n x => (hper n x).2
      have hpq : ∀ u v : FirstGraph, inner ℝ (P u) (firstRead v) = inner ℝ (firstRead u) (Q v) :=
        (body17% "periodicDifferential_integration_by_parts") A hA hAp B hB.continuous
      obtain ⟨_,_,_,_,c,hc,hcoer⟩ := (body17% "actual_first_order_estimates") A hA hsmall B hB.continuous
      have hmax := (body17% "actual_maximal_domains") A hA hAp hsmall B hB.continuous
      refine ⟨firstRead,(body17% "lower21"),P,Q,(body17% "read0_injective"),(fun _ => rfl),
        (body17% "lower21_values"),?_,?_,hpq,?_,⟨c,hc,hcoer⟩,hmax,?_⟩
      · exact (body17% "periodicDifferential_value") A (fun j => (hA j).continuous) B hB.continuous
      · exact (body17% "periodicFormalAdjoint_value") A hA B hB.continuous
      · intro f hf hfc hfs
        exact (body17% "physical_operator_core") U hUbox θ ((body17% "principalCoefficient") 1)
          (fun j x => (body17% "principalCoefficient") (g x) j)
          ((body17% "lowerCoefficient") κ g Γ Aref φ)
          A (fun j => (hA j).continuous) B hB.continuous hmatch f hf hfc hfs
      · refine ⟨wordGraph,wordGraph_closed,?_,wordRead,wordRead_injective,wordRead_value,?_,?_⟩
        · intro r z
          simpa only [bodyFc_apply,fc,mult,wordFrequency,emptyWord] using wordGraph_mem r z
        · intro r
          exact ⟨wordDown r,wordDown_injective r,wordDown_read r,wordDown_values r⟩
        · exact actual_all_finite_weak_bounds A hA hAp hsmall B hB hBp

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "AGY20:ALL_THREE_DECLARATIONS_SOURCE_EOF:NOT_PASS"
  out.flush


end HigherFourierGraphs


end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph


