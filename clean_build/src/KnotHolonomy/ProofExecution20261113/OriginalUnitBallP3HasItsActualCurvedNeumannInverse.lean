import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SameInverseWithItsActualBracket
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3DilationSuppliesItsActualSmallNeumannDefect
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombNeumannInverseWithItsActualSmallBracket

noncomputable section
open Filter Set MeasureTheory Function
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 4

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualCurvedNeumannInverse

open private perturbation_preserves_both_sides from KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SameInverseWithItsActualBracket
open private neumann_perturbation_linear from KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombNeumannInverseWithItsActualSmallBracket

private abbrev E4 := S4StereographicMetric.E4
private abbrev B := Metric.ball (0 : E4) 1
private abbrev S := ↥(Metric.sphere (0 : E4) 1)
private abbrev μ : Measure E4 := (volume : Measure E4).restrict B
private abbrev σ : Measure S := (volume : Measure E4).toSphere
private abbrev b := S4StereographicMetric.basis
private abbrev Adj := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev U := Lp Adj 3 μ
private abbrev B₀ := Lp Adj 3 σ
private abbrev B₁ := Lp Adj 3 (σ.prod σ)
private abbrev Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))

private abbrev weakSlot (f g : U) (i : Fin 4) : Prop :=
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
    (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, fderiv ℝ ψ x (b i) • f x ∂μ)

private abbrev weakPair (a : U × (Fin 4 → U)) : Prop :=
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
      -(∫ x : E4, fderiv ℝ ψ x (b i) • a.1 x ∂μ)

private theorem weak_rows_reorder (a : Jets) :
    ((∀ i : Fin 4, weakSlot a.1 (a.2.1 i) i) ∧
      (∀ i j : Fin 4, weakSlot (a.2.1 i) (a.2.2 i j) j)) ↔
      (weakPair (a.1, a.2.1) ∧ ∀ i : Fin 4, weakPair (a.2.1 i, a.2.2 i)) := by
  constructor
  · intro h
    exact ⟨fun ψ hψ hc hs i => h.1 i ψ hψ hc hs,
      fun i ψ hψ hc hs j => h.2 i j ψ hψ hc hs⟩
  · intro h
    exact ⟨fun i ψ hψ hc hs => h.1 ψ hψ hc hs i,
      fun i j ψ hψ hc hs => h.2 i ψ hψ hc hs j⟩

private theorem neumann_inverse_of_small_metric_defect
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (La E : X →L[ℝ] Y) (Ja : Y →L[ℝ] X) (Λ : ℝ)
    (hΛ : 0 ≤ Λ) (hJa : ∀ y : Y, ‖Ja y‖ ≤ Λ * ‖y‖)
    (hE : ‖E‖ ≤ (2 * (Λ + 1))⁻¹)
    (hLaJa : La.comp Ja = ContinuousLinearMap.id ℝ Y)
    (hJaLa : Ja.comp La = ContinuousLinearMap.id ℝ X) :
    ∃ (Ng : X →L[ℝ] X) (Jg : Y →L[ℝ] X),
      (∀ x : X, Ng (x + Ja (E x)) = x ∧ Ng x + Ja (E (Ng x)) = x) ∧
      (∀ x : X, ‖Ng x‖ ≤ 2 * ‖x‖) ∧
      Jg = Ng.comp Ja ∧
      (∀ y : Y, ‖Jg y‖ ≤ (2 * Λ) * ‖y‖) ∧
      (La + E).comp Jg = ContinuousLinearMap.id ℝ Y ∧
      Jg.comp (La + E) = ContinuousLinearMap.id ℝ X := by
  let K : X →L[ℝ] X := Ja.comp E
  have hDenom : 0 < 2 * (Λ + 1) := by positivity
  have hSmall : Λ * ‖E‖ ≤ 1 / 2 := by
    calc
      Λ * ‖E‖ ≤ Λ * (2 * (Λ + 1))⁻¹ := mul_le_mul_of_nonneg_left hE hΛ
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hDenom]
        linarith
  have hK (x : X) : ‖K.toLinearMap x‖ ≤ (1 / 2) * ‖x‖ := by
    change ‖Ja (E x)‖ ≤ (1 / 2) * ‖x‖
    calc
      ‖Ja (E x)‖ ≤ Λ * ‖E x‖ := hJa (E x)
      _ ≤ Λ * (‖E‖ * ‖x‖) := mul_le_mul_of_nonneg_left (E.le_opNorm x) hΛ
      _ = (Λ * ‖E‖) * ‖x‖ := (mul_assoc _ _ _).symm
      _ ≤ (1 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hSmall (norm_nonneg x)
  obtain ⟨N, hNLeft, hNRight, hNNorm⟩ := neumann_perturbation_linear K.toLinearMap hK
  let Ng : X →L[ℝ] X := N.mkContinuous 2 hNNorm
  let Jg := Ng.comp Ja
  have hNg (x : X) : Ng (x + Ja (E x)) = x ∧ Ng x + Ja (E (Ng x)) = x :=
    ⟨hNLeft x, hNRight x⟩
  have hJg (y : Y) : ‖Jg y‖ ≤ (2 * Λ) * ‖y‖ := by
    change ‖Ng (Ja y)‖ ≤ (2 * Λ) * ‖y‖
    calc
      ‖Ng (Ja y)‖ ≤ 2 * ‖Ja y‖ := hNNorm (Ja y)
      _ ≤ 2 * (Λ * ‖y‖) := mul_le_mul_of_nonneg_left (hJa y) (by norm_num)
      _ = (2 * Λ) * ‖y‖ := (mul_assoc _ _ _).symm
  refine ⟨Ng, Jg, hNg, fun x => hNNorm x, rfl, hJg, ?_⟩
  exact perturbation_preserves_both_sides La E Ja Jg Ng hLaJa hJaLa hNg rfl

theorem the_same_unit_ball_p3_has_its_actual_curved_neumann_inverse :
  let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lapC := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dc u i) C x (b i);
  let normalC := fun (u : E4 → ℝ) (θ : S) =>
    fderivWithin ℝ u C (θ : E4) (θ : E4);
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  0 < V ∧
  ∃ (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
    (H : Set A) = Weak ∧ (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧
    (∀ u v : H, (u.val 0 : F) = v.val 0 → u = v) ∧
    (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) ∧
    (∀ (t : ℝ), avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0)) ∧
    (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) ∧
    (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) ∧
    (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
    let test := fun (d : G) (u v : H) =>
      (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
          (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
    ∃ P : Submodule ℝ G,
      (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
      IsClosed (P : Set G) ∧
      ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
        (∀ d : P,
          let u : H := (inverse d).val;
          avg u = 0 ∧
          ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
          (∀ v : H, test d.val u v) ∧
          (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u)) ∧
        (∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a) ∧
        let p : ℝ := 3;
          let ep : ℝ≥0∞ := 3;
          letI : Fact (1 ≤ ep) := ⟨by norm_num [ep]⟩;
          let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
          let surf := fun h : E4 → ℝ =>
            (∫⁻ x : S, ENNReal.ofReal (|h (x : E4)| ^ p) ∂σ) +
            ∫⁻ q : S × S, ENNReal.ofReal (|h (q.2 : E4) - h (q.1 : E4)| ^ p /
              (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
          let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
          let W₂ := fun f : E4 → ℝ => N f + (∑ i : Fin 4, N (dc f i)) +
            ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc f i) j);
          ∃ Aₚ > (0 : ℝ),
            (∀ (d₀ : P) (fSmooth hSmooth : E4 → ℝ),
              ContDiff ℝ ∞ fSmooth → ContDiff ℝ ∞ hSmooth →
              surf hSmooth < ⊤ →
              (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
              (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ]
                (fun θ : S => hSmooth (θ : E4)) →
              let u : H := (inverse d₀).val;
              ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
                ContDiffOn ℝ ∞ uSmooth C ∧
                ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
                (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
                EqOn (lapC uSmooth) fSmooth C ∧
                (∀ θ : S, normalC uSmooth θ = hSmooth (θ : E4)) ∧
                ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
                (∫ x : E4, uSmooth x ∂μ) = 0 ∧
                (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
                TendstoUniformlyOn approximants uSmooth atTop C ∧
                (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
                TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C ∧
                MemLp uSmooth ep μ ∧ (∀ i : Fin 4, MemLp (dc uSmooth i) ep μ) ∧
                (∀ i j : Fin 4, MemLp (dc (dc uSmooth i) j) ep μ) ∧
                W₂ uSmooth ≤ Aₚ * (N fSmooth + (surf hSmooth).toReal ^ (1 / p))) ∧
            let BN := fun h : S → ℝ =>
              (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            let Jp := Lp ℝ ep μ;
            (∀ (data : P) (h : S → ℝ),
              let f : E4 → ℝ := (WithLp.ofLp data.val).1;
              MemLp f ep μ → Measurable h → BN h < ⊤ →
              (((WithLp.ofLp data.val).2 : M) : S → ℝ) =ᵐ[σ] h →
              let u : H := (inverse data).val;
              ∃ (U₀ : Jp) (U₁ : Fin 4 → Jp) (U₂ : Fin 4 → Fin 4 → Jp),
                (fun x : E4 => U₀ x) =ᵐ[μ] ((u.val 0 : F) : E4 → ℝ) ∧
                (∀ i : Fin 4, (fun x : E4 => U₁ i x) =ᵐ[μ] ((u.val i.succ : F) : E4 → ℝ)) ∧
                (∀ i j : Fin 4, ∀ ψ : E4 → ℝ,
                  ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, U₂ i j x * ψ x ∂μ) = -(∫ x : E4, U₁ i x * d ψ j x ∂μ)) ∧
                (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                N (fun x : E4 => U₀ x) + (∑ i : Fin 4, N (fun x : E4 => U₁ i x)) +
                  (∑ i : Fin 4, ∑ j : Fin 4, N (fun x : E4 => U₂ i j x)) ≤
                    Aₚ * (N f + (BN h).toReal ^ (1 / p))) ∧
            let C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel;
            letI : MeasurableSpace C₀ := borel C₀;
            letI : BorelSpace C₀ := ⟨rfl⟩;
            let I := Fin (Module.finrank ℝ C₀);
            let basis := stdOrthonormalBasis ℝ C₀;
            let coord := fun (a : I) (z : C₀) => (basis.repr z) a;
            let sumCoord := fun (v : I → ℝ) => ∑ a : I, v a • basis a;
            let VNorm := fun (f : E4 → C₀) => (eLpNorm f ep μ).toReal;
            let VB := fun h : S → C₀ =>
              (∫⁻ x : S, ENNReal.ofReal (‖h x‖ ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (‖h q.2 - h q.1‖ ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            ∃ lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap),
              (∀ (datum : I → P) (a : I), lift datum a = inverse (datum a)) ∧
              (∀ (f : E4 → C₀) (h : S → C₀),
                MemLp f 2 μ → MemLp f ep μ → Measurable h → MemLp h 2 σ → VB h < ⊤ →
                (∫ x : E4, f x ∂μ) + (∫ θ : S, h θ ∂σ) = 0 →
                ∃ datum : I → P,
                  (∀ a : I, (((WithLp.ofLp (datum a).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                    (fun x => coord a (f x))) ∧
                  (∀ a : I, (((WithLp.ofLp (datum a).val).2 : M) : S → ℝ) =ᵐ[σ]
                    (fun θ => -(coord a (h θ)))) ∧
                  let u := fun a : I => (lift datum a).val;
                  let J := fun (v : I → H) (k : Fin 5) (x : E4) =>
                    sumCoord (fun a => ((v a).val k : F) x);
                  let T := fun (v : I → H) (θ : S) => sumCoord (fun a => (trace (v a) : M) θ);
                  let testV := fun (w v : I → H) =>
                    (∑ i : Fin 4, ∫ x : E4, inner ℝ (J w i.succ x) (J v i.succ x) ∂μ) =
                      -(∫ θ : S, inner ℝ (h θ) (T v θ) ∂σ) -
                      (∫ x : E4, inner ℝ (f x) (J v 0 x) ∂μ);
                  (∀ a, avg (u a) = 0) ∧ (∫ x : E4, J u 0 x ∂μ) = 0 ∧
                  (∀ v : I → H, testV u v) ∧
                  (∀ w : I → H, (∀ a, avg (w a) = 0) → (∀ v : I → H, testV w v) → w = u) ∧
                  ∃ (U₀ : E4 → C₀) (U₁ : Fin 4 → E4 → C₀) (U₂ : Fin 4 → Fin 4 → E4 → C₀),
                    U₀ =ᵐ[μ] J u 0 ∧
                    (∀ i : Fin 4, U₁ i =ᵐ[μ] J u i.succ) ∧
                    MemLp U₀ ep μ ∧ (∀ i, MemLp (U₁ i) ep μ) ∧
                    (∀ i j, MemLp (U₂ i j) ep μ) ∧
                    (∀ i j, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                      tsupport ψ ⊆ B →
                      (∫ x : E4, ψ x • U₂ i j x ∂μ) = -(∫ x : E4, d ψ j x • U₁ i x ∂μ)) ∧
                    (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                    VNorm U₀ + (∑ i : Fin 4, VNorm (U₁ i)) +
                      (∑ i : Fin 4, ∑ j : Fin 4, VNorm (U₂ i j)) ≤
                        (Module.finrank ℝ C₀ : ℝ) * Aₚ *
                          (VNorm f + (VB h).toReal ^ (1 / p))) ∧
              let B₀ := Lp C₀ ep σ;
              let B₁ := Lp C₀ ep (σ.prod σ);
              let gap := fun (h : S → C₀) (q : S × S) =>
                ((dS q.1 q.2) ^ ((p + 2) / p))⁻¹ • (h q.2 - h q.1);
              let U := Lp C₀ ep μ;
              let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U));
              let Weak := fun (f g : U) (i : Fin 4) =>
                ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ);
              ∃ (Trace : Submodule ℝ (B₀ × B₁)) (W : Submodule ℝ Jets),
                (Trace : Set (B₀ × B₁)) =
                  {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} ∧
                (W : Set Jets) = {a | (∀ i : Fin 4, Weak a.1 (a.2.1 i) i) ∧
                  (∀ i j : Fin 4, Weak (a.2.1 i) (a.2.2 i j) j)} ∧
                IsClosed (Trace : Set (B₀ × B₁)) ∧ IsClosed (W : Set Jets) ∧
                CompleteSpace Trace ∧ CompleteSpace W ∧ Function.Injective (fun a : W => a.val.1) ∧
                let Data := U × Trace;
                ∃ (defect : Data →L[ℝ] C₀) (avgV : W →L[ℝ] C₀) (lapV : W →L[ℝ] U),
                  (∀ y : Data, defect y =
                    (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)) ∧
                  (∀ a : W, avgV a = V⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) ∧
                  (∀ a : W, lapV a = ∑ i : Fin 4, a.val.2.2 i i) ∧
                  let Ya := LinearMap.ker defect.toLinearMap;
                  let Wa := LinearMap.ker avgV.toLinearMap;
                  IsClosed (Ya : Set Data) ∧ IsClosed (Wa : Set W) ∧
                  CompleteSpace Ya ∧ CompleteSpace Wa ∧
                  ∃ J : Ya →L[ℝ] Wa,
                    (∀ y : Ya, ‖(J y).val.val‖ ≤ 3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ * ‖y.val‖) ∧
                    (∀ y : Ya,
                      let f : E4 → C₀ := y.val.1;
                      let h : S → C₀ := y.val.2.val.1;
                      let a : W := (J y).val;
                      lapV a = y.val.1 ∧
                      ∃ datum : I → P,
                        (∀ j : I, (((WithLp.ofLp (datum j).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                          (fun x => coord j (f x))) ∧
                        (∀ j : I, (((WithLp.ofLp (datum j).val).2 : M) : S → ℝ) =ᵐ[σ]
                          (fun θ => -(coord j (h θ)))) ∧
                        let u := fun j : I => (lift datum j).val;
                        let JH := fun (v : I → H) (k : Fin 5) (x : E4) =>
                          sumCoord (fun j => ((v j).val k : F) x);
                        let TH := fun (v : I → H) (θ : S) => sumCoord (fun j => (trace (v j) : M) θ);
                        ((fun x : E4 => a.val.1 x) =ᵐ[μ] JH u 0) ∧
                        (∀ i : Fin 4, (fun x : E4 => a.val.2.1 i x) =ᵐ[μ] JH u i.succ) ∧
                        (∀ v : I → H,
                          (∑ i : Fin 4, ∫ x : E4, inner ℝ (a.val.2.1 i x) (JH v i.succ x) ∂μ) =
                            -(∫ θ : S, inner ℝ (h θ) (TH v θ) ∂σ) -
                            (∫ x : E4, inner ℝ (f x) (JH v 0 x) ∂μ))) ∧
                    (∀ (R : E4 ≃ₗᵢ[ℝ] E4) (Q : C₀ ≃ₗᵢ[ℝ] C₀),
                      let rS := fun θ : S => (⟨R (θ : E4), by
                        change dist (R (θ : E4)) 0 = 1
                        calc
                          dist (R (θ : E4)) 0 = ‖R (θ : E4)‖ := dist_zero_right _
                          _ = ‖(θ : E4)‖ := R.norm_map _
                          _ = dist (θ : E4) 0 := (dist_zero_right _).symm
                          _ = 1 := θ.property
                      ⟩ : S)
                      let r := fun k i : Fin 4 => inner ℝ (b k) (R (b i));
                      ∃ (pullBulk : U ≃ₗᵢ[ℝ] U) (pullTrace : Trace ≃ₗᵢ[ℝ] Trace)
                        (pullY : Ya ≃ₗᵢ[ℝ] Ya) (pullW : W ≃L[ℝ] W)
                        (pullZeroMean : Wa ≃L[ℝ] Wa),
                        (∀ f : U, (fun x : E4 => pullBulk f x) =ᵐ[μ] fun x => Q (f (R x))) ∧
                        (∀ h : Trace, (fun θ : S => (pullTrace h).val.1 θ) =ᵐ[σ]
                          fun θ => Q (h.val.1 (rS θ))) ∧
                        (∀ h : Trace, (fun q : S × S => (pullTrace h).val.2 q) =ᵐ[σ.prod σ]
                          fun q => Q (h.val.2 (rS q.1, rS q.2))) ∧
                        (∀ y : Ya, (pullY y).val = (pullBulk y.val.1, pullTrace y.val.2)) ∧
                        (∀ a : W,
                          (pullW a).val.1 = pullBulk a.val.1 ∧
                          (∀ i : Fin 4, (pullW a).val.2.1 i =
                            ∑ k : Fin 4, r k i • pullBulk (a.val.2.1 k)) ∧
                          (∀ i j : Fin 4, (pullW a).val.2.2 i j =
                            ∑ k : Fin 4, ∑ l : Fin 4, (r k i * r l j) • pullBulk (a.val.2.2 k l))) ∧
                        (∀ a : Wa, (pullZeroMean a).val = pullW a.val) ∧
                        ∀ y : Ya, pullZeroMean (J y) = J (pullY y)) ∧
                    ∃ L : Wa →L[ℝ] Ya,
                      (∀ a : Wa, (L a).val.1 = lapV a.val) ∧
                      (∀ a : Wa, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ →
                        (∑ i : Fin 4, ∫ x : E4, d ψ i x • a.val.val.2.1 i x ∂μ) =
                          -(∫ x : E4, ψ x • (L a).val.1 x ∂μ) -
                            (∫ θ : S, ψ (θ : E4) • (L a).val.2.val.1 θ ∂σ)) ∧
                      L.comp J = ContinuousLinearMap.id ℝ Ya ∧
                      J.comp L = ContinuousLinearMap.id ℝ Wa ∧
                      let bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear;
                      let R := fun (c : Fin 4 → Lp C₀ 4 μ) (a : Wa) (x : E4) =>
                        ∑ i : Fin 4, bracket (c i x) (a.val.val.2.1 i x);
                      let NoFlux := fun (c : Fin 4 → Lp C₀ 4 μ) =>
                        ∀ u : E4 → C₀, ContDiff ℝ ∞ u → HasCompactSupport u →
                          (∫ x : E4, (∑ i : Fin 4, bracket (c i x)
                            (fderiv ℝ u x (b i))) ∂μ) = 0;
                      let weak := fun (a : U × (Fin 4 → U)) =>
                        ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                          ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
                            -(∫ x : E4, (fderiv ℝ ψ x (b i)) • a.1 x ∂μ)
                      let agrees := fun (F : E4 → C₀) (a : U × (Fin 4 → U)) =>
                        (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
                        ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))
                      let Λ : ℝ := 2 * (3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ);
                      ∃ Cbr > (0 : ℝ), ∃ ε > (0 : ℝ),
                        ∃ X : Submodule ℝ (U × (Fin 4 → U)),
                          (X : Set (U × (Fin 4 → U))) = {a | weak a} ∧
                          ∃ (tr : X →L[ℝ] Trace) (C : ℝ), 0 < C ∧ ‖tr‖ ≤ C ∧
                            (∀ F : E4 → C₀, ContDiff ℝ ∞ F → HasCompactSupport F →
                              ∃ a : X, agrees F a.val) ∧
                            (∀ (F : E4 → C₀) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → agrees F a.val →
                              (fun x : S => (tr a).val.1 x) =ᵐ[σ] (fun x : S => F (x : E4)) ∧
                              (fun q : S × S => (tr a).val.2 q) =ᵐ[σ.prod σ] gap (fun x : S => F (x : E4))) ∧
                            (∀ a : X, ∃ (F : ℕ → E4 → C₀) (approximants : ℕ → X),
                              (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ agrees (F n) (approximants n).val) ∧
                              Tendsto approximants atTop (nhds a) ∧ Tendsto (fun n => tr (approximants n)) atTop (nhds (tr a))) ∧
                            (∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
                              (∫ x : E4, (fderiv ℝ ψ x (b i)) • a.val.1 x ∂μ) =
                                -(∫ x : E4, ψ x • a.val.2 i x ∂μ) +
                                  (∫ θ : S, (ψ (θ : E4) * (θ : E4) i) • (tr a).val.1 θ ∂σ)) ∧
                            ∃ grad : Wa →L[ℝ] (Fin 4 → X),
                              (ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Wa) (F := Fin 4 → X) (σ₁₂ := RingHom.id ℝ) grad) ≤ 1 ∧
                              (∀ (a : Wa) (j : Fin 4), (grad a j).val =
                                (a.val.val.2.1 j, a.val.val.2.2 j)) ∧
                              ∀ (g : E4 → Matrix (Fin 4) (Fin 4) ℝ),
                                (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
                                (∀ x ∈ Metric.closedBall (0 : E4) 1, (g x).PosDef) → g 0 = 1 →
                                ∃ (ρ : E4 → ℝ) (G : E4 → Matrix (Fin 4) (Fin 4) ℝ),
                                  ContDiff ℝ ∞ ρ ∧
                                  (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
                                  (∀ x ∈ Metric.closedBall (0 : E4) 1,
                                    ρ x = Real.sqrt (g x).det ∧ 0 < ρ x ∧ G x = ρ x • (g x)⁻¹) ∧
                                  G 0 = 1 ∧
                                  ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
                                    ∀ r : ℝ, 0 < r → r ≤ r₀ →
                                      let Dg := fun x : E4 => G (r • x) - (1 : Matrix (Fin 4) (Fin 4) ℝ)
                                      ∃ E : Wa →L[ℝ] Ya,
                                        (ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Wa) (F := Ya) (σ₁₂ := RingHom.id ℝ) E) ≤ (2 * (Λ + 1))⁻¹ ∧
                                        (∀ a : Wa,
                                          ((fun x : E4 => (E a).val.1 x) =ᵐ[μ]
                                            fun x => ∑ i : Fin 4, ∑ j : Fin 4,
                                              ((fderiv ℝ (fun y => Dg y i j) x (b i)) • (grad a j).val.1 x +
                                                Dg x i j • (grad a j).val.2 i x)) ∧
                                          ((fun θ : S => (E a).val.2.val.1 θ) =ᵐ[σ]
                                            fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
                                              ((θ : E4) i * Dg (θ : E4) i j) • (tr (grad a j)).val.1 θ)) ∧
                                          ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ →
                                            (∑ i : Fin 4, ∫ x : E4, (fderiv ℝ ψ x (b i)) •
                                              (∑ j : Fin 4, Dg x i j • (grad a j).val.1 x) ∂μ) =
                                              -(∫ x : E4, ψ x • (E a).val.1 x ∂μ) -
                                                (∫ θ : S, ψ (θ : E4) • (E a).val.2.val.1 θ ∂σ)) ∧
                                        ∀ c : Fin 4 → Lp C₀ 4 μ, NoFlux c →
                                          ∃ Pa : Wa →L[ℝ] Ya,
                                            (∀ a : Wa, MemLp (R c a) ep μ ∧ Integrable (R c a) μ ∧
                                              (∫ x : E4, R c a x ∂μ) = 0 ∧
                                              (fun x : E4 => (Pa a).val.1 x) =ᵐ[μ] R c a ∧
                                              (Pa a).val.2 = 0) ∧
                                            (∀ x : Wa, ‖(Pa x).val‖ ≤ Cbr * (∑ i : Fin 4, ‖c i‖) * ‖x.val.val‖) ∧
                                            ((∑ i : Fin 4, ‖c i‖) < ε →
                                              ∃ (N : Wa →L[ℝ] Wa) (Ja : Ya →L[ℝ] Wa),
                                                (∀ x : Wa, N (x + J (Pa x)) = x ∧ N x + J (Pa (N x)) = x) ∧
                                                (∀ x : Wa, ‖(N x).val.val‖ ≤ 2 * ‖x.val.val‖) ∧
                                                Ja = N.comp J ∧
                                                (∀ y : Ya, ‖(Ja y).val.val‖ ≤
                                                  (2 * (3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ)) * ‖y.val‖) ∧
                                                (∀ y : Ya,
                                                  let a := Ja y;
                                                  a = J (y - Pa a) ∧
                                                  lapV a.val + (Pa a).val.1 = y.val.1 ∧
                                                  (∀ a' : Wa, a' = J (y - Pa a') → a' = a) ∧
                                                  let JH := fun (v : I → H) (k : Fin 5) (x : E4) =>
                                                    sumCoord (fun j => ((v j).val k : F) x);
                                                  let TH := fun (v : I → H) (θ : S) =>
                                                    sumCoord (fun j => (trace (v j) : M) θ);
                                                  ∀ v : I → H,
                                                    (∑ i : Fin 4, ∫ x : E4,
                                                      inner ℝ (a.val.val.2.1 i x) (JH v i.succ x) ∂μ) =
                                                      -(∫ θ : S, inner ℝ (y.val.2.val.1 θ) (TH v θ) ∂σ) -
                                                      (∫ x : E4, inner ℝ (y.val.1 x - R c a x) (JH v 0 x) ∂μ)
                                                ) ∧
                                                (L + Pa).comp Ja = ContinuousLinearMap.id ℝ Ya ∧
                                                Ja.comp (L + Pa) = ContinuousLinearMap.id ℝ Wa ∧
                                                ∃ (Ng : Wa →L[ℝ] Wa) (Jg : Ya →L[ℝ] Wa),
                                                  (∀ a : Wa,
                                                    Ng (a + Ja (E a)) = a ∧ Ng a + Ja (E (Ng a)) = a) ∧
                                                  (∀ a : Wa, ‖(Ng a).val.val‖ ≤ 2 * ‖a.val.val‖) ∧
                                                  Jg = Ng.comp Ja ∧
                                                  (∀ y : Ya, ‖(Jg y).val.val‖ ≤ (2 * Λ) * ‖y.val‖) ∧
                                                  (L + Pa + E).comp Jg = ContinuousLinearMap.id ℝ Ya ∧
                                                  Jg.comp (L + Pa + E) = ContinuousLinearMap.id ℝ Wa) := by
  have hOriginal := KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SameInverseWithItsActualBracket.the_same_unit_ball_p3_inverse_with_its_actual_bracket_has_both_sides
  dsimp only at hOriginal ⊢
  obtain ⟨hV, H, avg, constant, trace, hWeak, hClosure, hClosed, hFaith, hAvg, hConst,
    hTraceBound, hPoincare, hTrace, hTail⟩ := hOriginal
  refine ⟨hV, H, avg, constant, trace, hWeak, hClosure, hClosed, hFaith, hAvg, hConst,
    hTraceBound, hPoincare, hTrace, ?_⟩
  obtain ⟨P, hCompatible, hPClosed, inverse, hWeakSolve, hSmoothSolve, hEstimate⟩ := hTail
  refine ⟨P, hCompatible, hPClosed, inverse, hWeakSolve, hSmoothSolve, ?_⟩
  obtain ⟨Aₚ, hAP, hSmoothP, hRoughP, hLiftPackage⟩ := hEstimate
  refine ⟨Aₚ, hAP, hSmoothP, hRoughP, ?_⟩
  obtain ⟨lift, hLift, hLiftSolve, hWeakPackage⟩ := hLiftPackage
  refine ⟨lift, hLift, hLiftSolve, ?_⟩
  obtain ⟨Trace, W, hTraceClass, hWeakClass, hClosedTrace, hClosedW, hCompleteTrace,
    hCompleteW, hInjective, hMapPackage⟩ := hWeakPackage
  refine ⟨Trace, W, hTraceClass, hWeakClass, hClosedTrace, hClosedW, hCompleteTrace,
    hCompleteW, hInjective, ?_⟩
  obtain ⟨defect, avgV, lapV, hDefect, hAvgV, hLapV, hYClosed, hWClosed, hYComplete,
    hWComplete, hInversePackage⟩ := hMapPackage
  refine ⟨defect, avgV, lapV, hDefect, hAvgV, hLapV, hYClosed, hWClosed, hYComplete,
    hWComplete, ?_⟩
  obtain ⟨J, hJNorm, hJSolve, hEquiv, hForwardPackage⟩ := hInversePackage
  refine ⟨J, hJNorm, hJSolve, hEquiv, ?_⟩
  obtain ⟨L, hLBulk, hLGreen, hLJ, hJL, hBracketPackage⟩ := hForwardPackage
  refine ⟨L, hLBulk, hLGreen, hLJ, hJL, ?_⟩
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let Ya := LinearMap.ker defect.toLinearMap
  let Wa := LinearMap.ker avgV.toLinearMap
  let : CompleteSpace Wa := hWComplete
  let Cbr := hBracketPackage.choose
  have hCbr := hBracketPackage.choose_spec.1
  let ε := hBracketPackage.choose_spec.2.choose
  have hε := hBracketPackage.choose_spec.2.choose_spec.1
  have hBracket := hBracketPackage.choose_spec.2.choose_spec.2
  have hExpo : ((3 : ℝ) + 2) / 3 = 5 / 3 := by norm_num
  have hTraceExact : (Trace : Set (B₀ × B₁)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] fun q : S × S =>
        ((Real.arccos (inner ℝ (q.1 : E4) (q.2 : E4))) ^ (5 / 3 : ℝ))⁻¹ •
          (a.1 q.2 - a.1 q.1)} := by
    simpa only [hExpo] using hTraceClass
  have hWExact : (W : Set Jets) =
      {a | weakPair (a.1, a.2.1) ∧ ∀ i : Fin 4, weakPair (a.2.1 i, a.2.2 i)} := by
    rw [hWeakClass]
    exact Set.ext fun a => weak_rows_reorder a
  have hMetric := KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3DilationSuppliesItsActualSmallNeumannDefect.the_same_unit_ball_p3_dilation_supplies_its_actual_small_neumann_defect Trace hTraceExact hCompleteTrace
  let X := hMetric.choose
  have hX := hMetric.choose_spec.1
  have hTraceMaps := hMetric.choose_spec.2
  let tr := hTraceMaps.choose
  let Ctrace := hTraceMaps.choose_spec.choose
  have hTraceFields := hTraceMaps.choose_spec.choose_spec
  refine ⟨Cbr, hCbr, ε, hε, X, hX, tr, Ctrace,
    hTraceFields.1, hTraceFields.2.1, hTraceFields.2.2.1, ?_, hTraceFields.2.2.2.2.1,
    hTraceFields.2.2.2.2.2.1, ?_⟩
  · simpa only [hExpo] using hTraceFields.2.2.2.1
  have hGradPackage := hTraceFields.2.2.2.2.2.2 W hWExact avgV defect hDefect
  let grad := hGradPackage.choose
  have hGrad := hGradPackage.choose_spec
  refine ⟨grad, hGrad.1, hGrad.2.1, ?_⟩
  intro g hg hPos hOrigin
  let Λ : ℝ := 2 * (3 * (Module.finrank ℝ Adj : ℝ) * Aₚ)
  have hΛ : 0 ≤ Λ := by
    unfold Λ
    exact mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hAP.le)
  have hMetricAtG := hGrad.2.2 g Λ hΛ hg hPos hOrigin
  let ρ := hMetricAtG.choose
  let G := hMetricAtG.choose_spec.choose
  have hGeometry := hMetricAtG.choose_spec.choose_spec
  have hRadius := hGeometry.2.2.2.2
  let r₀ := hRadius.choose
  have hRad := hRadius.choose_spec
  refine ⟨ρ, G, hGeometry.1, hGeometry.2.1, hGeometry.2.2.1, hGeometry.2.2.2.1,
    r₀, hRad.1, hRad.2.1, ?_⟩
  intro r hr hr₀
  have hEDefect := hRad.2.2 r hr hr₀
  let E := hEDefect.choose
  have hE := hEDefect.choose_spec
  refine ⟨E, hE.1, hE.2, ?_⟩
  intro c hc
  have hPaCase := hBracket c hc
  let Pa := hPaCase.choose
  have hPa := hPaCase.choose_spec
  refine ⟨Pa, hPa.1, hPa.2.1, ?_⟩
  intro hSmall
  have hBracketInverse := hPa.2.2 hSmall
  let N := hBracketInverse.choose
  let Ja := hBracketInverse.choose_spec.choose
  have hJa := hBracketInverse.choose_spec.choose_spec
  have hJaNorm := hJa.2.2.2.1
  have hLeft := hJa.2.2.2.2.2.1
  have hRight := hJa.2.2.2.2.2.2
  refine ⟨N, Ja, hJa.1, hJa.2.1, hJa.2.2.1, hJaNorm,
    hJa.2.2.2.2.1, hLeft, hRight, ?_⟩
  have hJaBound (y : Ya) : ‖Ja y‖ ≤ Λ * ‖y‖ := hJaNorm y
  exact neumann_inverse_of_small_metric_defect (X := Wa) (Y := Ya)
    (L + Pa) E Ja Λ hΛ hJaBound hE.1 hLeft hRight

#print axioms the_same_unit_ball_p3_has_its_actual_curved_neumann_inverse

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualCurvedNeumannInverse
