import KnotHolonomy.ProofExecution20261113.OriginalAllOrderedStrongSmoothApproximationsAreStableUnderEveryLocalLinearCoefficient
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation (axisOrdered)
open OriginalAllOrderedStrongSmoothApproximationsAreStableUnderEveryLocalLinearCoefficient
set_option maxHeartbeats 1650000000
set_option maxRecDepth 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothChangesOfCoordinatesKeepAllOrderedLimitsInTheActualCovariantRecursion

private theorem inverseDirection {O K : Set V} (ho : IsOpen O) (hc : IsCompact K)
    (hk : K ⊆ O) {F G : V → V} (hF : ContDiffOn ℝ ∞ F O)
    (hG : ∀ z ∈ O, ContDiffAt ℝ ∞ G (F z) ∧ G (F z) = z ∧
      ∀ᶠ y in 𝓝 (F z), F (G y) = y)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (H : ℕ → V → E) (u : V)
    (h : StrongOrderedOn O K (m+1) (fun n z => H n (F z))) :
    StrongOrderedOn O K m (fun n z => fderiv ℝ (H n) (F z) u) := by
  let A := fun n => H n ∘ F
  let v : V → V := fun z => fderiv ℝ G (F z) u
  have hv : ContDiffOn ℝ ∞ v O := by
    intro z hz
    have hDG : ContDiffAt ℝ ∞ (fderiv ℝ G) (F z) :=
      (hG z hz).1.fderiv_right (by simp)
    exact ((hDG.comp z (hF.contDiffAt (ho.mem_nhds hz))).clm_apply
      (contDiffAt_const (c := u))).contDiffWithinAt
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have calcE :=
    the_same_compact_ordered_limits_allow_all_smooth_coefficients_sums_differences_and_real_directions
      O K ho hc hk m (E := E)
  let a := fun (i : Fin 4) (n : ℕ) (z : V) =>
    b.repr (v z) i • fderiv ℝ (A n) z (b i)
  have ha (i : Fin 4) : StrongOrderedOn O K m (a i) := by
    have hi : ContDiffOn ℝ ∞ (fun z => b.repr (v z) i) O :=
      (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
    have hL := hi.smul (contDiffOn_const (c := ContinuousLinearMap.id ℝ E))
    exact calcE.2.2.2 _ _ hL (calcE.2.2.1 A h (b i))
  apply (calcE.1 _ (calcE.2.1 a ha)).2.1
  intro n z hz
  obtain ⟨hg, hgf, hfg⟩ := hG z hz
  have he : H n =ᶠ[𝓝 (F z)] (A n ∘ G) :=
    hfg.mono fun y hy => congrArg (H n) hy.symm
  have hd : DifferentiableAt ℝ (A n) (G (F z)) := by
    rw [hgf]
    exact ((h.1 n).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  change fderiv ℝ (H n) (F z) u = ∑ i, a i n z
  rw [he.fderiv_eq, fderiv_comp (F z) hd (hg.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, hgf]
  have hs := congrArg (fun w : V => fderiv ℝ (A n) z w) (b.sum_repr (v z)).symm
  simpa only [a, v, map_sum, map_smul] using hs

theorem every_local_inverse_reads_the_whole_unscaled_covariant_recursion_on_the_same_compact_domain :
  ∀ (O K : Set V), IsOpen O → IsCompact K → K ⊆ O →
    ∀ (F G : V → V), ContDiffOn ℝ ∞ F O →
      (∀ z ∈ O, ContDiffAt ℝ ∞ G (F z) ∧ G (F z) = z ∧
        ∀ᶠ y in 𝓝 (F z), F (G y) = y) →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (C₀ : Fin 4 → V → E →L[ℝ] E) (Γ : V → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ i, ContDiffOn ℝ ∞ (fun z => C₀ i (F z)) O) →
        (∀ i j l, ContDiffOn ℝ ∞ (fun z => Γ (F z) i j l) O) →
        let Word := fun k : ℕ => Fin k → Fin 4
        let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∃ D : ∀ p : ℕ, (V → E) → Word p → V → E,
          (∀ f w, D 0 f w = f) ∧
          (∀ p f i (w : Word p) y, D (p+1) f (Fin.cons i w) y =
            fderiv ℝ (D p f w) y (d i) + C₀ i y (D p f w y) -
              ∑ l : Fin p, ∑ j : Fin 4, Γ y i (w l) j • D p f (Function.update w l j) y) ∧
          ∀ (k : ℕ) (f : ℕ → V → E),
            StrongOrderedOn O K k (fun n z => f n (F z)) →
            ∀ p, p ≤ k → ∀ w : Word p,
              StrongOrderedOn O K (k-p) (fun n z => D p (f n) w (F z)) := by
  intro O K ho hc hk F G hF hG E _ _ C₀ Γ hC hΓ Word d
  let D : ∀ p : ℕ, (V → E) → Word p → V → E :=
    Nat.rec (motive := fun p => (V → E) → Word p → V → E)
      (fun f _ => f)
      (fun p T f w y =>
        let q : Fin p → Fin 4 := Fin.tail w
        fderiv ℝ (T f q) y (d (w 0)) + C₀ (w 0) y (T f q y) -
          ∑ l : Fin p, ∑ j : Fin 4, Γ y (w 0) (q l) j • T f (Function.update q l j) y)
  have hs (p : ℕ) (f : V → E) (i : Fin 4) (w : Fin p → Fin 4) (y : V) :
      D (p+1) f (Fin.cons i w) y =
        fderiv ℝ (D p f w) y (d i) + C₀ i y (D p f w y) -
          ∑ l : Fin p, ∑ j : Fin 4, Γ y i (w l) j • D p f (Function.update w l j) y := by
    let r : Fin (p+1) → Fin 4 := Fin.cons i w
    change fderiv ℝ (D p f (Fin.tail r)) y (d (r 0)) +
      C₀ (r 0) y (D p f (Fin.tail r) y) -
        (∑ l : Fin p, ∑ j : Fin 4, Γ y (r 0) (Fin.tail r l) j •
          D p f (Function.update (Fin.tail r) l j) y) = _
    simp only [r, Fin.tail_cons, Fin.cons_zero]
  refine ⟨D, fun _ _ => rfl, hs, ?_⟩
  intro k f hf p hp w
  have calcE (m : ℕ) :=
    the_same_compact_ordered_limits_allow_all_smooth_coefficients_sums_differences_and_real_directions
      O K ho hc hk m (E := E)
  let B := fun (p : ℕ) (q : Fin p → Fin 4) (n : ℕ) (z : V) => D p (f n) q (F z)
  change StrongOrderedOn O K (k-p) (B p w)
  induction p with
  | zero => exact hf
  | succ p ih =>
    let m := k-(p+1)
    have prev (q : Fin p → Fin 4) : StrongOrderedOn O K (m+1) (B p q) := by
      rw [show m+1 = k-p by unfold m; omega]
      exact ih (by omega) q
    have low (q : Fin p → Fin 4) : StrongOrderedOn O K m (B p q) :=
      ((calcE (m+1)).1 _ (prev q)).1 m (Nat.le_succ _)
    suffices step : ∀ i (q : Fin p → Fin 4),
        StrongOrderedOn O K m (B (p+1) (Fin.cons i q)) by
      simpa only [Fin.cons_self_tail] using step (w 0) (Fin.tail w)
    intro i q
    have hd := inverseDirection ho hc hk hF hG m (fun n => D p (f n) q) (d i) (prev q)
    have hb := (calcE m).2.2.2 (fun z => C₀ i (F z)) _ (hC i) (low q)
    have hn := (calcE m).2.2.2 (fun _ => -(ContinuousLinearMap.id ℝ E))
      _ contDiffOn_const hb
    have hadd : StrongOrderedOn O K m
        (fun n z => fderiv ℝ (D p (f n) q) (F z) (d i) + C₀ i (F z) (B p q n z)) := by
      simpa only [neg_apply, ContinuousLinearMap.id_apply, sub_neg_eq_add] using
        ((calcE m).1 _ hd).2.2 _ hn
    have hsum : StrongOrderedOn O K m (fun n z =>
        ∑ l : Fin p, ∑ j : Fin 4, Γ (F z) i (q l) j • B p (Function.update q l j) n z) := by
      apply (calcE m).2.1 (fun l : Fin p => fun n z =>
        ∑ j : Fin 4, Γ (F z) i (q l) j • B p (Function.update q l j) n z)
      intro l
      apply (calcE m).2.1 (fun j : Fin 4 => fun n z =>
        Γ (F z) i (q l) j • B p (Function.update q l j) n z)
      intro j
      have hcoef : ContDiffOn ℝ ∞
          (fun z => Γ (F z) i (q l) j • ContinuousLinearMap.id ℝ E) O :=
        (hΓ i (q l) j).smul (contDiffOn_const (c := ContinuousLinearMap.id ℝ E))
      exact (calcE m).2.2.2 _ _ hcoef (low (Function.update q l j))
    have hr := ((calcE m).1 _ hadd).2.2 _ hsum
    exact ((calcE m).1 _ hr).2.1 _ (fun n z h => hs p (f n) i q (F z))

end KnotHolonomy.ProofExecution20261113.OriginalSmoothChangesOfCoordinatesKeepAllOrderedLimitsInTheActualCovariantRecursion
