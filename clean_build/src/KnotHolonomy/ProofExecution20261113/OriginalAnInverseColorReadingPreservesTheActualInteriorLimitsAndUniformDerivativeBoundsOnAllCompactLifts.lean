import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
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
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
set_option maxHeartbeats 166000000
set_option maxRecDepth 54000
set_option synthInstance.maxHeartbeats 1950000

namespace KnotHolonomy.ProofExecution20261113.OriginalAnInverseColorReadingPreservesTheActualInteriorLimitsAndUniformDerivativeBoundsOnAllCompactLifts

variable {E F H : Type} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

private def estimates (K : Set E) (p L : ℝ) (f : E → F) : Prop :=
  (∀ x ∈ K, ‖f x‖ ≤ L) ∧
  ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p

/-- Both estimates use the operator norm, including for maps with zero norm.
The two points never have to be joined inside the set. -/
private theorem estimates_of_linear_image
    (T : F →L[ℝ] H) {K : Set E} {p M L : ℝ}
    {f : E → F} {g : E → H}
    (heq : ∀ x ∈ K, g x = T (f x))
    (hf : estimates K p M f) (hL : ‖T‖ * M ≤ L) :
    estimates K p L g := by
  constructor
  · intro x hx
    calc
      ‖g x‖ = ‖T (f x)‖ := by rw [heq x hx]
      _ ≤ ‖T‖ * ‖f x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * M := mul_le_mul_of_nonneg_left (hf.1 x hx) (norm_nonneg T)
      _ ≤ L := hL
  · intro x hx y hy
    have hp : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg _
    calc
      ‖g x - g y‖ = ‖T (f x - f y)‖ := by
        rw [heq x hx, heq y hy, map_sub]
      _ ≤ ‖T‖ * ‖f x - f y‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (M * dist x y ^ p) :=
        mul_le_mul_of_nonneg_left (hf.2 x hx y hy) (norm_nonneg T)
      _ = ‖T‖ * M * dist x y ^ p := (mul_assoc _ _ _).symm
      _ ≤ L * dist x y ^ p := mul_le_mul_of_nonneg_right hL hp

/-- Use a single source bound for all indices and the limiting field.
The representative equalities need only hold at the points being tested. -/
private theorem transfer_family
    (T : F →L[ℝ] H) (K : Set E) (p : ℝ)
    (w : ℕ → E → F) (z : E → F) (a : ℕ → E → H) (b : E → H)
    (ha : ∀ n, ∀ x ∈ K, a n x = T (w n x))
    (hb : ∀ x ∈ K, b x = T (z x))
    (hu : TendstoUniformlyOn w z atTop K)
    (hbound : ∀ᶠ M : ℝ in atTop,
      (∀ n, estimates K p M (w n)) ∧ estimates K p M z) :
    TendstoUniformlyOn a b atTop K ∧
      ∀ᶠ L : ℝ in atTop, (∀ n, estimates K p L (a n)) ∧ estimates K p L b := by
  constructor
  · refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    have hC : 0 < ‖T‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg T) one_pos
    have hδ : 0 < ε / (‖T‖ + 1) := div_pos hε hC
    have he := Metric.tendstoUniformlyOn_iff.mp hu _ hδ
    refine he.mono ?_
    intro n hn x hx
    have hsmall : dist (z x) (w n x) * (‖T‖ + 1) < ε :=
      (lt_div_iff₀ hC).mp (hn x hx)
    calc
      dist (b x) (a n x) = ‖T (z x - w n x)‖ := by
        rw [hb x hx, ha n x hx, dist_eq_norm, map_sub]
      _ ≤ ‖T‖ * ‖z x - w n x‖ := T.le_opNorm _
      _ = dist (z x) (w n x) * ‖T‖ := by rw [dist_eq_norm, mul_comm]
      _ ≤ dist (z x) (w n x) * (‖T‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < ε := hsmall
  · obtain ⟨M, hw, hz⟩ := hbound.exists
    refine (eventually_ge_atTop (‖T‖ * M)).mono ?_
    intro L hL
    exact ⟨fun n => estimates_of_linear_image T (ha n) (hw n) hL,
      estimates_of_linear_image T hb hz hL⟩

variable [NormedSpace ℝ E]

/-- Differentiation requires the representative equality on a full neighborhood,
even at an isolated point of the compact lift. -/
private theorem decode_germ
    (read : H ≃L[ℝ] F) {f : E → F} {g : E → H} {x : E}
    (heq : ∀ᶠ y in 𝓝 x, read (g y) = f y)
    (hd : DifferentiableAt ℝ f x) :
    HasFDerivAt g (fderiv ℝ g x) x ∧
      fderiv ℝ g x = read.symm.toContinuousLinearMap.comp (fderiv ℝ f x) := by
  let T := read.symm.toContinuousLinearMap
  have hlocal : g =ᶠ[𝓝 x] T ∘ f := by
    refine heq.mono ?_
    intro y hy
    change g y = read.symm (f y)
    rw [← hy, read.symm_apply_apply]
  have hcomp : HasFDerivAt (T ∘ f) (T.comp (fderiv ℝ f x)) x :=
    T.hasFDerivAt.comp x hd.hasFDerivAt
  have hg : HasFDerivAt g (T.comp (fderiv ℝ f x)) x :=
    hcomp.congr_of_eventuallyEq hlocal
  exact ⟨hg.differentiableAt.hasFDerivAt, hg.fderiv⟩

private theorem transfer_derivatives
    (read : H ≃L[ℝ] F) (K : Set E) (p : ℝ)
    (w : ℕ → E → F) (z : E → F) (a : ℕ → E → H) (b : E → H)
    (heq : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (∀ n, read (a n y) = w n y) ∧ read (b y) = z y)
    (hw : ∀ n, ∀ x ∈ K, DifferentiableAt ℝ (w n) x)
    (hz : ∀ x ∈ K, DifferentiableAt ℝ z x)
    (hu : TendstoUniformlyOn (fun n => fderiv ℝ (w n)) (fderiv ℝ z) atTop K)
    (hbound : ∀ᶠ M : ℝ in atTop,
      (∀ n, estimates K p M (fderiv ℝ (w n))) ∧ estimates K p M (fderiv ℝ z)) :
    (∀ n, ∀ x ∈ K, HasFDerivAt (a n) (fderiv ℝ (a n) x) x) ∧
    (∀ x ∈ K, HasFDerivAt b (fderiv ℝ b x) x) ∧
    (∀ᶠ L : ℝ in atTop,
      (∀ n, estimates K p L (fderiv ℝ (a n))) ∧ estimates K p L (fderiv ℝ b)) ∧
    (∀ n, ∀ x ∈ K, fderiv ℝ (a n) x = read.symm.toContinuousLinearMap.comp (fderiv ℝ (w n) x)) ∧
    (∀ x ∈ K, fderiv ℝ b x = read.symm.toContinuousLinearMap.comp (fderiv ℝ z x)) ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (a n)) (fderiv ℝ b) atTop K := by
  let T := read.symm.toContinuousLinearMap
  let P : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] H) :=
    ContinuousLinearMap.compL ℝ E F H T
  have ha : ∀ n, ∀ x ∈ K, HasFDerivAt (a n) (fderiv ℝ (a n) x) x ∧
      fderiv ℝ (a n) x = P (fderiv ℝ (w n) x) := by
    intro n x hx
    have hlocal : ∀ᶠ y in 𝓝 x, read (a n y) = w n y :=
      (heq x hx).mono fun _ hy => hy.1 n
    exact decode_germ read hlocal (hw n x hx)
  have hb : ∀ x ∈ K, HasFDerivAt b (fderiv ℝ b x) x ∧
      fderiv ℝ b x = P (fderiv ℝ z x) := by
    intro x hx
    have hlocal : ∀ᶠ y in 𝓝 x, read (b y) = z y :=
      (heq x hx).mono fun _ hy => hy.2
    exact decode_germ read hlocal (hz x hx)
  have ha' : ∀ n, ∀ x ∈ K, fderiv ℝ (a n) x = P (fderiv ℝ (w n) x) :=
    fun n x hx => (ha n x hx).2
  have hb' : ∀ x ∈ K, fderiv ℝ b x = P (fderiv ℝ z x) :=
    fun x hx => (hb x hx).2
  obtain ⟨hlim, hbounds⟩ := transfer_family P K p
    (fun n => fderiv ℝ (w n)) (fderiv ℝ z)
    (fun n => fderiv ℝ (a n)) (fderiv ℝ b)
    ha' hb' hu hbound
  exact ⟨fun n x hx => (ha n x hx).1, fun x hx => (hb x hx).1,
    hbounds, ha', hb', hlim⟩


theorem the_inverse_color_operator_decodes_both_holder_estimates_and_the_same_convergent_frechet_derivatives :
  ∀ {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H],
    ∀ (read : H ≃L[ℝ] F) (K : Set E) (p : ℝ) (nextStep : Prop),
    ∀ (w : ℕ → E → F) (z : E → F) (a : ℕ → E → H) (b : E → H),
    (∀ x ∈ K, ∀ᶠ y in 𝓝 x, (∀ n, read (a n y) = w n y) ∧ read (b y) = z y) →
    let good := fun (L : ℝ) (f : E → F) =>
      (∀ x ∈ K, ‖f x‖ ≤ L) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p
    let goodD := fun (L : ℝ) (f : E → E →L[ℝ] F) =>
      (∀ x ∈ K, ‖f x‖ ≤ L) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p
    TendstoUniformlyOn w z atTop K →
    (∀ᶠ L : ℝ in atTop, (∀ n, good L (w n)) ∧ good L z) →
    (nextStep →
      (∀ n, ∀ x ∈ K, DifferentiableAt ℝ (w n) x) ∧
      (∀ x ∈ K, DifferentiableAt ℝ z x) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (w n)) (fderiv ℝ z) atTop K ∧
      ∀ᶠ L : ℝ in atTop, (∀ n, goodD L (fderiv ℝ (w n))) ∧ goodD L (fderiv ℝ z)) →
    let control := fun (L : ℝ) (f : E → H) =>
      (∀ x ∈ K, ‖f x‖ ≤ L) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ K, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    TendstoUniformlyOn a b atTop K ∧
    (∀ᶠ L : ℝ in atTop, (∀ n, control L (a n)) ∧ control L b) ∧
    (nextStep →
      (∀ n, ∀ x ∈ K, fderiv ℝ (a n) x = read.symm.toContinuousLinearMap.comp (fderiv ℝ (w n) x)) ∧
      (∀ x ∈ K, fderiv ℝ b x = read.symm.toContinuousLinearMap.comp (fderiv ℝ z x)) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (a n)) (fderiv ℝ b) atTop K) := by
  intro E F H _ _ _ _ _ _ read K p nextStep w z a b heq good goodD hu hbound hstep control
  let T := read.symm.toContinuousLinearMap
  have ha : ∀ n, ∀ x ∈ K, a n x = T (w n x) := by
    intro n x hx
    have hread : read (a n x) = w n x := (heq x hx).self_of_nhds.1 n
    change a n x = read.symm (w n x)
    rw [← hread, read.symm_apply_apply]
  have hb : ∀ x ∈ K, b x = T (z x) := by
    intro x hx
    have hread : read (b x) = z x := (heq x hx).self_of_nhds.2
    change b x = read.symm (z x)
    rw [← hread, read.symm_apply_apply]
  obtain ⟨hlim, hvalues⟩ := transfer_family T K p w z a b ha hb hu hbound
  refine ⟨hlim, ?_⟩
  by_cases h : nextStep
  · obtain ⟨hw, hz, hdu, hdb⟩ := hstep h
    obtain ⟨hda, hdb', hderivs, hfinal⟩ :=
      transfer_derivatives read K p w z a b heq hw hz hdu hdb
    refine ⟨?_, fun _ => hfinal⟩
    -- Intersect the eventual bounds before choosing either a field or a point.
    refine (hvalues.and hderivs).mono ?_
    intro L hL
    obtain ⟨⟨haL, hbL⟩, haD, hbD⟩ := hL
    have combine : ∀ f : E → H,
        estimates K p L f →
        (∀ x ∈ K, HasFDerivAt f (fderiv ℝ f x) x) →
        estimates K p L (fderiv ℝ f) → control L f := by
      intro f hf hd hdL
      refine ⟨hf.1, hf.2, ?_⟩
      intro _
      refine ⟨?_, hdL.2⟩
      intro x hx
      exact ⟨hd x hx, hdL.1 x hx⟩
    constructor
    · intro n
      exact combine (a n) (haL n) (hda n) (haD n)
    · exact combine b hbL hdb' hbD
  · refine ⟨?_, fun hn => (h hn).elim⟩
    refine hvalues.mono ?_
    intro L hL
    have onlyValues : ∀ f : E → H, estimates K p L f → control L f := by
      intro f hf
      exact ⟨hf.1, hf.2, fun hn => (h hn).elim⟩
    exact ⟨fun n => onlyValues (a n) (hL.1 n), onlyValues b hL.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalAnInverseColorReadingPreservesTheActualInteriorLimitsAndUniformDerivativeBoundsOnAllCompactLifts
