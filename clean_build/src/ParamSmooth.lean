import ParamPoly
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1350000

open Set Topology
open scoped ContDiff BigOperators

namespace Knot036.Gaussian

local notation "E" => (Fin 4 → ℝ)

private theorem fixed_eval_smooth (p : Poly) :
    ContDiff ℝ ∞ (fun e : E => MvPolynomial.eval e p) := by
  refine MvPolynomial.induction_on
    (motive := fun r : Poly => ContDiff ℝ ∞ (fun e : E => MvPolynomial.eval e r)) p ?_ ?_ ?_
  · intro c
    simpa only [MvPolynomial.eval_C] using (contDiff_const : ContDiff ℝ ∞ (fun _ : E => c))
  · intro r s hr hs
    simp only [map_add]
    exact hr.add hs
  · intro r j hr
    simpa only [map_mul, MvPolynomial.eval_X] using hr.mul (contDiff_apply ℝ ℝ j)

private theorem bell_smooth : ContDiff ℝ ∞ (bell : E → ℝ) := by
  have hSquares : ContDiff ℝ ∞ (fun e : E => ∑ j, e j ^ 2) :=
    ContDiff.sum (fun j _ => (contDiff_apply ℝ ℝ j).pow 2)
  exact (hSquares.neg.div_const 4).exp

variable {Y : Type*} [TopologicalSpace Y]

theorem ParamPoly.eval_continuous {U : Set Y} {p : Y → Poly} (hp : ParamPoly U p) :
    ContinuousOn (fun q : Y × E => MvPolynomial.eval q.2 (p q.1)) (U ×ˢ univ) := by
  induction hp with
  | const r =>
    exact ((fixed_eval_smooth r).continuous.comp continuous_snd).continuousOn
  | add _ _ hr hs =>
    simp only [map_add]
    exact hr.add hs
  | @scale r _ c hc hr =>
    have hC : ContinuousOn (fun q : Y × E => c q.1) (U ×ˢ univ) :=
      hc.comp continuous_fst.continuousOn (fun _ hq => hq.1)
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    exact hC.mul hr

private theorem param_scaled_div_continuous (U : Set Y) (m d : ℕ)
    (p : Y → Poly) (hp : ParamPoly U p) :
    ContinuousOn (fun q : ℝ × Y × E => scaled m (p q.2.1) q.1 q.2.2 / q.1 ^ d)
      (Ioi 0 ×ˢ (U ×ˢ univ)) := by
  let W : Set (ℝ × Y × E) := Ioi 0 ×ˢ (U ×ˢ univ)
  let τ := fun q : ℝ × Y × E => q.1
  let X := fun q : ℝ × Y × E => fun j => q.2.2 j / q.1
  have hτ : ContinuousOn τ W := continuous_fst.continuousOn
  have hNonzero : ∀ q ∈ W, τ q ≠ 0 := fun _ hq => ne_of_gt hq.1
  have hX : ContinuousOn X W := by
    apply continuousOn_pi.mpr
    intro j
    have hCoord : ContinuousOn (fun q : ℝ × Y × E => q.2.2 j) W :=
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd)).continuousOn
    exact hCoord.div hτ hNonzero
  have hpY : ContinuousOn (fun q : ℝ × Y × E => q.2.1) W := by fun_prop
  have hParam : ContinuousOn (fun q : ℝ × Y × E => (q.2.1, X q)) W := hpY.prodMk hX
  have hMap : Set.MapsTo (fun q : ℝ × Y × E => (q.2.1, X q)) W (U ×ˢ (univ : Set E)) :=
    fun _ hq => ⟨hq.2.1, mem_univ _⟩
  have hEq := hp.eval_continuous.comp hParam hMap
  have hEval : ContinuousOn (fun q : ℝ × Y × E => MvPolynomial.eval (X q) (p q.2.1)) W := hEq
  have hBell : ContinuousOn (fun q => bell (X q)) W :=
    bell_smooth.continuous.comp_continuousOn hX
  have hFactor : ContinuousOn (fun q => τ q ^ m / τ q ^ 4) W :=
    (hτ.pow m).div (hτ.pow 4) (fun q hq => pow_ne_zero 4 (hNonzero q hq))
  exact (hFactor.mul (hBell.mul hEval)).div (hτ.pow d) (fun q hq => pow_ne_zero d (hNonzero q hq))

theorem param_bundle_continuous (U : Set Y) (N : ℕ) (p : Y → ℕ → Poly)
    (hp : ∀ m, ParamPoly U (fun y => p y m)) :
    ContinuousOn (fun q : ℝ × Y × E => bundle N (p q.2.1) q.1 q.2.2)
      (Ioi 0 ×ˢ (U ×ˢ univ)) := by
  unfold bundle
  exact continuousOn_finsetSum _ (fun m _ => by
    simpa only [pow_zero, div_one] using param_scaled_div_continuous U m 0 (fun y => p y m) (hp m))

theorem param_bundle_partial_continuous (U : Set Y) (N : ℕ) (p : Y → ℕ → Poly)
    (hp : ∀ m, ParamPoly U (fun y => p y m)) (j : Fin 4) :
    ContinuousOn (fun q : ℝ × Y × E => «partial» j (bundle N (p q.2.1) q.1) q.2.2)
      (Ioi 0 ×ˢ (U ×ˢ univ)) := by
  simp only [bundle_partial]
  exact continuousOn_finsetSum _ (fun m _ => by
    simpa only [pow_one] using
      param_scaled_div_continuous U m 1 (fun y => grad j (p y m)) ((hp m).gradient j))

theorem param_bundle_second_continuous (U : Set Y) (N : ℕ) (p : Y → ℕ → Poly)
    (hp : ∀ m, ParamPoly U (fun y => p y m)) (j k : Fin 4) :
    ContinuousOn (fun q : ℝ × Y × E => «partial» j («partial» k (bundle N (p q.2.1) q.1)) q.2.2)
      (Ioi 0 ×ˢ (U ×ˢ univ)) := by
  simp only [bundle_second]
  exact continuousOn_finsetSum _ (fun m _ =>
    param_scaled_div_continuous U m 2 (fun y => grad j (grad k (p y m))) (((hp m).gradient k).gradient j))

theorem bundle_joint_smooth (N : ℕ) (p : ℕ → Poly) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => bundle N p q.1 q.2) (Ioi 0 ×ˢ univ) := by
  let W : Set (ℝ × E) := Ioi 0 ×ˢ univ
  let τ := fun q : ℝ × E => q.1
  let X := fun q : ℝ × E => fun j => q.2 j / q.1
  have hτ : ContDiffOn ℝ ∞ τ W := contDiff_fst.contDiffOn
  have hNonzero : ∀ q ∈ W, τ q ≠ 0 := fun _ hq => ne_of_gt hq.1
  have hX : ContDiffOn ℝ ∞ X W := by
    apply contDiffOn_pi.mpr
    intro j
    have hCoord : ContDiffOn ℝ ∞ (fun q : ℝ × E => q.2 j) W :=
      ((contDiff_apply ℝ ℝ j).comp contDiff_snd).contDiffOn
    exact hCoord.div hτ hNonzero
  have hBell := bell_smooth.comp_contDiffOn hX
  change ContDiffOn ℝ ∞ (fun q : ℝ × E => ∑ m ∈ Finset.range (N + 1), scaled m (p m) q.1 q.2) W
  apply ContDiffOn.sum
  intro m _
  have hFactor := (hτ.pow m).div (hτ.pow 4) (fun q hq => pow_ne_zero 4 (hNonzero q hq))
  have hEval := (fixed_eval_smooth (p m)).comp_contDiffOn hX
  exact hFactor.mul (hBell.mul hEval)

#print axioms ParamPoly.eval_continuous
#print axioms param_bundle_continuous
#print axioms param_bundle_partial_continuous
#print axioms param_bundle_second_continuous
#print axioms bundle_joint_smooth

end Knot036.Gaussian
end
