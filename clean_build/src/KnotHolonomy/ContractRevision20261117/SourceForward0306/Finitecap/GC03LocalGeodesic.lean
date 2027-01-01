import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03MetricSpray
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03
theorem det_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (g : E → Matrix (Fin m) (Fin m) ℝ) (q : E)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) q) :
    ContDiffAt ℝ ∞ (fun y => (g y).det) q := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply ContDiffAt.sum
  intro σ _
  apply ContDiffAt.mul contDiffAt_const
  suffices h : ∀ t : Finset (Fin m), ContDiffAt ℝ ∞ (fun y => ∏ i ∈ t, g y (σ i) i) q from h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (x := q) (c := (1:ℝ)) (n := ∞) (𝕜 := ℝ))
  | @insert a t ha ih => simpa [Finset.prod_insert ha] using ((hs (σ a) a).mul ih)

theorem inverse_contDiffAt {m : ℕ} (g : MetricCoeff m) (q : Coord m)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) q)
    (hn : (g q).det ≠ 0) (i j : Fin m) :
    ContDiffAt ℝ ∞ (fun y => (g y)⁻¹ i j) q := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv, Matrix.adjugate_apply]
  apply (ContDiffAt.inv (det_contDiffAt g q hs) hn).mul
  apply det_contDiffAt
  intro r k
  by_cases e : r = j
  · subst r
    simpa [Matrix.updateRow, Function.update] using (contDiffAt_const (𝕜 := ℝ)
      (x := q) (c := (Pi.single i (1:ℝ) : Fin m → ℝ) k) (n := ∞))
  · simpa [Matrix.updateRow,Function.update,e] using hs r k

theorem christoffel_contDiffAt {m : ℕ} (g : MetricCoeff m) (q : Coord m)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) q)
    (hn : (g q).det ≠ 0) (k i j : Fin m) :
    ContDiffAt ℝ ∞ (fun y => christoffel g y k i j) q := by
  have hP (a b c : Fin m) : ContDiffAt ℝ ∞ (fun y => metricPartial g y a b c) q :=
    ((hs b c).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  unfold christoffel
  apply contDiffAt_const.mul
  apply ContDiffAt.sum
  intro l _
  exact (inverse_contDiffAt g q hs hn k l).mul (((hP i l j).add (hP j l i)).sub (hP l i j))

theorem spray_contDiffAt {m : ℕ} (g : MetricCoeff m) (z : Coord m × Coord m)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) z.1)
    (hn : (g z.1).det ≠ 0) :
    ContDiffAt ℝ ∞ (spray g) z := by
  refine contDiffAt_snd.prodMk ?_
  apply contDiffAt_pi.mpr
  intro k
  unfold acceleration
  apply ContDiffAt.neg
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  have hv (n : Fin m) : ContDiffAt ℝ ∞ (fun v : Coord m × Coord m => v.2 n) z :=
    contDiffAt_pi.mp (contDiffAt_snd : ContDiffAt ℝ ∞ (Prod.snd : Coord m × Coord m → Coord m) z) n
  exact (((christoffel_contDiffAt g _ hs hn k i j).comp _ contDiffAt_fst).mul (hv i)).mul (hv j)

/-- Single neighbourhood/time for all nearby initial pairs, from the actual
coordinate metric alone, before the compact-K and chart-containment argument. -/
theorem local_geodesics {m : ℕ} (g : MetricCoeff m) (z : Coord m × Coord m)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) z.1)
    (hn : (g z.1).det ≠ 0) :
    ∃ r > 0, ∃ ε > 0, ∀ x ∈ Metric.closedBall z r,
      ∃ Y : ℝ → Coord m × Coord m, Y 0 = x ∧
        ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt Y (spray g (Y t)) t := by
  simpa using ((spray_contDiffAt g z hs hn).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
    ).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
#print axioms inverse_contDiffAt
#print axioms spray_contDiffAt
#print axioms local_geodesics
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03
