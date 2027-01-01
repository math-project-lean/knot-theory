import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03

abbrev Coord (m : ℕ) := Fin m → ℝ
abbrev MetricCoeff (m : ℕ) := Coord m → Matrix (Fin m) (Fin m) ℝ

def axisVector {m : ℕ} (i : Fin m) : Coord m := Pi.single i 1

def metricPartial {m : ℕ} (g : MetricCoeff m) (q : Coord m) (i j k : Fin m) : ℝ :=
  fderiv ℝ (fun y => g y j k) q (axisVector i)

/-- The Christoffel coefficients of the actual supplied coefficient matrix.
No unrelated inverse or connection array is an input. On a positive metric
the totalized matrix inverse agrees with the ordinary inverse. -/
def christoffel {m : ℕ} (g : MetricCoeff m) (q : Coord m) (k i j : Fin m) : ℝ :=
  (2:ℝ)⁻¹ * ∑ l, (g q)⁻¹ k l *
    (metricPartial g q i l j + metricPartial g q j l i - metricPartial g q l i j)

def acceleration {m : ℕ} (g : MetricCoeff m) (q v : Coord m) : Coord m :=
 fun k => -(∑ i, ∑ j, christoffel g q k i j * v i * v j)
def spray {m : ℕ} (g : MetricCoeff m) (qv : Coord m × Coord m) : Coord m × Coord m :=
 (qv.2,acceleration g qv.1 qv.2)

theorem acceleration_smul {m : ℕ} (g : MetricCoeff m) (q v : Coord m) (a : ℝ) :
    acceleration g q (a • v) = a^2 • acceleration g q v := by
  funext k
  simp only [acceleration, Pi.smul_apply, smul_eq_mul, mul_neg, neg_inj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem spray_zero {m : ℕ} (g : MetricCoeff m) (q : Coord m) :
    spray g (q,0) = (0,0) := by
  have h : acceleration g q (0 : Coord m) = 0 := by
    funext k
    simp [acceleration]
  exact congrArg (fun v : Coord m => ((0 : Coord m), v)) h

/-- The first-order solution is literally a geodesic in original chart
coordinates, not a solution of an independent auxiliary system. -/
theorem solution_components {m : ℕ} (g : MetricCoeff m)
    (Y : ℝ → Coord m × Coord m) (t : ℝ)
    (h : HasDerivAt Y (spray g (Y t)) t) :
    HasDerivAt (fun s => (Y s).1) (Y t).2 t ∧
    HasDerivAt (fun s => (Y s).2) (acceleration g (Y t).1 (Y t).2) t := by
  exact ⟨h.fst, h.snd⟩
#print axioms acceleration_smul
#print axioms spray_zero
#print axioms solution_components
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03
