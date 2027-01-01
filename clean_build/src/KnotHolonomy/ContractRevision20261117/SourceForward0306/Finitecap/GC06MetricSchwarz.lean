import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06NormalizedGauss
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04
variable {m : ℕ}
theorem metricPair_add (G : Mat m) (v w u : Coord m) :
    matrixPair G (v+w) u = matrixPair G v u + matrixPair G w u ∧
    matrixPair G u (v+w) = matrixPair G u v + matrixPair G u w := by
  have h : col (v+w) = col v + col w := rfl
  simp [matrixPair,h,Matrix.transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.add_apply]
theorem pair_nonneg (G : Mat m) (gp : G.PosDef) (v : Coord m) : 0 ≤ matrixPair G v v := by
  by_cases hv : v = 0
  · subst v; simp [matrixPair,col,Matrix.mul_apply]
  · have H := metricSquare_pos (g := fun _ => G) (p := (0:Coord m)) gp hv
    simpa only [metricSquare_eq] using H.le
theorem metric_schwarz (G : Mat m) (gp : G.PosDef) (v w : Coord m) :
    |matrixPair G v w| ≤ Real.sqrt (matrixPair G v v) * Real.sqrt (matrixPair G w w) := by
  let a := matrixPair G v v
  let b := matrixPair G w w
  let c := matrixPair G v w
  have ha : 0 ≤ a := pair_nonneg G gp v
  have hb : 0 ≤ b := pair_nonneg G gp w
  have sy : G.transpose = G := by ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun gp.isHermitian i) j
  have s : matrixPair G w v = c := scalar_sym G sy (col w) (col v)
  have sq : c^2 ≤ a*b := by
    by_cases hw : w = 0
    · subst w; simp [a,b,c,matrixPair,col,Matrix.mul_apply]
    have bp : 0 < b := by
      simpa only [b,metricSquare_eq] using (metricSquare_pos (g := fun _ => G) (p := (0:Coord m)) gp hw)
    have n := pair_nonneg G gp (b • v + (-c) • w)
    rw [(metricPair_add _ _ _ _).1,(metricPair_add _ _ _ _).2,(metricPair_add _ _ _ _).2] at n
    simp only [pair_smul,s] at n
    change 0 ≤ b*b*a + b*(-c)*c + ((-c)*b*c + (-c)*(-c)*b) at n
    have nn : 0 ≤ b*(a*b-c^2) := by linarith only [n]
    have := (mul_nonneg_iff_of_pos_left bp).mp nn
    linarith
  change |c| ≤ √a * √b
  have x := Real.sq_sqrt ha
  have y := Real.sq_sqrt hb
  have h := mul_self_nonneg (Real.sqrt a * Real.sqrt b)
  nlinarith [sq_abs c,show (Real.sqrt a * Real.sqrt b)^2 = a*b by rw [mul_pow,x,y],
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b),abs_nonneg c]
#print axioms metric_schwarz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
