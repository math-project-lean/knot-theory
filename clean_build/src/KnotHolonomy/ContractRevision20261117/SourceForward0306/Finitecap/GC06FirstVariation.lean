import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06SpeedConservation
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Matrix
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04
variable {m : ℕ}
theorem contracted_torsion (G : Mat m) (d : DerivMat m) (ds : ∀ a b c, d a b c = d a c b) (v w : Coord m) :
    directional (frameConnection G d) v * col w = directional (frameConnection G d) w * col v := by
  ext k l
  simp only [directional,col,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [connection_torsion G d ds k a b]; ring
theorem scalar_sym (G : Mat m) (sym : G.transpose = G) (a b : Matrix (Fin m) Unit ℝ) :
    (a.transpose * G * b) () () = (b.transpose * G * a) () () := by
  have h : (a.transpose * G * b).transpose = b.transpose * G * a := by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,sym,Matrix.mul_assoc]
  exact congrFun (congrFun h ()) ()
/-- Time variation paired with velocity is half the parameter derivative of kinetic energy.
Both derivatives are computed from the metric and the differential equation. -/
theorem first_variation {g : MetricCoeff m} {Y : ℝ → Phase m} {t s : ℝ}
    (J : ℝ → Coord m) (Z : ℝ → Phase m) (u : Coord m)
    (eq : HasDerivAt Y (spray g (Y t)) t) (dJ : HasDerivAt J u t)
    (zs : Z s = Y t) (dz : HasDerivAt Z (J t,u) s)
    (ds : ∀ l j, DifferentiableAt ℝ (fun x => g x l j) (Y t).1)
    (sym : ∀ᶠ x in 𝓝 (Y t).1, (g x).transpose = g x) (nd : (g (Y t).1).det ≠ 0) :
    HasDerivAt (fun r => matrixPair (g (Y r).1) (Y r).2 (J r))
      ((deriv (fun r => metricSquare g (Z r).1 (Z r).2) s)/2) t := by
  let G := g (Y t).1
  let d := metricPartial g (Y t).1
  let C := frameConnection G d
  let v := (Y t).2
  have em (a b c : Fin m) : d a b c = d a c b := by
    have E : (fun x => g x b c) =ᶠ[𝓝 (Y t).1] fun x => g x c b :=
      sym.mono fun x h => congrFun (congrFun h c) b
    exact congrArg (fun L : Coord m →L[ℝ] ℝ => L (axisVector a)) E.fderiv_eq
  have oq : HasDerivAt (fun r => (Y r).1) v t := eq.fst
  have ov : HasDerivAt (fun r => (Y r).2) (acceleration g (Y t).1 v) t := eq.snd
  have zq : HasDerivAt (fun r => (Z r).1) (J t) s := dz.fst
  have zv : HasDerivAt (fun r => (Z r).2) u s := dz.snd
  have X := pair_derivative oq ov dJ ds sym nd
  have E := pair_derivative zq zv zv (by simpa [zs] using ds) (by simpa [zs] using sym) (by simpa [zs] using nd)
  have acc : col (acceleration g (Y t).1 v) + directional C v * col v = 0 := by
    rw [acceleration_contract,← contract_col]; ext i j; simp [col,C,G,d]
  let M := col u + directional C v * col (J t)
  let k := ((col v).transpose * G * M) () ()
  have Xt : HasDerivAt (fun r => matrixPair (g (Y r).1) (Y r).2 (J r)) k t := by
    change HasDerivAt _ (((col (acceleration g (Y t).1 v) + directional C v * col v).transpose * G * col (J t) + (col v).transpose * G * M) () ()) t at X
    simpa only [acc,Matrix.transpose_zero,Matrix.zero_mul,zero_add] using X
  have Es : HasDerivAt (fun r => metricSquare g (Z r).1 (Z r).2) (k+k) s := by
    simp only [zs] at E
    have tor := contracted_torsion G d em (J t) v
    change directional C (J t) * col v = directional C v * col (J t) at tor
    change HasDerivAt _ (((col u + directional C (J t)*col v).transpose * G * col v +
      (col v).transpose * G * (col u + directional C (J t)*col v)) () ()) s at E
    rw [tor] at E
    have same := scalar_sym G sym.self_of_nhds M (col v)
    change HasDerivAt _ ((M.transpose * G * col v + (col v).transpose * G * M) () ()) s at E
    rw [Matrix.add_apply,same] at E
    simpa only [metricSquare_eq] using E
  rw [Es.deriv,show (k+k)/2=k by ring]
  exact Xt
#print axioms first_variation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
