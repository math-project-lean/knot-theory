import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06MetricCompatibility
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Matrix Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04
variable {m : ℕ}
theorem pair_derivative {g : MetricCoeff m} {q u v : ℝ → Coord m} {t : ℝ} {dq du dv : Coord m}
    (hq : HasDerivAt q dq t) (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (ds : ∀ l j, DifferentiableAt ℝ (fun x => g x l j) (q t))
    (sym : ∀ᶠ x in 𝓝 (q t), (g x).transpose = g x) (nd : (g (q t)).det ≠ 0) :
    let C := directional (frameConnection (g (q t)) (metricPartial g (q t))) dq
    HasDerivAt (fun s => matrixPair (g (q s)) (u s) (v s))
      (((col du + C * col (u t)).transpose * g (q t) * col (v t) +
        (col (u t)).transpose * g (q t) * (col dv + C * col (v t))) () ()) t := by
  intro C
  have em (a b c : Fin m) : metricPartial g (q t) a b c = metricPartial g (q t) a c b := by
    have E : (fun x => g x b c) =ᶠ[𝓝 (q t)] fun x => g x c b :=
      sym.mono fun x h => congrFun (congrFun h c) b
    exact congrArg (fun L : Coord m →L[ℝ] ℝ => L (axisVector a)) E.fderiv_eq
  have dG := path_metric hq ds
  have eq := directional_compat _ _ sym.self_of_nhds nd em dq
  have H := rect_path_mul (rect_path_mul (path_transpose (path_col hu)) dG) (path_col hv)
  have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp H ()) ()
  convert h using 1 <;> first | rfl | skip
  rw [eq,Matrix.transpose_add,Matrix.transpose_mul]
  dsimp only [C]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc,Matrix.add_apply]
  ring
theorem speed_derivative_zero {g : MetricCoeff m} {Y : ℝ → Phase m} {t : ℝ}
    (Yd : HasDerivAt Y (spray g (Y t)) t)
    (ds : ∀ l j, DifferentiableAt ℝ (fun x => g x l j) (Y t).1)
    (sym : ∀ᶠ x in 𝓝 (Y t).1, (g x).transpose = g x) (nd : (g (Y t).1).det ≠ 0) :
    HasDerivAt (fun s => metricSquare g (Y s).1 (Y s).2) 0 t := by
  have q : HasDerivAt (fun s => (Y s).1) (Y t).2 t := Yd.fst
  have v : HasDerivAt (fun s => (Y s).2) (acceleration g (Y t).1 (Y t).2) t := Yd.snd
  have eq : col (acceleration g (Y t).1 (Y t).2) +
      directional (frameConnection (g (Y t).1) (metricPartial g (Y t).1)) (Y t).2 * col (Y t).2 = 0 := by
    rw [acceleration_contract,←contract_col]
    ext i j; simp [col]
  simpa only [metricSquare_eq,eq,Matrix.transpose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,Matrix.zero_apply] using
    (pair_derivative q v v ds sym nd)
#print axioms pair_derivative
#print axioms speed_derivative_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
