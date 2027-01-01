import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04MetricPullbackDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04QuadraticTransport
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Filter Matrix Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
variable {m : ℕ}
theorem derivative_mulVec (f : Coord m → Coord m) (q v : Coord m) :
    fderiv ℝ f q v = (jac f q).mulVec v := by
  conv_lhs => arg 2; rw [←axis_decomp v]
  ext k
  simp [map_sum,Matrix.mulVec,dotProduct,jac,Finset.sum_apply,mul_comm]
theorem hessian_contract (f : Coord m → Coord m) (q v : Coord m) :
    fderiv ℝ (fderiv ℝ f) q v v = contract (hes f q) v := by
  conv_lhs => rw [←axis_decomp v]
  ext k
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    Pi.smul_apply,Finset.sum_apply,contract,Matrix.mulVec,dotProduct,hes,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring
structure MetricOverlapAt (g h : MetricCoeff m) (f : Coord m → Coord m) (q : Coord m) : Prop where
  smooth : ContDiffAt ℝ ∞ f q
  source_entries : ∀ l j, DifferentiableAt ℝ (fun x => g x l j) q
  target_entries : ∀ l j, DifferentiableAt ℝ (fun x => h x l j) (f q)
  source_det : (g q).det ≠ 0
  target_det : (h (f q)).det ≠ 0
  target_symmetric : ∀ᶠ x in 𝓝 (f q), (h x).transpose = h x
  pull : g =ᶠ[𝓝 q] fun x => (jac f x).transpose * h (f x) * jac f x
theorem overlap_acceleration {g h : MetricCoeff m} {f : Coord m → Coord m} {q : Coord m}
    (M : MetricOverlapAt g h f q) (v : Coord m) :
    fderiv ℝ (fderiv ℝ f) q v v + fderiv ℝ f q (acceleration g q v) =
      acceleration h (f q) (fderiv ℝ f q v) := by
  have es (a b c : Fin m) : metricPartial h (f q) a b c = metricPartial h (f q) a c b := by
    have e : (fun x => h x b c) =ᶠ[𝓝 (f q)] fun x => h x c b :=
      M.target_symmetric.mono fun x hx => congrFun (congrFun hx c) b
    exact congrArg (fun (L : Coord m →L[ℝ] ℝ) => L (axisVector a)) e.fderiv_eq
  have ps (k i j : Fin m) : hes f q i k j = hes f q j k i :=
    congrFun ((M.smooth.isSymmSndFDerivAt (by simp)).eq (axisVector i) (axisVector j)) k
  have law := connection_change _ _ _ _ _ _ M.target_symmetric.self_of_nhds M.target_det
    M.source_det es ps M.pull.eq_of_nhds
    (metric_pullback_deriv g h f q M.smooth M.source_entries M.target_entries M.pull)
  rw [hessian_contract,derivative_mulVec,derivative_mulVec,acceleration_contract,acceleration_contract,
    Matrix.mulVec_neg,quadratic_transport _ _ _ _ _ law]
  abel
def tangentChange (f : Coord m → Coord m) (z : Phase m) : Phase m :=
  (f z.1,fderiv ℝ f z.1 z.2)
theorem tangent_change_ode {g h : MetricCoeff m} {f : Coord m → Coord m} {Y : ℝ → Phase m} {t : ℝ}
    (M : MetricOverlapAt g h f (Y t).1) (dY : HasDerivAt Y (spray g (Y t)) t) :
    HasDerivAt (fun s => tangentChange f (Y s)) (spray h (tangentChange f (Y t))) t := by
  have dq : HasDerivAt (fun s => (Y s).1) (Y t).2 t := dY.fst
  have dv : HasDerivAt (fun s => (Y s).2) (acceleration g (Y t).1 (Y t).2) t := dY.snd
  have A := (M.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dq
  have B := ((M.smooth.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dq
  have C := (B.clm_apply dv)
  apply A.prodMk
  change HasDerivAt _ (acceleration h (f (Y t).1) (fderiv ℝ f (Y t).1 (Y t).2)) t
  rw [←overlap_acceleration M]
  exact C
#print axioms overlap_acceleration
#print axioms tangent_change_ode
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
