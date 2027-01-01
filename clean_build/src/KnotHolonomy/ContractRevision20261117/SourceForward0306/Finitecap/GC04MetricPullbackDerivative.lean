import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04ConnectionChange
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Filter Matrix
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
variable {m : ℕ}
def jac (f : Coord m → Coord m) (x : Coord m) : Mat m :=
  fun k j => fderiv ℝ f x (axisVector j) k
def hes (f : Coord m → Coord m) (x : Coord m) : DerivMat m :=
  fun i k j => fderiv ℝ (fderiv ℝ f) x (axisVector i) (axisVector j) k
theorem axis_decomp (v : Coord m) : ∑ i, v i • axisVector i = v := by
  ext j; simp [Finset.sum_apply,axisVector,Pi.single_apply]
theorem path_mul {A B : ℝ → Mat m} {a b : Mat m} {t : ℝ}
    (ha : HasDerivAt A a t) (hb : HasDerivAt B b t) :
    HasDerivAt (fun s => A s * B s) (a * B t + A t * b) t := by
  apply hasDerivAt_pi.mpr; intro i; apply hasDerivAt_pi.mpr; intro j
  have h (k : Fin m) := ((hasDerivAt_pi.mp (hasDerivAt_pi.mp ha i) k).mul
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hb k) j))
  have eqf : (∑ k : Fin m, (fun x => A x i k) * (fun x => B x k j)) = (fun x => (A x * B x) i j) := by
    funext x; simp [Finset.sum_apply,Matrix.mul_apply]
  simpa [eqf,Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib,Finset.sum_apply] using
    (HasDerivAt.sum (u := Finset.univ) fun k _ => h k)
theorem metric_pullback_deriv (g h : MetricCoeff m) (f : Coord m → Coord m) (q : Coord m)
    (hf : ContDiffAt ℝ ∞ f q)
    (hg : ∀ l j, DifferentiableAt ℝ (fun x => g x l j) q)
    (hh : ∀ l j, DifferentiableAt ℝ (fun x => h x l j) (f q))
    (pull : g =ᶠ[𝓝 q] fun x => (jac f x).transpose * h (f x) * jac f x) (i : Fin m) :
    metricPartial g q i = (hes f q i).transpose * h (f q) * jac f q +
      (jac f q).transpose * weighted (jac f q) (metricPartial h (f q)) i * jac f q +
      (jac f q).transpose * h (f q) * hes f q i := by
  let X := fun t : ℝ => q + t • axisVector i
  have X0 : X 0 = q := by simp [X]
  have dx : HasDerivAt X (axisVector i) 0 := by
    simpa [X] using ((hasDerivAt_id (0:ℝ)).smul_const (axisVector i)).const_add q
  have dg : HasDerivAt (fun t => g (X t)) (metricPartial g q i) 0 := by
    apply hasDerivAt_pi.mpr; intro l; apply hasDerivAt_pi.mpr; intro j
    have hh0 : HasFDerivAt (fun x => g x l j) (fderiv ℝ (fun x => g x l j) q) (X 0) := by rw [X0]; exact (hg l j).hasFDerivAt
    exact hh0.comp_hasDerivAt 0 dx
  have df := ((hf.differentiableAt (by simp)).hasFDerivAt)
  have dfX : HasDerivAt (fun t => f (X t)) (fderiv ℝ f q (axisVector i)) 0 := by
    have hh0 : HasFDerivAt f (fderiv ℝ f q) (X 0) := by rwa [X0]
    exact hh0.comp_hasDerivAt 0 dx
  have dh : HasDerivAt (fun t => h (f (X t))) (weighted (jac f q) (metricPartial h (f q)) i) 0 := by
    apply hasDerivAt_pi.mpr; intro l; apply hasDerivAt_pi.mpr; intro j
    have H := (hh l j).hasFDerivAt
    have H' : HasFDerivAt (fun x => h x l j) _ (f (X 0)) := X0 ▸ H
    have HH := H'.comp_hasDerivAt 0 dfX
    have vv : (weighted (jac f q) (metricPartial h (f q)) i) l j = fderiv ℝ (fun x => h x l j) (f q) (fderiv ℝ f q (axisVector i)) := by
      simp only [weighted,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      conv_rhs => arg 2; rw [←axis_decomp (fderiv ℝ f q (axisVector i))]
      simp [map_sum,metricPartial,jac]
      rfl
    rw [vv]; simpa only [X0,Function.comp_def] using HH
  have dj : HasDerivAt (fun t => jac f (X t)) (hes f q i) 0 := by
    have ddf := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have H := (X0 ▸ ddf).comp_hasDerivAt 0 dx
    apply hasDerivAt_pi.mpr; intro l; apply hasDerivAt_pi.mpr; intro j
    simpa [jac,hes,Function.comp_def,X0] using hasDerivAt_pi.mp (H.clm_apply (hasDerivAt_const (0:ℝ) (axisVector j))) l
  have djt : HasDerivAt (fun t => (jac f (X t)).transpose) (hes f q i).transpose 0 :=
    hasDerivAt_pi.mpr fun l => hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mp (hasDerivAt_pi.mp dj j) l
  have prod := path_mul (path_mul djt dh) dj
  have p := pull.comp_tendsto (show Tendsto X (𝓝 0) (𝓝 q) by simpa [X0] using dx.continuousAt.tendsto)
  ext l j
  have left := hasDerivAt_pi.mp (hasDerivAt_pi.mp dg l) j
  have right := hasDerivAt_pi.mp (hasDerivAt_pi.mp prod l) j
  have e := left.unique (right.congr_of_eventuallyEq (p.mono fun _ hh => congrFun (congrFun hh l) j))
  simpa only [X0,add_mul,mul_assoc] using e
#print axioms metric_pullback_deriv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
