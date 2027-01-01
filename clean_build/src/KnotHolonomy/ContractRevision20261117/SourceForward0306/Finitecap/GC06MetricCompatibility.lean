import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06RadialEnergy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Matrix Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04
variable {m : ℕ}
def directional (d : DerivMat m) (v : Coord m) : Mat m := ∑ i, v i • d i
def col (v : Coord m) : Matrix (Fin m) Unit ℝ := fun i _ => v i
def matrixPair (G : Mat m) (v w : Coord m) : ℝ := ((col v).transpose * G * col w) () ()
theorem metricSquare_eq (g : MetricCoeff m) (q v : Coord m) : metricSquare g q v = matrixPair (g q) v v := by
  simp only [metricSquare,matrixPair,Matrix.mul_apply,Matrix.transpose_apply,col,Finset.sum_mul]
  rw [Finset.sum_comm]
theorem contract_col (C : DerivMat m) (v : Coord m) : col (contract C v) = directional C v * col v := by
  ext k j
  simp only [contract,col,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,directional,
    Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _; ring
theorem directional_compat (G : Mat m) (d : DerivMat m) (sym : G.transpose = G)
    (nd : G.det ≠ 0) (ds : ∀ a b c, d a b c = d a c b) (v : Coord m) :
    directional d v = (directional (frameConnection G d) v).transpose * G + G * directional (frameConnection G d) v := by
  unfold directional
  simp only [Matrix.transpose_sum,Matrix.transpose_smul,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,←Finset.sum_add_distrib,←smul_add]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (connection_compat G d sym nd ds i)
theorem path_metric {g : MetricCoeff m} {q : ℝ → Coord m} {v : Coord m} {t : ℝ}
    (dq : HasDerivAt q v t) (dg : ∀ l j, DifferentiableAt ℝ (fun x => g x l j) (q t)) :
    HasDerivAt (fun s => g (q s)) (directional (metricPartial g (q t)) v) t := by
  apply hasDerivAt_pi.mpr; intro l; apply hasDerivAt_pi.mpr; intro j
  have H := (dg l j).hasFDerivAt.comp_hasDerivAt t dq
  have vv : directional (metricPartial g (q t)) v l j = fderiv ℝ (fun x => g x l j) (q t) v := by
    conv_rhs => arg 2; rw [←axis_decomp v]
    simp [directional,map_sum,metricPartial,Matrix.sum_apply,Finset.sum_apply]
    rfl
  rw [vv]; exact H
theorem rect_path_mul {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {A : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ ν ℝ} {a : Matrix ι κ ℝ} {b : Matrix κ ν ℝ} {t : ℝ}
    (ha : HasDerivAt A a t) (hb : HasDerivAt B b t) :
    HasDerivAt (fun s => A s * B s) (a * B t + A t * b) t := by
  apply hasDerivAt_pi.mpr; intro i; apply hasDerivAt_pi.mpr; intro j
  have h (k : κ) := ((hasDerivAt_pi.mp (hasDerivAt_pi.mp ha i) k).mul
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hb k) j))
  have eqf : (∑ k : κ, (fun x => A x i k) * (fun x => B x k j)) = (fun x => (A x * B x) i j) := by
    funext x; simp [Finset.sum_apply,Matrix.mul_apply]
  simpa [eqf,Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib,Finset.sum_apply] using
    (HasDerivAt.sum (u := Finset.univ) fun k _ => h k)
theorem path_col {v : ℝ → Coord m} {a : Coord m} {t : ℝ} (dv : HasDerivAt v a t) :
    HasDerivAt (fun s => col (v s)) (col a) t :=
  hasDerivAt_pi.mpr fun k => hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mp dv k
theorem path_transpose {ι κ : Type} [Fintype ι] [Fintype κ] {A : ℝ → Matrix ι κ ℝ} {a : Matrix ι κ ℝ} {t : ℝ} (ha : HasDerivAt A a t) :
    HasDerivAt (fun s => (A s).transpose) a.transpose t :=
  hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mp (hasDerivAt_pi.mp ha _) _
#print axioms path_metric
#print axioms directional_compat
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
