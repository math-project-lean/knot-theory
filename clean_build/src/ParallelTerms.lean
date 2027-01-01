import TransportQuadratic
import GradParallel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2750000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped BigOperators Matrix
namespace Knot036.Gaussian


open MvPolynomial
variable {I : Type*} [Fintype I] [DecidableEq I]
  {J : Jet I} {D D' : Geo} {b : Drift} {b' : Fin 4 → Poly} {W : M4 I} {U : M44 I} {V : Matrix I I ℝ}

variable {a : ℝ} {P : ℕ → KernelMatrix I} {p q : Poly}

private theorem t_sub (k : ℕ) (f g : Poly) :
    transport k (f-g) = transport k f - transport k g := (transport_linear k).map_sub _ _

private theorem t_const (k : ℕ) (a : ℝ) (f : Poly) :
    transport k (C a * f) = C a * transport k f := by
  simp only [← MvPolynomial.smul_eq_C_mul, transport_smul]

private theorem t_diag (k : ℕ) (f : Poly) (i j : I) :
    transport k (diagP f i j) = diagP (transport k f) i j := by
  by_cases h : i = j <;> simp [diagP,h, show transport k 0 = 0 from (transport_linear k).map_zero]

private theorem fourhalf (u v : Poly) :
    (4:ℝ) • (-C (1/2:ℝ) * u * v) = -(2 * u * v) := by
  have hh : (C (4:ℝ) : Poly) * C (1/2:ℝ) = 2 := by rw [← map_mul, show (4:ℝ)*(1/2)=2 by norm_num, map_ofNat]
  rw [MvPolynomial.smul_eq_C_mul,← mul_assoc,← mul_assoc,mul_neg,hh]
  ring

theorem parallel_one_row (h : connZero J D b W) (a : ℝ) (i j : I) :
    applyRows J.correct 0 (scalarId a) i j =
      diagP (geoOp D b (C a)) i j + 2 * C a * linearP W i j := by
  rw [row_zero h, scalarId_entry, commonOp_diag, matrixGrad_scalar,fourhalf,sub_neg_eq_add]
  rfl

theorem parallel_one (h : connZero J D b W)
    (hp : transport 1 p = -geoOp D b (C a)) (hP : matrixSolved J.correct a P) :
    P 1 = parallelOne a p W := by
  funext i j
  apply transport_injective 1 (by decide)
  have he := (hP.early i j).1
  rw [parallel_one_row h] at he
  rw [eq_neg_of_add_eq_zero_left he,parallelOne,t_sub,t_diag,hp,t_const,transport_linearP]
  simp only [MvPolynomial.smul_eq_C_mul,map_ofNat]
  by_cases hj : i=j <;> simp [diagP,hj] <;> ring

theorem parallel_two_one (h : connOne J D D' b b' W U V) (a : ℝ) (i j : I) :
    applyRows J.correct 1 (scalarId a) i j =
      diagP (commonOp D' b' (C a)) i j +
        2 * C a * ((∑ k, wmixed D W i j k * X k) + quadraticP U i j +
        C (connValue b W U V i j)) := by
  rw [row_one h,scalarId_entry,commonOp_diag,matrixGrad_scalar,fourhalf,drift_radial,
    matrixValue_scalar,MvPolynomial.smul_eq_C_mul,map_ofNat]
  ring

theorem parallel_two_zero (h : connZero J D b W) (hs : ∀ k l, D k l = D l k)
    (a : ℝ) (p : Poly) (i j : I) :
    applyRows J.correct 0 (parallelOne a p W) i j =
      diagP (geoOp D b p) i j - (linearP W i j * geoOp D b (C a) +
        2 * C a * ((∑ k, wmixed D W i j k * X k) + C (wdrift b W i j))) -
        (4:ℝ) • ((∑ k, C (W k i j) * grad k p) -
        C a * (C (wdiag (wprod W) i j) - C (1/2:ℝ) * quadraticP (wprod W) i j)) := by
  have hg : commonOp D (fun k => C (b k)) = geoOp D b := rfl
  have hg' (f g : Poly) : geoOp D b (f-g) = geoOp D b f - geoOp D b g :=
    (geoOp_linear D b).map_sub f g
  have hg'' (f : Poly) : geoOp D b (diagP f i j) = diagP (geoOp D b f) i j :=
    commonOp_diag D _ f i j
  rw [row_zero h,gradParallel,hg]
  unfold parallelOne
  rw [hg',hg'',geo_linearP D b W a hs i j,map_ofNat]

theorem parallel_two_transport (a : ℝ) (p : Poly) (W : M4 I) (U : M44 I) (V : Matrix I I ℝ)
    (i j : I) : transport 2 (parallelTwo a p W U V i j) =
      -(linearP W i j * transport 1 p - (4:ℝ) • (∑ k, C (W k i j) * grad k p)) + C a *
      (C (1/2:ℝ) * ((4:ℝ) • (quadraticP (wprod W) i j - C (wdiag (wprod W) i j)) -
        (4:ℝ) • (quadraticP U i j - C (wdiag U i j))) - (2:ℝ) • C (V i j)) := by
  have e (f : Poly) : transport 2 (-f) = -transport 2 f := (transport_linear 2).map_neg _
  rw [parallelTwo, transport_add, e, transport_linearP_mul, t_const,t_sub,t_const,t_sub,
    transport_quadraticP,transport_quadraticP,transport_C]
  simp only [Nat.cast_ofNat,MvPolynomial.smul_eq_C_mul,map_mul]
#print axioms parallel_one_row
#print axioms parallel_one
#print axioms parallel_two_one
#print axioms parallel_two_zero
#print axioms parallel_two_transport
end Knot036.Gaussian
end
