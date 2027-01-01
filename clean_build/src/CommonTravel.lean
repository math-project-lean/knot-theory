import ParallelTerms

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped BigOperators Matrix
namespace Knot036.Gaussian


open MvPolynomial
variable {I : Type*} [Fintype I] [DecidableEq I]
  {J : Jet I} {D D' : Geo} {b : Drift} {b' : Fin 4 → Poly} {W : M4 I} {U : M44 I} {V : Matrix I I ℝ}

variable {a : ℝ} {P : ℕ → KernelMatrix I} {p q : Poly}

theorem parallel_rows_cancel (h : connZero J D b W) (h' : connOne J D D' b b' W U V)
    (hs : ∀ k l, D k l = D l k)
    (hp : transport 1 p = -geoOp D b (C a)) (i j : I) :
    transport 2 (parallelTwo a p W U V i j) +
      (applyRows J.correct 0 (parallelOne a p W) i j + applyRows J.correct 1 (scalarId a) i j)
      = diagP (geoOp D b p + commonOp D' b' (C a)) i j := by
  rw [parallel_two_transport,parallel_two_zero h hs,parallel_two_one h',hp]
  have e : diagP (geoOp D b p + commonOp D' b' (C a)) i j =
      diagP (geoOp D b p) i j + diagP (commonOp D' b' (C a)) i j := by
    by_cases hj : i=j <;> simp [diagP,hj]
  rw [e]
  simp only [connValue, Matrix.sub_apply,Matrix.add_apply,map_sub,map_add,
    MvPolynomial.smul_eq_C_mul,map_ofNat]
  have hh : (2 : Poly) * C (1/2:ℝ) = 1 := by
    have hhalf : (2:ℝ)*(1/2) = 1 := by norm_num
    simpa only [map_mul,map_ofNat,map_one] using congrArg (C : ℝ →+* Poly) hhalf
  linear_combination -2 * C a * (C (wdiag (wprod W) i j) + quadraticP U i j -
    C (wdiag U i j)) * hh

theorem parallel_two (h : connZero J D b W) (h' : connOne J D D' b b' W U V)
    (hs : ∀ k l, D k l = D l k)
    (hp : transport 1 p = -geoOp D b (C a))
    (hq : transport 2 q = -(geoOp D b p + commonOp D' b' (C a)))
    (hP : matrixSolved J.correct a P) (i j : I) :
    P 2 i j = diagP q i j + parallelTwo a p W U V i j := by
  have he := (hP.early i j).2
  rw [parallel_one h hp hP] at he
  have hc := parallel_rows_cancel h h' hs hp i j
  have ht : transport 2 (diagP q i j) =
      -diagP (geoOp D b p + commonOp D' b' (C a)) i j := by
    by_cases hij : i = j <;> simp [diagP,hij,hq, show transport 2 0 = 0 from (transport_linear 2).map_zero]
  apply transport_injective 2 (by decide)
  rw [transport_add,ht,←hc, eq_neg_of_add_eq_zero_left he]
  abel

def travelSolved (a : ℝ) (W : M4 I) (U : M44 I) (V : Matrix I I ℝ)
    (p q : Poly) (P : ℕ → KernelMatrix I) : Prop :=
  P 0 = scalarId a ∧ P 1 = parallelOne a p W ∧
    ∀ i j, P 2 i j = diagP q i j + parallelTwo a p W U V i j

theorem common_travel (a : ℝ) (D D' : Geo) (b : Drift) (b' : Fin 4 → Poly)
    (hs : ∀ k l, D k l = D l k) :
    ∃ p q : Poly, ∀ (J : Jet I) (W : M4 I) (U : M44 I) (V : Matrix I I ℝ)
      (P : ℕ → KernelMatrix I), connZero J D b W → connOne J D D' b b' W U V →
        matrixSolved J.correct a P → travelSolved a W U V p q P := by
  obtain ⟨p,hp⟩ := transport_surjective 1 (by decide) (-geoOp D b (C a))
  obtain ⟨q,hq⟩ := transport_surjective 2 (by decide) (-(geoOp D b p + commonOp D' b' (C a)))
  refine ⟨p,q,fun J W U V P h h' hP =>
    ⟨hP.initial_eq,parallel_one h hp hP,parallel_two h h' hs hp hq hP⟩⟩
#print axioms parallel_rows_cancel
#print axioms parallel_two
#print axioms travelSolved
#print axioms common_travel
end Knot036.Gaussian
end
