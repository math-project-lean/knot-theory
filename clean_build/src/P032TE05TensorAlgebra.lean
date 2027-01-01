import P032TE05TensorOperator

/-! Tensor contraction identity, with both zero-degree edges and the Koszul sign. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct DirectSum

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

private theorem factorH_zero (X : TopCat.{0}) (a : (chainComplexQ X).X 0) :
    (chainComplexQ X).d 1 0 (originalHomologyH X 0 1 a) = a - (originalHomologyP X).f 0 a := by
  change (chainComplexQ X).d 1 0 (chainH (chainComplexQ X) 0 1 a) = _
  rw [chainH_succ]
  exact chainContraction_zero (chainComplexQ X) a

private theorem factorH_succ (X : TopCat.{0}) (k : ℕ) (a : (chainComplexQ X).X (k+1)) :
    originalHomologyH X k (k+1) ((chainComplexQ X).d (k+1) k a) +
      (chainComplexQ X).d (k+2) (k+1) (originalHomologyH X (k+1) (k+2) a) =
      a - (originalHomologyP X).f (k+1) a := by
  simp only [originalHomologyH, chainH_succ]
  exact chainContraction_succ (chainComplexQ X) k a

private theorem factorP_d (X : TopCat.{0}) (k : ℕ) (a : (chainComplexQ X).X (k + 1)) :
    (chainComplexQ X).d (k + 1) k ((originalHomologyP X).f (k + 1) a) =
      (originalHomologyP X).f k ((chainComplexQ X).d (k + 1) k a) :=
  congrArg (fun M : (chainComplexQ X).X (k + 1) ⟶ (chainComplexQ X).X k => M a)
    ((originalHomologyP X).comm (k + 1) k)

private theorem tensor_d_both_at (X Y : TopCat.{0}) {n p q : ℕ}
    (h : (p + 1) + (q + 1) = n + 1)
    (a : (chainComplexQ X).X (p + 1)) (b : (chainComplexQ Y).X (q + 1)) :
    awTotalBoundary X Y n (homologyTensorPureAt X Y (n + 1) (p + 1) (q + 1) h a b) =
      homologyTensorPureAt X Y n p (q + 1) (by omega) ((chainComplexQ X).d (p + 1) p a) b +
        ((-1 : ℤ)^(p + 1)) • homologyTensorPureAt X Y n (p + 1) q (by omega)
          a ((chainComplexQ Y).d (q + 1) q b) := by
  have hn : n = p + q + 1 := by omega
  subst n
  exact homologyTensor_d_pure_both X Y p q a b

private theorem tensor_d_left_at (X Y : TopCat.{0}) {n p : ℕ}
    (h : (p + 1) + 0 = n + 1)
    (a : (chainComplexQ X).X (p + 1)) (b : (chainComplexQ Y).X 0) :
    awTotalBoundary X Y n (homologyTensorPureAt X Y (n + 1) (p + 1) 0 h a b) =
      homologyTensorPureAt X Y n p 0 (by omega) ((chainComplexQ X).d (p + 1) p a) b := by
  have hn : n = p := by omega
  subst n
  exact homologyTensor_d_pure_left X Y p a b

private theorem tensor_d_right_at (X Y : TopCat.{0}) {n q : ℕ}
    (h : 0 + (q + 1) = n + 1)
    (a : (chainComplexQ X).X 0) (b : (chainComplexQ Y).X (q + 1)) :
    awTotalBoundary X Y n (homologyTensorPureAt X Y (n + 1) 0 (q + 1) h a b) =
      homologyTensorPureAt X Y n 0 q (by omega) a ((chainComplexQ Y).d (q + 1) q b) := by
  have hn : n = q := by omega
  subst n
  exact homologyTensor_d_pure_right X Y q a b

private theorem sign_square (p : ℕ) : ((-1 : ℤ)^p) * ((-1 : ℤ)^p) = 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    simp only [pow_succ, mul_neg_one, neg_mul_neg]
    exact ih

private theorem sign_twice {V : Type} [AddCommGroup V] (p : ℕ) (z : V) :
    ((-1 : ℤ)^p) • (((-1 : ℤ)^p) • z) = z := by
  rw [smul_smul, sign_square, one_zsmul]

private theorem pure_add_left (X Y : TopCat.{0}) {n p q : ℕ} (h : p + q = n)
    (a a' : (chainComplexQ X).X p) (b : (chainComplexQ Y).X q) :
    homologyTensorPureAt X Y n p q h (a + a') b =
      homologyTensorPureAt X Y n p q h a b + homologyTensorPureAt X Y n p q h a' b := by
  simp only [homologyTensorPureAt, TensorProduct.add_tmul, map_add]

private theorem pure_add_right (X Y : TopCat.{0}) {n p q : ℕ} (h : p + q = n)
    (a : (chainComplexQ X).X p) (b b' : (chainComplexQ Y).X q) :
    homologyTensorPureAt X Y n p q h a (b + b') =
      homologyTensorPureAt X Y n p q h a b + homologyTensorPureAt X Y n p q h a b' := by
  simp only [homologyTensorPureAt, TensorProduct.tmul_add, map_add]

private theorem pure_factor_telescope (X Y : TopCat.{0}) {n p q : ℕ} (h : p + q = n)
    (a a' : (chainComplexQ X).X p) (b b' : (chainComplexQ Y).X q) :
    homologyTensorPureAt X Y n p q h (a - a') b + homologyTensorPureAt X Y n p q h a' (b - b') =
      homologyTensorPureAt X Y n p q h a b - homologyTensorPureAt X Y n p q h a' b' := by
  simp only [homologyTensorPureAt, TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub]
  abel

/-- The factor cancellation in the true grade-zero slot, on pure tensors. -/
theorem homologyTensorH_zero_pure (X Y : TopCat.{0})
    (a : (chainComplexQ X).X 0) (b : (chainComplexQ Y).X 0) :
    awTotalBoundary X Y 0 (homologyTensorHAdj X Y 0 (homologyTensorPureAt X Y 0 0 0 rfl a b)) =
      homologyTensorPureAt X Y 0 0 0 rfl a b -
        homologyTensorPTotal X Y 0 (homologyTensorPureAt X Y 0 0 0 rfl a b) := by
  rw [homologyTensorHAdj_pure, homologyTensorPTotal_pure]
  simp only [pow_zero, one_zsmul, map_add]
  rw [homologyTensor_d_pure_left X Y 0, homologyTensor_d_pure_right X Y 0]
  rw [factorH_zero X a, factorH_zero Y b]
  exact pure_factor_telescope X Y rfl a ((originalHomologyP X).f 0 a) b ((originalHomologyP Y).f 0 b)

set_option maxHeartbeats 600000 in
/-- At positive total degree the zero-degree edges use the authentic
missing-boundary formulas, never a negative index or omitted sign. -/
theorem homologyTensorH_succ_pure (X Y : TopCat.{0}) (n p q : ℕ)
    (h : p + q = n + 1) (a : (chainComplexQ X).X p) (b : (chainComplexQ Y).X q) :
    let z := homologyTensorPureAt X Y (n + 1) p q h a b
    homologyTensorHAdj X Y n (awTotalBoundary X Y n z) +
      awTotalBoundary X Y (n + 1) (homologyTensorHAdj X Y (n + 1) z) =
      z - homologyTensorPTotal X Y (n + 1) z := by
  change homologyTensorHAdj X Y n (awTotalBoundary X Y n (homologyTensorPureAt X Y (n + 1) p q h a b)) +
      awTotalBoundary X Y (n + 1) (homologyTensorHAdj X Y (n + 1) (homologyTensorPureAt X Y (n + 1) p q h a b)) =
    homologyTensorPureAt X Y (n + 1) p q h a b - homologyTensorPTotal X Y (n + 1) (homologyTensorPureAt X Y (n + 1) p q h a b)
  rw [homologyTensorPTotal_pure X Y (n + 1) p q h a b]
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [tensor_d_right_at X Y h a b, homologyTensorHAdj_pure X Y (n + 1) 0 (q + 1) h a b]
      simp only [pow_zero, one_zsmul, map_add]
      rw [homologyTensorHAdj_pure X Y n 0 q (by omega) a ((chainComplexQ Y).d (q + 1) q b),
        tensor_d_both_at X Y (n := n + 1) (p := 0) (q := q) (by omega)
          (originalHomologyH X 0 1 a) b,
        tensor_d_right_at X Y (n := n + 1) (q := q + 1) (by omega)
          ((originalHomologyP X).f 0 a) (originalHomologyH Y (q + 1) (q + 2) b)]
      simp only [pow_zero, pow_one, one_zsmul, neg_one_zsmul]
      calc
        _ = homologyTensorPureAt X Y (n + 1) 0 (q + 1) h
              ((chainComplexQ X).d 1 0 (originalHomologyH X 0 1 a)) b +
            homologyTensorPureAt X Y (n + 1) 0 (q + 1) h ((originalHomologyP X).f 0 a)
              (originalHomologyH Y q (q + 1) ((chainComplexQ Y).d (q + 1) q b) +
                (chainComplexQ Y).d (q + 2) (q + 1) (originalHomologyH Y (q + 1) (q + 2) b)) := by
          simp only [pure_add_right]
          abel
        _ = _ := by
          rw [factorH_zero, factorH_succ]
          exact pure_factor_telescope X Y h _ _ _ _
  | succ p =>
    cases q with
    | zero =>
      rw [tensor_d_left_at X Y h a b, homologyTensorHAdj_pure X Y (n + 1) (p + 1) 0 h a b]
      simp only [map_add, map_zsmul]
      rw [homologyTensorHAdj_pure X Y n p 0 (by omega) ((chainComplexQ X).d (p + 1) p a) b,
        tensor_d_left_at X Y (n := n + 1) (p := p + 1) (by omega)
          (originalHomologyH X (p + 1) (p + 2) a) b,
        tensor_d_both_at X Y (n := n + 1) (p := p) (q := 0) (by omega)
          ((originalHomologyP X).f (p + 1) a) (originalHomologyH Y 0 1 b)]
      rw [factorP_d X p a]
      simp only [smul_add, sign_twice, pow_succ, mul_neg_one, neg_zsmul, smul_neg, neg_neg]
      calc
        _ = homologyTensorPureAt X Y (n + 1) (p + 1) 0 h
              (originalHomologyH X p (p + 1) ((chainComplexQ X).d (p + 1) p a) +
                (chainComplexQ X).d (p + 2) (p + 1) (originalHomologyH X (p + 1) (p + 2) a)) b +
            homologyTensorPureAt X Y (n + 1) (p + 1) 0 h ((originalHomologyP X).f (p + 1) a)
              ((chainComplexQ Y).d 1 0 (originalHomologyH Y 0 1 b)) := by
          simp only [pure_add_left]
          abel
        _ = _ := by
          rw [factorH_succ, factorH_zero]
          exact pure_factor_telescope X Y h _ _ _ _
    | succ q =>
      rw [tensor_d_both_at X Y h a b, homologyTensorHAdj_pure X Y (n + 1) (p + 1) (q + 1) h a b]
      simp only [map_add, map_zsmul]
      rw [homologyTensorHAdj_pure X Y n p (q + 1) (by omega) ((chainComplexQ X).d (p + 1) p a) b,
        homologyTensorHAdj_pure X Y n (p + 1) q (by omega) a ((chainComplexQ Y).d (q + 1) q b),
        tensor_d_both_at X Y (n := n + 1) (p := p + 1) (q := q) (by omega)
          (originalHomologyH X (p + 1) (p + 2) a) b,
        tensor_d_both_at X Y (n := n + 1) (p := p) (q := q + 1) (by omega)
          ((originalHomologyP X).f (p + 1) a) (originalHomologyH Y (q + 1) (q + 2) b)]
      rw [factorP_d X p a]
      simp only [smul_add, sign_twice, pow_succ, mul_neg_one, neg_zsmul, smul_neg, neg_neg]
      calc
        _ = homologyTensorPureAt X Y (n + 1) (p + 1) (q + 1) h
              (originalHomologyH X p (p + 1) ((chainComplexQ X).d (p + 1) p a) +
                (chainComplexQ X).d (p + 2) (p + 1) (originalHomologyH X (p + 1) (p + 2) a)) b +
            homologyTensorPureAt X Y (n + 1) (p + 1) (q + 1) h ((originalHomologyP X).f (p + 1) a)
              (originalHomologyH Y q (q + 1) ((chainComplexQ Y).d (q + 1) q b) +
                (chainComplexQ Y).d (q + 2) (q + 1) (originalHomologyH Y (q + 1) (q + 2) b)) := by
          simp only [pure_add_left, pure_add_right]
          abel
        _ = _ := by
          rw [factorH_succ, factorH_succ]
          exact pure_factor_telescope X Y h _ _ _ _

#print axioms homologyTensorH_zero_pure
#print axioms homologyTensorH_succ_pure

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
