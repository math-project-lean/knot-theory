import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04ChristoffelCharacterization
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
def weighted {m : ℕ} (J : Mat m) (C : DerivMat m) (i : Fin m) : Mat m :=
  ∑ b, J b i • C b
theorem weighted_tors {m : ℕ} (J : Mat m) (C : DerivMat m)
    (tors : ∀ k i j, C i k j = C j k i) (k i j : Fin m) :
    (weighted J C i * J) k j = (weighted J C j * J) k i := by
  simp only [Matrix.mul_apply,weighted,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [tors k a b]; ring
theorem connection_change {m : ℕ} (G H J : Mat m) (d e P : DerivMat m)
    (hs : H.transpose = H) (hn : H.det ≠ 0) (gn : G.det ≠ 0)
    (es : ∀ a b c, e a b c = e a c b) (ps : ∀ k i j, P i k j = P j k i)
    (metric : G = J.transpose * H * J)
    (leib : ∀ i, d i = (P i).transpose * H * J + J.transpose * weighted J e i * J +
      J.transpose * H * P i) (i : Fin m) :
    J * frameConnection G d i = P i + weighted J (frameConnection H e) i * J := by
  let B := weighted J (frameConnection H e)
  let C := fun a => J⁻¹ * (P a + B a * J)
  have jn : J.det ≠ 0 := by
    intro hz; apply gn; simp [metric, Matrix.det_mul,hz]
  have jC (a) : J * C a = P a + B a * J := by
    simp [C,←mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr jn)]
  have tor (k a b) : C a k b = C b k a := by
    simp only [C,Matrix.mul_apply,Matrix.add_apply]
    apply Finset.sum_congr rfl; intro l _
    have u := weighted_tors J _ (connection_torsion H e es) l a b
    change (∑ x, B a l x * J x b) = (∑ x, B b l x * J x a) at u
    rw [ps l a b,u]
  have bc (a) : weighted J e a = (B a).transpose * H + H * B a := by
    unfold B weighted
    simp only [Matrix.transpose_sum,Matrix.transpose_smul,Finset.sum_mul,Finset.mul_sum,
      Matrix.smul_mul,Matrix.mul_smul,←Finset.sum_add_distrib,←smul_add]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (connection_compat H e hs hn es k)
  have gs : G.transpose = G := by rw [metric]; simp [hs,mul_assoc]
  have comp (a) : d a = (C a).transpose * G + G * C a := by
    have u : (C a).transpose * G + G * C a =
        (J*C a).transpose * H * J + J.transpose * H * (J*C a) := by
      rw [metric,Matrix.transpose_mul J (C a)]; simp only [mul_assoc]
    rw [u,jC,leib,bc,Matrix.transpose_add,Matrix.transpose_mul]
    noncomm_ring
  rw [←connection_unique G d C gs gn tor comp i,jC]
#print axioms weighted_tors
#print axioms connection_change
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
