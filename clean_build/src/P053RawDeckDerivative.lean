import P053NativeLCDeckRaw
import P026NativeTensorOperator
import P026GG29TensorPackage

/-! Naturality of the original covariant derivative and metric trace under
one actual native deck map. The input is the original GG30 coefficient
covariance, not an operator or elliptic-estimate assumption. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 1
set_option maxHeartbeats 800000
open Set Function Filter
open scoped ContDiff Topology BigOperators Matrix
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P026LC P026TensorAllSlots
namespace P053.RawDeckConnection
universe u v
variable {M : Type u} [TopologicalSpace M]
  (A : NativeAtlasData M)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A)
  (C : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)

/- The genuine derivative covariance for two fields related by the actual
deck map. In particular the field need not itself be invariant. -/
theorem derivative_deck_two {q : ℕ}
    (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i)
    (s t : A.Model → NativeOrdered A.dimension q (V i))
    (hs : ContDiffOn ℝ ∞ s (A.domain i))
    (ht : ContDiffOn ℝ ∞ t (A.domain i))
    (hread : ∀ y ∈ A.domain i, ∀ a : Fin q → A.Model,
      t (A.deck i k y) (fun j => A.deckDerivative i k y (a j)) = B.deck i k (s y a))
    (hC : ∀ w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v))
    (a : Fin (q+1) → A.Model) :
    P026NativeTensorOperator.operator A g V C i t (A.deck i k z)
        (fun j => A.deckDerivative i k z (a j)) =
      B.deck i k (P026NativeTensorOperator.operator A g V C i s z a) := by
  have hf := (A.deck_smooth i k).contDiffAt ((A.domain_open i).mem_nhds hz)
  have h := direction_natural (nativeLC A g i) (nativeLC A g i) (C i) (C i)
    (A.deck i k) (fun _ => (B.deck i k).toContinuousLinearMap) s t z (a 0) (Fin.tail a)
    (hf.differentiableAt (by simp))
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
    (differentiableAt_const _)
    ((hs.contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp))
    ((ht.contDiffAt ((A.domain_open i).mem_nhds (A.deck_mem i k z hz))).differentiableAt (by simp))
    (by
      filter_upwards [(A.domain_open i).mem_nhds hz] with y hy
      intro c
      simpa only [native_deck_fderiv A i k y hy,ContinuousLinearEquiv.coe_coe] using hread y hy c)
    (by
      intro v
      simpa only [native_deck_fderiv A i k z hz,ContinuousLinearEquiv.coe_coe,
        fderiv_const_apply,zero_apply,zero_add] using hC (a 0) v)
    (P053NativeLCIsometry.nativeLC_deck_raw A g i k z hz (a 0))
  simpa +unfoldPartialApp only [P026NativeTensorOperator.operator,derivative,
    ContinuousLinearMap.uncurryLeft_apply,native_deck_fderiv A i k z hz,
    ContinuousLinearEquiv.coe_coe,Fin.tail] using h

theorem operator_deck_two {q : ℕ}
    (R : NativeOrderedTensorData A V B q)
    (Rnext : NativeOrderedTensorData A V B (q+1))
    (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i)
    (s t : A.Model → NativeOrdered A.dimension q (V i))
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) (ht : ContDiffOn ℝ ∞ t (A.domain i))
    (hread : ∀ y ∈ A.domain i, t (A.deck i k y) = R.toNativeLinearTransport.deck i k y (s y))
    (hC : ∀ w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v)) :
    P026NativeTensorOperator.operator A g V C i t (A.deck i k z) =
      Rnext.toNativeLinearTransport.deck i k z (P026NativeTensorOperator.operator A g V C i s z) := by
  ext a
  rw [Rnext.deck_apply i k z hz]
  have h := derivative_deck_two A V B g C i k z hz s t hs ht
    (by
      intro y hy c
      rw [hread y hy,R.deck_apply i k y hy]
      simp only [ContinuousLinearEquiv.symm_apply_apply]) hC
    (fun j => (A.deckDerivative i k z).symm (a j))
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

end P053.RawDeckConnection

#print axioms P053.RawDeckConnection.derivative_deck_two
#print axioms P053.RawDeckConnection.operator_deck_two
