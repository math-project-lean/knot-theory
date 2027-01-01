import P026NativeLCDeck
import P026TensorSmooth

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeTensorOperator
open P026LC P026TensorAllSlots
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
variable (g : NativeMetricData A)
variable (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
variable [∀ i, InnerProductSpace ℝ (V i)]
variable (B : NativeAdjointData A V)
variable (C : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)

/-- The native operator uses the SAME actual D8 metric and the GG30 original
coefficient family. No smooth metric on a larger set is requested. -/
def operator {r : ℕ} (i : A.Chart)
    (s : A.Model → NativeOrdered A.dimension r (V i)) :
    A.Model → NativeOrdered A.dimension (r+1) (V i) :=
  derivative (nativeLC A g i) (C i) s

theorem operator_smooth {r : ℕ} (i : A.Chart)
    (hC : ContDiffOn ℝ ∞ (C i) (A.domain i))
    (s : A.Model → NativeOrdered A.dimension r (V i))
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) :
    ContDiffOn ℝ ∞ (operator A g V C i s) (A.domain i) :=
  derivative_smoothOn _ _ _ _ (A.domain_open i) (nativeLC_smooth A g i) hC hs

/-- Every true native arrow, with ALL ordered slots. C's displayed equation
is supplied by the constructed GG30 coefficient law; LC is derived from D8. -/
theorem operator_arrow_forward {r : ℕ}
    (a : A.Arrow) (z : A.Model) (hz : z ∈ A.arrowDomain a)
    (s : A.Model → NativeOrdered A.dimension r (V (A.sourceChart a)))
    (t : A.Model → NativeOrdered A.dimension r (V (A.targetChart a)))
    (hs : ContDiffOn ℝ ∞ s (A.domain (A.sourceChart a)))
    (ht : ContDiffOn ℝ ∞ t (A.domain (A.targetChart a)))
    (hread : ∀ y ∈ A.arrowDomain a, ∀ b : Fin r → A.Model,
      t (A.arrow a y) (fun j => A.derivative a y (b j)) = B.transition a y (s y b))
    (hC : ∀ w v, B.transition a z (C (A.sourceChart a) z w v) =
      fderiv ℝ (fun y => (B.transition a y).toContinuousLinearMap) z w v +
        C (A.targetChart a) (A.arrow a z) (A.derivative a z w) (B.transition a z v))
    (b : Fin (r+1) → A.Model) :
    operator A g V C (A.targetChart a) t (A.arrow a z)
      (fun j => A.derivative a z (b j)) =
      B.transition a z (operator A g V C (A.sourceChart a) s z b) := by
  have hf := (A.arrow_smooth a).contDiffAt ((A.arrowDomain_open a).mem_nhds hz)
  have h := direction_natural (nativeLC A g (A.sourceChart a)) (nativeLC A g (A.targetChart a))
    (C (A.sourceChart a)) (C (A.targetChart a)) (A.arrow a)
    (fun y => (B.transition a y).toContinuousLinearMap) s t z (b 0) (Fin.tail b)
    (hf.differentiableAt (by simp))
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
    (((B.transition_smooth a).contDiffAt ((A.arrowDomain_open a).mem_nhds hz)
      ).differentiableAt (by simp))
    ((hs.contDiffAt ((A.domain_open _).mem_nhds (A.arrowDomain_subset a hz))).differentiableAt (by simp))
    ((ht.contDiffAt ((A.domain_open _).mem_nhds (A.arrow_mem a z hz))).differentiableAt (by simp))
    (by
      filter_upwards [(A.arrowDomain_open a).mem_nhds hz] with y hy
      intro c
      simpa only [native_arrow_fderiv A a y hy, ContinuousLinearEquiv.coe_coe] using hread y hy c)
    (by
      intro v
      simpa only [native_arrow_fderiv A a z hz,ContinuousLinearEquiv.coe_coe] using hC (b 0) v)
    (nativeLC_change A g a z hz (b 0))
  simpa +unfoldPartialApp only [operator,derivative,ContinuousLinearMap.uncurryLeft_apply,
    native_arrow_fderiv A a z hz,ContinuousLinearEquiv.coe_coe,Fin.tail] using h

/-- The output uses precisely the pre-existing GG29 all-slot transport.
Its covariance follows from the operator proof, not from an added output law. -/
theorem operator_preserves_arrow {r : ℕ}
    (R : NativeOrderedTensorData A V B r)
    (Rnext : NativeOrderedTensorData A V B (r+1))
    (a : A.Arrow) (z : A.Model) (hz : z ∈ A.arrowDomain a)
    (s : A.Model → NativeOrdered A.dimension r (V (A.sourceChart a)))
    (t : A.Model → NativeOrdered A.dimension r (V (A.targetChart a)))
    (hs : ContDiffOn ℝ ∞ s (A.domain (A.sourceChart a)))
    (ht : ContDiffOn ℝ ∞ t (A.domain (A.targetChart a)))
    (hread : ∀ y ∈ A.arrowDomain a,
      t (A.arrow a y) = R.toNativeLinearTransport.overlap a y (s y))
    (hC : ∀ w v, B.transition a z (C (A.sourceChart a) z w v) =
      fderiv ℝ (fun y => (B.transition a y).toContinuousLinearMap) z w v +
        C (A.targetChart a) (A.arrow a z) (A.derivative a z w) (B.transition a z v)) :
    operator A g V C (A.targetChart a) t (A.arrow a z) =
      Rnext.toNativeLinearTransport.overlap a z
        (operator A g V C (A.sourceChart a) s z) := by
  ext b
  rw [Rnext.overlap_apply a z hz]
  have h := operator_arrow_forward A g V B C a z hz s t hs ht
    (by
      intro y hy c
      rw [hread y hy,R.overlap_apply a y hy]
      simp only [ContinuousLinearEquiv.symm_apply_apply]) hC
    (fun j => (A.derivative a z).symm (b j))
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

/-- Exact same-deck covariance, using the actual base differential in every
slot and the original constant fibre representation. -/
theorem operator_deck_forward {r : ℕ} (L : NativeAtlasLaws A)
    (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i)
    (s : A.Model → NativeOrdered A.dimension r (V i))
    (hs : ContDiffOn ℝ ∞ s (A.domain i))
    (hread : ∀ y ∈ A.domain i, ∀ b : Fin r → A.Model,
      s (A.deck i k y) (fun j => A.deckDerivative i k y (b j)) = B.deck i k (s y b))
    (hC : ∀ w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v))
    (b : Fin (r+1) → A.Model) :
    operator A g V C i s (A.deck i k z) (fun j => A.deckDerivative i k z (b j)) =
      B.deck i k (operator A g V C i s z b) := by
  have hf := (A.deck_smooth i k).contDiffAt ((A.domain_open i).mem_nhds hz)
  have h := direction_natural (nativeLC A g i) (nativeLC A g i) (C i) (C i)
    (A.deck i k) (fun _ => (B.deck i k).toContinuousLinearMap) s s z (b 0) (Fin.tail b)
    (hf.differentiableAt (by simp))
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
    (differentiableAt_const _)
    ((hs.contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp))
    ((hs.contDiffAt ((A.domain_open i).mem_nhds (A.deck_mem i k z hz))).differentiableAt (by simp))
    (by
      filter_upwards [(A.domain_open i).mem_nhds hz] with y hy
      intro c
      simpa only [native_deck_fderiv A i k y hy,ContinuousLinearEquiv.coe_coe] using hread y hy c)
    (by
      intro v
      simpa only [native_deck_fderiv A i k z hz,ContinuousLinearEquiv.coe_coe,
        fderiv_const_apply,zero_apply,zero_add] using hC (b 0) v)
    (nativeLC_deck A L g i k z hz (b 0))
  simpa +unfoldPartialApp only [operator,derivative,ContinuousLinearMap.uncurryLeft_apply,
    native_deck_fderiv A i k z hz,ContinuousLinearEquiv.coe_coe,Fin.tail] using h

theorem operator_preserves_deck {r : ℕ} (L : NativeAtlasLaws A)
    (R : NativeOrderedTensorData A V B r)
    (Rnext : NativeOrderedTensorData A V B (r+1))
    (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i)
    (s : A.Model → NativeOrdered A.dimension r (V i))
    (hs : ContDiffOn ℝ ∞ s (A.domain i))
    (hread : ∀ y ∈ A.domain i, s (A.deck i k y) = R.toNativeLinearTransport.deck i k y (s y))
    (hC : ∀ w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v)) :
    operator A g V C i s (A.deck i k z) =
      Rnext.toNativeLinearTransport.deck i k z (operator A g V C i s z) := by
  ext b
  rw [Rnext.deck_apply i k z hz]
  have h := operator_deck_forward A g V B C L i k z hz s hs
    (by
      intro y hy c
      rw [hread y hy,R.deck_apply i k y hy]
      simp only [ContinuousLinearEquiv.symm_apply_apply]) hC
    (fun j => (A.deckDerivative i k z).symm (b j))
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

#print axioms operator_smooth
#print axioms operator_preserves_arrow
#print axioms operator_preserves_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeTensorOperator
end
