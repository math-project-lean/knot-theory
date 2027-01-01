import P053RawDeckAdjoint
import P053RawDeckTransport
import P053DeckAdjointAverage

/-! The actual covariant adjoint commutes with the original finite native
deck average. This is the local identity needed to transfer a full native
physical weak graph to the unchanged E27 tests. -/
noncomputable section
set_option autoImplicit false
set_option maxErrors 100
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Filter
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets P038Geometry P038NativePacket

namespace P053.RawDeckReconstruction
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M)

section Transport
variable (W : A.Chart → Type w)
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
  (R : NativeLinearTransport A W)
  (RL : P053.RawDeckTransport.Laws A W R)

def pull (i : A.Chart) (k : ZMod (A.order i)) (f : A.Model → W i)
    (z : A.Model) : W i :=
  R.deck i (-k) (A.deck i k z) (f (A.deck i k z))

include RL in
theorem forward_backward (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i) (v : W i) :
    R.deck i k z (R.deck i (-k) (A.deck i k z) v) = v := by
  have h := RL.deck_add i k (-k) (A.deck i k z) (A.deck_mem i k z hz) v
  rw [add_neg_cancel,RL.deck_zero i (A.deck i k z) (A.deck_mem i k z hz)] at h
  rw [← A.deck_add i (-k) k z hz,neg_add_cancel,A.deck_zero i z hz] at h
  exact h.symm

include RL in
theorem backward_forward (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i) (v : W i) :
    R.deck i (-k) (A.deck i k z) (R.deck i k z v) = v := by
  have h := RL.deck_add i (-k) k z hz v
  rw [neg_add_cancel,RL.deck_zero i z hz] at h
  exact h.symm

include RL in
theorem pull_smooth
    (i : A.Chart) (k : ZMod (A.order i)) (f : A.Model → W i)
    (hf : ContDiffOn ℝ ∞ f (A.domain i)) :
    ContDiffOn ℝ ∞ (pull A W R i k f) (A.domain i) :=
  ((RL.deck_smooth i (-k)).comp
    (A.deck_smooth i k) (A.deck_mem i k)).clm_apply
      (hf.comp (A.deck_smooth i k) (A.deck_mem i k))

theorem average_congr_on_domain (i : A.Chart) (f h : A.Model → W i)
    (he : EqOn f h (A.domain i)) : average A W R i f = average A W R i h := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  funext z
  by_cases hz : z ∈ A.domain i
  · rw [average,average,if_pos hz,if_pos hz,averageRaw,averageRaw]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (R.deck i (-k) (A.deck i k z)) (he (A.deck_mem i k z hz))
  · rw [average,average,if_neg hz,if_neg hz]


/-- A scalar pulled back from the original base commutes with the true deck
average. The inverse chart-order normalization remains unchanged. -/
theorem average_invariant_smul (i : A.Chart) (φ : A.Model → ℝ)
    (hφ : ∀ (k : ZMod (A.order i)) z, z ∈ A.domain i → φ (A.deck i k z) = φ z)
    (f : A.Model → W i) :
    average A W R i (fun y => φ y • f y) =
      (fun y => φ y • average A W R i f y) := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  funext z
  by_cases hz : z ∈ A.domain i
  · simp only [average,if_pos hz,averageRaw,map_smul,hφ _ z hz]
    rw [← Finset.smul_sum,smul_comm]
  · simp only [average,if_neg hz,smul_zero]

end Transport

variable (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A)
  (C : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)
  (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2)
  (R1 : NativeOrderedTensorData A V B 1)


/-- Evaluation of the original ordered scalar slot, retaining the genuine
alternating two-form slot. -/
def pairRead (i : A.Chart) : (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) i →L[ℝ] V i × NativeAlternating A.dimension 2 (V i) :=
  ((orderedEvaluation (Fin.elim0 : Fin 0 → A.Model)).comp
    (ContinuousLinearMap.fst ℝ ((fun j => NativeOrdered A.dimension 0 (V j)) i) ((fun j => NativeAlternating A.dimension 2 (V j)) i))).prod
      (ContinuousLinearMap.snd ℝ ((fun j => NativeOrdered A.dimension 0 (V j)) i) ((fun j => NativeAlternating A.dimension 2 (V j)) i))

theorem pairRead_apply (i : A.Chart) (v : (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) i) :
    pairRead A V i v = (v.1 Fin.elim0,v.2) := rfl

theorem adjoint_germ (i : A.Chart)
    (s t : A.Model → V i × NativeAlternating A.dimension 2 (V i))
    (z : A.Model) (h : s =ᶠ[𝓝 z] t) :
    nativeNormalizedAdjoint g (P053.DeckConnection.actualConnection A V g C) i s z = nativeNormalizedAdjoint g (P053.DeckConnection.actualConnection A V g C) i t z := by
  have h0 : (fun y => normalizedScalarLift (A:=A) (V:=V) i (s y)) =ᶠ[𝓝 z]
      (fun y => normalizedScalarLift (A:=A) (V:=V) i (t y)) :=
    h.mono (fun _ hh => congrArg (normalizedScalarLift (A:=A) (V:=V) i) hh)
  have h2 : (fun y => normalizedFormLift (A:=A) (V:=V) i (s y)) =ᶠ[𝓝 z]
      (fun y => normalizedFormLift (A:=A) (V:=V) i (t y)) :=
    h.mono (fun _ hh => congrArg (normalizedFormLift (A:=A) (V:=V) i) hh)
  have hd0 := orderedCovariantTensor_congr_germ (P053.DeckConnection.actualConnection A V g C) i _ _ z h0.eq_of_nhds h0
  have hd2 := orderedCovariantTensor_congr_germ (P053.DeckConnection.actualConnection A V g C) i _ _ z h2.eq_of_nhds h2
  exact congrArg₂ HSub.hSub (congrArg Neg.neg hd0)
    (congrArg (nativeDivergenceContraction g i z) hd2)

theorem adjoint_transport (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i) (s t : A.Model → (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) i)
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) (ht : ContDiffOn ℝ ∞ t (A.domain i))
    (hread : ∀ y ∈ A.domain i, t (A.deck i k y) = ((P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport)).deck i k y (s y))
    (hC : ∀ w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v)) :
    nativeNormalizedAdjoint g (P053.DeckConnection.actualConnection A V g C) i (fun y => pairRead A V i (t y)) (A.deck i k z) =
      (R1.toNativeLinearTransport).deck i k z
        (nativeNormalizedAdjoint g (P053.DeckConnection.actualConnection A V g C) i (fun y => pairRead A V i (s y)) z) := by
  ext a
  rw [R1.deck_apply i k z hz]
  have h := P053.RawDeckConnection.normalizedAdjoint_deck_two A V B g C i k z hz
    (fun y => pairRead A V i (s y)) (fun y => pairRead A V i (t y))
    ((pairRead A V i).contDiff.comp_contDiffOn hs)
    ((pairRead A V i).contDiff.comp_contDiffOn ht)
    (by
      intro y hy
      have he := congrArg Prod.fst (hread y hy)
      change (t (A.deck i k y)).1 = (R0.toNativeLinearTransport).deck i k y (s y).1 at he
      change (t (A.deck i k y)).1 Fin.elim0 = B.deck i k ((s y).1 Fin.elim0)
      rw [he,R0.deck_apply i k y hy]
      apply congrArg (B.deck i k)
      apply congrArg (s y).1
      exact Subsingleton.elim _ _)
    (by
      intro y hy b
      have he := congrArg Prod.snd (hread y hy)
      change (t (A.deck i k y)).2 = (Ra.toNativeLinearTransport).deck i k y (s y).2 at he
      change (t (A.deck i k y)).2 (fun j => A.deckDerivative i k y (b j)) =
        B.deck i k ((s y).2 b)
      rw [he,Ra.deck_apply i k y hy]
      simp only [ContinuousLinearEquiv.symm_apply_apply])
    hC (fun j => (A.deckDerivative i k z).symm (a j))
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

theorem adjoint_pull
    (RL0 : P053.RawDeckTransport.Laws A
      (fun j => NativeOrdered A.dimension 0 (V j)) R0.toNativeLinearTransport)
    (RLa : P053.RawDeckTransport.Laws A
      (fun j => NativeAlternating A.dimension 2 (V j)) Ra.toNativeLinearTransport)
    (RL1 : P053.RawDeckTransport.Laws A
      (fun j => NativeOrdered A.dimension 1 (V j)) R1.toNativeLinearTransport)
    (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i) (f : A.Model → (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) i)
    (hf : ContDiffOn ℝ ∞ f (A.domain i))
    (hC : ∀ w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v)) :
    nativeNormalizedAdjoint g (P053.DeckConnection.actualConnection A V g C) i
        (fun y => pairRead A V i (pull A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) i k f y)) z =
      (R1.toNativeLinearTransport).deck i (-k) (A.deck i k z)
        (nativeNormalizedAdjoint g (P053.DeckConnection.actualConnection A V g C) i (fun y => pairRead A V i (f y)) (A.deck i k z)) := by
  have h := adjoint_transport A V B g C R0 Ra R1 i k z hz
    (pull A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) i k f) f (pull_smooth A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) (P053.RawDeckTransport.product A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j))
      R0.toNativeLinearTransport Ra.toNativeLinearTransport RL0 RLa) i k f hf) hf
    (fun y hy => (forward_backward A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) (P053.RawDeckTransport.product A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j))
      R0.toNativeLinearTransport Ra.toNativeLinearTransport RL0 RLa) i k y hy (f (A.deck i k y))).symm) hC
  have he := congrArg ((R1.toNativeLinearTransport).deck i (-k) (A.deck i k z)) h
  exact (backward_forward A (fun j => NativeOrdered A.dimension 1 (V j)) R1.toNativeLinearTransport RL1 i k z hz _).symm.trans he.symm

/-- The operator and averaging map in this equality are the literal native
ones, with the original inverse chart-order factor and true deck derivative. -/
theorem adjoint_average
    (RL0 : P053.RawDeckTransport.Laws A
      (fun j => NativeOrdered A.dimension 0 (V j)) R0.toNativeLinearTransport)
    (RLa : P053.RawDeckTransport.Laws A
      (fun j => NativeAlternating A.dimension 2 (V j)) Ra.toNativeLinearTransport)
    (RL1 : P053.RawDeckTransport.Laws A
      (fun j => NativeOrdered A.dimension 1 (V j)) R1.toNativeLinearTransport)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (f : A.Model → (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) i) (hf : ContDiffOn ℝ ∞ f (A.domain i))
    (hC : ∀ (k : ZMod (A.order i)) w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v)) :
    nativeNormalizedAdjoint g (P053.DeckConnection.actualConnection A V g C) i
      (fun y => pairRead A V i (average A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) i f y)) z =
      average A (fun j => NativeOrdered A.dimension 1 (V j)) R1.toNativeLinearTransport i
        (fun y => nativeNormalizedAdjoint g (P053.DeckConnection.actualConnection A V g C) i (fun q => pairRead A V i (f q)) y) z := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  let p := fun k y => pairRead A V i (pull A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) i k f y)
  have hnear : (fun y => pairRead A V i (average A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) i f y)) =ᶠ[𝓝 z]
      (fun y => (A.order i : ℝ)⁻¹ • ∑ k : ZMod (A.order i), p k y) := by
    filter_upwards [(A.domain_open i).mem_nhds hz] with y hy
    simp only [average,if_pos hy,averageRaw,map_smul,map_sum]
    rfl
  rw [adjoint_germ A V g C i _ _ z hnear]
  have hp (k : ZMod (A.order i)) : DifferentiableAt ℝ (p k) z :=
    (((pairRead A V i).contDiff.comp_contDiffOn
      (pull_smooth A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) (P053.RawDeckTransport.product A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j))
      R0.toNativeLinearTransport Ra.toNativeLinearTransport RL0 RLa) i k f hf)).contDiffAt
        ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
  rw [P053.DeckAdjointSums.finite_average B g (P053.DeckConnection.actualConnection A V g C) i (A.order i : ℝ)⁻¹ p z hp]
  change (A.order i : ℝ)⁻¹ • _ = _
  rw [average,if_pos hz,averageRaw]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact adjoint_pull A V B g C R0 Ra R1 RL0 RLa RL1 i k z hz f hf (hC k)


/-- The original weighted adjoint φ P† φ⁻¹ also commutes with the same
average. Both occurrences of the actual base weight are retained. -/
theorem weighted_adjoint_average
    (RL0 : P053.RawDeckTransport.Laws A
      (fun j => NativeOrdered A.dimension 0 (V j)) R0.toNativeLinearTransport)
    (RLa : P053.RawDeckTransport.Laws A
      (fun j => NativeAlternating A.dimension 2 (V j)) Ra.toNativeLinearTransport)
    (RL1 : P053.RawDeckTransport.Laws A
      (fun j => NativeOrdered A.dimension 1 (V j)) R1.toNativeLinearTransport)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (φ : A.Model → ℝ) (hφ : ContDiffOn ℝ ∞ φ (A.domain i))
    (hne : ∀ y ∈ A.domain i, φ y ≠ 0)
    (hinv : ∀ (k : ZMod (A.order i)) y, y ∈ A.domain i → φ (A.deck i k y) = φ y)
    (f : A.Model → (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) i) (hf : ContDiffOn ℝ ∞ f (A.domain i))
    (hC : ∀ (k : ZMod (A.order i)) w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v)) :
    φ z • nativeNormalizedAdjoint g (P053.DeckConnection.actualConnection A V g C) i
      (fun y => (φ y)⁻¹ • pairRead A V i (average A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) i f y)) z =
      average A (fun j => NativeOrdered A.dimension 1 (V j)) R1.toNativeLinearTransport i
        (fun y => φ y • nativeNormalizedAdjoint g (P053.DeckConnection.actualConnection A V g C) i
          (fun q => (φ q)⁻¹ • pairRead A V i (f q)) y) z := by
  let u : A.Model → (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) i := fun y => (φ y)⁻¹ • f y
  have hu : ContDiffOn ℝ ∞ u (A.domain i) := (hφ.inv hne).smul hf
  have he : (fun y => (φ y)⁻¹ • pairRead A V i (average A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) i f y)) =
      (fun y => pairRead A V i (average A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) i u y)) := by
    funext y
    have hav := congrFun (average_invariant_smul A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) i
      (fun q => (φ q)⁻¹) (fun k q hq => congrArg Inv.inv (hinv k q hq)) f) y
    change (φ y)⁻¹ • pairRead A V i (average A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) i f y) = _
    rw [show average A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) i u y = (φ y)⁻¹ • average A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (V j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) i f y from hav,map_smul]
  rw [he,adjoint_average A V B g C R0 Ra R1 RL0 RLa RL1 i z hz u hu hC]
  have hav := congrFun (average_invariant_smul A (fun j => NativeOrdered A.dimension 1 (V j)) R1.toNativeLinearTransport i φ hinv
    (fun y => nativeNormalizedAdjoint g (P053.DeckConnection.actualConnection A V g C) i (fun q => pairRead A V i (u q)) y)) z
  simpa only [u,map_smul] using hav.symm

end P053.RawDeckReconstruction

#print axioms P053.RawDeckReconstruction.adjoint_pull
#print axioms P053.RawDeckReconstruction.adjoint_average
#print axioms P053.RawDeckReconstruction.weighted_adjoint_average
