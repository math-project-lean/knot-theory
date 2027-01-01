import P053DeckConnectionNaturality
import GeometryNativeProductTransport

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

namespace P053.DeckAdjointSums
open NativeFiniteJets P038Geometry
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A)
  (C : LocalConnectionCoefficients A V) (i : A.Chart)

include B in
/-- Finite deck averaging can pass through the actual first-order
covariant adjoint. The full connection and metric trace remain present. -/
theorem finite_sum {κ : Type w} (s : Finset κ)
    (f : κ → A.Model → V i × NativeAlternating A.dimension 2 (V i))
    (z : A.Model) (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) z) :
    nativeNormalizedAdjoint g C i (fun y => ∑ a ∈ s, f a y) z =
      ∑ a ∈ s, nativeNormalizedAdjoint g C i (f a) z := by
  rw [nativeNormalizedAdjoint_firstJet B g C i _ z (DifferentiableAt.fun_sum hf),
    fderiv_fun_sum hf,map_sum,map_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a ha =>
    (nativeNormalizedAdjoint_firstJet B g C i (f a) z (hf a ha)).symm)

include B in
theorem const_smul (r : ℝ)
    (f : A.Model → V i × NativeAlternating A.dimension 2 (V i))
    (z : A.Model) (hf : DifferentiableAt ℝ f z) :
    nativeNormalizedAdjoint g C i (fun y => r • f y) z =
      r • nativeNormalizedAdjoint g C i f z := by
  rw [nativeNormalizedAdjoint_firstJet B g C i (fun y => r • f y) z (hf.const_smul r),
    nativeNormalizedAdjoint_firstJet B g C i f z hf,
    fderiv_fun_const_smul hf r,map_smul,map_smul,smul_add]

include B in
theorem finite_average {κ : Type w} [Fintype κ] (r : ℝ)
    (f : κ → A.Model → V i × NativeAlternating A.dimension 2 (V i))
    (z : A.Model) (hf : ∀ a, DifferentiableAt ℝ (f a) z) :
    nativeNormalizedAdjoint g C i (fun y => r • ∑ a, f a y) z =
      r • ∑ a, nativeNormalizedAdjoint g C i (f a) z := by
  rw [const_smul B g C i r _ z (DifferentiableAt.fun_sum (fun a _ => hf a)),
    finite_sum B g C i Finset.univ f z (fun a _ => hf a)]

end P053.DeckAdjointSums

namespace P053.DeckReconstruction
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : NativeAtlasLaws A)

section Transport
variable (W : A.Chart → Type w)
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
  (R : NativeLinearTransport A W)
  (RL : GG29Construction.TransportLaws A AL W R)

def pull (i : A.Chart) (k : ZMod (A.order i)) (f : A.Model → W i)
    (z : A.Model) : W i :=
  R.deck i (-k) (A.deck i k z) (f (A.deck i k z))

include AL RL in
theorem forward_backward (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i) (v : W i) :
    R.deck i k z (R.deck i (-k) (A.deck i k z) v) = v := by
  have h := RL.deck_add i k (-k) (A.deck i k z) (A.deck_mem i k z hz) v
  rw [add_neg_cancel,RL.deck_zero i (A.deck i k z) (A.deck_mem i k z hz)] at h
  rw [← A.deck_add i (-k) k z hz,neg_add_cancel,A.deck_zero i z hz] at h
  exact h.symm

include AL RL in
theorem backward_forward (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i) (v : W i) :
    R.deck i (-k) (A.deck i k z) (R.deck i k z v) = v := by
  have h := RL.deck_add i (-k) k z hz v
  rw [neg_add_cancel,RL.deck_zero i z hz] at h
  exact h.symm

include AL RL in
theorem pull_smooth
    (hR : ∀ a : A.Arrow, ContDiffOn ℝ ∞ (R.overlap a) (A.arrowDomain a))
    (i : A.Chart) (k : ZMod (A.order i)) (f : A.Model → W i)
    (hf : ContDiffOn ℝ ∞ f (A.domain i)) :
    ContDiffOn ℝ ∞ (pull A W R i k f) (A.domain i) :=
  ((deckTransport_smooth A AL W R RL hR i (-k)).comp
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

local notation "F0" => fun i => NativeOrdered A.dimension 0 (V i)
local notation "F2" => fun i => NativeAlternating A.dimension 2 (V i)
local notation "F1" => fun i => NativeOrdered A.dimension 1 (V i)
local notation "FT" => fun i => P038.TargetCoefficientEnergy.Fibre A.dimension (V i)
local notation "RT" => P038.NativeProductTransport.transport A F0 F2
  R0.toNativeLinearTransport Ra.toNativeLinearTransport
local notation "Conn" => P053.DeckConnection.actualConnection A V g C

/-- Evaluation of the original ordered scalar slot, retaining the genuine
alternating two-form slot. -/
def pairRead (i : A.Chart) : FT i →L[ℝ] V i × NativeAlternating A.dimension 2 (V i) :=
  ((orderedEvaluation (Fin.elim0 : Fin 0 → A.Model)).comp
    (ContinuousLinearMap.fst ℝ (F0 i) (F2 i))).prod
      (ContinuousLinearMap.snd ℝ (F0 i) (F2 i))

theorem pairRead_apply (i : A.Chart) (v : FT i) :
    pairRead A V i v = (v.1 Fin.elim0,v.2) := rfl

theorem adjoint_germ (i : A.Chart)
    (s t : A.Model → V i × NativeAlternating A.dimension 2 (V i))
    (z : A.Model) (h : s =ᶠ[𝓝 z] t) :
    nativeNormalizedAdjoint g Conn i s z = nativeNormalizedAdjoint g Conn i t z := by
  have h0 : (fun y => normalizedScalarLift (A:=A) (V:=V) i (s y)) =ᶠ[𝓝 z]
      (fun y => normalizedScalarLift (A:=A) (V:=V) i (t y)) :=
    h.mono (fun _ hh => congrArg (normalizedScalarLift (A:=A) (V:=V) i) hh)
  have h2 : (fun y => normalizedFormLift (A:=A) (V:=V) i (s y)) =ᶠ[𝓝 z]
      (fun y => normalizedFormLift (A:=A) (V:=V) i (t y)) :=
    h.mono (fun _ hh => congrArg (normalizedFormLift (A:=A) (V:=V) i) hh)
  have hd0 := orderedCovariantTensor_congr_germ Conn i _ _ z h0.eq_of_nhds h0
  have hd2 := orderedCovariantTensor_congr_germ Conn i _ _ z h2.eq_of_nhds h2
  exact congrArg₂ HSub.hSub (congrArg Neg.neg hd0)
    (congrArg (nativeDivergenceContraction g i z) hd2)

include AL in
theorem adjoint_transport (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i) (s t : A.Model → FT i)
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) (ht : ContDiffOn ℝ ∞ t (A.domain i))
    (hread : ∀ y ∈ A.domain i, t (A.deck i k y) = (RT).deck i k y (s y))
    (hC : ∀ w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v)) :
    nativeNormalizedAdjoint g Conn i (fun y => pairRead A V i (t y)) (A.deck i k z) =
      (R1.toNativeLinearTransport).deck i k z
        (nativeNormalizedAdjoint g Conn i (fun y => pairRead A V i (s y)) z) := by
  ext a
  rw [R1.deck_apply i k z hz]
  have h := P053.DeckConnection.normalizedAdjoint_deck_two A AL V B g C i k z hz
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
    (RL0 : GG29Construction.TransportLaws A AL
      (fun j => NativeOrdered A.dimension 0 (V j)) R0.toNativeLinearTransport)
    (RLa : GG29Construction.TransportLaws A AL
      (fun j => NativeAlternating A.dimension 2 (V j)) Ra.toNativeLinearTransport)
    (RL1 : GG29Construction.TransportLaws A AL
      (fun j => NativeOrdered A.dimension 1 (V j)) R1.toNativeLinearTransport)
    (hR0 : ∀ a : A.Arrow, ContDiffOn ℝ ∞
      ((R0.toNativeLinearTransport).overlap a) (A.arrowDomain a))
    (hRa : ∀ a : A.Arrow, ContDiffOn ℝ ∞
      ((Ra.toNativeLinearTransport).overlap a) (A.arrowDomain a))
    (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i) (f : A.Model → FT i)
    (hf : ContDiffOn ℝ ∞ f (A.domain i))
    (hC : ∀ w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v)) :
    nativeNormalizedAdjoint g Conn i
        (fun y => pairRead A V i (pull A FT RT i k f y)) z =
      (R1.toNativeLinearTransport).deck i (-k) (A.deck i k z)
        (nativeNormalizedAdjoint g Conn i (fun y => pairRead A V i (f y)) (A.deck i k z)) := by
  have h := adjoint_transport A AL V B g C R0 Ra R1 i k z hz
    (pull A FT RT i k f) f (pull_smooth A AL FT RT (P038.NativeProductTransport.laws A AL F0 F2
      R0.toNativeLinearTransport Ra.toNativeLinearTransport RL0 RLa) (P038.NativeProductTransport.overlap_smooth A F0 F2
      R0.toNativeLinearTransport Ra.toNativeLinearTransport hR0 hRa) i k f hf) hf
    (fun y hy => (forward_backward A AL FT RT (P038.NativeProductTransport.laws A AL F0 F2
      R0.toNativeLinearTransport Ra.toNativeLinearTransport RL0 RLa) i k y hy (f (A.deck i k y))).symm) hC
  have he := congrArg ((R1.toNativeLinearTransport).deck i (-k) (A.deck i k z)) h
  exact (backward_forward A AL F1 R1.toNativeLinearTransport RL1 i k z hz _).symm.trans he.symm

/-- The operator and averaging map in this equality are the literal native
ones, with the original inverse chart-order factor and true deck derivative. -/
theorem adjoint_average
    (RL0 : GG29Construction.TransportLaws A AL
      (fun j => NativeOrdered A.dimension 0 (V j)) R0.toNativeLinearTransport)
    (RLa : GG29Construction.TransportLaws A AL
      (fun j => NativeAlternating A.dimension 2 (V j)) Ra.toNativeLinearTransport)
    (RL1 : GG29Construction.TransportLaws A AL
      (fun j => NativeOrdered A.dimension 1 (V j)) R1.toNativeLinearTransport)
    (hR0 : ∀ a : A.Arrow, ContDiffOn ℝ ∞
      ((R0.toNativeLinearTransport).overlap a) (A.arrowDomain a))
    (hRa : ∀ a : A.Arrow, ContDiffOn ℝ ∞
      ((Ra.toNativeLinearTransport).overlap a) (A.arrowDomain a))
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (f : A.Model → FT i) (hf : ContDiffOn ℝ ∞ f (A.domain i))
    (hC : ∀ (k : ZMod (A.order i)) w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v)) :
    nativeNormalizedAdjoint g Conn i
      (fun y => pairRead A V i (average A FT RT i f y)) z =
      average A F1 R1.toNativeLinearTransport i
        (fun y => nativeNormalizedAdjoint g Conn i (fun q => pairRead A V i (f q)) y) z := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  let p := fun k y => pairRead A V i (pull A FT RT i k f y)
  have hnear : (fun y => pairRead A V i (average A FT RT i f y)) =ᶠ[𝓝 z]
      (fun y => (A.order i : ℝ)⁻¹ • ∑ k : ZMod (A.order i), p k y) := by
    filter_upwards [(A.domain_open i).mem_nhds hz] with y hy
    simp only [average,if_pos hy,averageRaw,map_smul,map_sum]
    rfl
  rw [adjoint_germ A V g C i _ _ z hnear]
  have hp (k : ZMod (A.order i)) : DifferentiableAt ℝ (p k) z :=
    (((pairRead A V i).contDiff.comp_contDiffOn
      (pull_smooth A AL FT RT (P038.NativeProductTransport.laws A AL F0 F2
      R0.toNativeLinearTransport Ra.toNativeLinearTransport RL0 RLa) (P038.NativeProductTransport.overlap_smooth A F0 F2
      R0.toNativeLinearTransport Ra.toNativeLinearTransport hR0 hRa) i k f hf)).contDiffAt
        ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
  rw [P053.DeckAdjointSums.finite_average B g Conn i (A.order i : ℝ)⁻¹ p z hp]
  change (A.order i : ℝ)⁻¹ • _ = _
  rw [average,if_pos hz,averageRaw]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact adjoint_pull A AL V B g C R0 Ra R1 RL0 RLa RL1 hR0 hRa i k z hz f hf (hC k)


/-- The original weighted adjoint φ P† φ⁻¹ also commutes with the same
average. Both occurrences of the actual base weight are retained. -/
theorem weighted_adjoint_average
    (RL0 : GG29Construction.TransportLaws A AL
      (fun j => NativeOrdered A.dimension 0 (V j)) R0.toNativeLinearTransport)
    (RLa : GG29Construction.TransportLaws A AL
      (fun j => NativeAlternating A.dimension 2 (V j)) Ra.toNativeLinearTransport)
    (RL1 : GG29Construction.TransportLaws A AL
      (fun j => NativeOrdered A.dimension 1 (V j)) R1.toNativeLinearTransport)
    (hR0 : ∀ a : A.Arrow, ContDiffOn ℝ ∞
      ((R0.toNativeLinearTransport).overlap a) (A.arrowDomain a))
    (hRa : ∀ a : A.Arrow, ContDiffOn ℝ ∞
      ((Ra.toNativeLinearTransport).overlap a) (A.arrowDomain a))
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (φ : A.Model → ℝ) (hφ : ContDiffOn ℝ ∞ φ (A.domain i))
    (hne : ∀ y ∈ A.domain i, φ y ≠ 0)
    (hinv : ∀ (k : ZMod (A.order i)) y, y ∈ A.domain i → φ (A.deck i k y) = φ y)
    (f : A.Model → FT i) (hf : ContDiffOn ℝ ∞ f (A.domain i))
    (hC : ∀ (k : ZMod (A.order i)) w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v)) :
    φ z • nativeNormalizedAdjoint g Conn i
      (fun y => (φ y)⁻¹ • pairRead A V i (average A FT RT i f y)) z =
      average A F1 R1.toNativeLinearTransport i
        (fun y => φ y • nativeNormalizedAdjoint g Conn i
          (fun q => (φ q)⁻¹ • pairRead A V i (f q)) y) z := by
  let u : A.Model → FT i := fun y => (φ y)⁻¹ • f y
  have hu : ContDiffOn ℝ ∞ u (A.domain i) := (hφ.inv hne).smul hf
  have he : (fun y => (φ y)⁻¹ • pairRead A V i (average A FT RT i f y)) =
      (fun y => pairRead A V i (average A FT RT i u y)) := by
    funext y
    have hav := congrFun (average_invariant_smul A FT RT i
      (fun q => (φ q)⁻¹) (fun k q hq => congrArg Inv.inv (hinv k q hq)) f) y
    change (φ y)⁻¹ • pairRead A V i (average A FT RT i f y) = _
    rw [show average A FT RT i u y = (φ y)⁻¹ • average A FT RT i f y from hav,map_smul]
  rw [he,adjoint_average A AL V B g C R0 Ra R1 RL0 RLa RL1 hR0 hRa i z hz u hu hC]
  have hav := congrFun (average_invariant_smul A F1 R1.toNativeLinearTransport i φ hinv
    (fun y => nativeNormalizedAdjoint g Conn i (fun q => pairRead A V i (u q)) y)) z
  simpa only [u,map_smul] using hav.symm

end P053.DeckReconstruction

#print axioms P053.DeckReconstruction.adjoint_pull
#print axioms P053.DeckReconstruction.adjoint_average
#print axioms P053.DeckReconstruction.weighted_adjoint_average
