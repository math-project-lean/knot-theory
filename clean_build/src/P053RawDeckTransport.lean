import NativePacketAlternating
import GeometryNativeProductTransport

/-! The finite deck laws and smoothness actually used in adjoint averaging.
Every law is derived from the true deck derivative and original colour
transport; no oriented groupoid-law record is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
open Set Function Filter
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open GG29Construction P026TensorAllSlots P038NativePacket
namespace P053.RawDeckTransport
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M] (A : NativeAtlasData M)

structure Laws (F : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport A F) : Prop where
  deck_zero : ∀ i z, z ∈ A.domain i → ∀ T : F i, R.deck i 0 z T = T
  deck_add : ∀ i k l z, z ∈ A.domain i → ∀ T : F i,
    R.deck i (k+l) z T = R.deck i k (A.deck i l z) (R.deck i l z T)
  deck_smooth : ∀ i k, ContDiffOn ℝ ∞ (R.deck i k) (A.domain i)

theorem derivative_smooth (i : A.Chart) (k : ZMod (A.order i)) :
    ContDiffOn ℝ ∞ (fun z => (A.deckDerivative i k z).toContinuousLinearMap) (A.domain i) := by
  apply ((A.deck_smooth i k).fderiv_of_isOpen (A.domain_open i) (m := ∞) (by simp)).congr
  intro z hz
  exact deckDerivative_eq_fderiv A i k z hz

theorem inverseDerivative_smooth (i : A.Chart) (k : ZMod (A.order i)) :
    ContDiffOn ℝ ∞ (fun z => (A.deckDerivative i k z).symm.toContinuousLinearMap) (A.domain i) := by
  intro z hz
  have h := (contDiffAt_map_inverse (A.deckDerivative i k z)).comp z
    ((derivative_smooth A i k).contDiffAt ((A.domain_open i).mem_nhds hz))
  apply h.contDiffWithinAt.congr
  · intro y _
    dsimp only [Function.comp_apply]
    rw [ContinuousLinearMap.inverse_equiv]
  · dsimp only [Function.comp_apply]
    rw [ContinuousLinearMap.inverse_equiv]

variable (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F)

theorem ordered_smooth (q : ℕ) (i : A.Chart) (k : ZMod (A.order i)) :
    ContDiffOn ℝ ∞ ((orderedData A F B q).deck i k) (A.domain i) := by
  letI := B.finiteDimensional i
  letI := ordered_finiteDimensional A F B q i
  apply contDiffOn_clm_apply.mpr
  intro T z hz
  apply ContDiffAt.contDiffWithinAt
  apply tensor_smoothAt_of_apply q
  intro w
  have hD := (inverseDerivative_smooth A i k).contDiffAt ((A.domain_open i).mem_nhds hz)
  exact (contDiffAt_const (c := (B.deck i k).toContinuousLinearMap)).clm_apply
    (tensor_apply_smoothAt q (fun _ => T)
      (fun y j => (A.deckDerivative i k y).symm (w j)) z contDiffAt_const
      (fun j => hD.clm_apply contDiffAt_const))

theorem alternating_two_smooth (i : A.Chart) (k : ZMod (A.order i)) :
    ContDiffOn ℝ ∞ ((alternatingData A F B 2).deck i k) (A.domain i) := by
  letI := B.finiteDimensional i
  letI := alternating_finiteDimensional A F B 2 i
  apply contDiffOn_clm_apply.mpr
  intro T
  apply P026ArrowCurvature.alternating_smooth_of_multilinear
  have h := (ordered_smooth A F B 2 i k).clm_apply
    (contDiffOn_const (c := T.toContinuousMultilinearMap))
  convert h using 1
  funext z
  ext w
  rfl

theorem ordered_eq (q : ℕ) (R : NativeOrderedTensorData A F B q)
    (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i) :
    R.toNativeLinearTransport.deck i k z = (orderedData A F B q).deck i k z := by
  ext T w
  rw [R.deck_apply i k z hz,(orderedData A F B q).deck_apply i k z hz]

theorem alternating_eq (q : ℕ) (R : NativeAlternatingTensorData A F B q)
    (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i) :
    R.toNativeLinearTransport.deck i k z = (alternatingData A F B q).deck i k z := by
  ext T w
  rw [R.deck_apply i k z hz,(alternatingData A F B q).deck_apply i k z hz]

def ordered (q : ℕ) (R : NativeOrderedTensorData A F B q) :
    Laws A (fun i => NativeOrdered A.dimension q (F i)) R.toNativeLinearTransport where
  deck_zero := by
    intro i z hz T
    rw [ordered_eq A F B q R i 0 z hz]
    exact ordered_deck_zero A F B q i z hz T
  deck_add := by
    intro i k l z hz T
    rw [ordered_eq A F B q R i (k+l) z hz,
      ordered_eq A F B q R i k (A.deck i l z) (A.deck_mem i l z hz),
      ordered_eq A F B q R i l z hz]
    exact ordered_deck_add A F B q i k l z hz T
  deck_smooth := by
    intro i k
    apply (ordered_smooth A F B q i k).congr
    intro z hz
    exact ordered_eq A F B q R i k z hz

def alternatingTwo (R : NativeAlternatingTensorData A F B 2) :
    Laws A (fun i => NativeAlternating A.dimension 2 (F i)) R.toNativeLinearTransport where
  deck_zero := by
    intro i z hz T
    rw [alternating_eq A F B 2 R i 0 z hz]
    exact alternating_deck_zero A F B 2 i z hz T
  deck_add := by
    intro i k l z hz T
    rw [alternating_eq A F B 2 R i (k+l) z hz,
      alternating_eq A F B 2 R i k (A.deck i l z) (A.deck_mem i l z hz),
      alternating_eq A F B 2 R i l z hz]
    exact alternating_deck_add A F B 2 i k l z hz T
  deck_smooth := by
    intro i k
    apply (alternating_two_smooth A F B i k).congr
    intro z hz
    exact alternating_eq A F B 2 R i k z hz

section Product
variable (W Z : A.Chart → Type w)
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
  (R : NativeLinearTransport A W) (S : NativeLinearTransport A Z)
  (RL : Laws A W R) (SL : Laws A Z S)

def product : Laws A (fun i => W i × Z i) (P038.NativeProductTransport.transport A W Z R S) where
  deck_zero := by
    intro i z hz p
    exact Prod.ext (RL.deck_zero i z hz p.1) (SL.deck_zero i z hz p.2)
  deck_add := by
    intro i k l z hz p
    exact Prod.ext (RL.deck_add i k l z hz p.1) (SL.deck_add i k l z hz p.2)
  deck_smooth := by
    intro i k
    exact (ContinuousLinearMap.prodMapL ℝ (W i) (W i) (Z i) (Z i)).contDiff.comp_contDiffOn
      ((RL.deck_smooth i k).prodMk (SL.deck_smooth i k))
end Product

#print axioms ordered
#print axioms alternatingTwo
#print axioms product
end P053.RawDeckTransport
