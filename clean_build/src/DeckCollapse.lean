import P053DeckPhysicalAdjoint

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 800000

open Set Filter MeasureTheory
open scoped BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P053

universe u v

section Product

variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (F G : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
  (R : NativeLinearTransport A F) (S : NativeLinearTransport A G)

theorem collapse_average_pair (i : A.Chart) (f : A.Model → F i × G i) (z : A.Model) :
    P038NativePacket.average A (fun j => F j × G j)
        (_root_.P038.NativeProductTransport.transport A F G R S) i f z =
      (P038NativePacket.average A F R i (fun y => (f y).1) z,
        P038NativePacket.average A G S i (fun y => (f y).2) z) := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  by_cases hz : z ∈ A.domain i
  · simp only [P038NativePacket.average, if_pos hz, P038NativePacket.averageRaw]
    let D (k : ZMod (A.order i)) : F i × G i :=
      (_root_.P038.NativeProductTransport.transport A F G R S).deck i (-k) (A.deck i k z)
        (f (A.deck i k z))
    let c := ((A.order i : ℕ) : ℝ)⁻¹
    apply Prod.ext
    · change c • (∑ k, D k).1 = c • ∑ k, (D k).1
      exact congrArg (fun t : F i => c • t)
        (map_sum (ContinuousLinearMap.fst ℝ (F i) (G i)) D Finset.univ)
    · change c • (∑ k, D k).2 = c • ∑ k, (D k).2
      exact congrArg (fun t : G i => c • t)
        (map_sum (ContinuousLinearMap.snd ℝ (F i) (G i)) D Finset.univ)
  · simp only [P038NativePacket.average, if_neg hz] <;> rfl

end Product

section Physical

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : NativeAtlasLaws A)
  (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F) (hB : NativeAdjointLaws A AL F B)
  (g : NativeMetricData A) (i : A.Chart)

local notation "μ" => DeckPhysicalMeasure.chartMeasure A g i

section Ordered

variable (q : ℕ)
local notation "O" => (fun j => NativeOrdered A.dimension q (F j))
local notation "R" => (GG29Construction.orderedData A F B q).toNativeLinearTransport
local notation "Pq" => (fun z => DeckPhysicalPairing.orderedPairingCLM A F g i z q)

include AL hB in
theorem collapse_ordered (u f : A.Model → O i)
    (hu : ∀ k, ∀ z ∈ A.domain i, u (A.deck i k z) = (R).deck i k z (u z))
    (hf : Integrable (fun z => (Pq) z (u z) (f z)) (μ)) :
    (∫ z, (Pq) z (u z) (P038NativePacket.average A O R i f z) ∂(μ)) =
      ∫ z, (Pq) z (u z) (f z) ∂(μ) :=
  DeckPairingNative.integral_average_of_map A AL O R
    (GG29Construction.orderedLaws A AL F B hB q) i μ Pq
    (DeckPhysicalMeasure.chartMeasure_domain A g i)
    (DeckPhysicalMeasure.deck_aemeasurable A g i)
    (DeckPhysicalMeasure.deck_map_chartMeasure A g i)
    (fun k z hz T U => DeckPhysicalPairing.orderedPairingCLM_deck A F B g i z q k hz T U)
    u f hu hf

end Ordered

local notation "F0" => (fun j => NativeOrdered A.dimension 0 (F j))
local notation "F2" => (fun j => NativeAlternating A.dimension 2 (F j))
local notation "FT" => (fun j => F0 j × F2 j)
local notation "R0" => (GG29Construction.orderedData A F B 0).toNativeLinearTransport
local notation "R2" => (GG29Construction.alternatingData A F B 2).toNativeLinearTransport
local notation "RT" => _root_.P038.NativeProductTransport.transport A F0 F2 R0 R2
local notation "PT" => (fun z => DeckPhysicalPairing.genuineTargetPairingCLM A F g i z)

include AL hB in
theorem collapse_target (u f : A.Model → FT i)
    (hu : ∀ k, ∀ z ∈ A.domain i, u (A.deck i k z) = (RT).deck i k z (u z))
    (hf : Integrable (fun z => (PT) z (u z) (f z)) (μ)) :
    (∫ z, (PT) z (u z) (P038NativePacket.average A FT RT i f z) ∂(μ)) =
      ∫ z, (PT) z (u z) (f z) ∂(μ) :=
  DeckPairingNative.integral_average_of_map A AL FT RT
    (_root_.P038.NativeProductTransport.laws A AL F0 F2 R0 R2
      (GG29Construction.orderedLaws A AL F B hB 0)
      (GG29Construction.alternatingLaws A AL F B hB 2)) i μ PT
    (DeckPhysicalMeasure.chartMeasure_domain A g i)
    (DeckPhysicalMeasure.deck_aemeasurable A g i)
    (DeckPhysicalMeasure.deck_map_chartMeasure A g i)
    (fun k z hz T U => DeckPhysicalPairing.genuineTargetPairingCLM_deck A F B g i z k hz T U)
    u f hu hf

end Physical

#print axioms collapse_average_pair
#print axioms collapse_ordered
#print axioms collapse_target
end Knot036.Chart
