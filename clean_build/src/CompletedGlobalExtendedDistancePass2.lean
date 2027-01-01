import CompletedScalarPairPass2
open Set Filter Topology UniformSpace Function
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u
variable {X:Type u} [PseudoEMetricSpace X]

def completedIntrinsicExtendedDistance (p q:Completion X):ENNReal:=
  if completedDistanceFlag p q=1 then ⊤ else ENNReal.ofReal (completedDistanceReal p q)

theorem completedIntrinsicExtendedDistance_coe (a b:X):
    completedIntrinsicExtendedDistance (a:Completion X) b=edist a b:=by
  rw [completedIntrinsicExtendedDistance,completedDistanceFlag_coe,completedDistanceReal_coe]
  by_cases h:edist a b=⊤
  · simp [infiniteOriginalDistanceFlag,h]
  · simp [infiniteOriginalDistanceFlag,h,ENNReal.ofReal_toReal h]

theorem completedIntrinsicExtendedDistance_continuous:Continuous (fun pq:Completion X×Completion X=>completedIntrinsicExtendedDistance pq.1 pq.2):=by
  let T:Set (Completion X×Completion X):={pq|completedDistanceFlag pq.1 pq.2=1}
  have hc:IsClosed T:=isClosed_eq completedDistanceFlag_continuous continuous_const
  have eq:T={pq|0<completedDistanceFlag pq.1 pq.2}:=by
    ext pq;change (completedDistanceFlag pq.1 pq.2=1) ↔ 0<completedDistanceFlag pq.1 pq.2
    rcases completedDistanceFlag_values pq.1 pq.2 with h|h <;> rw [h] <;> norm_num
  have ho:IsOpen T:=eq ▸ isOpen_lt continuous_const completedDistanceFlag_continuous
  have hf:frontier T=∅:=by rw [frontier,hc.closure_eq,ho.interior_eq];exact Set.sdiff_self
  apply Continuous.if _ continuous_const (ENNReal.continuous_ofReal.comp completedDistanceReal_continuous)
  intro pq h;change pq∈frontier T at h;rw [hf] at h;exact False.elim h

theorem globalCompletedDistanceReadback {Y:Type u} (A:EMetricSpace Y):
    letI:=A; ∀p q:Completion Y,FullCompletedDistanceReadback A p q (completedIntrinsicExtendedDistance p q):=by
  letI:=A
  intro p q
  let f:=fun ab:Y×Y=>((ab.1:Completion Y),(ab.2:Completion Y))
  have h:Tendsto (fun ab:Y×Y=>completedIntrinsicExtendedDistance (f ab).1 (f ab).2) (comap f (𝓝 (p,q))) (𝓝 (completedIntrinsicExtendedDistance p q)):=
    completedIntrinsicExtendedDistance_continuous.continuousAt.tendsto.comp tendsto_comap
  exact h.congr' (Eventually.of_forall fun ab=>completedIntrinsicExtendedDistance_coe ab.1 ab.2)
#print axioms globalCompletedDistanceReadback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
