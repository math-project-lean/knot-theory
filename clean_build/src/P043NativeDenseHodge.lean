import P039ActualCapHodge

/-! A genuine native Hodge equation extends from an actual dense reading
set by the stored Hodge smoothness and the stored native core smoothness. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeDenseHodge
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart→Type v) [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (Ra : NativeAlternatingTensorData A V B 2)
  (H : NativeHodgeTwoData A V)
  (O : A.Chart→Set A.Model)
  (dense : ∀i,A.domain i⊆closure (A.domain i∩O i))
  (s : NativeCompactCore.Core A (fun i=>NativeAlternating A.dimension 2 (V i)) Ra.toNativeLinearTransport)
  (read : ∀i z,z∈A.domain i→z∈O i→H.star i z (s.val i z)=s.val i z)

include dense read in
theorem selfDual (i : A.Chart) (z : A.Model) (hz : z∈A.domain i) :
    H.star i z (s.val i z)=s.val i z := by
  have hleft : ContDiffOn ℝ ∞ (fun y=>H.star i y (s.val i y)) (A.domain i) :=
    (H.smooth i).clm_apply (NativeCompactCore.core_smooth s i)
  have he : EqOn (fun y=>H.star i y (s.val i y)) (s.val i) (A.domain i∩O i) :=
    fun y hy=>read i y hy.1 hy.2
  exact he.of_subset_closure hleft.continuousOn
    (NativeCompactCore.core_smooth s i).continuousOn inter_subset_left (dense i) hz

#print axioms selfDual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeDenseHodge
