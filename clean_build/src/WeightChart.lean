import NativePiece
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Knot036.NativeGraph
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity P043NativeChannelCores P039OriginalChannelDensity
open P053N12OriginalChannelDifferential NativePositiveWeights
open Filter Topology Set
open scoped Topology ContDiff
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})

theorem weight_continuous {X : Type*} [TopologicalSpace X] (A : NativeAtlasData X)
    (w : BaseWeight A) : Continuous w.val := by
  rw [continuous_def]
  intro s hs
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨i,z,hz,rfl⟩ := A.covers p
  have hd := (A.domain_open i).mem_nhds hz
  have hc := (w.smooth i).continuousOn.continuousAt hd
  have hmem : A.domain i ∩ A.projection i ⁻¹' (w.val ⁻¹' s) ∈ 𝓝 z :=
    inter_mem hd (hc (hs.mem_nhds hp))
  obtain ⟨V,hV,hO,hzV⟩ := mem_nhds_iff.mp hmem
  have h := A.projection_open i V hO (fun _ h => (hV h).1)
  refine mem_of_superset (h.mem_nhds ⟨z,hzV,rfl⟩) ?_
  rintro _ ⟨a,ha,rfl⟩
  exact (hV ha).2

theorem compact_weight [CompactSpace D.Base] :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ p, D.weight.val p ≤ c) ∧ (∀ p, 1 ≤ c * D.weight.val p) := by
  have h := weight_continuous D.atlas D.weight
  have hi := h.inv₀ (fun p => (D.weight.pos p).ne')
  obtain ⟨a,ha⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hi.continuousOn
  refine ⟨max (max a b) 0, le_max_right _ _, ?_, ?_⟩
  · intro p
    exact (le_abs_self _).trans ((ha p (mem_univ _)).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  · intro p
    have hp := D.weight.pos p
    have h' : (D.weight.val p)⁻¹ ≤ max (max a b) 0 :=
      (le_abs_self _).trans ((hb p (mem_univ _)).trans
        ((le_max_right _ _).trans (le_max_left _ _)))
    exact (inv_mul_cancel₀ hp.ne').symm.trans_le (mul_le_mul_of_nonneg_right h' hp.le)

def graphPiece (T : D.SourceCore →ₗ[ℝ] D.TargetCore) : Excision.Piece D.SourceCore D.TargetCore where
  X := Minimal.graph (sourceInsertionLinear D 0) ((targetInsertionLinear D 0).comp T)
  H := D.SourceSpace 0
  Y := D.TargetSpace 0
  cx := Minimal.complete _ _
  src := Minimal.embed (sourceInsertionLinear D 0) ((targetInsertionLinear D 0).comp T)
  tgt := targetInsertionLinear D 0
  J := Minimal.value (sourceInsertionLinear D 0) ((targetInsertionLinear D 0).comp T)
  D := Minimal.output (sourceInsertionLinear D 0) ((targetInsertionLinear D 0).comp T)
  d := T
  source_dense := Minimal.dense _ _
  target_dense := P043NativeChannelCores.targetInsertion_denseRange D 0
  control := Minimal.control _ _
  read _ := rfl

theorem graphPiece_J (T : D.SourceCore →ₗ[ℝ] D.TargetCore) (s : D.SourceCore) :
    (graphPiece D T).J ((graphPiece D T).src s) = D.sourceInsertion 0 s := rfl

theorem graphPiece_D (T : D.SourceCore →ₗ[ℝ] D.TargetCore) (s : D.SourceCore) :
    (graphPiece D T).D ((graphPiece D T).src s) = D.targetInsertion 0 (T s) := rfl

#print axioms weight_continuous
#print axioms compact_weight
#print axioms graphPiece
#print axioms graphPiece_J
#print axioms graphPiece_D
end Knot036.NativeGraph
end
