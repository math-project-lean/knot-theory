import I13OriginalWeightedTransport
import RellichCompactTransport

/-! Transport an already constructed operator through the original I13
paired distribution graphs. Both the original coefficient and the literal
physical distribution coordinate are retained by graphTransport. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
open Set Function Filter
open scoped Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open I13OriginalWeightedTransport NativePositiveWeights

namespace P053.CompletionGraphTransport
universe u v w x
variable {X0 : Type u} [NormedAddCommGroup X0] [NormedSpace ℝ X0]
  {X1 : Type v} [NormedAddCommGroup X1] [NormedSpace ℝ X1]
  {Y0 : Type w} {Y1 : Type x} (F0 : X0 → Y0) (F1 : X1 → Y1)
  (K : X1 →L[ℝ] X0)

def graphMap : PairedGraph F1 →L[ℝ] PairedGraph F0 :=
  (graphTransport F0).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (K.comp (graphTransport F1).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem graphMap_transport (a : X1) :
    graphMap F0 F1 K (graphTransport F1 a) = graphTransport F0 (K a) := by
  change graphTransport F0 (K ((graphTransport F1).symm (graphTransport F1 a))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem graphMap_first (a : PairedGraph F1) :
    (graphMap F0 F1 K a).val.1 = K a.val.1 := rfl

theorem graphMap_second (a : PairedGraph F1) :
    (graphMap F0 F1 K a).val.2 = F0 (K a.val.1) := rfl

theorem graphMap_compact (hK : IsCompactOperator K) :
    IsCompactOperator (graphMap F0 F1 K) :=
  (hK.comp_clm (graphTransport F1).symm.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    (graphTransport F0).toContinuousLinearEquiv.toContinuousLinearMap

theorem compact_subsequence (hK : IsCompactOperator K)
    (a : ℕ → X1) (r : ℝ) (ha : ∀ j, ‖a j‖ ≤ r) :
    ∃ b : X0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => K (a (φ j))) atTop (𝓝 b) := by
  have hc := hK.isCompact_closure_image_closedBall (f := K.toLinearMap) r
  have hm (j : ℕ) : K (a j) ∈ closure (K '' Metric.closedBall 0 r) :=
    subset_closure ⟨a j,by simpa only [Metric.mem_closedBall,dist_zero_right] using ha j,rfl⟩
  obtain ⟨b,_hb,φ,hφ,ht⟩ := hc.isSeqCompact hm
  exact ⟨b,φ,hφ,ht⟩

#print axioms graphMap_transport
#print axioms graphMap_compact
#print axioms compact_subsequence
end P053.CompletionGraphTransport
