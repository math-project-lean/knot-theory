import NativePacketStage
import CutoffsOriginal

/-! Compact native packets for a tensor smooth only on an actual open
subdomain containing the cutoff carrier, such as the original deep end.
The chart has local order one; the original global deck order is unchanged. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 120000
open Set Function Filter
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.OpenDomainSmoothPacket
open P038NativePacket NativeCompactTestStages
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : NativeAtlasLaws A)
  (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport A F) (RL : GG29Construction.TransportLaws A AL F R)
  {i : A.Chart} {K : Set A.Model} (c : P038.Cutoffs.NativeCutoff A i K)
  (horder : A.order i = 1) (U : Set A.Model) (hU : IsOpen U)
  (hcU : c.carrier ⊆ U) (f : A.Model → F i) (hf : ContDiffOn ℝ ∞ f U)

def packet : compactPackets A F R i c.carrier := by
  let g : A.Model → F i := fun z => c.value z • f z
  have hz : ∀ z ∉ c.carrier, g z = 0 := by
    intro z hz
    change c.value z • f z = 0
    rw [P038.Cutoffs.cutoff_zero_of_out c.support_subset hz,zero_smul]
  refine ⟨g,?_,hz,?_⟩
  · exact contDiff_of_compact_inside hU c.compact_carrier
      hcU g (c.smooth.contDiffOn.smul hf) hz
  · intro k z hzu
    haveI : Subsingleton (ZMod (A.order i)) := by rw [horder]; infer_instance
    have hk : k = 0 := Subsingleton.elim _ _
    rw [hk,A.deck_zero i z hzu,RL.deck_zero i z hzu]

theorem packet_readback (z : A.Model) :
    (packet A AL F R RL c horder U hU hcU f hf).val z = c.value z • f z := rfl

variable (synthesis : compactPackets A F R i c.carrier →ₗ[ℝ]
    nativeChartStage R i c.carrier)

def extension : nativeChartStage R i c.carrier :=
  synthesis (packet A AL F R RL c horder U hU hcU f hf)

theorem extension_readback
    (hread : ∀ p, (synthesis p).val.val i = p.val) (z : A.Model) :
    (extension A AL F R RL c horder U hU hcU f hf synthesis).val.val i z = c.value z • f z :=
  congrFun (hread (packet A AL F R RL c horder U hU hcU f hf)) z

theorem extension_eventuallyEq
    (hread : ∀ p, (synthesis p).val.val i = p.val)
    (z : A.Model) (hc : ∀ᶠ y in 𝓝 z, c.value y = 1) :
    (extension A AL F R RL c horder U hU hcU f hf synthesis).val.val i =ᶠ[𝓝 z] f := by
  filter_upwards [hc] with y hy
  rw [extension_readback A AL F R RL c horder U hU hcU f hf synthesis hread y,hy,one_smul]

#print axioms packet
#print axioms extension
#print axioms extension_readback
#print axioms extension_eventuallyEq
end P053.OpenDomainSmoothPacket
