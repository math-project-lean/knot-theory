import K036OutgoingMixed
import PointGap

noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativePositiveWeights P036OriginalTargetDensity
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1640000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10500
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
  (BL : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
  (i : D.atlas.Chart) (z : D.atlas.Model)
local notation "A" => D.atlas

theorem outside_rule (s : D.SourceCore) (t : D.TargetCore) (U : Set D.Base)
    (hU : IsClosed U)
    (he : ∀ i z, z ∈ (A).domain i → (A).projection i z ∉ U →
      s.val i z = 0 ∧ observe D i z t = 0) :
    ∀ p ∉ U, targetEnergy D 0 (nativeCore D BL s - t) p = 0 := by
  intro p hp
  obtain ⟨k,y,hy,rfl⟩ := (A).covers p
  have h := ((A).domain_open k).mem_nhds hy
  have h₁ := ((A).projection_continuous k |>.continuousAt h).tendsto
  have h₂ : ∀ᶠ q in 𝓝 y, (A).projection k q ∉ U :=
    h₁.eventually (hU.isOpen_compl.mem_nhds hp)
  apply native_vanish D BL k y s t hy _ (he k y hy hp).2
  filter_upwards [h,h₂] with q hq hk
  exact (he k q hq hk).1

#print axioms outside_rule
end Knot036.Cutoff
end
