import FrameTransfer
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

open scoped BigOperators

namespace Knot036.Cutoff

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets

universe u v

private def oneSlotEquiv (I : Type*) : (Fin 1 → I) ≃ I where
  toFun p := p 0
  invFun j := fun _ => j
  left_inv p := funext (fun k => congrArg p (Subsingleton.elim 0 k))
  right_inv _ := rfl


theorem zero_order_energy (D : OriginalNativeAnalyticChannel.{u,v}) (r : ℕ)
    (s : P043GlobalOrderedChannelEnergy.Core D r) (i : D.atlas.Chart)
    (z : D.atlas.Model) (hz : z ∈ D.atlas.domain i) :
    P043GlobalOrderedChannelEnergy.energy D r 0 s (D.atlas.projection i z) =
      ∑ p : Fin r → Fin D.atlas.dimension,
        ‖s.val i z (fun k => Geometry.GG37.nativeMetricFrame D.atlas D.metric i z (p k))‖ ^ 2 := by
  have h := P043GlobalOrderedChannelEnergy.energy_read D r 0 s i z hz
  have hjet := nativeJetEnergy_eq_jetEnergy (R := D.ordered r) D.connection D.metric s 0 i z
  refine h.trans (hjet.trans ?_)
  simp only [jetEnergy, Nat.zero_add, Finset.sum_range_one] <;> rfl


theorem source_zero_energy (D : OriginalNativeAnalyticChannel.{u,v}) (s : D.SourceCore)
    (i : D.atlas.Chart) (z : D.atlas.Model) (hz : z ∈ D.atlas.domain i) :
    P043ChannelMeasureTransport.sourceEnergy D 0 s (D.atlas.projection i z) =
      ∑ j : Fin D.atlas.dimension, ‖s.val i z ![Geometry.GG37.nativeMetricFrame D.atlas D.metric i z j]‖ ^ 2 := by
  let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
  have hSource := congrFun (P043GlobalOrderedChannelEnergy.source_read D 0 s) (D.atlas.projection i z)
  refine hSource.symm.trans ((zero_order_energy D 1 s i z hz).trans ?_)
  refine Fintype.sum_equiv (oneSlotEquiv (Fin D.atlas.dimension)) _ _ ?_
  intro p
  have hSlots : (fun k : Fin 1 => F (p k)) = ![F ((oneSlotEquiv (Fin D.atlas.dimension)) p)] := by
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl
  exact congrArg (fun w : Fin 1 → D.atlas.Model => ‖s.val i z w‖ ^ 2) hSlots


theorem target_zero_energy (D : OriginalNativeAnalyticChannel.{u,v}) (t : D.TargetCore)
    (i : D.atlas.Chart) (z : D.atlas.Model) (hz : z ∈ D.atlas.domain i) :
    let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
    P043ChannelMeasureTransport.targetEnergy D 0 t (D.atlas.projection i z) =
      ‖t.1.val i z Fin.elim0‖ ^ 2 + (1 / 2 : ℝ) *
        (∑ p : Fin 2 → Fin D.atlas.dimension, ‖t.2.val.val i z ![F (p 0), F (p 1)]‖ ^ 2) := by
  let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
  have h₀ : P043GlobalOrderedChannelEnergy.energy D 0 0 t.1 (D.atlas.projection i z) =
      ‖t.1.val i z Fin.elim0‖ ^ 2 := by
    refine (zero_order_energy D 0 t.1 i z hz).trans ?_
    refine (Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Fin D.atlas.dimension)).trans ?_
    have hd : (fun k : Fin 0 => F ((Fin.elim0 : Fin 0 → Fin D.atlas.dimension) k)) =
        (Fin.elim0 : Fin 0 → D.atlas.Model) := Subsingleton.elim _ _
    exact congrArg (fun w : Fin 0 → D.atlas.Model => ‖t.1.val i z w‖ ^ 2) hd
  have h₂ : P043GlobalOrderedChannelEnergy.energy D 2 0 (P043NativeEnergyIntegration.targetTwo D t.2)
      (D.atlas.projection i z) =
        ∑ p : Fin 2 → Fin D.atlas.dimension, ‖t.2.val.val i z ![F (p 0), F (p 1)]‖ ^ 2 := by
    refine (zero_order_energy D 2 (P043NativeEnergyIntegration.targetTwo D t.2) i z hz).trans ?_
    apply Finset.sum_congr rfl
    intro p _
    have hSlots : (fun k : Fin 2 => F (p k)) = ![F (p 0), F (p 1)] := by
      funext k
      fin_cases k <;> rfl
    change ‖(P043NativeEnergyIntegration.targetTwo D t.2).val i z (fun k => F (p k))‖ ^ 2 = _
    rw [hSlots] <;> first
    | rfl
    | simp [P043NativeEnergyIntegration.targetTwo, NativeTargetJets.alternatingCoreToOrdered, hz]
  have h := P043GlobalOrderedChannelEnergy.target_read D 0 t (D.atlas.projection i z)
  k036_done h.trans (congrArg₂ (fun a b : ℝ => a + (1 / 2 : ℝ) * b) h₀ h₂)

#print axioms zero_order_energy
#print axioms source_zero_energy
#print axioms target_zero_energy

end Knot036.Cutoff
end
