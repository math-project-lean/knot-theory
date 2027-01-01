import P053OriginalPhysicalTensor

/-! The scalar and ordered two-tensor components of the unchanged
genuine original target. The second component is the existing inclusion
of the genuine self-dual alternating core; its normalization is unchanged. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
namespace P053.WholeTargetOrderedCore
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

def scalar : E29RetainedI13.targetCore S hS →ₗ[ℝ] OriginalPhysicalTensor.Core S 0 :=
  LinearMap.fst ℝ _ _

def two : E29RetainedI13.targetCore S hS →ₗ[ℝ] OriginalPhysicalTensor.Core S 2 :=
  (P038.TargetChartCore.orderedPart (E29RetainedI13.alternating S)
    (E29RetainedI13.ordered S 2) (E29RetainedI13.hodge S hS)).comp
      (LinearMap.snd ℝ _ _)

theorem scalar_apply (a : E29RetainedI13.targetCore S hS)
    (i : (KnotHolonomy.P002I02.originalNativeAtlas S).Chart) (z : NativeE 4) :
    (scalar S hS a).val i z = a.1.val i z := rfl

theorem two_apply (a : E29RetainedI13.targetCore S hS)
    (i : (KnotHolonomy.P002I02.originalNativeAtlas S).Chart) (z : NativeE 4)
    (v : Fin 2 → NativeE 4) :
    (two S hS a).val i z v = a.2.val.val i z v := rfl

#print axioms scalar
#print axioms two
end P053.WholeTargetOrderedCore
