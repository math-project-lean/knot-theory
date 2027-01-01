import P053WholeTargetOrderedCore
import P053RetainedI13PhysicalGraph

/-! The original normalized target lifts as actual original compact cores.
The scalar minus sign and the square-root-two factor are inherited from
the fixed native adjoint, with no change to the target norm. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets P038Geometry
open KnotHolonomy.P002I02
namespace P053.OriginalNormalizedTargetCore
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
local instance orderedSMul (q : ℕ) : SMul ℝ (NativeOrdered 4 q AdjointModel) := inferInstance

def scalar : E29RetainedI13.targetCore S hS →ₗ[ℝ] OriginalPhysicalTensor.Core S 0 :=
  -WholeTargetOrderedCore.scalar S hS

def two : E29RetainedI13.targetCore S hS →ₗ[ℝ] OriginalPhysicalTensor.Core S 2 :=
  Real.sqrt 2 • WholeTargetOrderedCore.two S hS

theorem scalar_readback (a : E29RetainedI13.targetCore S hS)
    (i : (originalNativeAtlas S).Chart) (z : NativeE 4) :
    (scalar S hS a).val i z =
      normalizedScalarLift (A := originalNativeAtlas S) (V := fun _ => AdjointModel) i
        (a.1.val i z Fin.elim0,a.2.val.val i z) := by
  apply ContinuousMultilinearMap.ext
  intro v
  change -(a.1.val i z v) = -(a.1.val i z Fin.elim0)
  exact congrArg (fun w => -(a.1.val i z w)) (Subsingleton.elim v Fin.elim0)

theorem two_readback (a : E29RetainedI13.targetCore S hS)
    (i : (originalNativeAtlas S).Chart) (z : NativeE 4) :
    (two S hS a).val i z =
      normalizedFormLift (A := originalNativeAtlas S) (V := fun _ => AdjointModel) i
        (a.1.val i z Fin.elim0,a.2.val.val i z) := by
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

theorem scalar_field (a : E29RetainedI13.targetCore S hS)
    (i : (originalNativeAtlas S).Chart) :
    (scalar S hS a).val i = fun z =>
      normalizedScalarLift (A := originalNativeAtlas S) (V := fun _ => AdjointModel) i
        (a.1.val i z Fin.elim0,a.2.val.val i z) :=
  funext (scalar_readback S hS a i)

theorem two_field (a : E29RetainedI13.targetCore S hS)
    (i : (originalNativeAtlas S).Chart) :
    (two S hS a).val i = fun z =>
      normalizedFormLift (A := originalNativeAtlas S) (V := fun _ => AdjointModel) i
        (a.1.val i z Fin.elim0,a.2.val.val i z) :=
  funext (two_readback S hS a i)

#print axioms scalar_readback
#print axioms two_readback
end P053.OriginalNormalizedTargetCore
