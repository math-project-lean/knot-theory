import FrameTransfer
import AlignedCharts
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Knot036.Back
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity P043NativeEnergyIntegration P043AlternatingTwoProjection
variable (D : OriginalNativeAnalyticChannel)
local notation "O" => NativeCompactCore.Core D.atlas
  (fun i => NativeOrdered D.atlas.dimension 2 (D.colour i))
  (D.ordered 2).toNativeLinearTransport
local notation "Z" => ActualNativeCores.Scalar D.atlas D.colour D.adjoint (D.ordered 0)
local notation "alt" => P043RotationAlternatingCore.core D.atlas D.colour D.adjoint
  (D.ordered 2) D.alternating2

def dual (t : O) : Prop :=
  ∀ i z, z ∈ D.atlas.domain i →
    ∃ a : NativeAlternating D.atlas.dimension 2 (D.colour i),
      t.val i z = a.toContinuousMultilinearMap ∧ D.hodge.star i z a = a

def pack (s : Z) (t : O) (ht : dual D t) : D.TargetCore := by
  refine ⟨s,⟨(alt) t,?_⟩⟩
  intro i z hz
  obtain ⟨a,ha,hs⟩ := ht i z hz
  change D.hodge.star i z (project (t.val i z)) = project (t.val i z)
  rw [ha,project_alternating]
  exact hs

theorem pack_zero (s : Z) (t : O) (ht : dual D t) :
    (pack D s t ht).1 = s := rfl

theorem pack_two (s : Z) (t : O) (ht : dual D t) :
    targetTwo D (pack D s t ht).2 = t := by
  apply NativeCompactCore.ext_on
  intro i z hz
  obtain ⟨a,ha,_⟩ := ht i z hz
  change (project (t.val i z)).toContinuousMultilinearMap = t.val i z
  rw [ha,project_alternating]

theorem ext_target (s t : D.TargetCore) (h₀ : s.1 = t.1)
    (h₂ : targetTwo D s.2 = targetTwo D t.2) : s = t := by
  apply Prod.ext h₀
  apply Subtype.ext
  apply NativeCompactCore.ext_on
  intro i z _
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun a : O => a.val i z v) h₂

#print axioms dual
#print axioms pack
#print axioms pack_zero
#print axioms pack_two
#print axioms ext_target
end Knot036.Back
end
