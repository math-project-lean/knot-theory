import P053N12OriginalFullBaseWeight
import P043OriginalProductCores

/-! The actual retained coefficient-to-physical weight on every original
compact native core. Its physical readback is precisely S.weight, and
the genuine scalar/self-dual target is preserved. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function
open scoped Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedOriginalCores
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData KnotHolonomy.P043OriginalWeight
open NativePositiveWeights
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

def orderedWeight {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r) :
    OriginalCore S r R ≃ₗ[ℝ] OriginalCore S r R :=
  coreEquiv R.toNativeLinearTransport (originalBaseWeight S hphi)

theorem orderedWeight_value {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
    (s : OriginalCore S r R) (i : OriginalNativeChart S) (z : (originalNativeAtlas S).Model) :
    (orderedWeight S hphi R s).val i z =
      (originalBaseWeight S hphi).val (originalNativeProjection S i z) • s.val i z := rfl

theorem orderedWeight_physical {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
    (s : OriginalCore S r R) (p : ASDGeometry.Complement S.completion) :
    physicalTensor S R (orderedWeight S hphi R s) p = S.weight p • physicalTensor S R s p := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [ContinuousMultilinearMap.smul_apply,physicalTensor_apply]
  change (centerFrame S p).symm
      (((originalBaseWeight S hphi).val (originalNativeProjection S (.inr p) (regularCenter S p))) •
        s.val (.inr p) (regularCenter S p)
          (fun j => (regularTangentEquiv S p (regularCenter S p) (regularCenter_mem S p)).symm (v j))) =
    S.weight p • (centerFrame S p).symm
      (s.val (.inr p) (regularCenter S p)
        (fun j => (regularTangentEquiv S p (regularCenter S p) (regularCenter_mem S p)).symm (v j)))
  rw [map_smul]
  congr 1
  have hp : originalNativeProjection S (.inr p) (regularCenter S p) = p.val := by
    exact congrArg Subtype.val (regularCenter_point S p)
  rw [hp,originalBaseWeight_readback]

def targetWeight (hS : S.GeometryConditions)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2) :
    Analytic.A07.targetCore S hS R0 Ra ≃ₗ[ℝ] Analytic.A07.targetCore S hS R0 Ra :=
  targetEquiv R0 Ra (hodge S hS) (originalBaseWeight S hphi)

theorem targetWeight_scalar (hS : S.GeometryConditions)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (s : Analytic.A07.targetCore S hS R0 Ra) :
    (targetWeight S hphi hS R0 Ra s).1 = orderedWeight S hphi R0 s.1 := rfl

theorem targetWeight_two_ordered (hS : S.GeometryConditions)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (s : Analytic.A07.targetCore S hS R0 Ra) :
    NativeTargetJets.alternatingCoreToOrdered Ra R2 ((targetWeight S hphi hS R0 Ra s).2.val) =
      orderedWeight S hphi R2 (NativeTargetJets.alternatingCoreToOrdered Ra R2 s.2.val) := by
  letI := S.completion.ambientT2
  exact I13OriginalPhysicalPairing.alternating_ordered_weight Ra R2 (hodge S hS) (originalBaseWeight S hphi) s.2

#print axioms orderedWeight
#print axioms orderedWeight_physical
#print axioms targetWeight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedOriginalCores
