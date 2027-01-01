import P053N12RawTargetOriginalNativeHodgeCoefficients
import P053N12RawTargetOriginalNativeHodgeOperator

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace KnotHolonomy.P036OriginalNativeHodgeInvolution
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeCoefficients
open KnotHolonomy.P036OriginalNativeHodgeOperator
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

def toCenterArrow (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    OriginalNativeArrow S :=
  originalNativeLocalChange_toArrow S
    (originalNativeLocalChangeBetween S i (Sum.inr (originalNativePoint S i z))
      z (regularCenterLift S (originalNativePoint S i z)))

theorem toCenterArrow_mem (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    z.val ∈ (toCenterArrow S i z).change.source :=
  originalNativeLocalChangeBetween_mem S i (Sum.inr (originalNativePoint S i z))
    z (regularCenterLift S (originalNativePoint S i z))
    (congrArg Subtype.val (regularCenter_point S (originalNativePoint S i z))).symm

theorem toCenterArrow_point (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    originalNativeArrowPoint S (toCenterArrow S i z) z (toCenterArrow_mem S i z) =
      regularCenterLift S (originalNativePoint S i z) := by
  apply Subtype.ext
  exact originalNativeLocalChangeBetween_apply S i (Sum.inr (originalNativePoint S i z))
    z (regularCenterLift S (originalNativePoint S i z))
    (congrArg Subtype.val (regularCenter_point S (originalNativePoint S i z))).symm

/-- The actual off-axis tangent map is invertible, by an actual native
arrow to the preferred regular chart of the same physical point. -/
def nativeTangentEquiv (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (originalNativePoint S i z) :=
  (originalNativeArrowDerivative S (toCenterArrow S i z) z.val).trans
    (regularTangentEquiv S (originalNativePoint S i z)
      (regularCenter S (originalNativePoint S i z))
      (regularCenter_mem S (originalNativePoint S i z)))

@[simp] theorem nativeTangentEquiv_apply (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (v : Model 4) :
    nativeTangentEquiv S i z v = originalNativeTangent S i z v := by
  have h := nativeTangent_arrow_value S (toCenterArrow S i z) z (toCenterArrow_mem S i z) v
  rw [toCenterArrow_point] at h
  exact h

/-- Every model alternating form is realized in the original physical
fibre using only the actual inverse tangent and inverse colour frame. -/
def physicalFormOfNative (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (T : NativeAlternating 4 2 ASDAdjoint.AdjointModel) :
    (TangentSpace (𝓡 4) (originalNativePoint S i z)) [⋀^Fin 2]→L[ℝ]
      ASDAdjoint.Fiber S.bundle (originalNativePoint S i z) :=
  (originalNativeFrame S i z).symm.toContinuousLinearMap.compContinuousAlternatingMap
    (T.compContinuousLinearMap (nativeTangentEquiv S i z).symm.toContinuousLinearMap)

theorem physicalFormOfNative_read (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (T : NativeAlternating 4 2 ASDAdjoint.AdjointModel) (v : Fin 2 → Model 4) :
    originalNativeFrame S i z
      (physicalFormOfNative S i z T (fun j => originalNativeTangent S i z (v j))) = T v := by
  change originalNativeFrame S i z ((originalNativeFrame S i z).symm
    (T (fun j => (nativeTangentEquiv S i z).symm (originalNativeTangent S i z (v j))))) = T v
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hv : (fun j => (nativeTangentEquiv S i z).symm
      (originalNativeTangent S i z (v j))) = v := by
    funext j
    rw [← nativeTangentEquiv_apply]
    exact ContinuousLinearEquiv.symm_apply_apply _ _
  rw [hv]

theorem physicalFormOfNative_six (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (T : NativeAlternating 4 2 ASDAdjoint.AdjointModel) (k : Fin 6) :
    nativeSixAt S i z (physicalFormOfNative S i z T) k =
      actualTwoFormFrameCoefficient T (EuclideanSpace.basisFun (Fin 4) ℝ) k := by
  have h := physicalFormOfNative_read S i z T
    ![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k),
      EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k)]
  have hv : (fun j : Fin 2 => originalNativeTangent S i z
      (![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k),
          EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k)] j)) =
      ![originalNativeTangent S i z (EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k)),
        originalNativeTangent S i z (EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k))] := by
    funext j
    fin_cases j <;> rfl
  rw [hv] at h
  exact h

theorem coefficient_square_offAxis (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (T : NativeAlternating 4 2 ASDAdjoint.AdjointModel) (k : Fin 6) :
    (∑ l, coefficient S i z.val k l •
      (∑ j, coefficient S i z.val l j •
        actualTwoFormFrameCoefficient T (EuclideanSpace.basisFun (Fin 4) ℝ) j)) =
      actualTwoFormFrameCoefficient T (EuclideanSpace.basisFun (Fin 4) ℝ) k := by
  have h := congrArg (fun F => nativeSixAt S i z F k)
    (KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget.actualHodgeAt_twice
      S.completion S.metricData.metric (originalNativePoint S i z) (physicalFormOfNative S i z T))
  simpa only [physicalHodge_nativeSixAt S hS, physicalFormOfNative_six] using h

theorem nativeFormAt_physicalFormOfNative
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (T : NativeAlternating 4 2 ASDAdjoint.AdjointModel) :
    nativeFormAt S i z (physicalFormOfNative S i z T) = T := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact physicalFormOfNative_read S i z T v

theorem nativeFormAt_injective (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    Function.Injective (nativeFormAt S i z) := by
  intro F G h
  apply ContinuousAlternatingMap.ext
  intro v
  let e := nativeTangentEquiv S i z
  have hv := congrArg (fun T => T (fun j => e.symm (v j))) h
  change originalNativeFrame S i z
    (F (fun j => originalNativeTangent S i z (e.symm (v j)))) =
    originalNativeFrame S i z (G (fun j => originalNativeTangent S i z (e.symm (v j)))) at hv
  have ht : (fun j => originalNativeTangent S i z (e.symm (v j))) = v := by
    funext j
    rw [← nativeTangentEquiv_apply]
    exact e.apply_symm_apply (v j)
  rw [ht] at hv
  exact (originalNativeFrame S i z).injective hv

theorem star_twice_offAxis (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (T : NativeAlternating 4 2 ASDAdjoint.AdjointModel) :
    star S i z.val (star S i z.val T) = T := by
  rw [← nativeFormAt_physicalFormOfNative S i z T]
  rw [star_actualHodge S hS, star_actualHodge S hS,
    KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget.actualHodgeAt_twice]

/-- Continuous native identities extend over the axes of the very same
original full chart, using its proved dense actual off-axis locus. -/
theorem eqOn_of_nativeOffAxis {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (i : OriginalNativeChart S) (f g : Model 4 → Y)
    (hf : ContinuousOn f ((originalNativeAtlas S).domain i))
    (hg : ContinuousOn g ((originalNativeAtlas S).domain i))
    (hfg : ∀ z : OriginalNativeOffAxis S i, f z.val = g z.val) :
    Set.EqOn f g ((originalNativeAtlas S).domain i) := by
  have he : Set.EqOn f g
      (((originalNativeAtlas S).domain i) ∩ originalNativeOffAxisSet S i) :=
    fun x hx => hfg ⟨x,hx.2⟩
  exact he.of_subset_closure hf hg Set.inter_subset_left
    (originalNativeOpenSource_subset_closure_offAxis S i
      ((originalNativeAtlas S).domain_open i) (fun _ hx => hx))

/-- Full-native involution, including every axis point, follows from
original physical involution and continuity of the fixed signed operator. -/
theorem star_twice_full (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (x : Model 4) (hx : x ∈ (originalNativeAtlas S).domain i)
    (T : NativeAlternating 4 2 ASDAdjoint.AdjointModel) :
    star S i x (star S i x T) = T := by
  have hs := (star_smooth S hS i).continuousOn
  exact eqOn_of_nativeOffAxis S i
    (fun z => star S i z (star S i z T)) (fun _ => T)
    (hs.clm_apply (hs.clm_apply continuousOn_const)) continuousOn_const
    (fun z => star_twice_offAxis S hS i z T) hx

theorem coefficient_square_full (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (x : Model 4) (hx : x ∈ (originalNativeAtlas S).domain i)
    (T : NativeAlternating 4 2 ASDAdjoint.AdjointModel) (k : Fin 6) :
    (∑ l, coefficient S i x k l •
      (∑ j, coefficient S i x l j •
        actualTwoFormFrameCoefficient T (EuclideanSpace.basisFun (Fin 4) ℝ) j)) =
      actualTwoFormFrameCoefficient T (EuclideanSpace.basisFun (Fin 4) ℝ) k := by
  have h := congrArg
    (fun U => actualTwoFormFrameCoefficient U KnotHolonomy.P036SignedHodgeOperator.e4 k)
    (star_twice_full S hS i x hx T)
  simp only [star_readback] at h
  simpa only [KnotHolonomy.P036SignedHodgeOperator.e4,
    OrthonormalBasis.coe_toBasis] using h

#print axioms nativeTangentEquiv_apply
#print axioms physicalFormOfNative_six
#print axioms coefficient_square_offAxis
#print axioms nativeFormAt_injective
#print axioms star_twice_full
#print axioms coefficient_square_full
end KnotHolonomy.P036OriginalNativeHodgeInvolution
