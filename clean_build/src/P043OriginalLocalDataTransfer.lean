import P043RotationOriginalLocalCore

/-! A proved local original reading transfers through a genuine original
atlas arrow on the inverse image of its own open carrier. This permits
ordinary physical inverse witnesses to cover every off-axis native chart. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalLocalDataTransfer
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036NativeLocalSmoothPullback KnotHolonomy.P036LocalSmoothDescent
open NativeInvariantSmoothing
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) {r : ℕ}
  (T : ASDAdjoint.CovariantTensor S.bundle r)
local notation "W" => ASDAdjoint.AdjointModel
section Transfer
variable (a : OriginalNativeArrow S) (z : Model 4) (hz : z∈a.change.source)
  (L : LocalSmoothData ((originalNativeAtlas S).domain a.targetChart)
    (originalNativeOffAxisSet S a.targetChart) (rawNativeReading S T a.targetChart) (a.change z))

def localCarrier : Set (Model 4) := a.change.source∩a.change⁻¹' L.carrier

theorem window_open : IsOpen (localCarrier S T a z L) :=
  a.smooth.continuousOn.isOpen_inter_preimage a.change.open_source L.open_carrier

include hz in
theorem window_mem : z∈localCarrier S T a z L := ⟨hz,L.mem_carrier⟩

theorem pull_smooth : ContDiffOn ℝ ∞ (backwardPull S a L.value) (localCarrier S T a z L) := by
  let U := localCarrier S T a z L
  have hc : ContDiffOn ℝ ∞ (fun x=>L.value (a.change x)) U :=
    L.smooth.comp (a.smooth.mono inter_subset_left) (fun _ h=>h.2)
  have hj : ContDiffOn ℝ ∞
      (fun x=>(originalNativeArrowDerivative S a x).toContinuousLinearMap) U :=
    (nativeArrowJacobian_smooth («A»:=originalNativeAtlas S) a).mono inter_subset_left
  have hp := orderedPullback_smooth 4 r W U (fun x=>L.value (a.change x))
    (fun x=>(originalNativeArrowDerivative S a x).toContinuousLinearMap) hc hj
  unfold backwardPull
  apply actualModelTensorFromCoefficients_contDiffOn
  intro index
  let ev : NativeOrdered 4 r W→L[ℝ]W :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin r=>Model 4) W
      (fun j=>EuclideanSpace.basisFun (Fin 4) ℝ (index j))
  have he : ContDiffOn ℝ ∞ (fun x=>ev
      ((L.value (a.change x)).compContinuousLinearMap
        (fun _=>(originalNativeArrowDerivative S a x).toContinuousLinearMap))) U :=
    ev.contDiff.comp_contDiffOn hp
  exact (a.linear_inverse_smooth.mono (show U⊆a.change.source from inter_subset_left)).clm_apply he

theorem pull_read (y : Model 4)
    (hy : y∈localCarrier S T a z L∩originalNativeOffAxisSet S a.sourceChart) :
    backwardPull S a L.value y=rawNativeReading S T a.sourceChart y := by
  rw [rawNativeReading,dif_pos hy.2]
  apply ContinuousMultilinearMap.ext
  intro v
  rw [backwardPull_formula]
  change (a.linear y).symm
    (L.value (a.change y) (fun j=>originalNativeArrowDerivative S a y (v j)))=
      nativeRead S T a.sourceChart ⟨y,hy.2⟩ v
  apply (a.linear y).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  let w := originalNativeArrowPoint S a ⟨y,hy.2⟩ hy.1.1
  have hw : w.val∈L.carrier := hy.1.2
  have he : L.value w.val=nativeTensorAt S T a.targetChart w :=
    (L.agrees ⟨hw,w.property⟩).trans (rawNativeReading_read S T a.targetChart w)
  exact (congrArg (fun U : NativeOrdered 4 r W=>
    U (fun j=>originalNativeArrowDerivative S a y (v j))) he).trans
      (nativeRead_arrow S T a ⟨y,hy.2⟩ hy.1.1 v)

def localData : LocalSmoothData ((originalNativeAtlas S).domain a.sourceChart)
    (originalNativeOffAxisSet S a.sourceChart) (rawNativeReading S T a.sourceChart) z :=
  ⟨localCarrier S T a z L,window_open S T a z L,window_mem S T a z hz L,
    fun _ h=>a.source_subset h.1,backwardPull S a L.value,pull_smooth S T a z L,
    pull_read S T a z L⟩

end Transfer

def atSamePoint (i j : OriginalNativeChart S) (x y : Model 4)
    (hx : x∈(originalNativeAtlas S).domain i) (hy : y∈(originalNativeAtlas S).domain j)
    (he : (originalNativeAtlas S).projection i x=(originalNativeAtlas S).projection j y)
    (P : LocalSmoothData ((originalNativeAtlas S).domain j) (originalNativeOffAxisSet S j)
      (rawNativeReading S T j) y) :
    LocalSmoothData ((originalNativeAtlas S).domain i) (originalNativeOffAxisSet S i)
      (rawNativeReading S T i) x := by
  classical
  let h := originalNativeAtlas_lift_complete S i j x y hx hy he
  let a := Classical.choose h
  have ha := Classical.choose_spec h
  have hsource := ha.1
  have htarget := ha.2.1
  have hax := ha.2.2.1
  have hay := ha.2.2.2
  change a.sourceChart=i at hsource
  change a.targetChart=j at htarget
  change x∈a.change.source at hax
  change a.change x=y at hay
  have P' : LocalSmoothData ((originalNativeAtlas S).domain a.targetChart)
      (originalNativeOffAxisSet S a.targetChart) (rawNativeReading S T a.targetChart) (a.change x) := by
    rw [htarget,hay]
    exact P
  simpa only [hsource] using localData S T a x hax P'

#print axioms localData
#print axioms atSamePoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalLocalDataTransfer
