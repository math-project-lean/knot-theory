import P053N12RawDensityNativeCompatibility
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07TensorPolynomial

/-! Smooth full-native local pullback along the actual coloured arrows.
Only each arrow's given smooth derivative and inverse fibre transport are
used; no global orientation law occurs. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036NativeLocalSmoothPullback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
open NativeInvariantSmoothing
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) {r : ℕ}
local notation "A" => originalNativeAtlas S
local notation "W" => ASDAdjoint.AdjointModel

def nativeTensorAt (T : ASDAdjoint.CovariantTensor S.bundle r)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) : NativeOrdered 4 r W :=
  (originalNativeFrame S i z).toContinuousLinearMap.compContinuousMultilinearMap
    ((T (originalNativePoint S i z)).compContinuousLinearMap
      (fun _ => originalNativeTangent S i z))

@[simp] theorem nativeTensorAt_apply (T : ASDAdjoint.CovariantTensor S.bundle r)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) (v : Fin r → Model 4) :
    nativeTensorAt S T i z v = nativeRead S T i z v := rfl

def rawNativeReading (T : ASDAdjoint.CovariantTensor S.bundle r)
    (i : OriginalNativeChart S) (x : Model 4) : NativeOrdered 4 r W := by
  classical
  exact if h : x ∈ originalNativeOffAxisSet S i then nativeTensorAt S T i ⟨x,h⟩ else 0

@[simp] theorem rawNativeReading_read (T : ASDAdjoint.CovariantTensor S.bundle r)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    rawNativeReading S T i z.val = nativeTensorAt S T i z := by
  simp only [rawNativeReading, dif_pos z.property]
  rfl

private def pre (a : OriginalNativeArrow S) (f : Model 4 → NativeOrdered 4 r W)
    (x : Model 4) : NativeOrdered 4 r W :=
  (f (a.change x)).compContinuousLinearMap
    (fun _ => (originalNativeArrowDerivative S a x).toContinuousLinearMap)

def backwardPull (a : OriginalNativeArrow S) (f : Model 4 → NativeOrdered 4 r W)
    (x : Model 4) : NativeOrdered 4 r W :=
  actualModelTensorFromCoefficients (fun index : Fin r → Fin 4 =>
    (a.linear x).symm (pre S a f x (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))))

theorem backwardPull_formula (a : OriginalNativeArrow S)
    (f : Model 4 → NativeOrdered 4 r W) (x : Model 4) :
    backwardPull S a f x =
      (a.linear x).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        ((f (a.change x)).compContinuousLinearMap
          (fun _ => (originalNativeArrowDerivative S a x).toContinuousLinearMap)) := by
  apply actualModelTensor_ext_basis
  intro index
  rw [backwardPull, actualModelTensorFromCoefficients_basis]
  rfl

theorem backwardPull_smooth (a : OriginalNativeArrow S)
    (f : Model 4 → NativeOrdered 4 r W)
    (hf : ContDiffOn ℝ ∞ f ((A).domain a.targetChart)) :
    ContDiffOn ℝ ∞ (backwardPull S a f) a.change.source := by
  have hc : ContDiffOn ℝ ∞ (fun x => f (a.change x)) a.change.source :=
    hf.comp a.smooth (fun _ hx => a.target_subset (a.change.map_source hx))
  have hj : ContDiffOn ℝ ∞
      (fun x => (originalNativeArrowDerivative S a x).toContinuousLinearMap) a.change.source :=
    nativeArrowJacobian_smooth («A» := originalNativeAtlas S) a
  have hp : ContDiffOn ℝ ∞ (pre S a f) a.change.source :=
    orderedPullback_smooth 4 r W a.change.source (fun x => f (a.change x))
      (fun x => (originalNativeArrowDerivative S a x).toContinuousLinearMap) hc hj
  unfold backwardPull
  apply actualModelTensorFromCoefficients_contDiffOn
  intro index
  let ev : NativeOrdered 4 r W →L[ℝ] W :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Model 4) W
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))
  have he : ContDiffOn ℝ ∞ (fun z => ev (pre S a f z)) a.change.source :=
    ev.contDiff.comp_contDiffOn hp
  exact a.linear_inverse_smooth.clm_apply he

theorem backwardPull_read (T : ASDAdjoint.CovariantTensor S.bundle r)
    (a : OriginalNativeArrow S) (f : Model 4 → NativeOrdered 4 r W)
    (hf : ∀ w : OriginalNativeOffAxis S a.targetChart,
      nativeTensorAt S T a.targetChart w = f w.val)
    (z : OriginalNativeOffAxis S a.sourceChart) (hz : z.val ∈ a.change.source) :
    backwardPull S a f z.val = nativeTensorAt S T a.sourceChart z := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [backwardPull_formula]
  change (a.linear z.val).symm
    (f (a.change z.val) (fun j => originalNativeArrowDerivative S a z.val (v j))) =
      nativeRead S T a.sourceChart z v
  apply (a.linear z.val).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have ht := congrArg (fun U : NativeOrdered 4 r W =>
    U (fun j => originalNativeArrowDerivative S a z.val (v j)))
      (hf (originalNativeArrowPoint S a z hz))
  exact ht.symm.trans (nativeRead_arrow S T a z hz v)

#print axioms backwardPull_smooth
#print axioms backwardPull_read
end KnotHolonomy.P036NativeLocalSmoothPullback
