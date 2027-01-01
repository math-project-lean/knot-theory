import P053N12RawDensityGlobalCutoff
import P053N12RawDensityNativeCompatibility

/-! Actual compact full-native approximation candidates for each old
original smooth orbifold tensor. All fields, arrows and support refer to
the unchanged original atlas and physical tensor. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativePhysicalCore

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) {r : ℕ}
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle

theorem originalNativeCutoffLift_smooth (hS : S.GeometryConditions)
    (radius : ℝ) (hR : 2 ≤ radius) (i : OriginalNativeChart S) :
    ContDiffOn ℝ ∞ (fun x => originalTimeCutoff S radius (originalNativeProjection S i x))
      ((originalNativeAtlas S).domain i) := by
  cases i with
  | inl p => exact (originalTimeCutoff_full_smooth S hS radius hR).2 p
  | inr q =>
    intro x hx
    have hc := (originalTimeCutoffScalar_smooth S radius).contMDiffAt
      (x := originalRegularPoint S q x)
    have hp := (originalRegularPoint_smoothOn S q).contMDiffAt
      ((originalRegularDomain_open S q).mem_nhds hx)
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp x hp)).contDiffWithinAt

def originalTensorCutoffFamily (radius : ℝ)
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T) :
    ∀ i : OriginalNativeChart S, Model 4 → NativeOrdered 4 r (OriginalNativeColour S i) := by
  classical
  exact fun i x => if x ∈ (originalNativeAtlas S).domain i then
    originalTimeCutoff S radius (originalNativeProjection S i x) •
      originalTensorNativeUncut S T hOrb i x else 0

theorem originalTensorCutoffFamily_on (radius : ℝ)
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T)
    (i : OriginalNativeChart S) (x : Model 4) (hx : x ∈ (originalNativeAtlas S).domain i) :
    originalTensorCutoffFamily S radius T hOrb i x =
      originalTimeCutoff S radius (originalNativeProjection S i x) •
        originalTensorNativeUncut S T hOrb i x := by
  simp only [originalTensorCutoffFamily, if_pos hx]

theorem originalTensorCutoffFamily_smooth (hS : S.GeometryConditions)
    (radius : ℝ) (hR : 2 ≤ radius)
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T) :
    NativeCompactCore.Smooth (originalNativeAtlas S)
      (fun i => NativeOrdered 4 r (OriginalNativeColour S i)) (originalTensorCutoffFamily S radius T hOrb) := by
  intro i
  apply ((originalNativeCutoffLift_smooth S hS radius hR i).smul
    (originalTensorNativeUncut_smooth S T hT hOrb i)).congr
  intro x hx
  exact originalTensorCutoffFamily_on S radius T hOrb i x hx

theorem originalTensorCutoffFamily_compatible (radius : ℝ)
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) :
    NativeCompactCore.Compatible (originalNativeAtlas S)
      (fun i => NativeOrdered 4 r (OriginalNativeColour S i)) R.toNativeLinearTransport
      (originalTensorCutoffFamily S radius T hOrb) := by
  have h := originalTensorNativeUncut_compatible S T hT hOrb R
  constructor
  · intro i g x hx
    have hd := (originalNativeAtlas S).deck_mem i g x hx
    have hp : originalNativeProjection S i ((originalNativeAtlas S).deck i g x) =
        originalNativeProjection S i x := (originalNativeAtlas S).deck_projection i g x hx
    rw [originalTensorCutoffFamily_on S radius T hOrb i _ hd,
      originalTensorCutoffFamily_on S radius T hOrb i _ hx,
      map_smul, hp, h.1 i g x hx]
  · intro a x hx
    have hs := (originalNativeAtlas S).arrowDomain_subset a hx
    have ht := (originalNativeAtlas S).arrow_mem a x hx
    have hp : originalNativeProjection S ((originalNativeAtlas S).targetChart a)
        ((originalNativeAtlas S).arrow a x) =
        originalNativeProjection S ((originalNativeAtlas S).sourceChart a) x :=
      (originalNativeAtlas S).arrow_projection a x hx
    rw [originalTensorCutoffFamily_on S radius T hOrb _ _ ht,
      originalTensorCutoffFamily_on S radius T hOrb _ _ hs,
      map_smul, hp, h.2 a x hx]

/-- A genuine member of the original native compact core. The support
witness is the actual compact attached-time cutoff support, simultaneously
for every regular and normal chart. -/
def originalTensorCutoffCore (hS : S.GeometryConditions)
    (radius : ℝ) (hR : 2 ≤ radius)
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) : OriginalCore S r R := by
  classical
  apply NativeCompactCore.ofFamily (originalTensorCutoffFamily S radius T hOrb)
    (originalTensorCutoffFamily_smooth S hS radius hR T hT hOrb)
    (originalTensorCutoffFamily_compatible S radius T hT hOrb R)
    (tsupport (originalTimeCutoff S radius)) (originalTimeCutoff_compact S radius hR)
  · intro i x hx hp
    rw [originalTensorCutoffFamily_on S radius T hOrb i x hx]
    have hz : originalTimeCutoff S radius (originalNativeProjection S i x) = 0 := by
      by_contra hn
      exact hp (subset_closure hn)
    rw [hz]
    change (0 : ℝ) • (originalTensorNativeUncut S T hOrb i x :
      NativeOrdered 4 r ASDAdjoint.AdjointModel) = 0
    exact zero_smul ℝ (originalTensorNativeUncut S T hOrb i x :
      NativeOrdered 4 r ASDAdjoint.AdjointModel)
  · intro i x hx
    simp only [originalTensorCutoffFamily, if_neg hx]

theorem originalTensorCutoffCore_read (hS : S.GeometryConditions)
    (radius : ℝ) (hR : 2 ≤ radius)
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) (v : Fin r → Model 4) :
    (originalTensorCutoffCore S hS radius hR T hT hOrb R).val i z.val v =
      originalTimeCutoffScalar S radius (originalNativePoint S i z) • nativeRead S T i z v := by
  change (originalTensorCutoffFamily S radius T hOrb i z.val) v = _
  rw [originalTensorCutoffFamily_on S radius T hOrb i z.val z.property.1,
    ContinuousMultilinearMap.smul_apply, originalTensorNativeUncut_read]
  rfl

def originalCutoffTensor (radius : ℝ) (T : ASDAdjoint.CovariantTensor S.bundle r) :
    ASDAdjoint.CovariantTensor S.bundle r := fun q => originalTimeCutoffScalar S radius q • T q

/-- Physical reconstruction returns literal scalar multiplication of the
SAME old tensor, at every point. This connects the new compact native core
to the unchanged old finite-jet target. -/
theorem originalTensorCutoffCore_physical (hS : S.GeometryConditions)
    (radius : ℝ) (hR : 2 ≤ radius)
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) :
    physicalTensor S R (originalTensorCutoffCore S hS radius hR T hT hOrb R) =
      originalCutoffTensor S radius T := by
  apply tensor_eq_of_nativeRead_center S
  intro q v
  rw [physicalTensor_nativeRead, originalTensorCutoffCore_read]
  simp only [nativeRead, originalCutoffTensor, ContinuousMultilinearMap.smul_apply, map_smul]

#print axioms originalNativeCutoffLift_smooth
#print axioms originalTensorCutoffFamily_compatible
#print axioms originalTensorCutoffCore
#print axioms originalTensorCutoffCore_read
#print axioms originalTensorCutoffCore_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
