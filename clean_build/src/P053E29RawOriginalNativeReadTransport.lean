import P053E29RawOriginalNativePhysicalCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) {r : ℕ}

theorem nativeRead_center_value (T : ASDAdjoint.CovariantTensor S.bundle r)
    (q : ASDGeometry.Complement S.completion) (v : Fin r → Model 4) :
    nativeRead S T (Sum.inr q) (regularCenterLift S q) v =
      centerFrame S q (T q
        (fun j => originalPreferredChartTangentMap S q (regularCenter S q) (v j))) := by
  unfold nativeRead
  rw [frame_tensor_transport S T (Sum.inr q) (regularCenterLift S q) q
    (regularCenter_point S q)]
  rfl

/-- Actual regular center readback detects equality in the original
physical tensor fibres. -/
theorem tensor_eq_of_nativeRead_center (T U : ASDAdjoint.CovariantTensor S.bundle r)
    (h : ∀ (q : ASDGeometry.Complement S.completion) (v : Fin r → Model 4),
      nativeRead S T (Sum.inr q) (regularCenterLift S q) v =
        nativeRead S U (Sum.inr q) (regularCenterLift S q) v) : T = U := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  let e := regularTangentEquiv S q (regularCenter S q) (regularCenter_mem S q)
  have hv := h q (fun j => e.symm (v j))
  rw [nativeRead_center_value, nativeRead_center_value] at hv
  have ht : (fun j => originalPreferredChartTangentMap S q (regularCenter S q)
      (e.symm (v j))) = v := by
    funext j
    change e (e.symm (v j)) = v j
    exact e.apply_symm_apply (v j)
  rw [ht] at hv
  exact (centerFrame S q).injective hv

/-- A physical tensor and a native jet family agree everywhere once they
agree in the preferred regular centers and obey the actual forward arrows.
This is a transport lemma, independent of any jet reconstruction. -/
theorem nativeRead_eq_of_center_eq
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (f : ∀ i : OriginalNativeChart S, Model 4 → NativeOrdered 4 r (OriginalNativeColour S i))
    (hArrow : ∀ (F : OriginalNativeArrow S) (x : Model 4), x ∈ F.change.source →
      ∀ v : Fin r → Model 4,
        f F.targetChart (F.change x) (fun j => originalNativeArrowDerivative S F x (v j)) =
          F.linear x (f F.sourceChart x v))
    (hCenter : ∀ (q : ASDGeometry.Complement S.completion) (v : Fin r → Model 4),
      nativeRead S T (Sum.inr q) (regularCenterLift S q) v =
        f (Sum.inr q) (regularCenter S q) v)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) (v : Fin r → Model 4) :
    nativeRead S T i z v = f i z.val v := by
  let p := originalNativePoint S i z
  let w := regularCenterLift S p
  have hp : originalNativeProjection S i z.val =
      originalNativeProjection S (Sum.inr p) w.val :=
    (congrArg Subtype.val (regularCenter_point S p)).symm
  let D := originalNativeLocalChangeBetween S i (Sum.inr p) z w
  let F := originalNativeLocalChange_toArrow S D
  have hz : z.val ∈ F.change.source :=
    originalNativeLocalChangeBetween_mem S i (Sum.inr p) z w hp
  have hw : F.change z.val = w.val :=
    originalNativeLocalChangeBetween_apply S i (Sum.inr p) z w hp
  have hw' : originalNativeArrowPoint S F z hz = w := Subtype.ext hw
  have hread := nativeRead_arrow S T F z hz v
  have hf := hArrow F z.val hz v
  change nativeRead S T (Sum.inr p) (originalNativeArrowPoint S F z hz)
    (fun j => originalNativeArrowDerivative S F z.val (v j)) =
      F.linear z.val (nativeRead S T i z v) at hread
  rw [hw', hCenter] at hread
  change f (Sum.inr p) (F.change z.val)
    (fun j => originalNativeArrowDerivative S F z.val (v j)) =
      F.linear z.val (f i z.val v) at hf
  rw [hw] at hf
  exact (F.linear z.val).injective (hread.symm.trans hf)

#print axioms nativeRead_eq_of_center_eq
#print axioms tensor_eq_of_nativeRead_center
end KnotHolonomy.P036OriginalNativePhysicalCore
