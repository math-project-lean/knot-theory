import P053N12RawTargetOriginalNativeArrowInverse

import P053N12RawDensityNativeCompatibility

/-! Actual physical descent of one deck-equivariant ordered tensor on a
native chart. Choice is used only to select a lift; deck equivariance and
the literal original tangent/fibre formulas prove independence. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036LocalPhysicalDescent
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeLaws
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) {r : ℕ}
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) r)
local notation "A" => originalNativeAtlas S
local notation "W" => ASDAdjoint.AdjointModel

/-- Reconstruction in the actual preferred regular frame, with no
compatibility assumption on the supplied values. -/
def fromCenterValues (f : ASDGeometry.Complement S.completion → NativeOrdered 4 r W) :
    ASDAdjoint.CovariantTensor S.bundle r :=
  fun q => (centerFrame S q).symm.toContinuousLinearMap.compContinuousMultilinearMap
    ((f q).compContinuousLinearMap (fun _ =>
      (regularTangentEquiv S q (regularCenter S q) (regularCenter_mem S q)).symm.toContinuousLinearMap))

theorem fromCenterValues_read
    (f : ASDGeometry.Complement S.completion → NativeOrdered 4 r W)
    (q : ASDGeometry.Complement S.completion) (v : Fin r → Model 4) :
    nativeRead S (fromCenterValues S f) (Sum.inr q) (regularCenterLift S q) v = f q v := by
  rw [nativeRead_center_value]
  change centerFrame S q ((centerFrame S q).symm
    (f q (fun j => (regularTangentEquiv S q (regularCenter S q) (regularCenter_mem S q)).symm
      (originalPreferredChartTangentMap S q (regularCenter S q) (v j))))) = f q v
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hv : (fun j => (regularTangentEquiv S q (regularCenter S q) (regularCenter_mem S q)).symm
      (originalPreferredChartTangentMap S q (regularCenter S q) (v j))) = v := by
    funext j
    exact (regularTangentEquiv S q (regularCenter S q) (regularCenter_mem S q)).symm_apply_apply (v j)
  rw [hv]

def centerArrow (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (q : ASDGeometry.Complement S.completion) : OriginalNativeArrow S :=
  originalNativeLocalChange_toArrow S
    (originalNativeLocalChangeBetween S i (Sum.inr q) z (regularCenterLift S q))

theorem centerArrow_mem (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (q : ASDGeometry.Complement S.completion) (hq : originalNativePoint S i z = q) :
    z.val ∈ (centerArrow S i z q).change.source :=
  originalNativeLocalChangeBetween_mem S i (Sum.inr q) z (regularCenterLift S q)
    (congrArg Subtype.val (hq.trans (regularCenter_point S q).symm))

theorem centerArrow_point (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (q : ASDGeometry.Complement S.completion) (hq : originalNativePoint S i z = q) :
    originalNativeArrowPoint S (centerArrow S i z q) z (centerArrow_mem S i z q hq) =
      regularCenterLift S q := by
  apply Subtype.ext
  exact originalNativeLocalChangeBetween_apply S i (Sum.inr q) z (regularCenterLift S q)
    (congrArg Subtype.val (hq.trans (regularCenter_point S q).symm))

def chartCenterValues (i : OriginalNativeChart S) (f : Model 4 → NativeOrdered 4 r W)
    (q : ASDGeometry.Complement S.completion) : NativeOrdered 4 r W := by
  classical
  exact if h : ∃ z : OriginalNativeOffAxis S i, originalNativePoint S i z = q then
    R.overlap (centerArrow S i h.choose q) h.choose.val (f h.choose.val)
  else 0

def chartTensor (i : OriginalNativeChart S) (f : Model 4 → NativeOrdered 4 r W) :
    ASDAdjoint.CovariantTensor S.bundle r :=
  fromCenterValues S (chartCenterValues S R i f)

theorem chartTensor_chosen_read (i : OriginalNativeChart S)
    (f : Model 4 → NativeOrdered 4 r W) (q : ASDGeometry.Complement S.completion)
    (h : ∃ z : OriginalNativeOffAxis S i, originalNativePoint S i z = q)
    (v : Fin r → Model 4) :
    nativeRead S (chartTensor S R i f) i h.choose v = f h.choose.val v := by
  let z := h.choose
  let a := centerArrow S i z q
  have ha : z.val ∈ a.change.source := centerArrow_mem S i z q h.choose_spec
  apply (a.linear z.val).injective
  have ht := nativeRead_arrow S (chartTensor S R i f) a z ha v
  rw [centerArrow_point S i z q h.choose_spec] at ht
  have hc := fromCenterValues_read S (chartCenterValues S R i f) q
    (fun j => originalNativeArrowDerivative S a z.val (v j))
  change nativeRead S (chartTensor S R i f) (Sum.inr q) (regularCenterLift S q)
    (fun j => originalNativeArrowDerivative S a z.val (v j)) = _ at hc
  have hr := R.overlap_apply a z.val ha (f z.val)
    (fun j => originalNativeArrowDerivative S a z.val (v j))
  have hd : (fun j => (originalNativeArrowDerivative S a z.val).symm
      (originalNativeArrowDerivative S a z.val (v j))) = v := by
    funext j
    exact (originalNativeArrowDerivative S a z.val).symm_apply_apply (v j)
  change (R.overlap a z.val (f z.val))
      (fun j => originalNativeArrowDerivative S a z.val (v j)) =
    a.linear z.val (f z.val (fun j => (originalNativeArrowDerivative S a z.val).symm
      (originalNativeArrowDerivative S a z.val (v j)))) at hr
  rw [hd] at hr
  have hval : chartCenterValues S R i f q = R.overlap a z.val (f z.val) := by
    simp only [chartCenterValues, dif_pos h]
    rfl
  rw [hval] at hc
  exact ht.symm.trans (hc.trans hr)

theorem chartTensor_read (i : OriginalNativeChart S)
    (f : Model 4 → NativeOrdered 4 r W)
    (hDeck : ∀ (g : ZMod (originalNativeOrder S i)) (x : Model 4),
      x ∈ (A).domain i → f (originalNativeDeck S i g x) = R.deck i g x (f x))
    (z : OriginalNativeOffAxis S i) (v : Fin r → Model 4) :
    nativeRead S (chartTensor S R i f) i z v = f z.val v := by
  let q := originalNativePoint S i z
  have h : ∃ w : OriginalNativeOffAxis S i, originalNativePoint S i w = q := ⟨z,rfl⟩
  let w := h.choose
  have hp : originalNativeProjection S i w.val = originalNativeProjection S i z.val :=
    congrArg Subtype.val h.choose_spec
  obtain ⟨g,hg⟩ := ((A).projection_fibres i w.val z.val w.property.1 z.property.1).mp hp
  have hzw : originalNativeDeckPoint S i g w = z := by
    apply Subtype.ext
    exact hg
  have ht := nativeRead_deck S (chartTensor S R i f) i g w
    (fun j => (originalNativeDeck S i g).symm (v j))
  have hv : (fun j => originalNativeDeck S i g ((originalNativeDeck S i g).symm (v j))) = v := by
    funext j
    exact (originalNativeDeck S i g).apply_symm_apply (v j)
  rw [hzw,hv,chartTensor_chosen_read S R i f q h] at ht
  have hr := R.deck_apply i g w.val w.property.1 (f w.val) v
  have hf := congrArg (fun T : NativeOrdered 4 r W => T v) (hDeck g w.val w.property.1)
  have hgv : originalNativeDeck S i g w.val = z.val := congrArg Subtype.val hzw
  rw [hgv] at hf
  exact ht.trans (hr.symm.trans hf.symm)

#print axioms fromCenterValues_read
#print axioms chartTensor_chosen_read
#print axioms chartTensor_read
end KnotHolonomy.P036LocalPhysicalDescent
