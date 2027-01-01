import P053N12RawDensityNativeFields
import P053N12RawDensityDeckRead

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativePhysicalCore
open P053.N12RawDensityDeckRead

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) {r : ℕ}
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
variable (T : ASDAdjoint.CovariantTensor S.bundle r)
  (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
  (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T)
include hT

theorem originalTensorNativeUncut_deck_forward
    (i : OriginalNativeChart S) (g : ZMod (originalNativeOrder S i))
    (x : Model 4) (hx : x ∈ (originalNativeAtlas S).domain i) (v : Fin r → Model 4) :
    originalTensorNativeUncut S T hOrb i (originalNativeDeck S i g x)
        (fun j => originalNativeDeck S i g (v j)) =
      originalNativeColourDeck S i g (originalTensorNativeUncut S T hOrb i x v) := by
  let f := originalTensorNativeUncut S T hOrb i
  have hs := (originalTensorNativeUncut_smooth S T hT hOrb i).continuousOn
  have hm : MapsTo (originalNativeDeck S i g) ((originalNativeAtlas S).domain i)
      ((originalNativeAtlas S).domain i) := fun y hy => (originalNativeAtlas S).deck_mem i g y hy
  have hf : ContinuousOn
      (fun y => f (originalNativeDeck S i g y) (fun j => originalNativeDeck S i g (v j)))
      ((originalNativeAtlas S).domain i) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Model 4) ASDAdjoint.AdjointModel
      (fun j => originalNativeDeck S i g (v j))).continuous.comp_continuousOn
        (hs.comp (originalNativeDeck S i g).continuous.continuousOn hm)
  have hg : ContinuousOn (fun y => originalNativeColourDeck S i g (f y v))
      ((originalNativeAtlas S).domain i) :=
    (originalNativeColourDeck S i g).continuous.comp_continuousOn
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Model 4) ASDAdjoint.AdjointModel v).continuous.comp_continuousOn hs)
  apply eqOn_of_nativeOffAxis S i _ _ hf hg _ hx
  intro z
  exact (originalTensorNativeUncut_read S T hOrb i (originalNativeDeckPoint S i g z)
    (fun j => originalNativeDeck S i g (v j))).trans
      ((nativeRead_deck S T i g z v).trans
        (congrArg (originalNativeColourDeck S i g)
          (originalTensorNativeUncut_read S T hOrb i z v).symm))

theorem originalTensorNativeUncut_arrow_forward
    (a : OriginalNativeArrow S) (x : Model 4) (hx : x ∈ a.change.source) (v : Fin r → Model 4) :
    originalTensorNativeUncut S T hOrb a.targetChart (a.change x)
        (fun j => originalNativeArrowDerivative S a x (v j)) =
      a.linear x (originalTensorNativeUncut S T hOrb a.sourceChart x v) := by
  have ht := (originalTensorNativeUncut_smooth S T hT hOrb a.targetChart).continuousOn.comp
    a.smooth.continuousOn (fun y hy => a.target_subset (a.change.map_source hy))
  have hd : ContinuousOn (fun y => (originalNativeArrowDerivative S a y).toContinuousLinearMap)
      a.change.source := (nativeArrowJacobian_smooth (A := originalNativeAtlas S) a).continuousOn
  have hv : ContinuousOn (fun y => fun j => originalNativeArrowDerivative S a y (v j))
      a.change.source := continuousOn_pi.mpr (fun j => hd.clm_apply continuousOn_const)
  have hev : Continuous (fun p : (NativeOrdered 4 r ASDAdjoint.AdjointModel) × (Fin r → Model 4) => p.1 p.2) := by
    fun_prop
  have hf := hev.comp_continuousOn (ht.prodMk hv)
  have hl : ContinuousOn (fun y => (a.linear y).toContinuousLinearEquiv.toContinuousLinearMap)
      a.change.source := a.linear_smooth.continuousOn
  have hs := (originalTensorNativeUncut_smooth S T hT hOrb a.sourceChart).continuousOn.mono a.source_subset
  have he := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Model 4)
    ASDAdjoint.AdjointModel v).continuous.comp_continuousOn hs
  have hg := hl.clm_apply he
  have hh : Set.EqOn
      (fun y => originalTensorNativeUncut S T hOrb a.targetChart (a.change y)
        (fun j => originalNativeArrowDerivative S a y (v j)))
      (fun y => a.linear y (originalTensorNativeUncut S T hOrb a.sourceChart y v))
      (a.change.source ∩ originalNativeOffAxisSet S a.sourceChart) := by
    intro y hy
    let z : OriginalNativeOffAxis S a.sourceChart := ⟨y,hy.2⟩
    exact (originalTensorNativeUncut_read S T hOrb a.targetChart (originalNativeArrowPoint S a z hy.1)
      (fun j => originalNativeArrowDerivative S a y (v j))).trans
        ((nativeRead_arrow S T a z hy.1 v).trans
          (congrArg (a.linear y)
            (originalTensorNativeUncut_read S T hOrb a.sourceChart z v).symm))
  exact hh.of_subset_closure hf hg Set.inter_subset_left
    (originalNativeOpenSource_subset_closure_offAxis S a.sourceChart
      a.change.open_source a.source_subset) hx

/-- Every supplied coloured arrow and every deck action is satisfied on
the complete domains, by original physical transport and dense off-axis
extension. No globally positive atlas orientation is required. -/
theorem originalTensorNativeUncut_compatible
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) :
    NativeCompactCore.Compatible (originalNativeAtlas S)
      (fun i => NativeOrdered 4 r (OriginalNativeColour S i)) R.toNativeLinearTransport
      (originalTensorNativeUncut S T hOrb) := by
  constructor
  · intro i g x hx
    apply ContinuousMultilinearMap.ext
    intro v
    have h := originalTensorNativeUncut_deck_forward S T hT hOrb i g x hx
      (fun j => (originalNativeDeck S i g).symm (v j))
    have hr := R.deck_apply i g x hx (originalTensorNativeUncut S T hOrb i x) v
    have hv : (fun j => originalNativeDeck S i g ((originalNativeDeck S i g).symm (v j))) = v := by
      funext j
      exact (originalNativeDeck S i g).apply_symm_apply (v j)
    rw [hv] at h
    exact h.trans hr.symm
  · intro a x hx
    apply ContinuousMultilinearMap.ext
    intro v
    have h := originalTensorNativeUncut_arrow_forward S T hT hOrb a x hx
      (fun j => (originalNativeArrowDerivative S a x).symm (v j))
    have hr := R.overlap_apply a x hx (originalTensorNativeUncut S T hOrb a.sourceChart x) v
    have hv : (fun j => originalNativeArrowDerivative S a x
        ((originalNativeArrowDerivative S a x).symm (v j))) = v := by
      funext j
      exact (originalNativeArrowDerivative S a x).apply_symm_apply (v j)
    rw [hv] at h
    exact h.trans hr.symm

#print axioms originalTensorNativeUncut_deck_forward
#print axioms originalTensorNativeUncut_arrow_forward
#print axioms originalTensorNativeUncut_compatible
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
