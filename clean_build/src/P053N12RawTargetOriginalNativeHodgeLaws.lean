import P053N12RawTargetOriginalNativeHodgeInvolution

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace KnotHolonomy.P036OriginalNativeHodgeLaws
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeOperator
open KnotHolonomy.P036OriginalNativeHodgeInvolution
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
variable (R : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 2)

/-- Pointwise extension is used only for algebraic transport. No
smoothness or finite norm is claimed for this auxiliary family. -/
def formExtension (p : ASDGeometry.Complement S.completion)
    (F : (TangentSpace (𝓡 4) p) [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle p) :
    ASDClosedGraph.TwoForm S.bundle := by
  classical
  exact fun q => if h : q = p then h.symm ▸ F else 0

@[simp] theorem formExtension_self (p : ASDGeometry.Complement S.completion)
    (F : (TangentSpace (𝓡 4) p) [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle p) :
    formExtension S p F p = F := by simp [formExtension]

theorem nativeFormAt_arrow (F : ASDClosedGraph.TwoForm S.bundle)
    (a : OriginalNativeArrow S) (z : OriginalNativeOffAxis S a.sourceChart)
    (hz : z.val ∈ a.change.source) :
    nativeFormAt S a.targetChart (originalNativeArrowPoint S a z hz)
        (F (originalNativePoint S a.targetChart (originalNativeArrowPoint S a z hz))) =
      R.overlap a z.val (nativeFormAt S a.sourceChart z (F (originalNativePoint S a.sourceChart z))) := by
  apply ContinuousAlternatingMap.ext
  intro v
  let D := originalNativeArrowDerivative S a z.val
  have h := nativeRead_arrow S (fun q => (F q).toContinuousMultilinearMap) a z hz
    (fun j => D.symm (v j))
  have hv : (fun j => D (D.symm (v j))) = v := by
    funext j
    exact D.apply_symm_apply (v j)
  change nativeRead S (fun q => (F q).toContinuousMultilinearMap) a.targetChart
    (originalNativeArrowPoint S a z hz) (fun j => D (D.symm (v j))) = _ at h
  rw [hv] at h
  have hr := R.overlap_apply a z.val hz
    (nativeFormAt S a.sourceChart z (F (originalNativePoint S a.sourceChart z))) v
  have hr' : (R.overlap a z.val
      (nativeFormAt S a.sourceChart z (F (originalNativePoint S a.sourceChart z)))) v =
      a.linear z.val (nativeFormAt S a.sourceChart z
        (F (originalNativePoint S a.sourceChart z)) (fun j => D.symm (v j))) := by
    simpa only [originalNativeAtlas, originalNativeAdjoint,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hr
  exact h.trans hr'.symm

theorem star_arrow_offAxis (hS : S.GeometryConditions)
    (a : OriginalNativeArrow S) (z : OriginalNativeOffAxis S a.sourceChart)
    (hz : z.val ∈ a.change.source)
    (T : NativeAlternating 4 2 ASDAdjoint.AdjointModel) :
    star S a.targetChart (a.change z.val) (R.overlap a z.val T) =
      R.overlap a z.val (star S a.sourceChart z.val T) := by
  let F := formExtension S (originalNativePoint S a.sourceChart z)
    (physicalFormOfNative S a.sourceChart z T)
  have hF : nativeFormAt S a.sourceChart z
      (F (originalNativePoint S a.sourceChart z)) = T := by
    dsimp only [F]
    rw [formExtension_self]
    exact nativeFormAt_physicalFormOfNative S a.sourceChart z T
  rw [← hF, ← nativeFormAt_arrow S R F a z hz]
  change star S a.targetChart (originalNativeArrowPoint S a z hz).val
    (nativeFormAt S a.targetChart (originalNativeArrowPoint S a z hz)
      (F (originalNativePoint S a.targetChart (originalNativeArrowPoint S a z hz)))) = _
  rw [star_actualHodge S hS, star_actualHodge S hS]
  exact nativeFormAt_arrow S R
    (fun q => ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)) a z hz

theorem nativeTangent_deck_value (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (z : OriginalNativeOffAxis S i) (v : Model 4) :
    originalNativeTangent S i (originalNativeDeckPoint S i g z)
      (originalNativeDeck S i g v) = originalNativeTangent S i z v := by
  cases i with
  | inr q => rfl
  | inl p =>
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective g
    let zs : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart :=
      ⟨z.val,z.property⟩
    let w := originalNativeDeckPoint S (Sum.inl p) (k : ZMod nu) z
    let ws : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart :=
      ⟨w.val,w.property⟩
    have hw : ws.val = ASDAdjoint.deckCoordinates nu k zs.val :=
      originalNativeDeckLinear_intCast nu k z.val
    have h := originalDeck_coverTangent S.bundle (S.atlas.charts p) k zs ws hw v
    simp only [originalComplementTangent_transport] at h
    change ASDAdjoint.coverTangent nu (S.atlas.charts p).chart ws
      (originalNativeDeckLinear nu (k : ZMod nu) v) =
      ASDAdjoint.coverTangent nu (S.atlas.charts p).chart zs v
    rw [originalNativeDeckLinear_intCast, ← originalDeckLinearMap_apply]
    exact h.symm

theorem nativeRead_deck {r : ℕ} (T : ASDAdjoint.CovariantTensor S.bundle r)
    (i : OriginalNativeChart S) (g : ZMod (originalNativeOrder S i))
    (z : OriginalNativeOffAxis S i) (v : Fin r → Model 4) :
    nativeRead S T i (originalNativeDeckPoint S i g z)
      (fun j => originalNativeDeck S i g (v j)) =
      originalNativeColourDeck S i g (nativeRead S T i z v) := by
  let w := originalNativeDeckPoint S i g z
  have hb := originalNativeDeckPoint_base S i g z
  have ht : (fun j => originalNativeTangent S i w (originalNativeDeck S i g (v j))) =
      (fun j => originalNativeTangent S i z (v j)) := by
    funext j
    exact nativeTangent_deck_value S i g z (v j)
  unfold nativeRead
  rw [ht]
  rw [← tensor_value_transport S T hb.symm]
  exact originalNativeColourDeck_actual S i g z
    (T (originalNativePoint S i z) (fun j => originalNativeTangent S i z (v j)))

theorem nativeFormAt_deck (F : ASDClosedGraph.TwoForm S.bundle)
    (i : OriginalNativeChart S) (g : ZMod (originalNativeOrder S i))
    (z : OriginalNativeOffAxis S i) :
    nativeFormAt S i (originalNativeDeckPoint S i g z)
        (F (originalNativePoint S i (originalNativeDeckPoint S i g z))) =
      R.deck i g z.val (nativeFormAt S i z (F (originalNativePoint S i z))) := by
  apply ContinuousAlternatingMap.ext
  intro v
  let D := originalNativeDeck S i g
  have h := nativeRead_deck S (fun q => (F q).toContinuousMultilinearMap) i g z
    (fun j => D.symm (v j))
  have hv : (fun j => D (D.symm (v j))) = v := by
    funext j
    exact D.apply_symm_apply (v j)
  change nativeRead S (fun q => (F q).toContinuousMultilinearMap) i
    (originalNativeDeckPoint S i g z) (fun j => D (D.symm (v j))) = _ at h
  rw [hv] at h
  have hr := R.deck_apply i g z.val z.property.1
    (nativeFormAt S i z (F (originalNativePoint S i z))) v
  have hr' : (R.deck i g z.val (nativeFormAt S i z (F (originalNativePoint S i z)))) v =
      originalNativeColourDeck S i g
        (nativeFormAt S i z (F (originalNativePoint S i z)) (fun j => D.symm (v j))) := by
    simpa only [originalNativeAtlas, originalNativeAdjoint,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hr
  exact h.trans hr'.symm

theorem star_deck_offAxis (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (g : ZMod (originalNativeOrder S i))
    (z : OriginalNativeOffAxis S i) (T : NativeAlternating 4 2 ASDAdjoint.AdjointModel) :
    star S i (originalNativeDeck S i g z.val) (R.deck i g z.val T) =
      R.deck i g z.val (star S i z.val T) := by
  let F := formExtension S (originalNativePoint S i z) (physicalFormOfNative S i z T)
  have hF : nativeFormAt S i z (F (originalNativePoint S i z)) = T := by
    dsimp only [F]
    rw [formExtension_self]
    exact nativeFormAt_physicalFormOfNative S i z T
  rw [← hF, ← nativeFormAt_deck S R F i g z]
  change star S i (originalNativeDeckPoint S i g z).val
    (nativeFormAt S i (originalNativeDeckPoint S i g z)
      (F (originalNativePoint S i (originalNativeDeckPoint S i g z)))) = _
  rw [star_actualHodge S hS, star_actualHodge S hS]
  exact nativeFormAt_deck S R
    (fun q => ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)) i g z

#print axioms nativeFormAt_arrow
#print axioms star_arrow_offAxis
#print axioms nativeTangent_deck_value
#print axioms nativeRead_deck
#print axioms star_deck_offAxis
end KnotHolonomy.P036OriginalNativeHodgeLaws
