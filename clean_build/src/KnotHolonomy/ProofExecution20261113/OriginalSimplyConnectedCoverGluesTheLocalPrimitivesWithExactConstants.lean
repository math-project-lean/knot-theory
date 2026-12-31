import KnotHolonomy.ProofExecution20261113.OriginalASDRelativePhysicalPairingAndSliceIndependence

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical _root_.Topology ContDiff InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

namespace KnotHolonomy.ProofExecution20261113.OriginalSimplyConnectedCoverGluesTheLocalPrimitivesWithExactConstants

universe u v w

theorem the_local_primitives_glue_uniquely_on_the_actual_simply_connected_cover :
  ∀ (X : Type u) [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (ι : Type v) (V : Type w) [AddCommGroup V]
    (U : ι → Set X) (f : ι → X → V),
    (∀ i, IsOpen (U i)) →
    (∀ x, ∃ i, x ∈ U i) →
    (∀ i j x, x ∈ U i → x ∈ U j →
      ∀ᶠ y in 𝓝 x, f i y - f j y = f i x - f j x) →
    ∀ (x₀ : X) (a : V),
      ∃! F : X → V, F x₀ = a ∧
        ∀ i x, x ∈ U i → ∀ᶠ y in 𝓝 x, F y - F x = f i y - f i x := by
  intro X _ _ _ ι V _ U f hOpen hCover hDiff x₀ a
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  let Z : FiberBundleCore ι X V :=
    { baseSet := U
      isOpen_baseSet := hOpen
      indexAt := fun x => (hCover x).choose
      mem_baseSet_at := fun x => (hCover x).choose_spec
      coordChange := fun i j x v => v + (f i x - f j x)
      coordChange_self := by
        intro i x _ v
        simp
      coordChange_comp := by
        intro i j k x _ v
        abel
      continuousOn_coordChange := by
        intro i j
        apply continuousOn_iff_continuous_domRestrict.mpr
        apply ((IsLocallyConstant.iff_eventually_eq _).mpr ?_).continuous
        let S := (U i ∩ U j) ×ˢ (univ : Set V)
        intro (z : S)
        have h₁ : Continuous (fun y : S => y.val.1) :=
          continuous_fst.comp continuous_subtype_val
        have h₂ : Continuous (fun y : S => y.val.2) :=
          continuous_snd.comp continuous_subtype_val
        have hBase := h₁.continuousAt (x := z) |>.preimage_mem_nhds
          (hDiff i j z.val.1 z.property.1.1 z.property.1.2)
        have hFiber := h₂.continuousAt (x := z) |>.preimage_mem_nhds
          ((isOpen_discrete {z.val.2}).mem_nhds rfl)
        filter_upwards [hBase, hFiber] with y hy hy'
        change f i y.val.1 - f j y.val.1 = f i z.val.1 - f j z.val.1 at hy
        change y.val.2 = z.val.2 at hy'
        change y.val.2 + (f i y.val.1 - f j y.val.1) =
          z.val.2 + (f i z.val.1 - f j z.val.1)
        rw [hy, hy'] }
  let z₀ : Z.TotalSpace := ⟨x₀, a - f (Z.indexAt x₀) x₀⟩
  have hZ : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  obtain ⟨s, ⟨hs₀, hs⟩, _⟩ :=
    hZ.existsUnique_continuousMap_lifts ⟨id, continuous_id⟩ x₀ z₀ rfl
  have hproj (x : X) : (s x).proj = x := congrFun hs x
  let fiberValue (z : Z.TotalSpace) : V := z.snd
  let F : X → V := fun x => fiberValue (s x) + f (Z.indexAt (s x).proj) (s x).proj
  have hF₀ : F x₀ = a := by
    change fiberValue (s x₀) + f (Z.indexAt (s x₀).proj) (s x₀).proj = a
    rw [hs₀]
    exact sub_add_cancel _ _
  have hChart (i : ι) (x : X) :
      F x = (Z.localTriv i (s x)).2 + f i x := by
    change fiberValue (s x) + f (Z.indexAt (s x).proj) (s x).proj =
      (fiberValue (s x) + (f (Z.indexAt (s x).proj) (s x).proj - f i (s x).proj)) +
        f i x
    rw [hproj x]
    abel
  have hF (i : ι) (x : X) (hx : x ∈ U i) :
      ∀ᶠ y in 𝓝 x, F y - F x = f i y - f i x := by
    let e := Z.localTriv i
    have hx' : s x ∈ e.source := by
      change (s x).proj ∈ U i
      rwa [hproj x]
    have he : ContinuousAt e (s x) :=
      e.continuousOn.continuousAt (e.open_source.mem_nhds hx')
    have he' : ContinuousAt (fun y : X => e (s y)) x :=
      he.comp (f := ⇑s) s.continuous.continuousAt
    have hGerm : ∀ᶠ y in 𝓝 x, (e (s y)).2 = (e (s x)).2 :=
      he'.snd.preimage_mem_nhds ((isOpen_discrete {(e (s x)).2}).mem_nhds rfl)
    filter_upwards [hGerm] with y hy
    change (Z.localTriv i (s y)).2 = (Z.localTriv i (s x)).2 at hy
    rw [hChart i y, hChart i x, hy]
    abel
  refine ⟨F, ⟨hF₀, hF⟩, ?_⟩
  intro G ⟨hG₀, hG⟩
  have hConst : IsLocallyConstant (fun x => G x - F x) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨i, hi⟩ := hCover x
    filter_upwards [hG i x hi, hF i x hi] with y hGy hFy
    calc
      G y - F y = (G y - G x) - (F y - F x) + (G x - F x) := by abel
      _ = G x - F x := by rw [hGy, hFy, sub_self, zero_add]
  funext x
  have hz : G x - F x = G x₀ - F x₀ := hConst.apply_eq_of_preconnectedSpace x x₀
  rw [hG₀, hF₀, sub_self] at hz
  exact sub_eq_zero.mp hz

end KnotHolonomy.ProofExecution20261113.OriginalSimplyConnectedCoverGluesTheLocalPrimitivesWithExactConstants
