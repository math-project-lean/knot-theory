import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DoubleOpenSubset
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- The literal double of an open part maps OPENLY into the original double,
including at the actual seam. This is proved on quotient representatives. -/
theorem doubleSubsetMap_isOpenMap {F : Type*} [TopologicalSpace F]
    (B U : Set F) (hU : IsOpen U) : IsOpenMap (doubleSubsetMap B U) := by
  have hid : IsOpenMap (id : Bool → Bool) := by
    intro s hs
    simpa only [image_id] using hs
  have hpair : IsOpenMap (doubleSubsetPairInclusion U) := hid.prodMap hU.isOpenMap_subtype_val
  intro V hV
  change IsOpen ((Quotient.mk (doubleSetoid B)) ⁻¹' (doubleSubsetMap B U '' V))
  rw [doubleSubsetMap_preimage_image]
  exact hpair _ hV

def homeomorphRangeOfOpenInjection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hc : Continuous f) (hi : Injective f) (ho : IsOpenMap f) : X ≃ₜ range f := by
  let g : X → range f := fun x => ⟨f x,⟨x,rfl⟩⟩
  have hgc : Continuous g := hc.subtype_mk _
  have hgi : Injective g := fun x y h => hi (congrArg Subtype.val h)
  have hgs : Surjective g := by
    rintro ⟨y,x,hxy⟩
    exact ⟨x,Subtype.ext hxy⟩
  have hgo : IsOpenMap g := by
    intro V hV
    have he : g '' V = Subtype.val ⁻¹' (f '' V) := by
      ext y
      constructor
      · rintro ⟨x,hx,hxy⟩
        exact ⟨x,hx,congrArg Subtype.val hxy⟩
      · rintro ⟨x,hx,hxy⟩
        exact ⟨x,hx,Subtype.ext hxy⟩
    rw [he]
    exact (ho V hV).preimage continuous_subtype_val
  have hq := hgo.isQuotientMap hgc hgs
  let e := Equiv.ofBijective g ⟨hgi,hgs⟩
  refine { toEquiv := e, continuous_toFun := hgc, continuous_invFun := ?_ }
  apply hq.continuous_iff.mpr
  have he : (e.symm : range f → X) ∘ g = id := by
    funext x
    exact e.symm_apply_apply x
  change Continuous ((e.symm : range f → X) ∘ g)
  rw [he]
  exact continuous_id

/-- Actual open-collar localization homeomorphism of the literal double.
Its map is exactly the original subset inclusion on both copies. -/
def doubleOpenSubsetHomeomorph {F : Type*} [TopologicalSpace F]
    (B U : Set F) (hU : IsOpen U) :
    Double (subsetBoundary B U) ≃ₜ range (doubleSubsetMap B U) :=
  homeomorphRangeOfOpenInjection (doubleSubsetMap B U)
    (map_continuous (subsetBoundary B U) B Subtype.val (fun _ h => h) continuous_subtype_val)
    (doubleSubsetMap_injective B U) (doubleSubsetMap_isOpenMap B U hU)

theorem doubleOpenSubset_range_open {F : Type*} [TopologicalSpace F]
    (B U : Set F) (hU : IsOpen U) : IsOpen (range (doubleSubsetMap B U)) := by
  rw [doubleSubsetMap_range]
  exact hU.preimage (projection_continuous B)

theorem doubleOpenSubsetHomeomorph_readback {F : Type*} [TopologicalSpace F]
    (B U : Set F) (hU : IsOpen U) (z : Double (subsetBoundary B U)) :
    (doubleOpenSubsetHomeomorph B U hU z).val = doubleSubsetMap B U z := rfl

#print axioms doubleSubsetMap_isOpenMap
#print axioms doubleOpenSubsetHomeomorph
#print axioms doubleOpenSubset_range_open
#print axioms doubleOpenSubsetHomeomorph_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
