import KnotHolonomy.ContractRevision20261109.SourceSimplyConnectedCoverSheets

/-! The literal union of the covering sheets is homeomorphic to the
discrete actual fibre times the SAME simply connected parameter space. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCoverSheetHomeomorph
open SourceSimplyConnectedCoverSheets
variable {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]
variable {p : E → X} (hp : IsCoveringMap p) [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
variable (f : C(A,X)) (a₀ : A)

def coveringSheetParameter : C((p ⁻¹' {f a₀}) × A,E) where
  toFun q := coveringSheet hp f a₀ q.1 q.2
  continuous_toFun := by
    letI : DiscreteTopology (p ⁻¹' {f a₀}) := (hp (f a₀)).discreteTopology_fiber
    exact continuous_prod_of_discrete_left.mpr fun e => (coveringSheet hp f a₀ e).continuous

theorem coveringSheetParameter_projection (q : (p ⁻¹' {f a₀}) × A) :
    p (coveringSheetParameter hp f a₀ q)=f q.2 :=
  congrFun (coveringSheet_projection hp f a₀ q.1) q.2

theorem coveringSheetParameter_injective (hf : Injective f) :
    Injective (coveringSheetParameter hp f a₀) := by
  rintro ⟨e,a⟩ ⟨b,c⟩ he
  have hac : a=c := hf (by
    exact (coveringSheetParameter_projection hp f a₀ (e,a)).symm.trans
      ((congrArg p he).trans (coveringSheetParameter_projection hp f a₀ (b,c))))
  subst c
  have heb : e=b := coveringSheetFiber_injective hp f a₀ a (Subtype.ext he)
  exact Prod.ext heb rfl

theorem coveringSheetParameter_image (U : Set ((p ⁻¹' {f a₀}) × A)) :
    coveringSheetParameter hp f a₀ '' U =
      ⋃ e : p ⁻¹' {f a₀}, coveringSheet hp f a₀ e '' ((fun a => (e,a)) ⁻¹' U) := by
  ext z
  constructor
  · rintro ⟨⟨e,a⟩,ha,hz⟩
    exact mem_iUnion.mpr ⟨e,a,ha,hz⟩
  · intro hz
    obtain ⟨e,a,ha,hz⟩ := mem_iUnion.mp hz
    exact ⟨(e,a),ha,hz⟩

theorem coveringSheetParameter_isOpenMap (hf : IsOpenEmbedding f) :
    IsOpenMap (coveringSheetParameter hp f a₀) := by
  intro U hU
  rw [coveringSheetParameter_image]
  exact isOpen_iUnion fun e => (coveringSheet_isOpenEmbedding hp f a₀ hf e).isOpenMap _
    (hU.preimage (continuous_const.prodMk continuous_id))

theorem coveringSheetParameter_isOpenEmbedding (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (coveringSheetParameter hp f a₀) :=
  .of_continuous_injective_isOpenMap (coveringSheetParameter hp f a₀).continuous
    (coveringSheetParameter_injective hp f a₀ hf.injective)
    (coveringSheetParameter_isOpenMap hp f a₀ hf)

theorem coveringSheetParameter_range :
    range (coveringSheetParameter hp f a₀)=p ⁻¹' range f := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.2,(coveringSheetParameter_projection hp f a₀ q).symm⟩
  · rintro ⟨a,ha⟩
    obtain ⟨e,he⟩ := coveringSheetFiber_surjective hp f a₀ a (⟨z,ha.symm⟩ : p ⁻¹' {f a})
    exact ⟨(e,a),congrArg Subtype.val he⟩

def coveringSheetsHomeomorph (hf : IsOpenEmbedding f) :
    (p ⁻¹' {f a₀}) × A ≃ₜ p ⁻¹' range f :=
  (coveringSheetParameter_isOpenEmbedding hp f a₀ hf).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (coveringSheetParameter_range hp f a₀))

theorem coveringSheetsHomeomorph_value (hf : IsOpenEmbedding f)
    (q : (p ⁻¹' {f a₀}) × A) :
    (coveringSheetsHomeomorph hp f a₀ hf q).val=coveringSheet hp f a₀ q.1 q.2 := rfl

#print axioms coveringSheetParameter_isOpenEmbedding
#print axioms coveringSheetsHomeomorph
end KnotHolonomy.ContractRevision20261109.SourceCoverSheetHomeomorph
