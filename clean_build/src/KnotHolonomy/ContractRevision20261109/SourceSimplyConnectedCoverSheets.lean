import KnotHolonomy.ContractRevision20261109.SourceCoveringLoopCriterion

/-! Actual sections of a covering over a simply connected open parameter
space. Evaluation is a bijection of literal fibres at every point. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceSimplyConnectedCoverSheets
variable {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]
variable {p : E → X} (hp : IsCoveringMap p) [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
variable (f : C(A,X)) (a₀ : A)

def coveringSheet (e : p ⁻¹' {f a₀}) : C(A,E) :=
  (hp.existsUnique_continuousMap_lifts f a₀ e.val e.property).choose

theorem coveringSheet_base (e : p ⁻¹' {f a₀}) : coveringSheet hp f a₀ e a₀ = e.val :=
  (hp.existsUnique_continuousMap_lifts f a₀ e.val e.property).choose_spec.1.1

theorem coveringSheet_projection (e : p ⁻¹' {f a₀}) :
    p ∘ coveringSheet hp f a₀ e = f :=
  (hp.existsUnique_continuousMap_lifts f a₀ e.val e.property).choose_spec.1.2

theorem coveringSheet_unique (e : p ⁻¹' {f a₀}) (F : C(A,E))
    (hbase : F a₀=e.val) (hproj : p ∘ F=f) : F=coveringSheet hp f a₀ e :=
  (hp.existsUnique_continuousMap_lifts f a₀ e.val e.property).choose_spec.2 F ⟨hbase,hproj⟩

include hp in
theorem coveringLifts_eq_of_eval (F G : C(A,E)) (hF : p ∘ F=f) (hG : p ∘ G=f)
    (a : A) (h : F a=G a) : F=G := by
  have H := hp.existsUnique_continuousMap_lifts f a (F a) (congrFun hF a)
  exact (H.choose_spec.2 F ⟨rfl,hF⟩).trans (H.choose_spec.2 G ⟨h.symm,hG⟩).symm

def coveringSheetFiber (a : A) (e : p ⁻¹' {f a₀}) : p ⁻¹' {f a} :=
  ⟨coveringSheet hp f a₀ e a, congrFun (coveringSheet_projection hp f a₀ e) a⟩

theorem coveringSheetFiber_injective (a : A) : Injective (coveringSheetFiber hp f a₀ a) := by
  intro e₁ e₂ he
  have h := coveringLifts_eq_of_eval hp f (coveringSheet hp f a₀ e₁)
    (coveringSheet hp f a₀ e₂) (coveringSheet_projection hp f a₀ e₁)
    (coveringSheet_projection hp f a₀ e₂) a (congrArg Subtype.val he)
  apply Subtype.ext
  have hb := congrArg (fun F : C(A,E) => F a₀) h
  simpa only [coveringSheet_base] using hb

theorem coveringSheetFiber_surjective (a : A) : Surjective (coveringSheetFiber hp f a₀ a) := by
  intro e
  let H := hp.existsUnique_continuousMap_lifts f a e.val e.property
  let F : C(A,E) := H.choose
  have hbase : F a=e.val := H.choose_spec.1.1
  have hproj : p ∘ F=f := H.choose_spec.1.2
  let b : p ⁻¹' {f a₀} := ⟨F a₀,congrFun hproj a₀⟩
  have hb : F=coveringSheet hp f a₀ b := coveringSheet_unique hp f a₀ b F rfl hproj
  refine ⟨b,Subtype.ext ?_⟩
  change coveringSheet hp f a₀ b a=e.val
  rw [←hb]
  exact hbase

def coveringSheetFiberEquiv (a : A) : (p ⁻¹' {f a₀}) ≃ (p ⁻¹' {f a}) :=
  Equiv.ofBijective (coveringSheetFiber hp f a₀ a)
    ⟨coveringSheetFiber_injective hp f a₀ a,coveringSheetFiber_surjective hp f a₀ a⟩

theorem coveringSheet_isOpenEmbedding (hf : IsOpenEmbedding f) (e : p ⁻¹' {f a₀}) :
    IsOpenEmbedding (coveringSheet hp f a₀ e) :=
  hp.isLocalHomeomorph.isOpenEmbedding_of_comp
    ((coveringSheet_projection hp f a₀ e).symm ▸ hf) (coveringSheet hp f a₀ e).continuous

theorem coveringSheet_ranges_disjoint (hf : Injective f) (e b : p ⁻¹' {f a₀}) (heb : e≠b) :
    Disjoint (range (coveringSheet hp f a₀ e)) (range (coveringSheet hp f a₀ b)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨a,rfl⟩ ⟨c,hc⟩
  have hac : a=c := hf (by
    have ha := congrFun (coveringSheet_projection hp f a₀ e) a
    have hb := congrFun (coveringSheet_projection hp f a₀ b) c
    exact ha.symm.trans ((congrArg p hc).symm.trans hb))
  subst c
  exact heb (coveringSheetFiber_injective hp f a₀ a (Subtype.ext hc.symm))

theorem coveringSheet_ranges_union :
    (⋃ e : p ⁻¹' {f a₀}, range (coveringSheet hp f a₀ e))=p ⁻¹' range f := by
  ext z
  constructor
  · intro hz
    obtain ⟨e,a,rfl⟩ := Set.mem_iUnion.mp hz
    exact ⟨a,(congrFun (coveringSheet_projection hp f a₀ e) a).symm⟩
  · rintro ⟨a,ha⟩
    obtain ⟨e,he⟩ := coveringSheetFiber_surjective hp f a₀ a (⟨z,ha.symm⟩ : p ⁻¹' {f a})
    exact Set.mem_iUnion.mpr ⟨e,a,congrArg Subtype.val he⟩

#print axioms coveringSheetFiberEquiv
#print axioms coveringSheet_isOpenEmbedding
#print axioms coveringSheet_ranges_union
end KnotHolonomy.ContractRevision20261109.SourceSimplyConnectedCoverSheets
