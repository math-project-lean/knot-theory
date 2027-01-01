import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualCollarContraction
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open GC01
variable {F : Type*} [TopologicalSpace F]

theorem closedDoubleCopy (B : Set F) (hc : IsClosed B) (s : Bool) :
    IsClosed (range (inclusion B s)) := by
  have he : (range (inclusion B s))ᶜ = inclusion B (!s) '' Bᶜ := by
    ext y
    obtain ⟨j,z,rfl⟩ := every_point_on_original_copy B y
    constructor
    · intro h
      have hne : s ≠ j := by rintro rfl; exact h ⟨z,rfl⟩
      have hz : z ∉ B := fun hb => h ⟨z,(inclusion_eq_iff B s j z z).mpr ⟨rfl,Or.inr hb⟩⟩
      exact ⟨z,hz,by cases s <;> cases j <;> simp_all⟩
    · rintro ⟨w,hw,he⟩ ⟨v,hv⟩
      have e := (inclusion_eq_iff B (!s) s w v).mp (he.trans hv.symm)
      rcases e.2 with h | h
      · cases s <;> cases h
      · exact hw h
  exact isOpen_compl_iff.mp (he ▸ inclusion_image_open B Bᶜ hc.isOpen_compl (Subset.rfl) (!s))

theorem pasteNegative (B U : Set F) (hc : IsClosed B) (hsub : B ⊆ U)
    (K : C(ScaleTime × U,U)) (h0 : ∀ u, K (scaleTimeZero,u) = u)
    (h1 : ∀ u, (K (scaleTimeOne,u)).val ∈ B)
    (hf : ∀ s u, u.val ∈ B → K (s,u) = u) :
    let V := enlargedNegative B U
    ∃ L : C(ScaleTime × V,V), (∀ y, L (scaleTimeZero,y) = y) ∧
    (∀ y, (L (scaleTimeOne,y)).val ∈ range (inclusion B false)) ∧
    (∀ s y, y.val ∈ range (inclusion B false) → L (s,y) = y) ∧
    ∀ (s : ScaleTime) (u : U), (L (s,⟨inclusion B true u.val,Or.inr ⟨u.val,u.property,rfl⟩⟩)).val =
      inclusion B true (K (s,u)).val := by
  classical
  let V := enlargedNegative B U
  let X := ScaleTime × V
  let pp : X → Double B := fun z => z.2.val
  have cpp : Continuous pp := continuous_subtype_val.comp continuous_snd
  let A := pp ⁻¹' range (inclusion B true)
  let N := pp ⁻¹' range (inclusion B false)
  have ca : IsClosed A := (closedDoubleCopy B hc true).preimage cpp
  have cn : IsClosed N := (closedDoubleCopy B hc false).preimage cpp
  have cov : A ∪ N = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨s,w,hw⟩ := every_point_on_original_copy B (pp z)
    cases s
    · exact Or.inr ⟨w,hw⟩
    · exact Or.inl ⟨w,hw⟩
  have projU (z : X) (hz : z ∈ A) : projection B (pp z) ∈ U := by
    obtain ⟨w,hw⟩ := hz
    have hy : pp z ∈ enlargedNegative B U := z.2.property
    rw [←hw] at hy ⊢
    exact (enlargedNegative_true B U hsub w).mp hy
  let k : X → Double B := fun z => if h : z ∈ A then
    inclusion B true (K (z.1,⟨projection B (pp z),projU z h⟩)).val else pp z
  have neg (z : X) (hz : z ∈ N) : k z = pp z := by
    dsimp only [k]
    split_ifs with h
    · obtain ⟨w,hw⟩ := h
      obtain ⟨v,hv⟩ := hz
      have hb := ((seam_eq_iff B w v).mp (hw.trans hv.symm)).2
      have hp : projection B (pp z) = w := by rw [←hw,projection_inclusion]
      rw [hf _ _ (hp ▸ hb)]
      exact (congrArg (inclusion B true) hp).trans hw
    · rfl
  have cneg : ContinuousOn k N := cpp.continuousOn.congr neg
  have cpos : ContinuousOn k A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let u : A → U := fun z => ⟨projection B (pp z.val),projU _ z.property⟩
    have cu : Continuous u := ((projection_continuous B).comp (cpp.comp continuous_subtype_val)).subtype_mk _
    have c := (inclusion_continuous B true).comp (continuous_subtype_val.comp
      (K.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk cu)))
    apply c.congr
    intro z
    change _ = dite (z.val ∈ A) _ _
    rw [dite_eq_left z.property]
    rfl
  have ck : Continuous k := continuousOn_univ.mp (cov ▸ cpos.union_of_isClosed cneg ca cn)
  have km (z : X) : k z ∈ V := by
    dsimp only [k]
    split_ifs with h
    · exact Or.inr ⟨_,(K _).property,rfl⟩
    · exact z.2.property
  let L : C(X,V) := ⟨fun z => ⟨k z,km z⟩,ck.subtype_mk _⟩
  have onPos (s : ScaleTime) (u : U) : (L (s,⟨inclusion B true u.val,Or.inr ⟨u.val,u.property,rfl⟩⟩)).val =
      inclusion B true (K (s,u)).val := by
    change dite _ _ _ = _
    rw [dite_eq_left (show (s,⟨inclusion B true u.val,Or.inr ⟨u.val,u.property,rfl⟩⟩) ∈ A from ⟨u.val,rfl⟩)]
    rfl
  have onNeg (s : ScaleTime) (y : V) (h : y.val ∈ range (inclusion B false)) : L (s,y) = y :=
    Subtype.ext (neg (s,y) h)
  refine ⟨L,?_,?_,onNeg,onPos⟩
  · rintro ⟨y,hy⟩
    rcases hy with hn | ⟨w,hw,rfl⟩
    · exact onNeg _ _ hn
    · apply Subtype.ext
      exact (onPos _ ⟨w,hw⟩).trans (congrArg (fun z : U => inclusion B true z.val) (h0 _))
  · rintro ⟨y,hy⟩
    rcases hy with hn | ⟨w,hw,rfl⟩
    · rw [onNeg _ _ hn]; exact hn
    · rw [onPos _ ⟨w,hw⟩]
      exact ⟨_,((seam_eq_iff B _ _).mpr ⟨rfl,h1 _⟩).symm⟩
#print axioms pasteNegative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
