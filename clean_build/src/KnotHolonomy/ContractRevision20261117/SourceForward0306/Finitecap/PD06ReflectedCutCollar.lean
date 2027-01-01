import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualNegativeContraction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualClosedCutSquare
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 GC01
variable {X : Type} [TopologicalSpace X] (B : Set X)
def reflectedRegion (V : Set (GC01.Double B)) : Set (GC01.Double B) := reflection B ⁻¹' V
private theorem reflection_in_region (V : Set (GC01.Double B)) (z : V) : reflection B z.val ∈ reflectedRegion B V := by
  change reflection B (reflection B z.val) ∈ V
  rw [reflection_involutive];exact z.property
def reflectWindow (V : Set (GC01.Double B)) : reflectedRegion B V ≃ₜ V where
  toFun z := ⟨reflection B z.val,z.property⟩
  invFun z := ⟨reflection B z.val,reflection_in_region B V z⟩
  left_inv z := Subtype.ext (reflection_involutive B z.val)
  right_inv z := Subtype.ext (reflection_involutive B z.val)
  continuous_toFun := ((reflection_continuous B).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((reflection_continuous B).comp continuous_subtype_val).subtype_mk _
theorem refl_in_neg (z : GC01.Double B) : reflection B z ∈ range (inclusion B false) ↔ z ∈ range (inclusion B true) := by
  constructor
  · rintro ⟨a,h⟩;exact ⟨a,(show inclusion B true a = reflection B (inclusion B false a) from rfl).trans ((congrArg (reflection B) h).trans (reflection_involutive B z))⟩
  · rintro ⟨a,rfl⟩;exact ⟨a,rfl⟩
theorem reflectedContraction (U : Set X) (hB : B ⊆ U) (Vop : IsOpen (enlargedNegative B U))
    (cov : interior (range (inclusion B true)) ∪ enlargedNegative B U = univ)
    (K : C(ScaleTime × U,U))
    (L : C(ScaleTime × enlargedNegative B U,enlargedNegative B U))
    (l0 : ∀ y,L (scaleTimeZero,y) = y)
    (l1 : ∀ y,(L (scaleTimeOne,y)).val ∈ range (inclusion B false))
    (lf : ∀ t y,y.val ∈ range (inclusion B false) → L (t,y) = y)
    (read : ∀ t (u : U), (L (t,⟨inclusion B true u.val,Or.inr ⟨u.val,u.property,rfl⟩⟩)).val = inclusion B true (K (t,u)).val)
    (C : Set (GC01.Double B)) :
    let V := reflectedRegion B (enlargedNegative B U)
    let F := range (inclusion B true)
    let N := range (inclusion B false)
    F ⊆ V ∧ interior V ∪ interior (N ∪ Cᶜ) = univ ∧
      ∃ T : C(ScaleTime × V,V), (∀ y,T (scaleTimeZero,y) = y) ∧ (∀ y,(T (scaleTimeOne,y)).val ∈ F) ∧
      (∀ t y,y.val ∈ F → T (t,y) = y) ∧ (∀ t y,y.val ∈ N ∪ Cᶜ → (T (t,y)).val ∈ N ∪ Cᶜ) := by
  let V := enlargedNegative B U
  let e := reflectWindow B V
  let T : C(ScaleTime × reflectedRegion B V,reflectedRegion B V) :=
    ⟨fun z => e.symm (L (z.1,e z.2)),by fun_prop⟩
  have Fsub : range (inclusion B true) ⊆ reflectedRegion B V := by
    rintro q ⟨a,rfl⟩;exact Or.inl ⟨a,rfl⟩
  have op : IsOpen (reflectedRegion B V) := Vop.preimage (reflection_continuous B)
  have cv : interior (reflectedRegion B V) ∪ interior (range (inclusion B false) ∪ Cᶜ) = univ := by
    rw [op.interior_eq];apply eq_univ_of_forall;intro z
    have h : reflection B z ∈ interior (range (inclusion B true)) ∪ V := cov ▸ mem_univ _
    rcases h with h|h
    · right
      let O := reflection B ⁻¹' interior (range (inclusion B true))
      have sub : O ⊆ range (inclusion B false) ∪ Cᶜ := by
        intro a ha;left
        rcases interior_subset ha with ⟨v,hv⟩
        exact ⟨v,(show inclusion B false v = reflection B (inclusion B true v) from rfl).trans ((congrArg (reflection B) hv).trans (reflection_involutive B a))⟩
      exact interior_maximal sub (isOpen_interior.preimage (reflection_continuous B)) h
    · exact Or.inl h
  refine ⟨Fsub,cv,T,fun y => ?_,fun y => ?_,fun t y h => ?_,?_⟩
  · change e.symm (L (scaleTimeZero,e y)) = y;rw [l0,e.symm_apply_apply]
  · apply (refl_in_neg B _).mp
    change reflection B (reflection B (L (scaleTimeOne,e y)).val) ∈ _
    rw [reflection_involutive];exact l1 _
  · change e.symm (L (t,e y)) = y
    rw [lf _ _ ((refl_in_neg B y.val).mpr h),e.symm_apply_apply]
  · intro t y hy
    by_cases pos : y.val ∈ range (inclusion B true)
    · change (e.symm (L (t,e y))).val ∈ _
      rw [lf _ _ ((refl_in_neg B y.val).mpr pos),e.symm_apply_apply];exact hy
    · obtain ⟨side,a,ha⟩ := every_point_on_original_copy B y.val
      cases side
      · have rr : (e y).val = inclusion B true a := (congrArg (reflection B) ha).symm
        have yy := (e y).property;rw [rr] at yy
        let u : U := ⟨a,(enlargedNegative_true B U hB a).mp yy⟩
        have eq : e y = ⟨inclusion B true u.val,Or.inr ⟨u.val,u.property,rfl⟩⟩ := Subtype.ext rr
        change reflection B (L (t,e y)).val ∈ _
        rw [eq,read];exact Or.inl ⟨_,rfl⟩
      · exact (pos ⟨a,ha⟩).elim
#print axioms reflectedContraction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
