import SC25SupportCechComparison

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open SC20Actual

abbrev subcomplexSupPair {X : SSet} (A B : X.Subcomplex) : SSetPair :=
  SSetPair.of (SSet.Subcomplex.homOfLE (show B ≤ A ⊔ B from le_sup_right))

def subcomplexSupExcision {X : SSet} (A B : X.Subcomplex) :
    A.interPair B ⟶ subcomplexSupPair A B :=
  SSetPair.homMk (SSet.Subcomplex.homOfLE inf_le_right)
    (SSet.Subcomplex.homOfLE le_sup_left) (by ext q s; rfl)

def subcomplexSupRelativeEquiv {X : SSet} (A B : X.Subcomplex) (n : ℕ) :
    (A.interPair B).RelativeSimplex n ≃ (subcomplexSupPair A B).RelativeSimplex n where
  toFun s := ⟨⟨s.val.val,Or.inl s.val.property⟩,by
    rintro ⟨t,ht⟩
    apply s.property
    have hv : t.val = s.val.val := congrArg Subtype.val ht
    refine ⟨⟨s.val.val,s.val.property,?_⟩,rfl⟩
    rw [← hv]
    exact t.property⟩
  invFun s := by
    have hn : s.val.val ∉ B.obj (Opposite.op ⦋n⦌) := by
      intro h
      exact s.property ⟨⟨s.val.val,h⟩,rfl⟩
    have ha : s.val.val ∈ A.obj (Opposite.op ⦋n⦌) := by
      rcases s.val.property with h | h
      · exact h
      · exact (hn h).elim
    exact ⟨⟨s.val.val,ha⟩,by
      rintro ⟨t,ht⟩
      apply hn
      have hv : t.val = s.val.val := congrArg Subtype.val ht
      rw [← hv]
      exact t.property.2⟩
  left_inv s := rfl
  right_inv s := rfl

theorem subcomplexSupExcision_isIso {X : SSet} (A B : X.Subcomplex) :
    IsIso (SSetPair.chainComplexMap (subcomplexSupExcision A B) rationalCoeff) :=
  SSetPair.isIso_chainComplexMap_of_relativeSimplex_equiv
    (subcomplexSupExcision A B) rationalCoeff (subcomplexSupRelativeEquiv A B)
    (fun _ _ => rfl)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
