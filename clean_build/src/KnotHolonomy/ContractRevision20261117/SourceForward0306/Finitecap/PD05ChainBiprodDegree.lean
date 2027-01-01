import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05NativePairLES
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
abbrev QC := ChainComplex (ModuleCat.{0} ℚ) ℕ
variable (B C : QC) (n : ℕ)
abbrev degreeFst := (biprod.fst : B ⊞ C ⟶ B).f n
abbrev degreeSnd := (biprod.snd : B ⊞ C ⟶ C).f n
abbrev degreeInl := (biprod.inl : B ⟶ B ⊞ C).f n
abbrev degreeInr := (biprod.inr : C ⟶ B ⊞ C).f n

def degreePair : ((B ⊞ C).X n) →ₗ[ℚ] (B.X n) × (C.X n) :=
  (degreeFst B C n).hom.prod (degreeSnd B C n).hom

def degreeUnpair : (B.X n) × (C.X n) →ₗ[ℚ] ((B ⊞ C).X n) :=
  (degreeInl B C n).hom.coprod (degreeInr B C n).hom

theorem degreePair_inl (y : B.X n) : degreePair B C n ((degreeInl B C n).hom y) = (y,0) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom
      (congrArg (fun t : B ⟶ B => t.f n) (biprod.inl_fst (X:=B) (Y:=C))) y
  · exact ConcreteCategory.congr_hom
      (congrArg (fun t : B ⟶ C => t.f n) (biprod.inl_snd (X:=B) (Y:=C))) y

theorem degreePair_inr (z : C.X n) : degreePair B C n ((degreeInr B C n).hom z) = (0,z) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom
      (congrArg (fun t : C ⟶ B => t.f n) (biprod.inr_fst (X:=B) (Y:=C))) z
  · exact ConcreteCategory.congr_hom
      (congrArg (fun t : C ⟶ C => t.f n) (biprod.inr_snd (X:=B) (Y:=C))) z

theorem degreePair_unpair (w : (B.X n) × (C.X n)) :
    degreePair B C n (degreeUnpair B C n w) = w := by
  change degreePair B C n ((degreeInl B C n).hom w.1 + (degreeInr B C n).hom w.2) = w
  rw [map_add,degreePair_inl,degreePair_inr]
  exact Prod.ext (add_zero _) (zero_add _)

theorem degreeUnpair_pair (w : (B ⊞ C).X n) :
    degreeUnpair B C n (degreePair B C n w) = w := by
  exact ConcreteCategory.congr_hom
    (congrArg (fun t : B ⊞ C ⟶ B ⊞ C => t.f n) biprod.total) w

def degreePairIso : ((B ⊞ C).X n) ≃ₗ[ℚ] (B.X n) × (C.X n) :=
  LinearEquiv.ofLinearMap (degreePair B C n) (degreeUnpair B C n)
    (LinearMap.ext (degreePair_unpair B C n)) (LinearMap.ext (degreeUnpair_pair B C n))

theorem degreePair_lift {A : QC} (a : A ⟶ B) (b : A ⟶ C) (p : A.X n) :
    degreePair B C n (((biprod.lift a b).f n).hom p) = ((a.f n).hom p,(b.f n).hom p) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom
      (congrArg (fun t : A ⟶ B => t.f n) (biprod.lift_fst a b)) p
  · exact ConcreteCategory.congr_hom
      (congrArg (fun t : A ⟶ C => t.f n) (biprod.lift_snd a b)) p

theorem degreeDesc_unpair {D : QC} (u : B ⟶ D) (v : C ⟶ D) (w : (B.X n) × (C.X n)) :
    ((biprod.desc u v).f n).hom (degreeUnpair B C n w) =
      (u.f n).hom w.1 + (v.f n).hom w.2 := by
  change ((biprod.desc u v).f n).hom ((degreeInl B C n).hom w.1 + (degreeInr B C n).hom w.2) = _
  rw [map_add]
  exact congrArg₂ (· + ·)
    (ConcreteCategory.congr_hom (congrArg (fun t : B ⟶ D => t.f n) (biprod.inl_desc u v)) w.1)
    (ConcreteCategory.congr_hom (congrArg (fun t : C ⟶ D => t.f n) (biprod.inr_desc u v)) w.2)

#print axioms degreePairIso
#print axioms degreePair_lift
#print axioms degreeDesc_unpair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
