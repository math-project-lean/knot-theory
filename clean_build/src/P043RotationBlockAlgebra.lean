import Mathlib.Algebra.Module.LinearMap.Prod
import Mathlib.Tactic.Abel

/-! Finite additive algebra for the three actual source components. The
geometric file supplies every component equation by its concrete proof. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
namespace KnotHolonomy.P043RotationBlockAlgebra
universe u v w a b c k
variable {R : Type k} [Ring R]
  {A : Type u} {C : Type v} {Bi : Type w} {Bo : Type a} {Di : Type b} {Do : Type c}
  [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
  [AddCommGroup Bi] [Module R Bi] [AddCommGroup Bo] [Module R Bo]
  [AddCommGroup Di] [Module R Di] [AddCommGroup Do] [Module R Do]
  (Cf : A→ₗ[R]C) (Cg : (Bi×Bo)→ₗ[R]C) (Af : C→ₗ[R]A)
  (Gi : A→ₗ[R]Di) (Go : A→ₗ[R]Do) (Ai : Di→ₗ[R]A) (Ao : Do→ₗ[R]A)
  (Fi : Bi→ₗ[R]Di) (Fo : Bo→ₗ[R]Do) (Pi : Di→ₗ[R]Bi) (Po : Do→ₗ[R]Bo)
  (Bc : C→ₗ[R]Bi) (Oc : C→ₗ[R]Bo)

theorem minus_original (a : A) (bi : Bi) (bo : Bo)
    (hdiag : Af (Cf a)+(Ai (Gi a)+Ao (Go a))=a)
    (hmix : Af (Cg (bi,bo))=Ai (Fi bi)+Ao (Fo bo)) :
    Af (Cf a+Cg (bi,bo))-Ai (-Gi a+Fi bi)-Ao (-Go a+Fo bo)=a := by
  simp only [map_add,map_neg]
  rw [hmix]
  calc
    _=Af (Cf a)+(Ai (Gi a)+Ao (Go a)) := by abel
    _=a := hdiag

theorem minus_incoming (a : A) (bi : Bi) (bo : Bo)
    (hdiag : Bc (Cg (bi,bo))+Pi (Fi bi)=bi)
    (hmix : Bc (Cf a)=Pi (Gi a)) :
    Bc (Cf a+Cg (bi,bo))+Pi (-Gi a+Fi bi)=bi := by
  simp only [map_add,map_neg]
  rw [hmix]
  calc
    _=Bc (Cg (bi,bo))+Pi (Fi bi) := by abel
    _=bi := hdiag

theorem minus_outgoing (a : A) (bi : Bi) (bo : Bo)
    (hdiag : Oc (Cg (bi,bo))+Po (Fo bo)=bo)
    (hmix : Oc (Cf a)=Po (Go a)) :
    Oc (Cf a+Cg (bi,bo))+Po (-Go a+Fo bo)=bo := by
  simp only [map_add,map_neg]
  rw [hmix]
  calc
    _=Oc (Cg (bi,bo))+Po (Fo bo) := by abel
    _=bo := hdiag

theorem plus_compact (c : C) (di : Di) (do_ : Do)
    (hdiag : Cf (Af c)+Cg (Bc c,Oc c)=c)
    (hmix : Cf (Ai di)+Cf (Ao do_)=Cg (Pi di,Po do_)) :
    Cf (Af c-Ai di-Ao do_)+Cg (Bc c+Pi di,Oc c+Po do_)=c := by
  have hpair : (Bc c+Pi di,Oc c+Po do_)=(Bc c,Oc c)+(Pi di,Po do_) := rfl
  rw [hpair,map_add,←hmix]
  simp only [map_sub]
  calc
    _=Cf (Af c)+Cg (Bc c,Oc c) := by abel
    _=c := hdiag

theorem plus_incoming (c : C) (di : Di) (do_ : Do)
    (hdiag : Gi (Ai di)+Fi (Pi di)=di)
    (hmix : Gi (Af c)=Fi (Bc c)) (hcross : Gi (Ao do_)=0) :
    -Gi (Af c-Ai di-Ao do_)+Fi (Bc c+Pi di)=di := by
  simp only [map_sub,map_add]
  rw [hmix,hcross]
  calc
    _=Gi (Ai di)+Fi (Pi di) := by abel
    _=di := hdiag

theorem plus_outgoing (c : C) (di : Di) (do_ : Do)
    (hdiag : Go (Ao do_)+Fo (Po do_)=do_)
    (hmix : Go (Af c)=Fo (Oc c)) (hcross : Go (Ai di)=0) :
    -Go (Af c-Ai di-Ao do_)+Fo (Oc c+Po do_)=do_ := by
  simp only [map_sub,map_add]
  rw [hmix,hcross]
  calc
    _=Go (Ao do_)+Fo (Po do_) := by abel
    _=do_ := hdiag

#print axioms minus_original
#print axioms plus_compact
end KnotHolonomy.P043RotationBlockAlgebra
