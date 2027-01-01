import Mathlib.Algebra.Module.LinearMap.Prod

/-! Two local mixed identities and four diagonal identities force the
remaining mixed identities. The actual geometric file supplies all six
component laws using the original native branch maps. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
namespace KnotHolonomy.P043RotationTwoBlockAlgebra
universe u v w a k
variable {R : Type k} [Ring R]
  {A : Type u} {B : Type v} {C : Type w} {D : Type a}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  (Cf : A→ₗ[R]C) (Cg : B→ₗ[R]C) (Af : C→ₗ[R]A) (Bg : C→ₗ[R]B)
  (G : A→ₗ[R]D) (F : B→ₗ[R]D) (Gi : D→ₗ[R]A) (Fi : D→ₗ[R]B)

theorem compact_test_injective (hC : ∀c,Cf (Af c)+Cg (Bg c)=c) :
    Function.Injective (fun c=>(Af c,Bg c)) := by
  intro c c' he
  have ha : Af c=Af c' := congrArg Prod.fst he
  have hb : Bg c=Bg c' := congrArg Prod.snd he
  calc
    c=Cf (Af c)+Cg (Bg c) := (hC c).symm
    _=Cf (Af c')+Cg (Bg c') := by rw [ha,hb]
    _=c' := hC c'

theorem cylinder_test_injective (hD : ∀d,G (Gi d)+F (Fi d)=d) :
    Function.Injective (fun d=>(Gi d,Fi d)) := by
  intro d d' he
  have ha : Gi d=Gi d' := congrArg Prod.fst he
  have hb : Fi d=Fi d' := congrArg Prod.snd he
  calc
    d=G (Gi d)+F (Fi d) := (hD d).symm
    _=G (Gi d')+F (Fi d') := by rw [ha,hb]
    _=d' := hD d'

variable (hA : ∀a,Af (Cf a)+Gi (G a)=a)
  (hB : ∀b,Bg (Cg b)+Fi (F b)=b)
  (hC : ∀c,Cf (Af c)+Cg (Bg c)=c)
  (hD : ∀d,G (Gi d)+F (Fi d)=d)
  (hcap : ∀a,Bg (Cf a)=Fi (G a))
  (horiginal : ∀b,Af (Cg b)=Gi (F b))

include hA hB hC hD hcap horiginal in
theorem compact_from_cylinder (d : D) : Cf (Gi d)=Cg (Fi d) := by
  apply compact_test_injective Cf Cg Af Bg hC
  apply Prod.ext
  · have ha := hA (Gi d)
    have hd := congrArg Gi (hD d)
    rw [map_add] at hd
    have he : Af (Cf (Gi d))=Gi (F (Fi d)) :=
      add_right_cancel (ha.trans (hd.symm.trans (add_comm _ _)))
    exact he.trans (horiginal (Fi d)).symm
  · have hd := congrArg Fi (hD d)
    rw [map_add] at hd
    have hb := hB (Fi d)
    have he : Fi (G (Gi d))=Bg (Cg (Fi d)) := add_right_cancel (hd.trans hb.symm)
    exact (hcap (Gi d)).trans he

include hA hB hC hD hcap horiginal in
theorem cylinder_from_compact (c : C) : G (Af c)=F (Bg c) := by
  apply cylinder_test_injective G F Gi Fi hD
  apply Prod.ext
  · have ha := hA (Af c)
    have hc := congrArg Af (hC c)
    rw [map_add] at hc
    have he : Gi (G (Af c))=Af (Cg (Bg c)) := add_left_cancel (ha.trans hc.symm)
    exact he.trans (horiginal (Bg c))
  · have hc := congrArg Bg (hC c)
    rw [map_add] at hc
    have hb := hB (Bg c)
    have he : Bg (Cf (Af c))=Fi (F (Bg c)) :=
      add_right_cancel (hc.trans (hb.symm.trans (add_comm _ _)))
    exact (hcap (Af c)).symm.trans he

#print axioms compact_from_cylinder
#print axioms cylinder_from_compact
end KnotHolonomy.P043RotationTwoBlockAlgebra
