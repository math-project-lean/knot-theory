import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
Algebraic five-term chase used inside PD10. The application to the original
signed singular Mayer–Vietoris rows is a separate obligation; this module
alone does not assert global cap duality.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
universe uR u0 u1 u2 u3 u4 v0 v1 v2 v3 v4
variable {R : Type uR} [Ring R]
variable {A0 : Type u0} {A1 : Type u1} {A2 : Type u2} {A3 : Type u3} {A4 : Type u4}
variable {B0 : Type v0} {B1 : Type v1} {B2 : Type v2} {B3 : Type v3} {B4 : Type v4}
variable [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup A2] [Module R A2] [AddCommGroup A3] [Module R A3]
  [AddCommGroup A4] [Module R A4]
variable [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup B2] [Module R B2] [AddCommGroup B3] [Module R B3]
  [AddCommGroup B4] [Module R B4]

/-- Elementwise exactness, retaining the actual maps rather than selecting
isomorphic substitute spaces. -/
def ExactAt {X Y Z : Type*} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) : Prop :=
  ∀ y, g y = 0 ↔ ∃ x, f x = y

theorem five_term_bijective
    (a01 : A0 →ₗ[R] A1) (a12 : A1 →ₗ[R] A2)
    (a23 : A2 →ₗ[R] A3) (a34 : A3 →ₗ[R] A4)
    (b01 : B0 →ₗ[R] B1) (b12 : B1 →ₗ[R] B2)
    (b23 : B2 →ₗ[R] B3) (b34 : B3 →ₗ[R] B4)
    (d0 : A0 →ₗ[R] B0) (d1 : A1 →ₗ[R] B1)
    (d2 : A2 →ₗ[R] B2) (d3 : A3 →ₗ[R] B3) (d4 : A4 →ₗ[R] B4)
    (eA1 : ExactAt a01 a12) (eA2 : ExactAt a12 a23) (eA3 : ExactAt a23 a34)
    (eB1 : ExactAt b01 b12) (eB2 : ExactAt b12 b23) (eB3 : ExactAt b23 b34)
    (comm0 : ∀ x, d1 (a01 x) = b01 (d0 x))
    (comm1 : ∀ x, d2 (a12 x) = b12 (d1 x))
    (comm2 : ∀ x, d3 (a23 x) = b23 (d2 x))
    (comm3 : ∀ x, d4 (a34 x) = b34 (d3 x))
    (onto0 : Function.Surjective d0) (bij1 : Function.Bijective d1)
    (bij3 : Function.Bijective d3) (inj4 : Function.Injective d4) :
    Function.Bijective d2 := by
  have hz : ∀ x, d2 x = 0 → x = 0 := by
    intro x hx
    have ax : a23 x = 0 := by
      apply bij3.1
      rw [comm2, hx, map_zero, map_zero]
    obtain ⟨y,hy⟩ := (eA2 x).1 ax
    have byzero : b12 (d1 y) = 0 := by rw [← comm1, hy, hx]
    obtain ⟨z,hz⟩ := (eB1 (d1 y)).1 byzero
    obtain ⟨w,hw⟩ := onto0 z
    have yw : y = a01 w := by
      apply bij1.1
      rw [comm0, hw, hz]
    rw [← hy, yw]
    exact (eA1 (a01 w)).2 ⟨w,rfl⟩
  refine ⟨?_,?_⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub,h,sub_self]
  · intro y
    obtain ⟨z,hz⟩ := bij3.2 (b23 y)
    have az : a34 z = 0 := by
      apply inj4
      rw [comm3,hz,map_zero]
      exact (eB3 (b23 y)).2 ⟨y,rfl⟩
    obtain ⟨x,hx⟩ := (eA3 z).1 az
    have byzero : b23 (y-d2 x) = 0 := by
      rw [map_sub,← comm2,hx,hz,sub_self]
    obtain ⟨w,hw⟩ := (eB2 (y-d2 x)).1 byzero
    obtain ⟨v,hv⟩ := bij1.2 w
    refine ⟨x+a12 v,?_⟩
    rw [map_add,comm1,hv,hw]
    rw [add_comm, sub_add_cancel]

/-- The inverse is on the unchanged middle carriers, and both inverse
identities follow from the actual middle-map bijection. -/
def fiveTermEquiv
    (f : A2 →ₗ[R] B2) (bij : Function.Bijective f) : A2 ≃ₗ[R] B2 :=
  LinearEquiv.ofBijective f bij

@[simp] theorem fiveTermEquiv_apply
    (f : A2 →ₗ[R] B2) (bij : Function.Bijective f) (x : A2) :
    fiveTermEquiv f bij x = f x := rfl

@[simp] theorem fiveTermEquiv_left_inverse
    (f : A2 →ₗ[R] B2) (bij : Function.Bijective f) (x : A2) :
    (fiveTermEquiv f bij).symm (f x) = x :=
  (fiveTermEquiv f bij).symm_apply_apply x

@[simp] theorem fiveTermEquiv_right_inverse
    (f : A2 →ₗ[R] B2) (bij : Function.Bijective f) (y : B2) :
    f ((fiveTermEquiv f bij).symm y) = y :=
  (fiveTermEquiv f bij).apply_symm_apply y

#print axioms five_term_bijective
#print axioms fiveTermEquiv_left_inverse
#print axioms fiveTermEquiv_right_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
