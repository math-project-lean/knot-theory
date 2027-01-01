import P029FiniteFiltration

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace P029FiniteFiltration
universe u v
variable (X : ℕ → Type u) (Y : ℕ → Type v)
variable [∀q, AddCommGroup (X q)] [∀q, AddCommGroup (Y q)]
variable (dX : ∀q, X q →+ X (q+1)) (dY : ∀q, Y q →+ Y (q+1))
variable (f : ∀q, X q →+ Y q)

def productD : (∀q,X q) →+ (∀q,X q) where
  toFun a q := match q with
    | 0 => 0
    | q+1 => dX q (a q)
  map_zero' := by funext q; cases q <;> simp only [map_zero,Pi.zero_apply]
  map_add' a b := by funext q; cases q <;> simp only [map_add,Pi.add_apply,add_zero]

def productF : (∀q,X q) →+ (∀q,Y q) where
  toFun a q := f q (a q)
  map_zero' := by funext q; exact map_zero _
  map_add' a b := by funext q; exact map_add _ _ _

/-- Product version of the local mapping-cone exactness, including its lowest
component. The proof uses every original representative/primitive equation
from the local ComparisonWitness. -/
theorem product_cone_primitive
    (comm : ∀q a, dY q (f q a)=f (q+1) (dX q a))
    (h : ComparisonWitness X Y dX dY f)
    (a : ∀q,X q) (b : ∀q,Y q)
    (ha : productD X dX a=0)
    (hb : productD Y dY b=productF X Y f a) :
    ∃ (u : ∀q,X q) (v : ∀q,Y q),
      productD X dX u=a ∧ productF X Y f u-productD Y dY v=b := by
  have hax (q : ℕ) : dX q (a q)=0 := congrFun ha (q+1)
  have hby (q : ℕ) : dY q (b q)=f (q+1) (a (q+1)) := congrFun hb (q+1)
  have hzero : f 0 (a 0)=0 := (congrFun hb 0).symm
  have a0 : a 0=0 := h.kernel_zero (a 0) (hax 0) hzero
  obtain ⟨u0,hu0,hfu0⟩ := cone_primitive_zero X Y dX dY f comm h (a 1) (b 0) (hax 1) (hby 0)
  have hs : ∀q, ∃ (u : X (q+1)) (v : Y q),
      dX (q+1) u=a (q+2) ∧ b (q+1)-f (q+1) u=dY q v := by
    intro q
    exact cone_primitive_succ X Y dX dY f comm h q (a (q+2)) (b (q+1)) (hax (q+2)) (hby (q+1))
  choose us vs hus hvs using hs
  let u : ∀q,X q := fun q => match q with
    | 0 => u0
    | q+1 => us q
  let v : ∀q,Y q := fun q => -vs q
  refine ⟨u,v,?_,?_⟩
  · funext q
    cases q with
    | zero => exact a0.symm
    | succ q =>
      cases q with
      | zero => exact hu0
      | succ q => exact hus q
  · funext q
    cases q with
    | zero => change f 0 u0-0=b 0; rw [sub_zero,hfu0]
    | succ q =>
      change f (q+1) (us q)-dY q (-vs q)=b (q+1)
      rw [map_neg,sub_neg_eq_add,←hvs q]
      abel

end P029FiniteFiltration
