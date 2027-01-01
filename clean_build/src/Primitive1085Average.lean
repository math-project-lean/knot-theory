import Primitive1085Orbit
noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace GC10Primitive1085
noncomputable def average {X:Type*} [TopologicalSpace X]
 (C:Chart X) (f:E→ℝ) (y:E) : ℝ :=
 let :NeZero C.order:=⟨C.order_pos.ne'⟩
 (∑a:ZMod C.order,f (C.deck a y))/(C.order:ℝ)

theorem average_invariant {X:Type*} [TopologicalSpace X]
 (C:Chart X) (f:E→ℝ) (b:ZMod C.order) (y:E) (hy:y∈C.domain) :
 average C f (C.deck b y)=average C f y :=by
 let :NeZero C.order:=⟨C.order_pos.ne'⟩
 have sums:(∑a:ZMod C.order,f (C.deck a (C.deck b y)))=(∑a:ZMod C.order,f (C.deck a y)):=by
  have eq:∀a:ZMod C.order,f (C.deck a (C.deck b y))=f (C.deck (a+b) y):=by
   intro a
   rw [C.deck_add a b y hy]
  simp_rw [eq]
  classical
  refine Finset.sum_bij (fun a _=>a+b) (fun _ _=>Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ c _ h
    exact add_right_cancel h
  · intro c _
    exact ⟨c-b,Finset.mem_univ _,sub_add_cancel c b⟩
  · intro a _
    rfl
 exact congrArg (fun v:ℝ=>v/(C.order:ℝ)) sums

theorem average_one {X:Type*} [TopologicalSpace X]
 (C:Chart X) (f:E→ℝ) (y:E)
 (hf:∀a:ZMod C.order,f (C.deck a y)=1) : average C f y=1 :=by
 let :NeZero C.order:=⟨C.order_pos.ne'⟩
 unfold average
 simp only [hf,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
 exact div_self (Nat.cast_ne_zero.mpr C.order_pos.ne')
end GC10Primitive1085
