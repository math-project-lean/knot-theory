import Primitive1085Average
noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace GC10Primitive1085
theorem average_smooth {X:Type*} [TopologicalSpace X]
 (C:Chart X) (f:E→ℝ) (hf:ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) :
 ContDiffOn ℝ ∞ (average C f) C.domain :=by
 let :NeZero C.order:=⟨C.order_pos.ne'⟩
 have sf:ContDiff ℝ ∞ f:=contMDiff_iff_contDiff.mp hf
 unfold average
 apply ContDiffOn.div_const
 apply ContDiffOn.sum
 intro a _
 exact sf.contDiffOn.comp (C.deck_smooth a) (fun y hy=>C.deck_mem a y hy)

theorem average_range {X:Type*} [TopologicalSpace X]
 (C:Chart X) (f:E→ℝ) (hf:∀y,f y∈Icc 0 1) (y:E) :
 average C f y∈Icc 0 1 :=by
 let :NeZero C.order:=⟨C.order_pos.ne'⟩
 have pos:0<(C.order:ℝ):=Nat.cast_pos.mpr C.order_pos
 unfold average
 constructor
 · exact div_nonneg (Finset.sum_nonneg (fun a _=>(hf (C.deck a y)).1)) pos.le
 · apply (div_le_one pos).mpr
   calc
    (∑a:ZMod C.order,f (C.deck a y))≤∑_a:ZMod C.order,(1:ℝ):=
     Finset.sum_le_sum (fun a _=>(hf (C.deck a y)).2)
    _=(C.order:ℝ):=by simp
end GC10Primitive1085
