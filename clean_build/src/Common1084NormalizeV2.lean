import Shared1082Cover
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped BigOperators
namespace GC10Shared1084
variable {X ι : Type*} [TopologicalSpace X]
/-- Smooth calculus operations, not partition evidence. -/
structure Calculus (X:Type*) where
 regular:(X → ℝ) → Prop
 sum:∀(t:Finset X) (f:X → X → ℝ),(∀p,regular (f p)) → regular (fun y=>∑p∈t,f p y)
 div:∀f g,regular f → regular g → (∀y,g y≠0) → regular (fun y=>f y/g y)

structure Partition (region:ι → Set X) (C:Calculus X) where
 labels:Finset X
 index:X → ι
 weight:X → X → ℝ
 continuous:∀p,Continuous (weight p)
 nonnegative:∀p y,0≤weight p y
 compact:∀p,HasCompactSupport (weight p)
 subordinate:∀p,tsupport (weight p)⊆region (index p)
 smooth:∀p,C.regular (weight p)
 unity:∀y,∑p∈labels,weight p y=1

theorem construct [CompactSpace X] (region:ι → Set X) (C:Calculus X)
 (seed:∀p:X,∃i:ι,∃K:Set X,∃f:X → ℝ,
 IsCompact K ∧ IsClosed K ∧ K⊆region i ∧ Continuous f ∧ f p=1 ∧
 (∀y,0≤f y) ∧ (∀y,y∉K → f y=0) ∧ C.regular f) :
 Nonempty (Partition region C) :=by
 classical
 choose i K f h using seed
 have op:∀p,IsOpen {y|0<f p y}:=fun p=>isOpen_lt continuous_const (h p).2.2.2.1
 have cover:(univ:Set X)⊆⋃p,{y|0<f p y}:=by
  intro y _
  refine mem_iUnion.mpr ⟨y,?_⟩
  change 0<f y y
  rw [(h y).2.2.2.2.1]
  norm_num
 obtain ⟨t,ht⟩:=isCompact_univ.elim_finite_subcover (fun p=>{y|0<f p y}) op cover
 have pos:∀y,0<∑p∈t,f p y:=by
  intro y
  obtain ⟨p,hp,hy⟩:=mem_iUnion₂.mp (ht (mem_univ y))
  exact Finset.sum_pos' (fun a _=>(h a).2.2.2.2.2.1 y) ⟨p,hp,hy⟩
 let den:=fun y=>∑p∈t,f p y
 have dc:Continuous den:=by
  apply continuous_finsetSum
  intro p _
  exact (h p).2.2.2.1
 have ds:C.regular den:=C.sum t f (fun p=>(h p).2.2.2.2.2.2.2)
 let r:=fun p y=>f p y/den y
 have supp:∀p,tsupport (r p)⊆K p:=by
  intro p
  apply closure_minimal _ (h p).2.1
  intro y hy
  by_contra out
  apply hy
  change f p y/den y=0
  rw [(h p).2.2.2.2.2.2.1 y out,zero_div]
 refine ⟨⟨t,i,r,?_,?_,?_,?_,?_,?_⟩⟩
 · intro p; exact (h p).2.2.2.1.div dc (fun y=>(pos y).ne')
 · intro p y; exact div_nonneg ((h p).2.2.2.2.2.1 y) (pos y).le
 · intro p; exact (h p).1.of_isClosed_subset isClosed_closure (supp p)
 · intro p; exact (supp p).trans (h p).2.2.1
 · intro p; exact C.div _ _ (h p).2.2.2.2.2.2.2 ds (fun y=>(pos y).ne')
 · intro y
   change (∑p∈t,f p y/den y)=1
   rw [←Finset.sum_div]
   exact div_self (pos y).ne'
#print axioms construct
end GC10Shared1084
