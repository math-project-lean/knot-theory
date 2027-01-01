import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06TrueLocalCyclicCriterion
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
variable {Y X : Type*} [TopologicalSpace Y] [T2Space Y] {n : ℕ} [NeZero n] [MulAction (Multiplicative (ZMod n)) Y]
structure FaithfulWindow (π : Y → X) (r : Y) (O : Set Y) (n : ℕ) where
  window : Set Y
  isOpen : IsOpen window
  center : r∈window
  contained : window ⊆ O
  order : ℕ
  order_pos : 0<order
  divides : order ∣ n
  action : ZMod order → Y → Y
  continuous : ∀ g,Continuous (action g)
  preserves : ∀ g z,z∈window → action g z∈window
  zero_act : ∀ z,action 0 z=z
  add_act : ∀ g h z,action (g+h) z=action g (action h z)
  fibres : ∀ z∈window,∀ w∈window,π z=π w ↔ ∃ g,action g z=w
  projection : ∀ g z,z∈window → π (action g z)=π z
theorem faithfulWindow_exists (π : Y → X) (co : ∀ g : Multiplicative (ZMod n),Continuous (fun z : Y => g • z))
    (orbit : ∀ z w,π z=π w ↔ ∃ g : Multiplicative (ZMod n),g • z=w)
    (r : Y) (O : Set Y) (ho : IsOpen O) (hr : r∈O) (branch : Prop)
    (fixed : branch → ∀ g : Multiplicative (ZMod n),g • r=r)
    (free : ¬branch → ∀ g : Multiplicative (ZMod n),g • r=r → g=1) :
    ∃ W : FaithfulWindow π r O n,(branch → W.order=n) ∧ (¬branch → W.order=1) ∧
      (branch → ∀ (a : ZMod n) z,∃ g : ZMod W.order,W.action g z=Multiplicative.ofAdd a • z) := by
  classical
  obtain ⟨V,vo,vr,vs,fi,st,law⟩ := localCyclicCriterion π co orbit r O ho hr
  by_cases hb : branch
  · let W : FaithfulWindow π r O n :=
      ⟨V,vo,vr,vs,n,NeZero.pos n,dvd_rfl,fun g z => Multiplicative.ofAdd g • z,
       fun g => co _,fun g => st (fixed hb) _,fun z => one_smul _ z,
       fun g h z => mul_smul (Multiplicative.ofAdd g) (Multiplicative.ofAdd h) z,
       fun z _ w _ => by
         constructor
         · intro e; obtain ⟨g,hg⟩ := (orbit z w).mp e; exact ⟨g.toAdd,hg⟩
         · rintro ⟨g,hg⟩; exact (orbit z w).mpr ⟨Multiplicative.ofAdd g,hg⟩,
       fun g z _ => ((orbit z _).mpr ⟨_,rfl⟩).symm⟩
    exact ⟨W,fun _ => rfl,fun h => (h hb).elim,fun _ a _ => ⟨a,rfl⟩⟩
  · let W : FaithfulWindow π r O n :=
      ⟨V,vo,vr,vs,1,by decide,one_dvd _,fun _ z => z,fun _ => continuous_id,
       fun _ _ h => h,fun _ => rfl,fun _ _ _ => rfl,fun z hz w hw => by
         constructor
         · intro e; exact ⟨0,fi (free hb) hz hw e⟩
         · rintro ⟨_,rfl⟩; rfl,fun _ _ _ => rfl⟩
    exact ⟨W,fun h => (hb h).elim,fun _ => rfl,fun h => (hb h).elim⟩
#print axioms faithfulWindow_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
