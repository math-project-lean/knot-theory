import P029ProductCone
import P029HomogeneousTotal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open scoped BigOperators

namespace P029Homogeneous
universe u v w
variable (L : Type u) [DecidableEq L] [Fintype L]
variable (C : ℕ → Finset L → Type v) (E : ℕ → Finset L → Type w)
variable [∀q s, AddCommGroup (C q s)] [∀q s, Module ℂ (C q s)]
variable [∀q s, AddCommGroup (E q s)] [∀q s, Module ℂ (E q s)]
variable (dC : ∀s q, C q s →ₗ[ℂ] C (q+1) s)
variable (dE : ∀s q, E q s →ₗ[ℂ] E (q+1) s)
variable (f : ∀q s, C q s →ₗ[ℂ] E q s)

def cellMap : Pos L C →ₗ[ℂ] Pos L E where
  toFun a := ⟨fun q s => f q s (a.val q s),by
    intro q
    change f q ∅ (a.val q ∅)=0
    rw [a.property,map_zero]⟩
  map_add' a b := by apply Subtype.ext; funext q s; exact map_add _ _ _
  map_smul' r a := by apply Subtype.ext; funext q s; exact map_smul _ _ _

@[simp] theorem cellMap_apply (a : Pos L C) (q : ℕ) (s : Finset L) :
    (cellMap L C E f a).val q s=f q s (a.val q s) := rfl

def coneD (DA : Module.End ℂ (Pos L C)) (DB : Module.End ℂ (Pos L E)) :
    Module.End ℂ ((Pos L C) × (Pos L E)) where
  toFun a := (DA a.1,cellMap L C E f a.1-DB a.2)
  map_add' a b := by
    apply Prod.ext
    · exact map_add _ _ _
    · change cellMap L C E f (a.1+b.1)-DB (a.2+b.2)=
        (cellMap L C E f a.1-DB a.2)+(cellMap L C E f b.1-DB b.2)
      rw [map_add,map_add]
      abel
  map_smul' r a := by
    apply Prod.ext
    · exact map_smul _ _ _
    · change cellMap L C E f (r • a.1)-DB (r • a.2)=r • (cellMap L C E f a.1-DB a.2)
      rw [map_smul,map_smul,smul_sub]

theorem coneD_sq (DA : Module.End ℂ (Pos L C)) (DB : Module.End ℂ (Pos L E))
    (hA : ∀a,DA (DA a)=0) (hB : ∀b,DB (DB b)=0)
    (hF : ∀a,DB (cellMap L C E f a)=cellMap L C E f (DA a)) :
    ∀z,coneD L C E f DA DB (coneD L C E f DA DB z)=0 := by
  intro z
  apply Prod.ext
  · exact hA z.1
  · change cellMap L C E f (DA z.1)-DB (cellMap L C E f z.1-DB z.2)=0
    rw [map_sub,hF,hB,sub_zero,sub_self]

/-- Literal leading-column rule. It imposes no cohomological assumption:
when lower Čech columns are zero, the actual total differential is the local
signed vertical differential. -/
def Leading (D : Module.End ℂ (Pos L C)) : Prop :=
  ∀ (a : Pos L C) (s : Finset L),
    (∀q t,t.card<s.card → a.val q t=0) →
    (D a).val 0 s=0 ∧ ∀q,(D a).val (q+1) s=dC s q (a.val q s)

variable (DA : Module.End ℂ (Pos L C)) (DB : Module.End ℂ (Pos L E))
variable (leadA : Leading L C dC DA) (leadB : Leading L E dE DB)
variable (comm : ∀s q a,dE s q (f q s a)=f (q+1) s (dC s q a))
variable (localComparison : ∀s : Finset L,s.Nonempty →
  P029FiniteFiltration.ComparisonWitness (fun q => C q s) (fun q => E q s)
    (fun q => (dC s q).toAddMonoidHom) (fun q => (dE s q).toAddMonoidHom)
    (fun q => (f q s).toAddMonoidHom))

include leadA leadB comm localComparison

/-- Exact lifting of a single actual finite-cover column of the global cone. -/
theorem cone_column_lift (p : ℕ) (hp : 0<p)
    (r : Pos L C × Pos L E) (hr : coneD L C E f DA DB r=0)
    (hl : ∀q s,s.card<p → r.1.val q s=0 ∧ r.2.val q s=0) :
    ∃z : Pos L C × Pos L E, ∀q s,s.card≤p →
      (coneD L C E f DA DB z).1.val q s=r.1.val q s ∧
      (coneD L C E f DA DB z).2.val q s=r.2.val q s := by
  have sol : ∀s : Finset L,s.card=p →
      ∃ (a : ∀q,C q s) (b : ∀q,E q s),
        P029FiniteFiltration.productD (fun q => C q s) (fun q => (dC s q).toAddMonoidHom) a =
          (fun q => r.1.val q s) ∧
        P029FiniteFiltration.productF (fun q => C q s) (fun q => E q s)
          (fun q => (f q s).toAddMonoidHom) a -
          P029FiniteFiltration.productD (fun q => E q s) (fun q => (dE s q).toAddMonoidHom) b =
          (fun q => r.2.val q s) := by
    intro s hs
    have nla : ∀q t,t.card<s.card → r.1.val q t=0 := by intro q t ht; exact (hl q t (by omega)).1
    have nlb : ∀q t,t.card<s.card → r.2.val q t=0 := by intro q t ht; exact (hl q t (by omega)).2
    have hda := leadA r.1 s nla
    have hdb := leadB r.2 s nlb
    have hfa : DA r.1=0 := congrArg Prod.fst hr
    have hfb : cellMap L C E f r.1-DB r.2=0 := congrArg Prod.snd hr
    have hprodA : P029FiniteFiltration.productD (fun q => C q s)
        (fun q => (dC s q).toAddMonoidHom) (fun q => r.1.val q s)=0 := by
      funext q
      cases q with
      | zero => rfl
      | succ q =>
        have he := congrArg (fun a : Pos L C => a.val (q+1) s) hfa
        rw [hda.2 q] at he
        exact he
    have hprodB : P029FiniteFiltration.productD (fun q => E q s)
        (fun q => (dE s q).toAddMonoidHom) (fun q => r.2.val q s)=
        P029FiniteFiltration.productF (fun q => C q s) (fun q => E q s)
          (fun q => (f q s).toAddMonoidHom) (fun q => r.1.val q s) := by
      funext q
      have he := congrArg (fun a : Pos L E => a.val q s) (sub_eq_zero.mp hfb)
      change f q s (r.1.val q s)=(DB r.2).val q s at he
      cases q with
      | zero => rw [hdb.1] at he; exact he.symm
      | succ q => rw [hdb.2 q] at he; exact he.symm
    exact P029FiniteFiltration.product_cone_primitive (fun q => C q s) (fun q => E q s)
      (fun q => (dC s q).toAddMonoidHom) (fun q => (dE s q).toAddMonoidHom)
      (fun q => (f q s).toAddMonoidHom) (comm s)
      (localComparison s (Finset.card_pos.mp (by omega)))
      (fun q => r.1.val q s) (fun q => r.2.val q s) hprodA hprodB
  choose ua ub hua hub using sol
  let a : Pos L C := ⟨fun q s => if hs : s.card=p then ua s hs q else 0,by
    intro q
    change (if hs : (∅ : Finset L).card=p then ua ∅ hs q else 0)=0
    rw [dif_neg (by simp only [Finset.card_empty]; omega)]⟩
  let b : Pos L E := ⟨fun q s => if hs : s.card=p then ub s hs q else 0,by
    intro q
    change (if hs : (∅ : Finset L).card=p then ub ∅ hs q else 0)=0
    rw [dif_neg (by simp only [Finset.card_empty]; omega)]⟩
  have aeval (q : ℕ) (s : Finset L) : a.val q s = if hs : s.card=p then ua s hs q else 0 := rfl
  have beval (q : ℕ) (s : Finset L) : b.val q s = if hs : s.card=p then ub s hs q else 0 := rfl
  refine ⟨(a,b),?_⟩
  intro q s hs
  have nla : ∀k t,t.card<s.card → a.val k t=0 := by
    intro k t ht
    rw [aeval,dif_neg (by omega)]
  have nlb : ∀k t,t.card<s.card → b.val k t=0 := by
    intro k t ht
    rw [beval,dif_neg (by omega)]
  have hda := leadA a s nla
  have hdb := leadB b s nlb
  by_cases hsp : s.card=p
  · have ha : ∀k,a.val k s=ua s hsp k := by intro k; rw [aeval,dif_pos hsp]
    have hb : ∀k,b.val k s=ub s hsp k := by intro k; rw [beval,dif_pos hsp]
    have hu := congrFun (hua s hsp) q
    have hv := congrFun (hub s hsp) q
    cases q with
    | zero =>
      constructor
      · change (DA a).val 0 s=r.1.val 0 s
        rw [hda.1]
        exact hu
      · change f 0 s (a.val 0 s)-(DB b).val 0 s=r.2.val 0 s
        rw [ha 0,hdb.1]
        exact hv
    | succ q =>
      constructor
      · change (DA a).val (q+1) s=r.1.val (q+1) s
        rw [hda.2 q,ha q]
        exact hu
      · change f (q+1) s (a.val (q+1) s)-(DB b).val (q+1) s=r.2.val (q+1) s
        rw [ha (q+1),hdb.2 q,hb q]
        exact hv
  · have hlt : s.card<p := by omega
    have ha : ∀k,a.val k s=0 := by intro k; rw [aeval,dif_neg hsp]
    have hb : ∀k,b.val k s=0 := by intro k; rw [beval,dif_neg hsp]
    have hz := hl q s hlt
    cases q with
    | zero =>
      constructor
      · change (DA a).val 0 s=r.1.val 0 s
        rw [hda.1,hz.1]
      · change f 0 s (a.val 0 s)-(DB b).val 0 s=r.2.val 0 s
        rw [ha 0,map_zero,hdb.1,sub_self,hz.2]
    | succ q =>
      constructor
      · change (DA a).val (q+1) s=r.1.val (q+1) s
        rw [hda.2 q,ha q,map_zero,hz.1]
      · change f (q+1) s (a.val (q+1) s)-(DB b).val (q+1) s=r.2.val (q+1) s
        rw [ha (q+1),map_zero,hdb.2 q,hb q,map_zero,sub_self,hz.2]

/-- Finite local-to-global cone exactness on the original nonempty cells.
The proof terminates at the actual finite number of original cover labels. -/
theorem cone_exact
    (hA : ∀a,DA (DA a)=0) (hB : ∀b,DB (DB b)=0)
    (hF : ∀a,DB (cellMap L C E f a)=cellMap L C E f (DA a))
    (r : Pos L C × Pos L E) (hr : coneD L C E f DA DB r=0) :
    ∃z,coneD L C E f DA DB z=r := by
  let K := coneD L C E f DA DB
  have Ksq : ∀z,K (K z)=0 := coneD_sq L C E f DA DB hA hB hF
  have elim : ∀p : ℕ,∃z,∀q s,s.card≤p →
      (r-K z).1.val q s=0 ∧ (r-K z).2.val q s=0 := by
    intro p
    induction p with
    | zero =>
      refine ⟨0,?_⟩
      intro q s hs
      have hse : s=∅ := Finset.card_eq_zero.mp (by omega)
      subst s
      exact ⟨(r-K 0).1.property q,(r-K 0).2.property q⟩
    | succ p ih =>
      obtain ⟨z,hz⟩ := ih
      have hc : K (r-K z)=0 := by rw [map_sub,hr,Ksq,sub_self]
      obtain ⟨w,hw⟩ := cone_column_lift L C E dC dE f DA DB leadA leadB comm localComparison
        (p+1) (by omega) (r-K z) hc (by intro q s hs; exact hz q s (by omega))
      refine ⟨z+w,?_⟩
      intro q s hs
      have heq : r-K (z+w)=(r-K z)-K w := by rw [map_add]; abel
      rw [heq]
      have h := hw q s hs
      constructor
      · change (r-K z).1.val q s-(K w).1.val q s=0
        rw [h.1,sub_self]
      · change (r-K z).2.val q s-(K w).2.val q s=0
        rw [h.2,sub_self]
  obtain ⟨z,hz⟩ := elim (Fintype.card L)
  refine ⟨z,?_⟩
  have he : r-K z=0 := by
    apply Prod.ext
    · apply Subtype.ext
      funext q s
      exact (hz q s (Finset.card_le_univ s)).1
    · apply Subtype.ext
      funext q s
      exact (hz q s (Finset.card_le_univ s)).2
  exact (sub_eq_zero.mp he).symm

end P029Homogeneous
