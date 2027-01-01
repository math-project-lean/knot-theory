import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable (K L : Submodule ℚ V)

abbrev qRestrict {A B : Submodule ℚ V} (h : A ≤ B) : V ⧸ A →ₗ[ℚ] V ⧸ B :=
  A.liftQ B.mkQ (by simpa using h)

/-- The exact relative chain convention, before identifying a small denominator
with the full union denominator by excision. -/
def signedT : V ⧸ (K ⊓ L) →ₗ[ℚ] (V ⧸ K) × (V ⧸ L) :=
  (qRestrict inf_le_left).prod (-qRestrict inf_le_right)

def summingF : (V ⧸ K) × (V ⧸ L) →ₗ[ℚ] V ⧸ (K ⊔ L) :=
  (qRestrict le_sup_left).coprod (qRestrict le_sup_right)

def signS : ((V ⧸ K) × (V ⧸ L)) ≃ₗ[ℚ] ((V ⧸ K) × (V ⧸ L)) :=
  LinearEquiv.prodCongr (LinearEquiv.refl ℚ _) (LinearEquiv.neg ℚ)

theorem signedT_on_rep (v : V) :
    signedT K L ((K ⊓ L).mkQ v) = (K.mkQ v, -L.mkQ v) := by
  rfl

theorem summingF_on_rep (v w : V) :
    summingF K L (K.mkQ v, L.mkQ w) = (K ⊔ L).mkQ (v+w) := by
  change (K ⊔ L).mkQ v + (K ⊔ L).mkQ w = _
  exact ((K ⊔ L).mkQ.map_add v w).symm

theorem signS_on_rep (v : V ⧸ K) (w : V ⧸ L) :
    signS K L (v,w) = (v,-w) := rfl

theorem signedT_injective : Injective (signedT K L) := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨v,rfl⟩ := (K ⊓ L).mkQ_surjective z
  have e : (K.mkQ v,-L.mkQ v) = (0,0) :=
    (signedT_on_rep K L v).symm.trans (LinearMap.mem_ker.mp hz)
  have hK : K.mkQ v = 0 := congrArg Prod.fst e
  have hL : L.mkQ v = 0 := neg_eq_zero.mp (congrArg Prod.snd e)
  exact (by simpa using ((Submodule.Quotient.mk_eq_zero (K ⊓ L)).mpr
    ⟨(Submodule.Quotient.mk_eq_zero _).mp hK,(Submodule.Quotient.mk_eq_zero _).mp hL⟩))

theorem summingF_surjective : Surjective (summingF K L) := by
  intro z
  obtain ⟨v,rfl⟩ := (K ⊔ L).mkQ_surjective z
  refine ⟨(K.mkQ v, L.mkQ 0),?_⟩
  rw [summingF_on_rep,add_zero]

theorem signed_exact (z : (V ⧸ K) × (V ⧸ L)) :
    summingF K L z = 0 ↔ ∃ t, signedT K L t = z := by
  obtain ⟨v,hv⟩ := K.mkQ_surjective z.1
  obtain ⟨w,hw⟩ := L.mkQ_surjective z.2
  obtain rfl : (K.mkQ v,L.mkQ w) = z := Prod.ext hv hw
  rw [summingF_on_rep]
  constructor
  · intro hz
    have e : v+w ∈ K ⊔ L := (Submodule.Quotient.mk_eq_zero _).mp hz
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp e
    let t := v-a
    refine ⟨(K ⊓ L).mkQ t,?_⟩
    rw [signedT_on_rep]
    apply Prod.ext
    · change K.mkQ (v-a) = K.mkQ v
      rw [map_sub,show K.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ha,sub_zero]
    · change -L.mkQ (v-a) = L.mkQ w
      have ht : v-a = b-w := by
        calc
          v-a = (v+w)-(a+w) := by abel
          _ = (a+b)-(a+w) := by rw [hab]
          _ = b-w := by abel
      rw [ht,map_sub,show L.mkQ b = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hb,zero_sub,neg_neg]
  · rintro ⟨t,ht⟩
    obtain ⟨u,rfl⟩ := (K ⊓ L).mkQ_surjective t
    have h1 := congrArg Prod.fst ((signedT_on_rep K L u).symm.trans ht)
    have h2 := congrArg Prod.snd ((signedT_on_rep K L u).symm.trans ht)
    have Kvu : v-u ∈ K := (Submodule.Quotient.mk_eq_zero _).mp (by
      change K.mkQ (v-u) = 0
      rw [map_sub,show K.mkQ u = K.mkQ v from h1,sub_self])
    have Lwu : w+u ∈ L := (Submodule.Quotient.mk_eq_zero _).mp (by
      change L.mkQ (w+u) = 0
      rw [map_add,← show -L.mkQ u = L.mkQ w from h2,neg_add_cancel])
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_sup.mpr ⟨v-u,Kvu,w+u,Lwu,by abel⟩)

#print axioms signedT_injective
#print axioms summingF_surjective
#print axioms signed_exact
#print axioms signS_on_rep
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
