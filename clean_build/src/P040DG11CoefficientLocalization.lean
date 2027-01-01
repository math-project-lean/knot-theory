import P040DG11CoefficientSupport

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function CategoryTheory Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11.Coefficient
variable {R : Type} [Ring R] (M : ModuleCat R)
variable {X : Type} [TopologicalSpace X]
section Readback
variable (n : ℕ)
def allPointRestrictionInjective (K : Set X) : Prop :=
  ∀ a b : supportH M n K,
    (∀ p : K, supportRestriction M n (singleton_subset_iff.mpr p.property) a =
      supportRestriction M n (singleton_subset_iff.mpr p.property) b) → a = b

def positiveReadback (orientation : ∀ p : X, supportH M n ({p} : Set X))
    {K : Set X} (a : supportH M n K) : Prop :=
  ∀ p : K, supportRestriction M n (singleton_subset_iff.mpr p.property) a = orientation p.val

theorem restricted_positiveReadback (orientation : ∀ p : X, supportH M n ({p} : Set X))
    {K L : Set X} (h : L ⊆ K) {a : supportH M n K} (ha : positiveReadback M n orientation a) :
    positiveReadback M n orientation (supportRestriction M n h a) := by
  intro p
  exact (supportRestriction_comp M n h (singleton_subset_iff.mpr p.property) a).trans
    (ha ⟨p.val,h p.property⟩)

theorem positiveReadback_agree_on_intersection (orientation : ∀ p : X, supportH M n ({p} : Set X))
    (K L : Set X) (hinj : allPointRestrictionInjective M n (K ∩ L))
    {a : supportH M n K} {b : supportH M n L}
    (ha : positiveReadback M n orientation a) (hb : positiveReadback M n orientation b) :
    supportRestriction M n (Set.inter_subset_left (s:=K) (t:=L)) a =
      supportRestriction M n (Set.inter_subset_right (s:=K) (t:=L)) b := by
  apply hinj
  intro p
  exact (restricted_positiveReadback M n orientation Set.inter_subset_left ha p).trans
    (restricted_positiveReadback M n orientation Set.inter_subset_right hb p).symm

theorem glued_positiveReadback (orientation : ∀ p : X, supportH M n ({p} : Set X))
    (K L : Set X) {a : supportH M n K} {b : supportH M n L} {c : supportH M n (K ∪ L)}
    (ha : positiveReadback M n orientation a) (hb : positiveReadback M n orientation b)
    (hK : supportRestriction M n Set.subset_union_left c = a)
    (hL : supportRestriction M n Set.subset_union_right c = b) :
    positiveReadback M n orientation c := by
  intro p
  rcases p.property with hp|hp
  · exact (supportRestriction_comp M n Set.subset_union_left (singleton_subset_iff.mpr hp) c).symm.trans
      ((congrArg (supportRestriction M n (singleton_subset_iff.mpr hp)) hK).trans (ha ⟨p.val,hp⟩))
  · exact (supportRestriction_comp M n Set.subset_union_right (singleton_subset_iff.mpr hp) c).symm.trans
      ((congrArg (supportRestriction M n (singleton_subset_iff.mpr hp)) hL).trans (hb ⟨p.val,hp⟩))


end Readback
section Gluing
variable (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : ℕ)
local notation "T" => nativeHomologyT M n K L
local notation "F" => nativeHomologyF M n K L
local notation "rK" => supportRestriction M n (Set.subset_union_left (s:=K) (t:=L))
local notation "rL" => supportRestriction M n (Set.subset_union_right (s:=K) (t:=L))

private theorem left_coordinate (x : supportH M n (K ∪ L)) :
    (biprod.fst : _ ⟶ supportH M n K).hom (ConcreteCategory.hom (T) x) = rK x :=
  ConcreteCategory.congr_hom (biprod.lift_fst _ _) x

private theorem right_coordinate (x : supportH M n (K ∪ L)) :
    (biprod.snd : _ ⟶ supportH M n L).hom (ConcreteCategory.hom (T) x) = -(rL x) :=
  ConcreteCategory.congr_hom (biprod.lift_snd _ _) x

private theorem mid_eq (x y : ↑(supportH M n K ⊞ supportH M n L))
    (hfst : (biprod.fst : _ ⟶ supportH M n K).hom x = (biprod.fst : _ ⟶ supportH M n K).hom y)
    (hsnd : (biprod.snd : _ ⟶ supportH M n L).hom x = (biprod.snd : _ ⟶ supportH M n L).hom y) :
    x = y := by
  have e (w : ↑(supportH M n K ⊞ supportH M n L)) :
      (biprod.inl : supportH M n K ⟶ _).hom ((biprod.fst : _ ⟶ supportH M n K).hom w) +
      (biprod.inr : supportH M n L ⟶ _).hom ((biprod.snd : _ ⟶ supportH M n L).hom w) = w :=
    ConcreteCategory.congr_hom biprod.total w
  exact (e x).symm.trans ((congrArg₂ (· + ·) (congrArg _ hfst) (congrArg _ hsnd)).trans (e y))

include hK hL in
theorem native_support_glue (hI : Subsingleton (supportH M (n+1) (K ∩ L)))
    (a : supportH M n K) (b : supportH M n L)
    (h : supportRestriction M n Set.inter_subset_left a = supportRestriction M n Set.inter_subset_right b) :
    ∃! c : supportH M n (K ∪ L), rK c = a ∧ rL c = b := by
  let iK : supportH M n K ⟶ supportH M n K ⊞ supportH M n L := biprod.inl
  let iL : supportH M n L ⟶ supportH M n K ⊞ supportH M n L := biprod.inr
  let z := iK.hom a + iL.hom (-b)
  have hz : (ConcreteCategory.hom (F)) z = 0 := by
    change (F).hom (iK.hom a + iL.hom (-b)) = 0
    rw [map_add]
    have h1 := ConcreteCategory.congr_hom (biprod.inl_desc
      (supportRestrictH M n (Set.inter_subset_left (s:=K) (t:=L))) (supportRestrictH M n Set.inter_subset_right)) a
    have h2 := ConcreteCategory.congr_hom (biprod.inr_desc
      (supportRestrictH M n (Set.inter_subset_left (s:=K) (t:=L))) (supportRestrictH M n Set.inter_subset_right)) (-b)
    change (F).hom (iK.hom a) = _ at h1
    change (F).hom (iL.hom (-b)) = _ at h2
    rw [h1,h2,show supportRestriction M n Set.inter_subset_right (-b) =
      -supportRestriction M n Set.inter_subset_right b from map_neg _ _,h,add_neg_cancel]
  obtain ⟨c,hc⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (supportHomologyRow_exact M n K L hK hL) z hz
  have zK : (biprod.fst : _ ⟶ supportH M n K).hom z = a := by
    change (biprod.fst : _ ⟶ supportH M n K).hom (iK.hom a + iL.hom (-b)) = _
    rw [map_add]
    exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom (biprod.inl_fst (X:=supportH M n K) (Y:=supportH M n L)) a)
      (ConcreteCategory.congr_hom (biprod.inr_fst (X:=supportH M n K) (Y:=supportH M n L)) (-b)) |>.trans (add_zero _)
  have zL : (biprod.snd : _ ⟶ supportH M n L).hom z = -b := by
    change (biprod.snd : _ ⟶ supportH M n L).hom (iK.hom a + iL.hom (-b)) = _
    rw [map_add]
    exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom (biprod.inl_snd (X:=supportH M n K) (Y:=supportH M n L)) a)
      (ConcreteCategory.congr_hom (biprod.inr_snd (X:=supportH M n K) (Y:=supportH M n L)) (-b)) |>.trans (zero_add _)
  have eK := ((left_coordinate M K L n c).symm.trans (congrArg _ hc)).trans zK
  have eL := neg_injective (((right_coordinate M K L n c).symm.trans (congrArg _ hc)).trans zL)
  refine ⟨c,⟨eK,eL⟩,?_⟩
  intro q hq
  apply (ModuleCat.mono_iff_injective (T)).mp (supportHomologyT_mono_of_overlap_zero M n K L hK hL hI)
  apply mid_eq M K L n
  · exact (left_coordinate M K L n q).trans (hq.1.trans (eK.symm.trans (left_coordinate M K L n c).symm))
  · exact (right_coordinate M K L n q).trans
      ((congrArg Neg.neg (hq.2.trans eL.symm)).trans (right_coordinate M K L n c).symm)

end Gluing
variable [T1Space X]

/-- Exact finite localization for the original coefficient support-homology
functor. It is obtained from its checked Mayer--Vietoris row, rather than a
new direct-sum hypothesis. Every prescribed local class has a unique lift. -/
theorem finite_support_glue (k : ℕ) (K : Set X) (fin : K.Finite)
    (v : ∀ p : X, supportH M k ({p} : Set X)) :
    ∃! c : supportH M k K, positiveReadback M k v c := by
  classical
  induction K, fin using Set.Finite.induction_on with
  | empty =>
    refine ⟨0,?_,?_⟩
    · intro p
      exact False.elim p.property
    · intro c _
      exact (support_empty_subsingleton M k).elim c 0
  | @insert p K hp fin ih =>
    obtain ⟨b,hb,uniqueB⟩ := ih
    have dis : ({p} : Set X) ∩ K = ∅ := by
      ext q
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hq
      exact hp (Set.mem_singleton_iff.mp hq.1 ▸ hq.2)
    have snext : Subsingleton (supportH M (k+1) (({p} : Set X) ∩ K)) := by
      rw [dis]
      exact support_empty_subsingleton M (k+1)
    have snow : Subsingleton (supportH M k (({p} : Set X) ∩ K)) := by
      rw [dis]
      exact support_empty_subsingleton M k
    have point : positiveReadback M k v (v p) := by
      intro q
      obtain ⟨q,hq⟩ := q
      have eq : q = p := Set.mem_singleton_iff.mp hq
      subst q
      exact supportRestriction_self M k {p} (v p)
    obtain ⟨c,hc,uniqueC⟩ := native_support_glue M ({p} : Set X) K
      isClosed_singleton fin.isClosed k snext (v p) b (snow.elim _ _)
    change ∃! c : supportH M k (({p} : Set X) ∪ K), positiveReadback M k v c
    refine ⟨c,glued_positiveReadback M k v {p} K point hb hc.1 hc.2,?_⟩
    intro z hz
    apply uniqueC z
    constructor
    · exact hz ⟨p,Or.inl (Set.mem_singleton p)⟩
    · exact uniqueB _ (restricted_positiveReadback M k v Set.subset_union_right hz)

/-- Point restrictions detect all original homology classes supported on a
finite closed set. No manifold or duality hypothesis is used. -/
theorem finite_support_restriction_injective (k : ℕ) (K : Set X) (fin : K.Finite) :
    allPointRestrictionInjective M k K := by
  classical
  intro a b same
  let v : ∀ p : X, supportH M k ({p} : Set X) := fun p =>
    if hp : p ∈ K then supportRestriction M k (Set.singleton_subset_iff.mpr hp) a else 0
  obtain ⟨c,hc,unique⟩ := finite_support_glue M k K fin v
  have ha : positiveReadback M k v a := by
    intro p
    simp only [v,dite_eq_left p.property]
  have hb : positiveReadback M k v b := by
    intro p
    rw [← same p]
    exact ha p
  exact (unique a ha).trans (unique b hb).symm

/-- Literal restrictions of one original supported class to all of its points. -/
def finiteSupportRestriction (k : ℕ) (K : Set X) :
    supportH M k K →ₗ[R] (∀ p : K, supportH M k ({p.val} : Set X)) where
  toFun c p := supportRestriction M k (Set.singleton_subset_iff.mpr p.property) c
  map_add' a b := by funext p; exact map_add _ a b
  map_smul' a b := by funext p; exact map_smul _ a b

/-- Native finite localization is a linear equivalence, proved from the
original Mayer--Vietoris quotient rather than assumed Poincaré duality. -/
def finiteSupportLocalization (k : ℕ) (K : Set X) (fin : K.Finite) :
    supportH M k K ≃ₗ[R] (∀ p : K, supportH M k ({p.val} : Set X)) :=
  LinearEquiv.ofBijective (finiteSupportRestriction M k K) (by
    classical
    constructor
    · intro a b eq
      exact finite_support_restriction_injective M k K fin a b (fun p => congrFun eq p)
    · intro v
      let w : ∀ p : X, supportH M k ({p} : Set X) := fun p =>
        if hp : p ∈ K then v ⟨p,hp⟩ else 0
      obtain ⟨c,hc,_⟩ := finite_support_glue M k K fin w
      refine ⟨c,?_⟩
      funext p
      exact (hc p).trans (by simp only [w,dite_eq_left p.property]))

/-- The inclusion of a single local class in the finite-support group is
canonically determined by the original restriction maps. -/
def finitePointContribution (k : ℕ) (K : Set X) (fin : K.Finite) [DecidableEq K]
    (p : K) (c : supportH M k ({p.val} : Set X)) : supportH M k K := by
  classical
  exact (finiteSupportLocalization M k K fin).symm (Pi.single p c)

theorem finitePointContribution_localization (k : ℕ) (K : Set X) (fin : K.Finite) [DecidableEq K]
    (p : K) (c : supportH M k ({p.val} : Set X)) :
    finiteSupportLocalization M k K fin (finitePointContribution M k K fin p c) = Pi.single p c := by
  classical
  exact (finiteSupportLocalization M k K fin).apply_symm_apply _

/-- The actual finite-supported class is the sum of its local contributions.
The source class is retained literally; it is not replaced by an arbitrary
chain with a fitted evaluation. -/
theorem finite_support_sum (k : ℕ) (K : Set X) (fin : K.Finite)
    [Fintype K] [DecidableEq K] (c : supportH M k K) :
    c = ∑ p : K, finitePointContribution M k K fin p
      (supportRestriction M k (Set.singleton_subset_iff.mpr p.property) c) := by
  classical
  apply (finiteSupportLocalization M k K fin).injective
  rw [map_sum]
  simp only [finitePointContribution_localization M]
  funext p
  rw [Finset.sum_apply]
  exact (Fintype.sum_pi_single p (fun q : K =>
    supportRestriction M k (Set.singleton_subset_iff.mpr q.property) c)).symm

/-- Any actual linear Kronecker functional on the original support quotient
splits as the finite sum of its genuine local evaluations. -/
theorem finite_support_evaluation_sum (k : ℕ) (K : Set X) (fin : K.Finite)
    [Fintype K] [DecidableEq K] {V : Type} [AddCommGroup V] [Module R V]
    (evaluate : supportH M k K →ₗ[R] V) (c : supportH M k K) :
    evaluate c = ∑ p : K, evaluate (finitePointContribution M k K fin p
      (supportRestriction M k (Set.singleton_subset_iff.mpr p.property) c)) := by
  calc
    evaluate c = evaluate (∑ p : K, finitePointContribution M k K fin p
      (supportRestriction M k (Set.singleton_subset_iff.mpr p.property) c)) :=
      congrArg evaluate (finite_support_sum M k K fin c)
    _ = _ := map_sum evaluate _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11.Coefficient
