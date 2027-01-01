import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ChainBiprodDegree
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PushoutRanges
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05AmbientSmallDenominator
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG08.CurrentMVShortExact
variable {A B C D V : QC} {a : A ⟶ B} {b : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D}
variable (sq : CommSq a b u v) (hs : (signedPushoutComplex sq).ShortExact) (n : ℕ)
local notation "EV" => HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n

include hs in
theorem degreeSignedPushout_exact (y : B.X n) (z : C.X n)
    (h : (u.f n).hom y + (v.f n).hom z = 0) :
    ∃ p : A.X n, (a.f n).hom p = y ∧ -(b.f n).hom p = z := by
  let S := (signedPushoutComplex sq).map EV
  have hS : S.ShortExact := hs.map_of_exact EV
  have H := (ShortComplex.moduleCat_exact_iff S).mp hS.exact
  have hz : (ConcreteCategory.hom S.g) (degreeUnpair B C n (y,z)) = 0 :=
    (degreeDesc_unpair B C n u v (y,z)).trans h
  obtain ⟨p,hp⟩ := H _ hz
  have eq := (degreePair_lift B C n a (-b) p).symm.trans
    ((congrArg (degreePair B C n) hp).trans (degreePair_unpair B C n (y,z)))
  exact ⟨p,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

include hs in
theorem degreeSignedPushout_sum (x : D.X n) :
    ∃ (y : B.X n) (z : C.X n), (u.f n).hom y + (v.f n).hom z = x := by
  let S := (signedPushoutComplex sq).map EV
  have hS : S.ShortExact := hs.map_of_exact EV
  obtain ⟨p,hp⟩ := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g x
  let q := degreePair B C n p
  refine ⟨q.1,q.2,?_⟩
  have H := degreeDesc_unpair B C n u v q
  change (ConcreteCategory.hom S.g) (degreeUnpair B C n q) = _ at H
  exact H.symm.trans ((congrArg (ConcreteCategory.hom S.g) (degreeUnpair_pair B C n p)).trans hp)

include hs in
theorem degreeSignedPushout_range_inf (j : D ⟶ V)
    (hj : Injective (j.f n).hom) :
    LinearMap.range ((a ≫ u ≫ j).f n).hom =
      LinearMap.range ((u ≫ j).f n).hom ⊓ LinearMap.range ((v ≫ j).f n).hom :=
  signedPushout_ambient_range_inf (a.f n).hom (b.f n).hom (u.f n).hom (v.f n).hom
    (j.f n).hom hj (congrArg (fun t : A ⟶ D => (t.f n).hom) sq.w)
    (degreeSignedPushout_exact sq hs n)

include hs in
theorem degreeSignedPushout_range_sup (j : D ⟶ V) :
    LinearMap.range (j.f n).hom =
      LinearMap.range ((u ≫ j).f n).hom ⊔ LinearMap.range ((v ≫ j).f n).hom :=
  signedPushout_ambient_range_sup (u.f n).hom (v.f n).hom (j.f n).hom
    (degreeSignedPushout_sum sq hs n)

#print axioms degreeSignedPushout_range_inf
#print axioms degreeSignedPushout_range_sup
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
