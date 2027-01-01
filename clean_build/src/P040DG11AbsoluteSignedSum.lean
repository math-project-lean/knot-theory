import P040DG11SignedSum
import P040DG11AbsoluteRestriction

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Set Metric CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry Coefficient DG01 DG01.RationalCap TE03.PureAW

theorem support_rational_signed_sum
    {X Y : Type} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y]
    (Z : Set X) (fin : Z.Finite) [Fintype Z] [DecidableEq Z]
    (B : Set Y) (f : C(X,Y)) (hZ : MapsTo f Zᶜ Bᶜ)
    (D : ∀ p : Z, ZeroBallDiagram Z B f hZ p)
    (c : supportH coeff 4 Z)
    (fundamental : ∀ p : Z,
      supportRestriction coeff 4 (Set.singleton_subset_iff.mpr p.property) c =
        rationalizeSupport 4 {p.val} (D p).sourcePointClass)
    (evaluate : supportH coeff 4 B →ₗ[ℚ] ℚ)
    (normalized : ∀ p, evaluate ((TopPair.singularHomologyMap (D p).fibre coeff 4).hom
      (rationalizeSupport 4 _ nativePositiveFour)) = 1) :
    evaluate (supportMap coeff 4 Z B f hZ c) = ((∑ p : Z, (D p).sign : ℤ):ℚ) := by
  have hs := finite_support_evaluation_sum coeff 4 Z fin
    (evaluate.comp (supportMap coeff 4 Z B f hZ)) c
  change evaluate (supportMap coeff 4 Z B f hZ c) =
    ∑ p : Z, evaluate (supportMap coeff 4 Z B f hZ
      (finitePointContribution coeff 4 Z fin p
        (supportRestriction coeff 4 (Set.singleton_subset_iff.mpr p.property) c))) at hs
  rw [Int.cast_sum]
  refine hs.trans (Finset.sum_congr rfl (fun p _ => ?_))
  let w := (⟨0,mem_ball_self (D p).radius_positive⟩ : ball (0:E4) (D p).radius)
  let v := rationalizeSupport 4 {w} (positiveBallClass (D p).radius (D p).radius_positive)
  have hp : supportRestriction coeff 4 (Set.singleton_subset_iff.mpr p.property) c =
      supportMap coeff 4 {w} {p.val} (D p).param
        (pointParamPuncture Z w (D p).param (D p).hits p) v :=
    (fundamental p).trans (rationalizeSupport_natural 4 _ _ (D p).param _ _)
  have hball := pointParamPush_eq_contribution coeff 4 Z fin w (D p).param (D p).hits
    p (D p).center v
  have hh : finitePointContribution coeff 4 Z fin p
      (supportRestriction coeff 4 (Set.singleton_subset_iff.mpr p.property) c) =
      pointParamPush coeff 4 Z w (D p).param (D p).hits v :=
    (congrArg (finitePointContribution coeff 4 Z fin p) hp).trans hball.symm
  exact (congrArg (fun q => evaluate (supportMap coeff 4 Z B f hZ q)) hh).trans
    ((D p).rational_local_value evaluate (normalized p))

theorem absoluteRestriction_support_natural (X Y : TopCat.{0}) (Z : Set X) (B : Set Y)
    (f : C(X,Y)) (hZ : MapsTo f Zᶜ Bᶜ) (k : ℕ) (c : (awQChains X).homology k) :
    supportMap coeff k Z B f hZ ((PD06.absoluteRestriction X k Z).hom c) =
      (PD06.absoluteRestriction Y k B).hom
        ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom f)) k).hom c) := by
  rw [absoluteRestriction_is_projection X k Z,absoluteRestriction_is_projection Y k B]
  have h : qSubsetπ Zᶜ ≫ pairChainMap (supportMapPair Z B f hZ) =
      qPush (TopCat.ofHom f) ≫ qSubsetπ Bᶜ := by
    ext i v
    exact ConcreteCategory.congr_hom (pairπ_natural_f (supportMapPair Z B f hZ) i).symm v
  have hh := congrArg (fun g => HomologicalComplex.homologyMap g k) h
  rw [HomologicalComplex.homologyMap_comp,HomologicalComplex.homologyMap_comp] at hh
  exact ConcreteCategory.congr_hom hh c

theorem absoluteRestriction_support_point (X : TopCat.{0}) (Z : Set X) (p : Z)
    (k : ℕ) (c : (awQChains X).homology k) :
    supportRestriction coeff k (Set.singleton_subset_iff.mpr p.property)
      ((PD06.absoluteRestriction X k Z).hom c) =
      (PD06.absoluteRestriction X k {p.val}).hom c := by
  change PD05.supportRestriction k _ (PD05.supportRestriction k _
    ((PD06.absoluteToUnivSupport X k).hom.hom c)) = PD05.supportRestriction k _ _
  rw [PD05.supportRestriction_comp]
  rfl

/-- Closed-source specialization still uses the actual local pair maps
and the original absolute class, with no fitted relative replacement. -/
theorem absolute_rational_signed_sum
    (X Y : TopCat.{0}) [T1Space X]
    (Z : Set X) (fin : Z.Finite) [Fintype Z] [DecidableEq Z]
    (B : Set Y) (f : C(X,Y)) (hZ : MapsTo f Zᶜ Bᶜ)
    (D : ∀ p : Z, ZeroBallDiagram Z B f hZ p)
    (c : (awQChains X).homology 4)
    (fundamental : ∀ p : Z, (PD06.absoluteRestriction X 4 {p.val}).hom c =
      rationalizeSupport 4 {p.val} (D p).sourcePointClass)
    (evaluate : supportH coeff 4 B →ₗ[ℚ] ℚ)
    (normalized : ∀ p, evaluate ((TopPair.singularHomologyMap (D p).fibre coeff 4).hom
      (rationalizeSupport 4 _ nativePositiveFour)) = 1) :
    evaluate ((PD06.absoluteRestriction Y 4 B).hom
      ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom f)) 4).hom c)) =
      ((∑ p : Z, (D p).sign : ℤ):ℚ) := by
  rw [←absoluteRestriction_support_natural X Y Z B f hZ 4 c]
  apply support_rational_signed_sum Z fin B f hZ D _ _ evaluate normalized
  intro p
  exact (absoluteRestriction_support_point X Z p 4 c).trans (fundamental p)

#print axioms absolute_rational_signed_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
