import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourSmallPairIntegralCochain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
private theorem throughSurjection {R P H N : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup H] [Module R H] [AddCommGroup N] [Module R N] (q : P →ₗ[R] H) (sq : Surjective q) (F : P →ₗ[R] N) (k : q.ker ≤ F.ker) :
    ∃ Z : H →ₗ[R] N, ∀ p,Z (q p) = F p := by
  let e := LinearMap.quotKerEquivOfSurjective q sq
  refine ⟨(q.ker.liftQ F k).comp e.symm.toLinearMap,fun p => ?_⟩
  change (q.ker.liftQ F k) (e.symm (q p)) = F p
  rw [show q p = e (Submodule.Quotient.mk p) from rfl,LinearEquiv.symm_apply_apply];rfl
theorem cycleFunctional_on_homology (S : ShortComplex (ModuleCat.{0} ℤ)) (L : S.X₂ →ₗ[ℤ] ℤ) (zero : ∀ w,L (S.f.hom w) = 0) :
    ∃ Z : S.homology →ₗ[ℤ] ℤ, ∀ z : S.g.hom.ker, Z (moduleHomologyClass S z) = L z.val := by
  letI : Module ℤ S.g.hom.ker := S.g.hom.ker.module
  apply throughSurjection (moduleHomologyClass S) (moduleHomologyClass_surjective S) (L.comp S.g.hom.ker.subtype)
  intro z hz;obtain ⟨w,hw⟩ := (moduleHomologyClass_eq_zero_iff S z).1 hz
  exact (congrArg L hw.symm).trans (zero w)
theorem small4_homology_eval (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (cl : ∀ w,L ((planePointChains.d 3 2).hom w) = 0) :
    ∃ Z : ((small4.chainComplex CZ).homology 4) →ₗ[ℤ] ℤ, ∀ (v : (integralSingularChains (V 4)).X 4) (z : ((small4.chainComplex CZ).sc 4).g.hom.ker),
      z.val = ((small4.chainComplexπ CZ).f 4).hom v → Z (moduleHomologyClass _ z) = fourClosedCup L v := by
  obtain ⟨D,hD⟩ := small4_descends L
  let C := small4.chainComplex CZ
  let π := small4.chainComplexπ CZ
  have closed (u : C.X 5) : D ((C.d 5 4).hom u) = 0 := by
    haveI : Epi (π.f 5) := inferInstanceAs (Epi ((small4.chainComplexπ CZ).f 5))
    obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (π.f 5)).1 inferInstance u
    have ew := ConcreteCategory.congr_hom (π.comm 5 4) w
    exact (congrArg D ew).trans ((hD _).trans (z22Cup_closed _ _ (physicalTwoProbe_closed L cl false) (physicalTwoProbe_closed L cl true) w))
  have fzero (w : (C.sc 4).X₁) : D ((C.sc 4).f.hom w) = 0 := by
    change D ((C.dTo 4).hom w) = 0
    rw [C.dTo_eq (show (ComplexShape.down ℕ).Rel 5 4 from rfl)]
    exact closed _
  obtain ⟨Z,hZ⟩ := cycleFunctional_on_homology (C.sc 4) D fzero
  exact ⟨Z,fun v z e => (hZ z).trans ((congrArg D e).trans (hD v))⟩
#print axioms small4_homology_eval
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
