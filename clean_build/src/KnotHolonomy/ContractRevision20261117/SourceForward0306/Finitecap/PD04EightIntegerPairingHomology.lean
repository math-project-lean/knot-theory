import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegerPairingHomology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightSmallPairIntegralCochain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
theorem small8_homology_eval (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) (cl : ∀ w,L ((fourPointChains.d 5 4).hom w) = 0) :
    ∃ Z : ((small8.chainComplex CZ).homology 8) →ₗ[ℤ] ℤ, ∀ (v : (integralSingularChains (V 8)).X 8) (z : ((small8.chainComplex CZ).sc 8).g.hom.ker),
      z.val = ((small8.chainComplexπ CZ).f 8).hom v → Z (moduleHomologyClass _ z) = eightClosedCup L v := by
  obtain ⟨D,hD⟩ := small8_descends L
  let C := small8.chainComplex CZ
  let π := small8.chainComplexπ CZ
  have closed (u : C.X 9) : D ((C.d 9 8).hom u) = 0 := by
    haveI : Epi (π.f 9) := inferInstanceAs (Epi ((small8.chainComplexπ CZ).f 9))
    obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (π.f 9)).1 inferInstance u
    have ew := ConcreteCategory.congr_hom (π.comm 9 8) w
    exact (congrArg D ew).trans ((hD _).trans (z44Cup_closed _ _ (physicalFourProbe_closed L cl false) (physicalFourProbe_closed L cl true) w))
  have fzero (w : (C.sc 8).X₁) : D ((C.sc 8).f.hom w) = 0 := by
    change D ((C.dTo 8).hom w) = 0
    rw [C.dTo_eq (show (ComplexShape.down ℕ).Rel 9 8 from rfl)]
    exact closed _
  obtain ⟨Z,hZ⟩ := cycleFunctional_on_homology (C.sc 8) D fzero
  exact ⟨Z,fun v z e => (hZ z).trans ((congrArg D e).trans (hD v))⟩
#print axioms small8_homology_eval
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
