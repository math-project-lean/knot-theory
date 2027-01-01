import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD08
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09NormalizedTopCapClass

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open DG01 DG01.RationalCap PD03Reentry1024 PD08Reentry1057

/-- The literal zero-chain augmentation commutes with the original
singular chain map of any continuous map. -/
theorem original_pointCount_natural {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (qPush f).f 0 ≫ pointCount Y = pointCount X := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [←Category.assoc, qPush_generator, pointCount_simplex, pointCount_simplex]

/-- The actual small-chain local cap, followed by point count, is exactly
the original cochain evaluation after the actual relative projection. -/
theorem original_local_top_chain_count (Y : TopCat.{0}) (K U : Set Y) (p : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff) :
    actualLocalCapMap Y K U p 0 a ≫ pointCount (subsetPair Y U).left =
      (actualLocalToRelative Y K U).f p ≫ a := by
  have hn : (qPush (subsetPair Y U).hom).f 0 ≫ pointCount Y =
      pointCount (subsetPair Y U).left := original_pointCount_natural (subsetPair Y U).hom
  have hc : relativeAWChains (subsetPair Y Kᶜ) p 0 a ≫ pointCount Y = a :=
    pointCount_relative_top_cap (subsetPair Y Kᶜ) p a
  rw [← hn, ← Category.assoc, actual_local_relative_readback, Category.assoc, hc]
  simp only [Nat.add_zero]

/-- Cycle-level readback of the retained local top cap. -/
theorem original_local_top_cycle_count (Y : TopCat.{0}) (K U : Set Y) (p : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0)
    (z : (actualLocalSmallChains Y K U).cycles p) :
    (rationalH0Count (subsetPair Y U).left).hom
      ((actualLocalGradedCap Y K U p a ha 0).hom
        (((actualLocalSmallChains Y K U).homologyπ p).hom z)) =
      a.hom (((actualLocalToRelative Y K U).f p).hom
        (((actualLocalSmallChains Y K U).iCycles p).hom z)) := by
  let y := (actualLocalCapMap Y K U p 0 a).hom
    (((actualLocalSmallChains Y K U).iCycles p).hom z)
  let w := (awQChains (subsetPair Y U).left).moduleCatCyclesMk y
    ((ComplexShape.down ℕ).next 0) rfl (degreeZeroCycle (subsetPair Y U).left y _)
  have hw : (actualLocalCapMap Y K U p 0 a).hom
      (((actualLocalSmallChains Y K U).iCycles p).hom z) =
      ((awQChains (subsetPair Y U).left).iCycles 0).hom w := by
    simp only [w, HomologicalComplex.iCycles_moduleCatCyclesMk]
    rfl
  have hr := actual_local_graded_representative Y K U p 0 a ha z w hw
  change (actualLocalGradedCap Y K U p a ha 0).hom
    (((actualLocalSmallChains Y K U).homologyπ p).hom z) =
      pointH0Class (subsetPair Y U).left y at hr
  rw [hr, pointH0Class_value]
  exact ConcreteCategory.congr_hom (original_local_top_chain_count Y K U p a)
    (((actualLocalSmallChains Y K U).iCycles p).hom z)

/-- The displayed degree-(p+1) cocycle equation is the literal short
complex cocycle equation used by the homology quotient. -/
theorem original_short_cocycle_closed (C : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (p : ℕ) (a : C.X p ⟶ coeff) (ha : C.d (p+1) p ≫ a = 0) :
    (C.sc p).f ≫ a = 0 := by
  change C.d ((ComplexShape.down ℕ).prev p) p ≫ a = 0
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (p+1) p from rfl)]
  exact ha

/-- The top local cap augmentation on homology is the original
Kronecker functional after the actual local-to-relative chain map. -/
theorem original_local_top_homology_count (Y : TopCat.{0}) (K U : Set Y) (p : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    actualLocalGradedCap Y K U p a ha 0 ≫ rationalH0Count (subsetPair Y U).left =
      HomologicalComplex.homologyMap (actualLocalToRelative Y K U) p ≫
        CurrentCoefficients.chainKronecker ((relQ (subsetPair Y Kᶜ)).sc p) a
          (original_short_cocycle_closed _ p a ha) := by
  let C := actualLocalSmallChains Y K U
  let R := relQ (subsetPair Y Kᶜ)
  let f := actualLocalToRelative Y K U
  have rr : C.homologyπ p ≫ HomologicalComplex.homologyMap f p ≫
      CurrentCoefficients.chainKronecker (R.sc p) a
        (original_short_cocycle_closed R p a ha) = C.iCycles p ≫ f.f p ≫ a := by
    rw [←Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc]
    change HomologicalComplex.cyclesMap f p ≫ (R.sc p).homologyπ ≫
      CurrentCoefficients.chainKronecker (R.sc p) a _ = _
    rw [CurrentCoefficients.chainKronecker_π]
    change HomologicalComplex.cyclesMap f p ≫ R.iCycles p ≫ a = _
    rw [←Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc]
  apply (cancel_epi (C.homologyπ p)).mp
  change C.homologyπ p ≫ _ = C.homologyπ p ≫ HomologicalComplex.homologyMap f p ≫ _
  rw [rr]
  ext z
  exact congrArg ULift.down (original_local_top_cycle_count Y K U p a ha z)

/-- Absolute readback after the very same original small-chain excision
used in PD08. -/
theorem original_absolute_top_homology_count (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U) (p : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    actualLocalAbsoluteGradedCap Y K U hK hU inside p 0 a ha ≫
      rationalH0Count (subsetPair Y U).left =
      HomologicalComplex.homologyMap
        ((TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplexπ coeff) p ≫
        CurrentCoefficients.chainKronecker ((relQ (subsetPair Y Kᶜ)).sc p) a
          (original_short_cocycle_closed _ p a ha) := by
  let F := SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff
  have he : (actualOrdinarySmallIso Y Kᶜ U hK.isOpen_compl hU
      (actual_support_open_cover Y K U inside) p).hom =
      HomologicalComplex.homologyMap F p :=
    TauCeti.smallSingularHomologyIso_hom coeff _ _ _ _
  letI : IsIso (HomologicalComplex.homologyMap F p) := by rw [← he]; infer_instance
  have small : HomologicalComplex.homologyMap F p ≫
      actualLocalAbsoluteGradedCap Y K U hK hU inside p 0 a ha =
        actualLocalGradedCap Y K U p a ha 0 := by
    simpa only [Nat.add_zero] using actual_local_absolute_graded_small Y K U hK hU inside p 0 a ha
  apply (cancel_epi (HomologicalComplex.homologyMap F p)).mp
  rw [←Category.assoc, small, original_local_top_homology_count]
  simp only [actualLocalToRelative, F, HomologicalComplex.homologyMap_comp, Category.assoc]

#print axioms original_local_top_chain_count
#print axioms original_local_top_cycle_count
#print axioms original_absolute_top_homology_count
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
