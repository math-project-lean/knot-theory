import P040DG11RelativeCup44
import P040DG11AbsoluteRestriction

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap P040DG03

theorem cochainPull_closed {C D : ChainComplex (ModuleCat ℚ) ℕ}
    (f : C ⟶ D) (k : ℕ) (a : D.X k ⟶ coeff)
    (ha : D.d (k+1) k ≫ a = 0) : C.d (k+1) k ≫ f.f k ≫ a = 0 := by
  rw [←Category.assoc,←f.comm (k+1) k,Category.assoc,ha,comp_zero]

/-- The exact relative cup evaluation transports across an actual pair
map and an equality of the same degree-four Thom cohomology classes. -/
theorem relativeCup44Evaluation_transport {P Q : TopPair.{0}} (f : P ⟶ Q)
    (a : (dualQ Q).X 4) (ha : ((dualQ Q).d 4 5).hom a = 0)
    (a' : (dualQ P).X 4) (ha' : ((dualQ P).d 4 5).hom a' = 0)
    (same : cohomologyClass4 P ((pairChainMap f).f 4 ≫ a)
      (pullbackCochain4_closed f a ha) = cohomologyClass4 P a' ha')
    (b : (awQChains Q.right).X 4 ⟶ coeff)
    (hb : (awQChains Q.right).d 5 4 ≫ b = 0)
    (z : (relQ P).cycles 8) (c : (awQChains P.right).X 8)
    (read : (pairπ P 8).hom c = ((relQ P).iCycles 8).hom z) :
    (relativeCup44Evaluation Q a ha b hb).hom
      ((TopPair.singularHomologyMap f coeff 8).hom (((relQ P).homologyπ 8).hom z)) =
    (((qPush (TopPair.Hom.fst f)).f 4 ≫ b).hom
      ((rationalAWChains P.right 4 4 (pairπ P 4 ≫ a')).hom c)) := by
  have he := ConcreteCategory.congr_hom
    (cocycleEvaluation_natural (pairChainMap f) 8 (relativeRationalCup Q 4 4 a b)
      (relativeRationalCup44_closed Q a ha b hb)
      (cochainPull_closed (pairChainMap f) 8 _ (relativeRationalCup44_closed Q a ha b hb)))
    (((relQ P).homologyπ 8).hom z)
  change (relativeCup44Evaluation Q a ha b hb).hom
      ((TopPair.singularHomologyMap f coeff 8).hom (((relQ P).homologyπ 8).hom z)) = _ at he
  rw [cocycleEvaluation_π] at he
  erw [relativeRationalCup_natural f 4 4 a b] at he
  have hp : (awQChains P.right).d 5 4 ≫ (qPush (TopPair.Hom.fst f)).f 4 ≫ b = 0 :=
    cochainPull_closed (qPush (TopPair.Hom.fst f)) 4 b hb
  refine he.trans ((relativeRationalCup44_cohomologous P _ a'
    (pullbackCochain4_closed f a ha) ha' same _ hp _
      (ConcreteCategory.congr_hom ((relQ P).iCycles_d 8 7) z)).trans ?_)
  erw [←read]
  exact ConcreteCategory.congr_hom
    (relativeRationalCup_readback P 4 4 a' ((qPush (TopPair.Hom.fst f)).f 4 ≫ b)) c

/-- Exact readback on the quotient of an actual absolute eight-cycle. -/
theorem relativeCup44Evaluation_absolute (Y : TopCat.{0}) (K : Set Y)
    (a : (dualQ (PD05.supportPair K)).X 4)
    (ha : ((dualQ (PD05.supportPair K)).d 4 5).hom a = 0)
    (b : (awQChains Y).X 4 ⟶ coeff) (hb : (awQChains Y).d 5 4 ≫ b = 0)
    (c : (awQChains Y).X 8) (hc : ((awQChains Y).d 8 7).hom c = 0) :
    (relativeCup44Evaluation (PD05.supportPair K) a ha b hb).hom
      ((PD06.absoluteRestriction Y 8 K).hom (absoluteCycleClass Y 7 c hc)) =
      b.hom ((rationalAWChains Y 4 4 (pairπ (PD05.supportPair K) 4 ≫ a)).hom c) := by
  rw [absoluteCycleClass_restrict]
  exact relativeCup44Evaluation_readback (PD05.supportPair K) a ha b hb
    (((qSubsetPair Kᶜ).chainComplex coeff).moduleCatCyclesMk
      (((qSubsetπ Kᶜ).f 8).hom c) 7 (by simp) (absolute_cycle_relative Y Kᶜ 7 c hc)) c
    (by simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]; rfl)

#print axioms relativeCup44Evaluation_transport
#print axioms relativeCup44Evaluation_absolute
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
