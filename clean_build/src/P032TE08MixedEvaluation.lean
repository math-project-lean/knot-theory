import TE06ActualOriginalMixedKoszul
import P032TE06SameSurfaceSquare

/-! TE08 actually invokes the TE06 mixed-product law on the retained
surface/product cycles. The middle (1,1) term has the literal minus sign. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE08
open TE06 TE03.PureAW TE03.OriginalSurface
open KnotHolonomy.Topology.SingularLoopClass

theorem cohomologous_eval_on_closed (X : TopCat.{0}) (m : ℕ)
    (a b : RationalFunctional X (m+1)) (h : OriginalCohomologous X (m+1) a b)
    (z : (chainComplexQ X).X (m+1)) (hz : (chainComplexQ X).d (m+1) m z = 0) :
    a z = b z := by
  obtain ⟨u,hu⟩ := h
  have hv := LinearMap.congr_fun hu z
  change a z - b z = u ((chainComplexQ X).d (m+1) m z) at hv
  rw [hz,map_zero] at hv
  exact sub_eq_zero.mp hv

def middleCross (X : TopCat.{0}) (a b : RationalFunctional X 1) :=
  originalCrossAt X X 2 ⟨(1,1),rfl⟩ a b

def middleCup (X : TopCat.{0}) (a b : RationalFunctional X 1) :=
  originalCupAt X 2 ⟨(1,1),rfl⟩ a b

def middleProductCup (X : TopCat.{0}) (a b c e : RationalFunctional X 1) :=
  originalCupAt (actualProduct X X) 4 ⟨(2,2),rfl⟩
    (middleCross X a b) (middleCross X c e)

theorem middleProductCup_Koszul (X : TopCat.{0})
    (a b c e : RationalFunctional X 1)
    (ha : OriginalRationalCocycle X 1 a) (hb : OriginalRationalCocycle X 1 b)
    (hc : OriginalRationalCocycle X 1 c) (he : OriginalRationalCocycle X 1 e) :
    OriginalCohomologous (actualProduct X X) 4 (middleProductCup X a b c e)
      (-(originalCrossAt X X 4 ⟨(2,2),rfl⟩ (middleCup X a c) (middleCup X b e))) := by
  have h := originalGradedCrossCup_Koszul X X
    (⟨1,a⟩ : OriginalGradedCochain X) (⟨1,c⟩ : OriginalGradedCochain X)
    (⟨1,b⟩ : OriginalGradedCochain X) (⟨1,e⟩ : OriginalGradedCochain X) ha hb hc he
  obtain ⟨h,hh⟩ := h
  change OriginalCohomologous (actualProduct X X) 4 (middleProductCup X a b c e)
    (((-1:ℤ)^(1*1)) • originalCrossAt X X 4 ⟨(2,2),rfl⟩
      (middleCup X a c) (middleCup X b e)) at hh
  simpa only [Nat.one_mul,pow_one,neg_one_zsmul] using hh

theorem middleCup_closed (X : TopCat.{0}) (a c : RationalFunctional X 1)
    (ha : OriginalRationalCocycle X 1 a) (hc : OriginalRationalCocycle X 1 c) :
    OriginalRationalCocycle X 2 (middleCup X a c) :=
  originalGradedNormalizedCup_cocycle X ⟨1,a⟩ ⟨1,c⟩ ha hc

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

/-- Literal TE06-to-TE08 use: the sign and the evaluation are on the same
retained representatives of the positive surface/product classes. -/
theorem actualMiddleProductCup_evaluation
    (a b c e : RationalFunctional Σ₀ 1)
    (ha : OriginalRationalCocycle Σ₀ 1 a) (hb : OriginalRationalCocycle Σ₀ 1 b)
    (hc : OriginalRationalCocycle Σ₀ 1 c) (he : OriginalRationalCocycle Σ₀ 1 e) :
    middleProductCup Σ₀ a b c e (surfaceSquareChain x d n S) =
      -(middleCup Σ₀ a c (surfaceRepresentative x d n S) *
        middleCup Σ₀ b e (surfaceRepresentative x d n S)) := by
  have h := cohomologous_eval_on_closed (SurfaceProduct x d n S) 3 _ _
    (middleProductCup_Koszul Σ₀ a b c e ha hb hc he)
    (surfaceSquareChain x d n S) (surfaceSquareChain_closed x d n S)
  have hpair := originalCrossAWFunctional_shuffle Σ₀ Σ₀ 2 2
    (middleCup Σ₀ a c) (middleCup Σ₀ b e)
    (surfaceRepresentative x d n S) (surfaceRepresentative x d n S)
  rw [originalFactorProjected_on_cycle Σ₀ 1 _ (middleCup_closed Σ₀ a c ha hc)
      _ (surfaceRepresentative_closed x d n S),
    originalFactorProjected_on_cycle Σ₀ 1 _ (middleCup_closed Σ₀ b e hb he)
      _ (surfaceRepresentative_closed x d n S)] at hpair
  change middleProductCup Σ₀ a b c e (surfaceSquareChain x d n S) =
    -(originalCrossAWFunctional Σ₀ Σ₀ 2 2 (actualAWChainMap Σ₀ Σ₀)
      (middleCup Σ₀ a c) (middleCup Σ₀ b e) (surfaceSquareChain x d n S)) at h
  exact h.trans (congrArg Neg.neg hpair)

theorem actualTE08_positive_product_normalization :
    originalKronecker (SurfaceProduct x d n S) 4 (surfaceOmegaSquare x d n S)
      (surfaceOmegaSquare_closed x d n S) (surfaceSquareClass x d n S) = 1 :=
  surfaceOmegaSquare_class_eval x d n S

#print axioms actualMiddleProductCup_evaluation
#print axioms actualTE08_positive_product_normalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE08
