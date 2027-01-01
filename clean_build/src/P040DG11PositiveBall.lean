import P040DG11RationalSupportBridge
import P040DG11NativeIntegralDegree

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry DG11R1005 Coefficient

/-- The positive ball generator is the actual excision inverse of the fixed
PD04 literal four-cube class. It is not a freely chosen or fitted class. -/
def positiveBallClass (r : ℝ) (hr : 0 < r) :
    supportH integralSingularCoefficients 4
      ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} : Set (ball (0:E4) r)) :=
  (literalRelativeHIso 4 _).inv.hom
    ((integralLocalHomologyNeighborhoodIso 4 (0:E4) (ball (0:E4) r) isOpen_ball
      (mem_ball_self hr)).inv.hom PD04.literalFourClass)

theorem positiveBallClass_inclusion (r : ℝ) (hr : 0 < r) :
    supportMap integralSingularCoefficients 4
      {(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} {(0:E4)}
      (singularSubspaceInclusion (ball (0:E4) r)) (ball_inclusion_avoids r hr)
      (positiveBallClass r hr) = nativePositiveFour := by
  apply (literalRelativeHIso 4 ({(0:E4)}ᶜ)).toLinearEquiv.injective
  let J := integralLocalHomologyNeighborhoodIso 4 (0:E4) (ball (0:E4) r)
    isOpen_ball (mem_ball_self hr)
  let A := literalRelativeHIso 4 ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ)
  have ha : A.hom.hom (positiveBallClass r hr) = J.inv.hom PD04.literalFourClass :=
    ConcreteCategory.congr_hom A.inv_hom_id _
  have hj : J.hom.hom (J.inv.hom PD04.literalFourClass) = PD04.literalFourClass :=
    ConcreteCategory.congr_hom J.inv_hom_id _
  have hb : (literalRelativeHIso 4 ({(0:E4)}ᶜ)).hom.hom nativePositiveFour = PD04.literalFourClass :=
    ConcreteCategory.congr_hom (literalRelativeHIso 4 ({(0:E4)}ᶜ)).inv_hom_id _
  have hn := literalRelativeHIso_natural 4 _ _ (singularSubspaceInclusion (ball (0:E4) r))
    (ball_inclusion_avoids r hr) (positiveBallClass r hr)
  exact hn.trans ((congrArg J.hom.hom ha).trans (hj.trans hb.symm))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
