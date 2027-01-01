import P040DG11BallParametrization
import P040DG11SignedSum

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
set_option maxRecDepth 2000
open Set Metric CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry Coefficient PD05 DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- The actual positive chart-ball parameter sends the fixed literal ball
class to the retained positive point orientation. -/
theorem positiveBallParam_integral
    (r : ℝ) (hr : 0 < r) (e : OpenPartialHomeomorph X E4) (p : X) (hp : p ∈ e.source)
    (f : C(ball (0:E4) r,X))
    (hf : MapsTo f ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) ({p}ᶜ))
    (inside : ∀ w, f w ∈ e.source)
    (L : E4 ≃L[ℝ] E4) (positive : 0 < LinearMap.det L.toLinearMap)
    (coordinates : ∀ w, e (f w) - e p = L w) :
    integralRelativeHomologyMap 4 f hf
      ((literalRelativeHIso 4 _).hom.hom (positiveBallClass r hr)) =
      (actualPhysicalChartNormalizingIso 4 e p hp).inv.hom PD04.literalFourClass := by
  let J := integralLocalHomologyNeighborhoodIso 4 (0:E4) (ball (0:E4) r)
    isOpen_ball (mem_ball_self hr)
  let A := literalRelativeHIso 4 ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ)
  have ha : A.hom.hom (positiveBallClass r hr) = J.inv.hom PD04.literalFourClass :=
    ConcreteCategory.congr_hom A.inv_hom_id _
  change integralRelativeHomologyMap 4 f hf (A.hom.hom (positiveBallClass r hr)) = _
  rw [ha]
  exact ball_physical_parametrization r hr e p hp f hf inside L positive coordinates PD04.literalFourClass

/-- The same readback in the original rational support quotient. -/
theorem positiveBallParam_rational
    (r : ℝ) (hr : 0 < r)
    (chart : X → OpenPartialHomeomorph X E4) (chart_mem : ∀ p, p ∈ (chart p).source)
    (p : X) (f : C(ball (0:E4) r,X))
    (hf : MapsTo f ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) ({p}ᶜ))
    (inside : ∀ w, f w ∈ (chart p).source)
    (L : E4 ≃L[ℝ] E4) (positive : 0 < LinearMap.det L.toLinearMap)
    (coordinates : ∀ w, chart p (f w) - chart p p = L w) :
    supportMap coeff 4 {(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} {p} f hf
      (rationalizeSupport 4 _ (positiveBallClass r hr)) =
        primitivePointOrientation 4 PD04.literalFourClass chart chart_mem p := by
  exact (DG01.actual_integral_pair_map_readback f hf 4
    ((literalRelativeHIso 4 _).hom.hom (positiveBallClass r hr))).trans
      (congrArg (integerToRationalRelativeH ({p}ᶜ) 4).hom
        (positiveBallParam_integral r hr (chart p) p (chart_mem p) f hf inside L positive coordinates))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
