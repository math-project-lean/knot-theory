import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartPosting
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinGlobalReturn
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNormalCoefficient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinPostedCircle
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceNativePositiveMeridianLift SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GG13 GG14 GG17 GG21PositiveAxisPoint GG21PositiveNormalWinding GG21FullChartPosting GG21WithinPacket

open GG21FullChartDomain GG21ActualNormalCoefficient GG21WithinEndpoint GG21WithinGlobalReturn
open DifferentialGeometry.Topology GG19
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (anchor : Circle) (ε : ℝ) (hε : 0<ε)

def actualPostedCircle : C(Circle,KnotHolonomy.Family.KnotComplement.Complement (endKnot (K:=K) true)) :=
  (boundaryPosting S anchor (originalAnchor S hS hAb anchor (postingSize S anchor ε)
    (postingSize_pos S anchor ε hε))).comp
      ((axisNormalInclusion (tangentBase S anchor) (chartRadius S anchor) (chartRadius S anchor)
        (chartRadius_pos S anchor)).comp
        (coefficientBallCircle (chartRadius S anchor)
          (originalNormalCoefficient nu (postedPacket S hS hAb anchor ε hε).normal)
          (postedPacket_coefficient_nonzero S hS hAb anchor ε hε)
          (postedPacket_coefficient_bound S hS hAb anchor ε hε)))

theorem actualPostedCircle_path_readback (t : unitInterval) :
    actualPostedCircle S hS hAb anchor ε hε (Circle.exp (2*Real.pi*(t:ℝ))) =
      originalPositiveLoop S hS hAb anchor (postingSize S anchor ε) (postingSize_pos S anchor ε hε) t := by
  let D := postedPacket S hS hAb anchor ε hε
  apply congrArg (endBoundary S.completion true
    (originalAnchor S hS hAb anchor (postingSize S anchor ε) (postingSize_pos S anchor ε hε)))
  apply Subtype.ext
  change (S.atlas.charts (positiveAxisSurface (d:=d) anchor)).chart.chart
    (fullCoordinates ((tangentBase S anchor),
      originalNormalCoefficient nu D.normal * (Circle.exp (2*Real.pi*(t:ℝ)) : ℂ))) = (D.physicalPath t.val).val
  rw [D.physicalPath_original_readback]
  congr 1
  change positiveAxisPoint S anchor + normalInclusion
    (complexToNative (originalNormalCoefficient nu D.normal * (Circle.exp (2*Real.pi*(t:ℝ)) : ℂ))) = _
  rw [native_loop_coefficient_readback]

/-- Actual posted WithinPacket circle has the same exterior H1 class as the
positive-radius axis circle in the SAME full chart. No integer class premise. -/
theorem actualPostedCircle_positive_axis_class (r : ℝ) (hr : 0<r) (hrR : r<chartRadius S anchor) :
    integralSingularHomologyMap 1 (actualPostedCircle S hS hAb anchor ε hε) positiveCircleClass =
    integralSingularHomologyMap 1
      (((boundaryPosting S anchor (originalAnchor S hS hAb anchor (postingSize S anchor ε)
        (postingSize_pos S anchor ε hε))).comp
        (axisNormalInclusion (tangentBase S anchor) (chartRadius S anchor) (chartRadius S anchor)
          (chartRadius_pos S anchor))).comp
        (positiveBallCircle (chartRadius S anchor) r hr hrR)) positiveCircleClass := by
  exact arbitrary_normal_coefficient_tube_class (tangentBase S anchor) (chartRadius S anchor)
    (chartRadius S anchor) (chartRadius_pos S anchor)
    (originalNormalCoefficient nu (postedPacket S hS hAb anchor ε hε).normal)
    (postedPacket_coefficient_nonzero S hS hAb anchor ε hε)
    (postedPacket_coefficient_bound S hS hAb anchor ε hε) r hr hrR _
    (boundaryPosting S anchor (originalAnchor S hS hAb anchor (postingSize S anchor ε)
      (postingSize_pos S anchor ε hε)))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinPostedCircle
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinPostedCircle.actualPostedCircle_path_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinPostedCircle.actualPostedCircle_positive_axis_class
