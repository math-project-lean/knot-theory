import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingEndDomain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingProduct
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartPosting
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalPunctured
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalMap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartCoordinates
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalTubeInChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingOriginalRadius
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalTubePosting
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNormalWindingBinding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualPositiveClass
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply NativeEndParameterGeometry
open GG13 GG14 GG17 GG21PositiveAxisPoint GG21OutgoingEndDomain GG21PositiveNormalWinding

open GG21FullChartDomain GG21FullChartPosting GG21EndNormalComparison
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

open GG21FullChartCoordinates
open GG21OriginalTubeInChart GG20
open KnotHolonomy.Family KnotTubularNeighborhood KnotTubeMap KnotBoundaryTorus
open DifferentialGeometry.Topology GG19
open GG21OriginalTubePosting GG21ActualNormalWindingBinding
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (anchor : Circle)

def nativeAxisProduct : C(NativePuncturedBall (chartRadius S anchor),ActualProduct S anchor) where
  toFun v := (⟨tangentBase S anchor,by simpa using chartRadius_pos S anchor⟩,
    ⟨complexToNative.symm v.val,by
      refine ⟨?_,?_⟩
      · exact (Complex.orthonormalBasisOneI.repr.symm.norm_map v.val).trans_lt v.property.1
      · intro hz
        apply v.property.2
        have h := congrArg complexToNative hz
        simpa only [complexToNative.apply_symm_apply,map_zero] using h⟩)
  continuous_toFun := continuous_const.prodMk
    ((complexToNative.symm.continuous.comp continuous_subtype_val).subtype_mk _)

theorem nativeAxisProduct_complex :
    (nativeAxisProduct S anchor).comp (ballToNative (chartRadius S anchor)) =
      axisNormalInclusion (tangentBase S anchor) (chartRadius S anchor) (chartRadius S anchor)
        (chartRadius_pos S anchor) := by
  apply ContinuousMap.ext
  intro c
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact complexToNative.symm_apply_apply c.val

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualPositiveClass.nativeAxisProduct_complex

theorem productCoordinates_normal (q : ActualProduct S anchor) :
    normalProjection (productCoordinates S anchor q) = complexToNative q.2.val :=
  fullCoordinates_normal (q.1.val,q.2.val)

theorem flatten_of_normal_readback
    (f : C(Circle,ActualProduct S anchor))
    (b : C(Circle,PuncturedBall (chartRadius S anchor)))
    (hb : ∀c,(f c).2.val=(b c).val) :
    flattenBase (chartRadius_pos S anchor) f =
      (axisNormalInclusion (tangentBase S anchor) (chartRadius S anchor) (chartRadius S anchor) (chartRadius_pos S anchor)).comp b := by
  apply ContinuousMap.ext
  intro c
  exact Prod.ext rfl (Subtype.ext (hb c))

theorem originalTube_flatten_readback (r : ℝ) (hr : 0<r)
    (hrs : r<tubeSliceRadius S anchor)
    (hc : Continuous (fun z : Circle => nativeComplexMap (originalEndNormalMap S anchor) (circleVector r z)))
    (hrR : r<chartRadius S anchor)
    (hs : ∀ z : Circle, ‖nativeComplexMap (originalEndNormalMap S anchor) (circleVector r z)‖<chartRadius S anchor ∧ nativeComplexMap (originalEndNormalMap S anchor) (circleVector r z)≠0)
 :
    flattenBase (chartRadius_pos S anchor) (originalTubeInProduct S anchor r hr hrs) =
      (axisNormalInclusion (tangentBase S anchor) (chartRadius S anchor) (chartRadius S anchor) (chartRadius_pos S anchor)).comp
      (ballMap (chartRadius S anchor) (fun z=>nativeComplexMap (originalEndNormalMap S anchor) (circleVector r z)) hc hs) := by
  apply flatten_of_normal_readback
  intro c
  have hn := congrArg normalProjection
    (originalTubeInProduct_coordinates S anchor r hr hrs c)
  have hp := productCoordinates_normal S anchor (originalTubeInProduct S anchor r hr hrs c)
  have he := congrArg complexToNative.symm (hp.symm.trans hn)
  have he' : (originalTubeInProduct S anchor r hr hrs c).2.val =
      complexToNative.symm (originalEndNormalMap S anchor (nativeCircleVector r c)) := by
    simpa only [complexToNative.symm_apply_apply, originalEndNormalMap] using he
  exact he'.trans (nativeComplex_circle_readback (originalEndNormalMap S anchor) r c).symm


theorem originalTube_flatten_class (r : ℝ) (hr : 0<r)
    (hrs : r<tubeSliceRadius S anchor)
    (hc : Continuous (fun z : Circle => nativeComplexMap (originalEndNormalMap S anchor) (circleVector r z)))
    (hrR : r<chartRadius S anchor)
    (hs : ∀ z : Circle, ‖nativeComplexMap (originalEndNormalMap S anchor) (circleVector r z)‖<chartRadius S anchor ∧ nativeComplexMap (originalEndNormalMap S anchor) (circleVector r z)≠0)
    (a0 : physicalEndOpen S.completion true)
    (hclass : ∀ (X : Type) [TopologicalSpace X] (tube : C(NativePuncturedBall (chartRadius S anchor),X)),
      integralSingularHomologyMap 1 ((tube.comp (ballToNative (chartRadius S anchor))).comp
        (ballMap (chartRadius S anchor) (fun z=>nativeComplexMap (originalEndNormalMap S anchor) (circleVector r z)) hc hs)) positiveCircleClass =
      integralSingularHomologyMap 1 ((tube.comp (ballToNative (chartRadius S anchor))).comp
        (positiveBallCircle (chartRadius S anchor) r hr hrR)) positiveCircleClass) :
    integralSingularHomologyMap 1 (((boundaryPosting S anchor a0).comp
      (axisNormalInclusion (tangentBase S anchor) (chartRadius S anchor) (chartRadius S anchor) (chartRadius_pos S anchor))).comp
      (positiveBallCircle (chartRadius S anchor) r hr hrR)) positiveCircleClass =
      originalExteriorPositiveMeridianClass K anchor := by
  let f := originalTubeInProduct S anchor r hr hrs
  let F := originalEndNormalMap S anchor
  let b := ballMap (chartRadius S anchor) (fun z=>nativeComplexMap F (circleVector r z)) hc hs
  let inc := axisNormalInclusion (tangentBase S anchor) (chartRadius S anchor) (chartRadius S anchor) (chartRadius_pos S anchor)
  let tube := boundaryPosting S anchor a0
  have hf := originalTube_flatten_readback S anchor r hr hrs hc hrR hs
  have hflat := flattenBase_tube_class (chartRadius_pos S anchor) f _ tube
  rw [hf] at hflat
  have hcomp : (tube.comp (nativeAxisProduct S anchor)).comp (ballToNative (chartRadius S anchor)) = tube.comp inc := by
    rw [ContinuousMap.comp_assoc,nativeAxisProduct_complex]
  have hh := hclass _ (tube.comp (nativeAxisProduct S anchor))
  rw [hcomp] at hh
  have he : integralSingularHomologyMap 1 (tube.comp f) positiveCircleClass =
      integralSingularHomologyMap 1 ((tube.comp inc).comp (positiveBallCircle (chartRadius S anchor) r hr hrR)) positiveCircleClass := by
    exact hflat.trans (by simpa only [ContinuousMap.comp_assoc] using hh)
  exact he.symm.trans (originalTubeInProduct_exterior_class S anchor r hr hrs a0)

/-- Actual original tube H1 class equals the positive native chart circle.
Only the actual derivative CLE/readback and positive determinant remain as
explicit upstream calculus inputs. No H1 or linking equality is an input. -/
theorem actual_positive_axis_exterior_class
    (A : NativeNormal ≃L[ℝ] NativeNormal)
    (hA : A.toContinuousLinearMap=originalNormalDerivativeBlock S anchor)
    (hpositive : 0<nativeDet A) :
    ∃ r : ℝ, ∃ hr : 0<r, ∃ hrR : r<chartRadius S anchor,
      ∀ a0 : physicalEndOpen S.completion true,
        integralSingularHomologyMap 1
          (((boundaryPosting S anchor a0).comp
            (axisNormalInclusion (tangentBase S anchor) (chartRadius S anchor) (chartRadius S anchor)
              (chartRadius_pos S anchor))).comp
            (positiveBallCircle (chartRadius S anchor) r hr hrR)) positiveCircleClass =
          originalExteriorPositiveMeridianClass K anchor := by
  obtain ⟨ε,hε,hall⟩ := actual_normal_bounded_class S anchor A hA hpositive
    (chartRadius S anchor) (chartRadius_pos S anchor)
  let r := min ε (tubeSliceRadius S anchor) / 2
  have hr : 0<r := half_pos (lt_min hε (tubeSliceRadius_pos S anchor))
  have hrε : r<ε := (half_lt_self (lt_min hε (tubeSliceRadius_pos S anchor))).trans_le (min_le_left _ _)
  have hrs : r<tubeSliceRadius S anchor :=
    (half_lt_self (lt_min hε (tubeSliceRadius_pos S anchor))).trans_le (min_le_right _ _)
  obtain ⟨hc,hrR,hs,hclass⟩ := hall r hr hrε
  refine ⟨r,hr,hrR,?_⟩
  intro a0
  exact originalTube_flatten_class S anchor r hr hrs hc hrR hs a0 hclass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualPositiveClass
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualPositiveClass.actual_positive_axis_exterior_class
