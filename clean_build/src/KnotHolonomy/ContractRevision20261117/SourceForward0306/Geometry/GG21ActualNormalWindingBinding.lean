import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalMap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingNativeBounded
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNormalWindingBinding
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GG21EndNormalComparison GG21PositiveNormalWinding GG19 DifferentialGeometry.Topology
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (anchor : Circle)

/-- Typed binding to the literal original tube-to-native normal map. The
remaining internal supplier is precisely its invertible positive derivative,
not a desired winding, linking, homology, or holonomy assertion. Smoothness
and the derivative equation are consumed from the actual original producers. -/
theorem actual_normal_bounded_class
    (A : NativeNormal ≃L[ℝ] NativeNormal)
    (hA : A.toContinuousLinearMap = originalNormalDerivativeBlock S anchor)
    (hpositive : 0<nativeDet A) (R : ℝ) (hR : 0<R) :
    ∃ ε>0, ∀ r (hr : 0<r), r<ε →
      ∃ hc : Continuous (fun z : Circle => nativeComplexMap (originalEndNormalMap S anchor) (circleVector r z)),
      ∃ hrR : r<R,
      ∃ hs : ∀ z : Circle, ‖nativeComplexMap (originalEndNormalMap S anchor) (circleVector r z)‖<R ∧
        nativeComplexMap (originalEndNormalMap S anchor) (circleVector r z)≠0,
        ∀ (X : Type) [TopologicalSpace X] (tube : C(NativePuncturedBall R,X)),
          integralSingularHomologyMap 1 ((tube.comp (ballToNative R)).comp
            (ballMap R (fun z => nativeComplexMap (originalEndNormalMap S anchor) (circleVector r z)) hc hs))
            positiveCircleClass =
          integralSingularHomologyMap 1 ((tube.comp (ballToNative R)).comp
            (positiveBallCircle R r hr hrR)) positiveCircleClass := by
  have hd : HasFDerivAt (originalEndNormalMap S anchor) A.toContinuousLinearMap 0 := by
    rw [hA]
    exact originalEndNormalMap_hasFDerivAt S anchor
  obtain ⟨δ,hδ,hall⟩ := exists_native_bounded_tube_class (originalEndNormalMap S anchor)
    (originalEndNormalMap_zero S anchor) A hd hpositive R hR
  obtain ⟨r0,hr0,hsmooth⟩ := originalEndNormalMap_smooth_ball S anchor
  refine ⟨min δ r0,lt_min hδ hr0,?_⟩
  intro r hr hre
  have hc := native_restricted_circle_continuous (originalEndNormalMap S anchor) r0 hsmooth.continuousOn r hr
    (hre.trans_le (min_le_right _ _))
  obtain ⟨hrR,hs,hclass⟩ := hall r hr (hre.trans_le (min_le_left _ _)) hc
  exact ⟨hc,hrR,hs,hclass⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNormalWindingBinding
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNormalWindingBinding.actual_normal_bounded_class
