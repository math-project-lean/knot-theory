import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingBounded
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingNative
noncomputable section
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
abbrev NativePuncturedBall (R : ℝ) := {v : NativeNormal // ‖v‖<R ∧ v≠0}

def ballToNative (R : ℝ) : C(PuncturedBall R,NativePuncturedBall R) where
  toFun z := ⟨complexToNative z.val,by
    refine ⟨?_,?_⟩
    · exact (Complex.orthonormalBasisOneI.repr.norm_map z.val).trans_lt z.property.1
    · intro hz
      exact z.property.2 (complexToNative.injective (hz.trans (map_zero complexToNative).symm))⟩
  continuous_toFun := (complexToNative.continuous.comp continuous_subtype_val).subtype_mk _

theorem native_ball_curve_readback (F : NativeNormal → NativeNormal) (R r : ℝ)
    (hc : Continuous (fun z : Circle => nativeComplexMap F (circleVector r z)))
    (hs : ∀ z : Circle, ‖nativeComplexMap F (circleVector r z)‖<R ∧ nativeComplexMap F (circleVector r z)≠0)
    (z : Circle) :
    ((ballToNative R).comp (ballMap R (fun z => nativeComplexMap F (circleVector r z)) hc hs) z).val=
      F (nativeCircleVector r z) := by
  change complexToNative (nativeComplexMap F (circleVector r z))=F (nativeCircleVector r z)
  rw [nativeComplex_circle_readback,complexToNative.apply_symm_apply]

theorem native_positive_ball_readback (R r : ℝ) (hr : 0<r) (hrR : r<R) (z : Circle) :
    ((ballToNative R).comp (positiveBallCircle R r hr hrR) z).val=nativeCircleVector r z := by
  change complexToNative ((r:ℂ)*(z:ℂ))=r • complexToNative (z:ℂ)
  exact complexToNative.map_smul r (z:ℂ)

/-- Any actual native tube inclusion now consumes bounded homotopy in its own
normal Model2 ball, with literal input and output pointwise readbacks above. -/
theorem exists_native_bounded_tube_class (F : NativeNormal → NativeNormal) (hF0 : F 0=0)
    (A : NativeNormal ≃L[ℝ] NativeNormal) (hD : HasFDerivAt F A.toContinuousLinearMap 0)
    (hA : 0<nativeDet A) (R : ℝ) (hR : 0<R) :
    ∃ ε>0, ∀ r (hr : 0<r), r<ε →
      ∀ hc : Continuous (fun z : Circle => nativeComplexMap F (circleVector r z)),
      ∃ hrR : r<R,
      ∃ hs : ∀ z : Circle, ‖nativeComplexMap F (circleVector r z)‖<R ∧ nativeComplexMap F (circleVector r z)≠0,
        ∀ (X : Type) [TopologicalSpace X] (tube : C(NativePuncturedBall R,X)),
          integralSingularHomologyMap 1 ((tube.comp (ballToNative R)).comp
            (ballMap R (fun z => nativeComplexMap F (circleVector r z)) hc hs)) positiveCircleClass =
          integralSingularHomologyMap 1 ((tube.comp (ballToNative R)).comp
            (positiveBallCircle R r hr hrR)) positiveCircleClass := by
  have hp : 0<normalDet (nativeComplexDerivative A).toContinuousLinearMap := by
    rw [nativeComplexDerivative_det]
    exact hA
  obtain ⟨ε,hε,hall⟩ := exists_positive_circle_tube_homology (nativeComplexMap F)
    (nativeComplexMap_zero F hF0) (nativeComplexDerivative A)
    (nativeComplexMap_deriv F A hF0 hD) hp R hR
  refine ⟨ε,hε,?_⟩
  intro r hr hrε hc
  obtain ⟨hrR,hs,hh⟩ := hall r hr hrε hc
  exact ⟨hrR,hs,fun X _ tube => hh X (tube.comp (ballToNative R))⟩

#print axioms native_ball_curve_readback
#print axioms native_positive_ball_readback
#print axioms exists_native_bounded_tube_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
