import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingNative
noncomputable section
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19

theorem exists_native_local_positive_circle (F : NativeNormal → NativeNormal)
    (hF0 : F 0=0) (A : NativeNormal ≃L[ℝ] NativeNormal)
    (hD : HasFDerivAt F A.toContinuousLinearMap 0) (hA : 0<nativeDet A)
    (R : ℝ) (hR : 0<R) (hf : ContinuousOn F (Metric.ball 0 R)) :
    ∃ δ>0, δ≤R ∧ ∀ r, 0<r → r<δ →
      ∃ hc : Continuous (fun z : Circle => nativeComplexMap F (circleVector r z)),
      ∃ hn : ∀ z : Circle, nativeComplexMap F (circleVector r z)≠0,
        (∀ z : Circle, F (nativeCircleVector r z)≠0) ∧
        normalWinding (integralSingularHomologyMap 1
          (nonlinearCircle (nativeComplexMap F) r hc hn) positiveCircleClass)=1 := by
  obtain ⟨δ,hδ,hall⟩ := exists_native_positive_circle F hF0 A hD hA
  refine ⟨min δ R,lt_min hδ hR,min_le_right _ _,?_⟩
  intro r hr hrδ
  have hrd : r<δ := hrδ.trans_le (min_le_left _ _)
  have hrr : r<R := hrδ.trans_le (min_le_right _ _)
  let hc := native_restricted_circle_continuous F R hf r hr hrr
  obtain ⟨hn,hne,hw⟩ := hall r hr hrd hc
  exact ⟨hc,hn,hne,hw⟩

#print axioms exists_native_local_positive_circle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding

noncomputable section
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup

def nonlinearNormalLoop (F : ℂ → ℂ) (r : ℝ)
    (hc : Continuous (fun z : Circle => F (circleVector r z)))
    (hn : ∀ z : Circle, F (circleVector r z)≠0) :=
  positiveLoop.map (nonlinearCircle F r hc hn).continuous

theorem nonlinearNormalLoop_class (F : ℂ → ℂ) (r : ℝ)
    (hc : Continuous (fun z : Circle => F (circleVector r z)))
    (hn : ∀ z : Circle, F (circleVector r z)≠0) :
    loopClassZ (nonlinearNormalLoop F r hc hn)=
      integralSingularHomologyMap 1 (nonlinearCircle F r hc hn) positiveCircleClass := by
  exact (loopClassZ_map (nonlinearCircle F r hc hn) positiveLoop).symm

/-- Every continuous actual coordinate inclusion consumes the same produced loop class.
This is naturality, not an assumed linking normalization for the physical tube. -/
theorem exists_positive_normal_loop_class (F : ℂ → ℂ) (hF0 : F 0=0)
    (A : ℂ ≃L[ℝ] ℂ) (hD : HasFDerivAt F A.toContinuousLinearMap 0)
    (hA : 0<normalDet A.toContinuousLinearMap) :
    ∃ δ>0, ∀ r, 0<r → r<δ →
      ∀ hc : Continuous (fun z : Circle => F (circleVector r z)),
      ∃ hn : ∀ z : Circle, F (circleVector r z)≠0,
        loopClassZ (nonlinearNormalLoop F r hc hn)=positiveNormalClass := by
  obtain ⟨δ,hδ,hall⟩ := exists_positive_small_circle_homology F hF0 A hD hA
  refine ⟨δ,hδ,?_⟩
  intro r hr hrδ hc
  obtain ⟨hn,he⟩ := hall r hr hrδ hc
  exact ⟨hn,(nonlinearNormalLoop_class F r hc hn).trans he⟩

#print axioms nonlinearNormalLoop_class
#print axioms exists_positive_normal_loop_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
