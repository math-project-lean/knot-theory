import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalConnection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ParallelCurve
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalParallel
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG13CoverLift Geometry.GG13CoverNative
open Geometry.GG14 Geometry.GG16 Geometry.GG17ParallelCurve Geometry.GG17PhysicalConnection
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z : Model 4) (hz : z∈actualStrictTail S p)

def actualPhysicalTransport (γ : ℝ → Model 4)
    (hγ : ∀ t, γ t∈OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (t0 : ℝ) (h0 : γ t0∈fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (a : AdjointModel) (t : ℝ) : Fiber S.bundle (physicalCurve S p γ hγ t) :=
  ((S.atlas.charts p).fiberIsometry ⟨γ t,hγ t⟩).symm
    (actualCurveTransport S hS hAb p z hz γ t0 h0 a t)

/-- Intrinsic metric-dual parallel equation in the ORIGINAL physical fibre,
for every original smooth test section. No holonomy or parallel-output input. -/
theorem actualPhysicalTransport_metric_dual_parallel (γ : ℝ → Model 4)
    (hγ : ∀ t, γ t∈OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (t0 : ℝ) (h0 : γ t0∈fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (a : AdjointModel) (t : ℝ) (v : Model 4) (hd : HasDerivAt γ v t)
    (hdom : γ t∈fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    HasDerivAt (fun s => inner ℝ
      (actualPhysicalTransport S hS hAb p z hz γ hγ t0 h0 a s)
      (T (physicalCurve S p γ hγ s)))
      (inner ℝ (actualPhysicalTransport S hS hAb p z hz γ hγ t0 h0 a t)
        (S.nativeAdjoint.val T (physicalCurve S p γ hγ t)
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (physicalCurve S p γ hγ) t
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)))) t := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let U := actualCurveTransport S hS hAb p z hz γ t0 h0 a
  let f := localLift S.bundle (S.atlas.charts p) T
  have hu := actualCurveTransport_hasDerivAt S hS hAb p z hz γ t0 h0 a t v hd hdom
  have hf := ((actual_localLift_smoothAt S p T hT ⟨γ t,hγ t⟩).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hd
  have hh := HasDerivAt.inner ℝ hu hf
  have heq : (fun s => inner ℝ
      (actualPhysicalTransport S hS hAb p z hz γ hγ t0 h0 a s)
      (T (physicalCurve S p γ hγ s))) = (fun s => inner ℝ (U s) (f (γ s))) := by
    funext s
    have hi := ((S.atlas.charts p).fiberIsometry ⟨γ s,hγ s⟩).inner_map_map
      (actualPhysicalTransport S hS hAb p z hz γ hγ t0 h0 a s)
      (T (physicalCurve S p γ hγ s))
    simpa only [actualPhysicalTransport,LinearIsometryEquiv.apply_symm_apply,
      localLift,dif_pos (hγ s),physicalCurve,U,f] using hi.symm
  rw [heq]
  have hi := ((S.atlas.charts p).fiberIsometry ⟨γ t,hγ t⟩).inner_map_map
    (actualPhysicalTransport S hS hAb p z hz γ hγ t0 h0 a t)
    (S.nativeAdjoint.val T (physicalCurve S p γ hγ t)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (physicalCurve S p γ hγ) t
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)))
  rw [original_section_along_curve S hS p γ hγ t v hd T hT] at hi
  simp only [actualPhysicalTransport,LinearIsometryEquiv.apply_symm_apply] at hi
  erw [←hi,hf.deriv,inner_add_right]
  have hs := actualReferenceCoverCoefficients_skew S hS p (γ t) (hγ t).1 v (U t) (f (γ t))
  have hc : inner ℝ (-(actualReferenceCoverCoefficients S hS p (γ t) v (U t))) (f (γ t)) =
      inner ℝ (U t) (actualReferenceCoverCoefficients S hS p (γ t) v (f (γ t))) := by
    rw [inner_neg_left]
    linarith
  convert hh using 1 <;> simp only [U,f,Function.comp_apply] at *
  rw [hc]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalParallel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalParallel.actualPhysicalTransport_metric_dual_parallel
