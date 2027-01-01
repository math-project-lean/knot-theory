import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointAlgebra
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def actualCoverDirection (B : ActualCoverCoefficients) (f : Model 4 → AdjointModel)
    (v z : Model 4) : AdjointModel := fderiv ℝ f z v+B z v (f z)

def actualPulledNativeDirection (p : Completion.Surface d) (T : Section S.bundle)
    (v z : Model 4) : AdjointModel := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact if hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart then
    (S.atlas.charts p).fiberIsometry ⟨z,hz⟩
      (S.nativeAdjoint.val T (coverPoint nu (S.atlas.charts p).chart ⟨z,hz⟩)
        (coverTangent nu (S.atlas.charts p).chart ⟨z,hz⟩ v)) else 0

theorem actualCoverDirection_native (hS : S.GeometryConditions)
    (p : Completion.Surface d) (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) (v : Model 4) :
    actualCoverDirection (actualReferenceCoverCoefficients S hS p)
      (localLift S.bundle (S.atlas.charts p) T) v z.val =
      actualPulledNativeDirection S p T v z.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have h := (actualReferenceCoverCoefficients_condition S hS p).2.2 T hT z v
  rw [fderivWithin_of_isOpen (S.atlas.charts p).offAxis_open z.property] at h
  simpa only [actualCoverDirection,actualPulledNativeDirection,dif_pos z.property] using h

theorem actualCoverDirection_native_germ (hS : S.GeometryConditions)
    (p : Completion.Surface d) (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) (v : Model 4) :
    actualCoverDirection (actualReferenceCoverCoefficients S hS p)
      (localLift S.bundle (S.atlas.charts p) T) v =ᶠ[𝓝 z.val]
      actualPulledNativeDirection S p T v := by
  filter_upwards [(S.atlas.charts p).offAxis_open.mem_nhds z.property] with x hx
  exact actualCoverDirection_native S hS p T hT ⟨x,hx⟩ v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder.actualCoverDirection_native
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder.actualCoverDirection_native_germ
