import KnotHolonomy.ContractRevision20261125.P003.BoundaryCoverConnectionPullback
import KnotHolonomy.ContractRevision20261125.P003.BoundaryOrbifoldLiftSmoothness

/-!
Exact chain rule for the original cover connection and original adjoint
section. The off-axis derivative is the original fderivWithin; openness
and the proved localLift smoothness turn it into the differential of the
literal composed lift. No replacement coefficient or jet hypothesis occurs.
The internal smooth map L is to be supplied by the actual geometric lift.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryCoverConnectionChain
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open ASDSectors ASDAdjoint BoundaryAdjointModel
open BoundaryCoverConnectionPullback BoundaryOrbifoldLiftSmoothness

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable {n : ℕ} {omega : ℝ}

def pulledLift (E : FramedSU2Bundle.{u} d G) (C : OrbifoldChart E n omega)
    (T : Section E) (L : Model 3 → Model 4) (x : Model 3) : HilbertSU2 :=
  modelIdentification.val (localLift E C T (L x))

theorem pulledLift_contDiffOn (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    (C : OrbifoldChart E n omega) (T : Section E) (hT : SmoothSection E J T)
    (L : Model 3 → Model 4) (U : Set (Model 3))
    (hL : ContDiffOn ℝ ∞ L U) (hLU : MapsTo L U (OffAxisSource (G := G) n C.chart)) :
    ContDiffOn ℝ ∞ (pulledLift E C T L) U :=
  modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
    ((localLift_contDiffOn E J C T hT).comp hL hLU)

/-- The exact original fderivWithin becomes the derivative of the composed
actual local lift. Only ordinary pointwise differentiability of L is needed. -/
theorem localLift_comp_fderiv (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    (C : OrbifoldChart E n omega) (T : Section E) (hT : SmoothSection E J T)
    (L : Model 3 → Model 4) (x : Model 3) (hL : DifferentiableAt ℝ L x)
    (hx : L x ∈ OffAxisSource (G := G) n C.chart) :
    fderiv ℝ (fun y => localLift E C T (L y)) x =
      (fderivWithin ℝ (localLift E C T) (OffAxisSource (G := G) n C.chart) (L x)).comp
        (fderiv ℝ L x) := by
  have hf : DifferentiableAt ℝ (localLift E C T) (L x) :=
    ((localLift_contDiffOn E J C T hT).contDiffAt (C.offAxis_open.mem_nhds hx)).differentiableAt
      (by simp)
  rw [fderivWithin_of_isOpen C.offAxis_open hx]
  exact (hf.hasFDerivAt.comp x hL.hasFDerivAt).fderiv

theorem pulledLift_fderiv (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    (C : OrbifoldChart E n omega) (T : Section E) (hT : SmoothSection E J T)
    (L : Model 3 → Model 4) (x v : Model 3) (hL : DifferentiableAt ℝ L x)
    (hx : L x ∈ OffAxisSource (G := G) n C.chart) :
    fderiv ℝ (pulledLift E C T L) x v = modelIdentification.val
      (fderivWithin ℝ (localLift E C T) (OffAxisSource (G := G) n C.chart) (L x)
        (fderiv ℝ L x v)) := by
  have hf : DifferentiableAt ℝ (localLift E C T) (L x) :=
    ((localLift_contDiffOn E J C T hT).contDiffAt (C.offAxis_open.mem_nhds hx)).differentiableAt
      (by simp)
  let e := modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap
  have he := (e.hasFDerivAt.comp x (hf.hasFDerivAt.comp x hL.hasFDerivAt)).fderiv
  rw [fderivWithin_of_isOpen C.offAxis_open hx]
  exact congrArg (fun D : Model 3 →L[ℝ] HilbertSU2 => D v) he

/-- SAME hS, SAME original nativeAdjoint and coverTangent, with the true
native pulled coefficient. The left derivative now differentiates the
composed section itself in the native three-dimensional direction. -/
theorem original_connection_chain_at (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (L : Model 3 → Model 4) (x v : Model 3) (hL : DifferentiableAt ℝ L x)
    (hx : L x ∈ OffAxisSource (G := S.completion) n (S.atlas.charts a).chart) :
    fderiv ℝ (pulledLift S.bundle (S.atlas.charts a) T L) x v +
      nativeCoefficient S hS a L x v (pulledLift S.bundle (S.atlas.charts a) T L x) =
      modelIdentification.val ((S.atlas.charts a).fiberIsometry ⟨L x,hx⟩
        (S.nativeAdjoint.val T (coverPoint n (S.atlas.charts a).chart ⟨L x,hx⟩)
          (coverTangent n (S.atlas.charts a).chart ⟨L x,hx⟩ (fderiv ℝ L x v)))) := by
  rw [pulledLift_fderiv S.bundle S.adjoint (S.atlas.charts a) T hT L x v hL hx]
  exact original_connection_readback S hS a T hT ⟨L x,hx⟩ (fderiv ℝ L x v)

theorem original_connection_chain (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (L : Model 3 → Model 4) (U : Set (Model 3)) (hU : IsOpen U)
    (hL : ContDiffOn ℝ ∞ L U)
    (hLU : MapsTo L U (OffAxisSource (G := S.completion) n (S.atlas.charts a).chart))
    (x : Model 3) (hx : x ∈ U) (v : Model 3) :
    fderiv ℝ (pulledLift S.bundle (S.atlas.charts a) T L) x v +
      nativeCoefficient S hS a L x v (pulledLift S.bundle (S.atlas.charts a) T L x) =
      modelIdentification.val ((S.atlas.charts a).fiberIsometry ⟨L x,hLU hx⟩
        (S.nativeAdjoint.val T (coverPoint n (S.atlas.charts a).chart ⟨L x,hLU hx⟩)
          (coverTangent n (S.atlas.charts a).chart ⟨L x,hLU hx⟩ (fderiv ℝ L x v)))) :=
  original_connection_chain_at S hS a T hT L x v
    ((hL.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) (hLU hx)

#print axioms localLift_comp_fderiv
#print axioms original_connection_chain_at
#print axioms original_connection_chain

end KnotHolonomy.ContractRevision20261125.P003.BoundaryCoverConnectionChain
