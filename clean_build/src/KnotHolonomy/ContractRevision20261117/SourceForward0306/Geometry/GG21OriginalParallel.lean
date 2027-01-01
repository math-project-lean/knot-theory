import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndMatrixDictionary
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21TracePair
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndBoundaryCurve
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalParallel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit
open GG21PhysicalCoefficient GG21PhysicalTransport GG21ActualBoundaryForward GG21AdjointForward
open GG21EndMatrixDictionary GG21TracePair GG21EndBoundaryCurve
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def originalPhysicalTransport (side : Bool) (anchor : physicalEndOpen S.completion side)
    (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hdom : ∀t,(gamma t).val ∈ actualEndOpen S.completion side)
    (t0 : ℝ) (A : Fiber S.bundle (gamma t0)) (t : ℝ) : Fiber S.bundle (gamma t) :=
  adjointFibreMap S.bundle side (gamma t0) (gamma t) (hdom t0) (hdom t)
    (givenPhase (actualBoundaryCurveScalarIntegrand S side (originalBoundaryCurve S side anchor gamma)) t0 t) A

theorem originalPhysicalTransport_coefficient (side : Bool) (anchor : physicalEndOpen S.completion side)
    (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hdom : ∀t,(gamma t).val ∈ actualEndOpen S.completion side)
    (t0 : ℝ) (A : Fiber S.bundle (gamma t0)) (t : ℝ) :
    originalAdjointEndFrame S.bundle side (gamma t) (hdom t)
      (originalPhysicalTransport S side anchor gamma hdom t0 A t) =
    originalBoundaryAdjointCurve S side (originalBoundaryCurve S side anchor gamma) t0
      (originalAdjointEndFrame S.bundle side (gamma t0) (hdom t0) A) t :=
  adjointFibreMap_coefficient S.bundle side (gamma t0) (gamma t) (hdom t0) (hdom t) _ A

theorem originalPhysicalTransport_pair (side : Bool) (anchor : physicalEndOpen S.completion side)
    (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hdom : ∀t,(gamma t).val ∈ actualEndOpen S.completion side)
    (t0 : ℝ) (A : Fiber S.bundle (gamma t0)) (t : ℝ) (B : Fiber S.bundle (gamma t)) :
    ⟪originalPhysicalTransport S side anchor gamma hdom t0 A t,B⟫_ℝ =
    tracePair (modelMatrix (originalBoundaryAdjointCurve S side
      (originalBoundaryCurve S side anchor gamma) t0
      (originalAdjointEndFrame S.bundle side (gamma t0) (hdom t0) A) t))
      (endMatrix S side (gamma t) B) := by
  rw [← originalAdjointEndFrame_inner S.bundle side (gamma t) (hdom t),
    original_inner_tracePair,originalPhysicalTransport_coefficient,
    ← endMatrix_originalFrame S side (gamma t) (hdom t)]

/-- Intrinsic parallel equation for the ORIGINAL physical connection, tested
against every original smooth adjoint section. The transport was constructed
from the given boundary coefficient, not an expected character or a log. -/
theorem originalPhysicalTransport_metric_parallel (hS : S.GeometryConditions)
    (hAb : AbelianBoundary S) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hdom : ∀t,(gamma t).val ∈ actualEndOpen S.completion side)
    (t0 : ℝ) (A : Fiber S.bundle (gamma t0))
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T) (t : ℝ)
    (ht : 1 < actualAttachedTime d (gamma t).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma →
    HasDerivAt (fun s=>⟪originalPhysicalTransport S side anchor gamma hdom t0 A s,T (gamma s)⟫_ℝ)
      ⟪originalPhysicalTransport S side anchor gamma hdom t0 A t,
        S.nativeAdjoint.val T (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1)⟫_ℝ t := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hg
  let beta := originalBoundaryCurve S side anchor gamma
  let A0 := originalAdjointEndFrame S.bundle side (gamma t0) (hdom t0) A
  let F := fun s=>modelMatrix (originalBoundaryAdjointCurve S side beta t0 A0 s)
  let Gm := fun s=>endMatrix S side (gamma s) (T (gamma s))
  let X := mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1
  let H := (S.boundary side).val (endBoundary S.completion side anchor (gamma t))
    (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) (gamma t) X)
  let D := endMatrix S side (gamma t) (S.nativeAdjoint.val T (gamma t) X)
  have hb := originalBoundaryCurve_smooth S side anchor gamma hdom hg
  have hf := originalBoundaryAdjointCurve_matrix_ODE S hAb side beta hb t0 A0 t
  rw [originalBoundaryCurve_tangent S side anchor gamma t (hdom t) (hg t)] at hf
  have hf' : ∀i j,HasDerivAt (fun s=>F s i j) (-(H*F t-F t*H) i j) t :=
    fun i j=>hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j
  have hg' : ∀i j,HasDerivAt (fun s=>Gm s i j) ((D-(H*Gm t-Gm t*H)) i j) t :=
    fun i j=>originalEndTestMatrix_hasDerivAt S hS side anchor T hT gamma t (hdom t) ht i j (hg t)
  have hp := tracePair_parallel_hasDerivAt H F Gm D t hf' hg'
  simpa only [F,Gm,D,A0,beta,← originalPhysicalTransport_pair] using hp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalParallel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalParallel.originalPhysicalTransport_metric_parallel
