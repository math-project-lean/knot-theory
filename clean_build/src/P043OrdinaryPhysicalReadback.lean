import P043OrdinaryMetricReadback
import P043PhysicalGlobalFrameBase

/-! Literal physical value and colour coefficient in the unchanged ordinary
chart, read in the actual original global adjoint frame. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryPhysicalReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG02.OriginalFrame809
open KnotHolonomy.P002I02 P026Ordinary P026OrdinaryCurvature
open P043OrdinaryMetricReadback
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
  (p : Complement S.completion) (z : E4)

theorem fixed_point :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ordinaryPoint x d S q a z∈(extChartAt (𝓡 4) p).source →
    originalRegularPoint S p (actualCoordinates x d S q a p z)=ordinaryPoint x d S q a z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hp
  simpa [originalRegularPoint,actualCoordinates,extChartAt] using
      (extChartAt (𝓡 4) p).left_inv hp

theorem tensor_readback {r : ℕ} (T : CovariantTensor S.bundle r)
    (β : ℝ) (hz : z∈ordinarySource x d S β q a) (v : Fin r→E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ordinaryPoint x d S q a z∈(extChartAt (𝓡 4) p).source →
    KnotHolonomy.P043PhysicalGlobalFrame.tensor S T p (actualCoordinates x d S q a p z)
      (fun j=>fderiv ℝ (actualCoordinates x d S q a p) z (v j))=
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q a z)).symm
        (T (ordinaryPoint x d S q a z)
          (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (v j))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hp
  change (actualOriginalFrame S.bundle
    (originalRegularPoint S p (actualCoordinates x d S q a p z))).symm
      (T (originalRegularPoint S p (actualCoordinates x d S q a p z))
        (fun j=>originalPreferredChartTangentMap S p (actualCoordinates x d S q a p z)
          (fderiv ℝ (actualCoordinates x d S q a p) z (v j))))=_
  have hv : (fun j=>originalPreferredChartTangentMap S p (actualCoordinates x d S q a p z)
      (fderiv ℝ (actualCoordinates x d S q a p) z (v j)))=
      (fun j=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (v j)) := by
    funext j
    exact tangent_fixed_chart x d n S q a β p z (v j) hz hp
  rw [hv,fixed_point x d S q a p z hp]

theorem coefficient_read (β : ℝ) (hz : z∈ordinarySource x d S β q a)
    (v : E4) (c : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ordinaryPoint x d S q a z∈(extChartAt (𝓡 4) p).source →
    actualCoefficients x d S β q a z v c=
      KnotHolonomy.P043PhysicalGlobalFrame.coefficient S p (actualCoordinates x d S q a p z)
        (fderiv ℝ (actualCoordinates x d S q a p) z v) c := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hp
  rw [actualCoefficients_on x d S β q a ⟨z,hz⟩]
  change originalFrameConnection S.bundle (actualAmbientSection S.bundle)
      (actualAmbientSection_smooth S.bundle) S.adjoint S.reference S.nativeAdjoint
      (actualOriginalPoint S.bundle (ordinaryPoint x d S q a z))
      (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z v) c =
    originalFrameConnection S.bundle (actualAmbientSection S.bundle)
      (actualAmbientSection_smooth S.bundle) S.adjoint S.reference S.nativeAdjoint
      (actualOriginalPoint S.bundle
        (originalRegularPoint S p (actualCoordinates x d S q a p z)))
      (originalPreferredChartTangentMap S p (actualCoordinates x d S q a p z)
        (fderiv ℝ (actualCoordinates x d S q a p) z v)) c
  rw [fixed_point x d S q a p z hp,tangent_fixed_chart x d n S q a β p z v hz hp]

#print axioms tensor_readback
#print axioms coefficient_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrdinaryPhysicalReadback
