import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24PhysicalFrameReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24FrameCurveODE
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG20 GG22 GG21WithinPacket GG21WithinEndpoint GG21OutgoingPositivePacket
open GG21EndBoundaryCurve GG21EndMatrixDictionary GG21TracePair
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
include hPositive D20

/-- The actual constructed physical frame is parallel for the ORIGINAL
reference connection in metric-dual form, against every original smooth test
section. No frame-parallelism premise appears among the inputs. -/
theorem actualCanonicalPhysicalFrame_metric_parallel
    (e : ℝ→ActualPulledEndCover x d S) (he : Continuous e)
    (v : GG26CanonicalFibre.V S hS hAb anchor)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (t : ℝ) (ht : 1 < actualAttachedTime d.disk (e t).val.2.val.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun s=>(e s).val.2.val) →
    HasDerivAt (fun s=>⟪actualCanonicalPhysicalFrame x d S hS hAb anchor (e s) v,T (e s).val.2.val⟫_ℝ)
      ⟪actualCanonicalPhysicalFrame x d S hS hAb anchor (e t) v,
        S.nativeAdjoint.val T (e t).val.2.val
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (fun s=>(e s).val.2.val) t 1)⟫_ℝ t := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hg
  let gamma := fun s=>(e s).val.2.val
  let L := fun s=>(e s).val.1
  let a0 := originalAnchor S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor)
  let beta := originalBoundaryCurve S true a0 gamma
  let A0 := actualCanonicalInitialCoefficient x d S hS hAb anchor v
  let F := fun s=>modelMatrix (actualChosenCoverModelFrame x d S hAb (L s) A0)
  let Gm := fun s=>endMatrix S true (gamma s) (T (gamma s))
  let X := mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1
  let H := (S.boundary true).val (endBoundary S.completion true a0 (gamma t))
    (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion true a0) (gamma t) X)
  let D := endMatrix S true (gamma t) (S.nativeAdjoint.val T (gamma t) X)
  have hdom (s : ℝ) : (gamma s).val ∈ actualEndOpen S.completion true := (e s).val.2.property
  have hL : Continuous L := (continuous_fst.comp continuous_subtype_val).comp he
  have hb := originalBoundaryCurve_smooth S true a0 gamma hdom hg
  have hproj : (fun s=>actualBoundaryCoverProjection x d n (L s))=beta := by
    funext s
    exact (e s).property.trans (actualPhysicalProjection_originalBoundary S.completion true a0 (e s).val.2)
  have hbeta : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 3) ∞
      (fun s=>actualBoundaryCoverProjection x d n (L s)) t := by
    rw [hproj]
    exact hb t
  have hf := actualChosenCoverModelFrame_curve_matrix_ODE x d S hS hAb hPositive anchor D20
    L t hL.continuousAt hbeta A0
  dsimp only at hf
  have hc1 := congrArg (fun b : ℝ→KnotHolonomy.Family.KnotComplement.Complement d.representative=>
    (S.boundary true).val (b t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) b t 1)) hproj
  have hc2 := congrArg ((S.boundary true).val (beta t))
    (originalBoundaryCurve_tangent S true a0 gamma t (hdom t) (hg t))
  have hc : (S.boundary true).val (actualBoundaryCoverProjection x d n (L t))
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) (fun s=>actualBoundaryCoverProjection x d n (L s)) t 1)=H :=
    hc1.trans hc2
  rw [hc] at hf
  have hf' : ∀ i j,HasDerivAt (fun s=>F s i j) (-(H*F t-F t*H) i j) t :=
    fun i j=>hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j
  have hg' : ∀i j,HasDerivAt (fun s=>Gm s i j) ((D-(H*Gm t-Gm t*H)) i j) t :=
    fun i j=>originalEndTestMatrix_hasDerivAt S hS true a0 T hT gamma t (hdom t) ht i j (hg t)
  have hp := tracePair_parallel_hasDerivAt H F Gm D t hf' hg'
  simpa only [F,Gm,D,X,A0,gamma,L,←actualCanonicalPhysicalFrame_pair] using hp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualCanonicalPhysicalFrame_metric_parallel
