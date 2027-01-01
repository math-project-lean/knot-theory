import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01LocalLiftTotalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNativeBase
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GG20 GG22 GG13CoverNative
universe u
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p : Completion.Surface d.disk) (gamma : P→Model 4)
  (hoff : ∀s,gamma s∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
  (hend : ∀s,(coverPoint n (S.atlas.charts p).chart ⟨gamma s,hoff s⟩).val∈actualEndOpen S.completion true)

def actualNativeEndPoint (s : P) : physicalEndOpen S.completion true :=
  ⟨coverPoint n (S.atlas.charts p).chart ⟨gamma s,hoff s⟩,hend s⟩

theorem actualNativeEndPoint_continuousAt (t : P) (hg : ContDiffAt ℝ ∞ gamma t) :
    ContinuousAt (actualNativeEndPoint x d S p gamma hoff hend) t := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let q0 := coverPoint n (S.atlas.charts p).chart ⟨gamma t,hoff t⟩
  have he : (fun s=>coverPoint n (S.atlas.charts p).chart ⟨gamma s,hoff s⟩)=
      coverBaseExtension S p q0 ∘ gamma := by
    funext s
    exact (coverBaseExtension_apply S p q0 ⟨gamma s,hoff s⟩).symm
  have hq : ContMDiffAt 𝓘(ℝ,P) (𝓡 4) ∞
      (fun s=>coverPoint n (S.atlas.charts p).chart ⟨gamma s,hoff s⟩) t := by
    rw [he]
    exact (coverBaseExtension_smoothAt S p q0 ⟨gamma t,hoff t⟩).comp t hg.contMDiffAt
  exact tendsto_subtype_rng.mpr hq.continuousAt

/-- A genuine local native spatial branch, constructed from the actual cap
cover. The native projection equality is proved, never taken as an input. -/
def actualNativeSpatialBranch (t s : P) : ActualBoundaryCover x d n :=
  actualPhysicalLocalLift x d S.completion n
    (actualNativeEndPoint x d S p gamma hoff hend t)
    (actualNativeEndPoint x d S p gamma hoff hend s)

theorem actualNativeSpatialBranch_projection (t s : P) :
    actualBoundaryCoverProjection x d n (actualNativeSpatialBranch x d S p gamma hoff hend t s)=
      actualPhysicalEndProjection S.completion true
        (actualNativeEndPoint x d S p gamma hoff hend s) :=
  actualPhysicalLocalLift_projection x d S.completion n _ _

theorem actualNativeSpatialBranch_continuousAt (t : P) (hg : ContDiffAt ℝ ∞ gamma t) :
    ContinuousAt (actualNativeSpatialBranch x d S p gamma hoff hend t) t :=
  (actualPhysicalLocalLift_continuousAt x d S.completion n _).comp
    (actualNativeEndPoint_continuousAt x d S p gamma hoff hend t hg)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualNativeSpatialBranch_projection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualNativeSpatialBranch_continuousAt
