import P037ActualCylinderNativeAtlases
import P015IncomingOrientationCompatibility

/-! The actual cylinder inverse charts have the unchanged original boundary
inverse derivative and literal raw-time derivative one, in every tangent slot. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
open Geometry.GG41IncomingMeasure
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open P037ActualNative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity

section Generic
variable {Y E H : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace H Y] (I : ModelWithCorners ℝ E H)
  (e : BoundaryCoord → Y) (a : ℝ)

def rawInverseParameter (z : E4) : Y × ℝ :=
  (e (originalProductCoordinates z).1,(originalProductCoordinates z).2-a)

theorem rawInverseParameter_derivative (z v : E4)
    (he : MDifferentiableAt 𝓘(ℝ,BoundaryCoord) I e (originalProductCoordinates z).1) :
    mfderiv (𝓡 4) (I.prod 𝓘(ℝ,ℝ)) (rawInverseParameter e a) z v =
      (mfderiv 𝓘(ℝ,BoundaryCoord) I e (originalProductCoordinates z).1 (originalProductCoordinates v).1,
        (originalProductCoordinates v).2) := by
  let A : E4 →L[ℝ] BoundaryCoord := (ContinuousLinearMap.fst ℝ BoundaryCoord ℝ).comp
    originalProductCoordinates.toContinuousLinearMap
  let T : E4 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ BoundaryCoord ℝ).comp
    originalProductCoordinates.toContinuousLinearMap
  have hA := (A.hasMFDerivAt (x:=z)).mdifferentiableAt
  have hB := he.comp z hA
  have hT := (T.hasFDerivAt (x:=z)).sub_const a
  have htm : HasMFDerivAt (𝓡 4) 𝓘(ℝ,ℝ) (fun p => T p-a) z T := hT.hasMFDerivAt
  have hb := mfderiv_comp_apply z he hA v
  rw [(A.hasMFDerivAt (x:=z)).mfderiv] at hb
  have hp := congrArg (fun L : E4 →L[ℝ] (E × ℝ) => L v)
    (mfderiv_prodMk hB htm.mdifferentiableAt)
  change mfderiv (𝓡 4) (I.prod 𝓘(ℝ,ℝ)) (rawInverseParameter e a) z v =
    (mfderiv (𝓡 4) I (e ∘ A) z v,mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (fun p => T p-a) z v) at hp
  rw [hb,htm.mfderiv] at hp
  exact hp
end Generic

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

theorem outgoingCylinder_inverse_derivative (ia : OutgoingChartIndex x d n hn × ℝ) (z v : E4)
    (hz : z ∈ (outgoingCylinderChartE4 x d n hn ia).target) :
    mfderiv (𝓡 4) OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn ia).symm z v =
      (mfderiv 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord) (outgoingFixedBoundaryChart x d n hn ia.1).symm
        (originalProductCoordinates z).1 (originalProductCoordinates v).1,(originalProductCoordinates v).2) := by
  have hb : (originalProductCoordinates z).1 ∈ (outgoingFixedBoundaryChart x d n hn ia.1).target := hz.2.1
  have he := ((outgoingFixedBoundaryChart_native_smooth x d n hn ia.1).2 _ hb).mdifferentiableWithinAt (by simp)
  have he' := he.mdifferentiableAt ((outgoingFixedBoundaryChart x d n hn ia.1).open_target.mem_nhds hb)
  exact rawInverseParameter_derivative 𝓘(ℝ,BoundaryCoord)
    (outgoingFixedBoundaryChart x d n hn ia.1).symm ia.2 z v he'

theorem incomingCylinder_inverse_derivative (ia : IncomingChartIndex × ℝ) (z v : E4)
    (hz : z ∈ (incomingCylinderChartE4 ia).target) :
    mfderiv (𝓡 4) SphereTimeModel (incomingCylinderChartE4 ia).symm z v =
      (incomingFixedBoundaryTangent ia.1 (originalProductCoordinates z).1 (originalProductCoordinates v).1,
        (originalProductCoordinates v).2) := by
  have hb : (originalProductCoordinates z).1 ∈ (incomingFixedBoundaryChart ia.1).target := hz.2.1
  exact rawInverseParameter_derivative (𝓡 3) (incomingFixedBoundaryChart ia.1).symm ia.2 z v
    ((incomingFixedBoundaryChart_inverse_smoothAt ia.1 _ hb).mdifferentiableAt (by simp))

#print axioms outgoingCylinder_inverse_derivative
#print axioms incomingCylinder_inverse_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
