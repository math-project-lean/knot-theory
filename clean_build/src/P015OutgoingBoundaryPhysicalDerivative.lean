import P015OutgoingBoundaryNormal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapTubeProjectionOrientation
open GG41Product GG41ProductMeasure GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- Literal original boundary inverse is the zero-normal slice of its original
native cap chart, in every selected finite boundary chart. -/
theorem outgoingBoundaryParameter_capChart_inverse
    (i : OutgoingChartIndex x d n hn) (u : BoundaryCoord)
    (hu : u∈(outgoingFixedBoundaryChart x d n hn i).target) :
    outgoingBoundaryParameter x d n hn i u =
      (capFilledChartAt x d n hn i.val.val).symm (actualBoundaryModelInsert u) := by
  have hu' : u∈(actualBoundaryPartialChart x d n hn i.val).target := by
    simpa only [outgoingFixedBoundaryChart,outgoingBoundaryChart_target] using hu
  have h := actualBoundaryPartialChart_inverse x d n hn i.val u hu'
  change outgoingBoundaryParameter x d n hn i u =
    (capFilledChartAt x d n hn i.val.val).symm
      ((modelWithCornersEuclideanHalfSpace 4).symm (tangentialInsertCLM4 u)) at h
  have hi : (modelWithCornersEuclideanHalfSpace 4).symm (tangentialInsertCLM4 u) =
      actualBoundaryModelInsert u := (modelWithCornersEuclideanHalfSpace 4).left_inv (actualBoundaryModelInsert u)
  rwa [hi] at h

def outgoingBoundaryPhysicalParameter (i : OutgoingChartIndex x d n hn) (u : BoundaryCoord) : E4 :=
  capAmbientProjection x d n (outgoingBoundaryParameter x d n hn i u)

theorem outgoingBoundaryPhysicalParameter_value
    (i : OutgoingChartIndex x d n hn) (u : BoundaryCoord) :
    outgoingBoundaryPhysicalParameter x d n hn i u =
      ((outgoingFixedBoundaryChart x d n hn i).symm u).val.2.val := by
  rfl

/-- The actual physical fixed-boundary derivative is the original cap-inverse
physical derivative applied to the original tangential insertion, in every slot. -/
theorem outgoingBoundaryPhysicalParameter_derivative
    (i : OutgoingChartIndex x d n hn) (u : BoundaryCoord)
    (hu : u∈(outgoingFixedBoundaryChart x d n hn i).target)
    (hreg : outgoingBoundaryParameter x d n hn i u∈range (capCoverInclusion x d n)) :
    fderiv ℝ (outgoingBoundaryPhysicalParameter x d n hn i) u =
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4)
        (fun z : EuclideanHalfSpace 4 => capAmbientProjection x d n
          ((capFilledChartAt x d n hn i.val.val).symm z))
        (actualBoundaryModelInsert u)).comp tangentialInsertCLM4 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let c := capFilledChartAt x d n hn i.val.val
  let P := fun z : EuclideanHalfSpace 4 => capAmbientProjection x d n (c.symm z)
  have hu' : u∈(actualBoundaryPartialChart x d n hn i.val).target := by
    simpa only [outgoingFixedBoundaryChart,outgoingBoundaryChart_target] using hu
  have hi : I.symm (tangentialInsertCLM4 u)=actualBoundaryModelInsert u :=
    I.left_inv (actualBoundaryModelInsert u)
  have ht : actualBoundaryModelInsert u∈c.target := by
    have h := (actualBoundaryPartialChart_target_insert x d n hn i.val u hu').2
    change I.symm (tangentialInsertCLM4 u)∈c.target at h
    rwa [hi] at h
  have hc : ContMDiffAt I I ∞ c.symm (actualBoundaryModelInsert u) :=
    (contMDiffOn_chart_symm (I:=I) (n:=∞) (x:=i.val.val)).contMDiffAt
      (c.open_target.mem_nhds ht)
  have hr : c.symm (actualBoundaryModelInsert u)∈range (capCoverInclusion x d n) := by
    rw [←outgoingBoundaryParameter_capChart_inverse x d n hn i u hu]
    exact hreg
  have hP : ContMDiffAt I (𝓡 4) ∞ P (actualBoundaryModelInsert u) :=
    (capAmbientProjection_smoothAt x d n hn _ hr).comp _ hc
  have hcomp := (hP.mdifferentiableAt (by simp)).hasMFDerivAt.comp u
    ((actualBoundaryModelInsert_smooth u).mdifferentiableAt (by simp)).hasMFDerivAt
  have he : outgoingBoundaryPhysicalParameter x d n hn i =ᶠ[𝓝 u]
      P ∘ actualBoundaryModelInsert := by
    filter_upwards [(outgoingFixedBoundaryChart x d n hn i).open_target.mem_nhds hu] with v hv
    exact congrArg (capAmbientProjection x d n)
      (outgoingBoundaryParameter_capChart_inverse x d n hn i v hv)
  have h := hcomp.mfderiv
  have hIns : (mfderiv (modelWithCornersSelf ℝ BoundaryCoord) I actualBoundaryModelInsert u :
      BoundaryCoord →L[ℝ] E4)=tangentialInsertCLM4 := by
    ext v
    exact actualBoundaryModelInsert_tangent u v
  rw [mfderiv_eq_fderiv,hIns] at h
  exact he.fderiv_eq.trans h

#print axioms outgoingBoundaryPhysicalParameter_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
