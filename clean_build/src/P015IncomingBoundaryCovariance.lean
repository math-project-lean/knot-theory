import P015IncomingFixedParameter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GG41Original GG41Product GG41IncomingMeasure

def incomingFixedTransition (i j : IncomingChartIndex) (u : BoundaryCoord) : BoundaryCoord :=
  incomingFixedBoundaryChart j ((incomingFixedBoundaryChart i).symm u)

def incomingFixedOverlap (i j : IncomingChartIndex) : TopologicalSpace.Opens BoundaryCoord :=
  ⟨((incomingFixedBoundaryChart i).symm.trans (incomingFixedBoundaryChart j)).source,
    ((incomingFixedBoundaryChart i).symm.trans (incomingFixedBoundaryChart j)).open_source⟩

theorem incomingFixedTransition_smoothAt (i j : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ incomingFixedOverlap i j) :
    ContDiffAt ℝ ∞ (incomingFixedTransition i j) u := by
  exact (incomingBoundaryChart_transition_smooth i.val j.val).contDiffAt
    ((incomingFixedOverlap i j).isOpen.mem_nhds hu)

theorem incomingFixedTransition_target (i j : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ incomingFixedOverlap i j) :
    incomingFixedTransition i j u ∈ (incomingFixedBoundaryChart j).target :=
  (incomingFixedBoundaryChart j).map_source hu.2

theorem incomingFixedTransition_inverse (i j : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ incomingFixedOverlap i j) :
    (incomingFixedBoundaryChart j).symm (incomingFixedTransition i j u) =
      (incomingFixedBoundaryChart i).symm u :=
  (incomingFixedBoundaryChart j).left_inv hu.2

/-- Exact inverse-chart derivative identity on the actual native overlap. -/
theorem incomingFixedBoundaryTangent_transition (i j : IncomingChartIndex) (u v : BoundaryCoord)
    (hu : u ∈ incomingFixedOverlap i j) :
    incomingFixedBoundaryTangent j (incomingFixedTransition i j u)
      (fderiv ℝ (incomingFixedTransition i j) u v) = incomingFixedBoundaryTangent i u v := by
  have hgerm : (fun w => (incomingFixedBoundaryChart j).symm (incomingFixedTransition i j w))
      =ᶠ[𝓝 u] (incomingFixedBoundaryChart i).symm := by
    filter_upwards [(incomingFixedOverlap i j).isOpen.mem_nhds hu] with w hw
    exact incomingFixedTransition_inverse i j w hw
  have hi := (incomingFixedBoundaryChart_inverse_smoothAt j _
    (incomingFixedTransition_target i j u hu)).mdifferentiableAt (by simp)
  have ht := (incomingFixedTransition_smoothAt i j u hu).contMDiffAt.mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply u hi ht v
  have he := congrArg (fun L : BoundaryCoord →L[ℝ] NativeBoundaryCoord => L v)
    (hgerm.mfderiv_eq (I := modelWithCornersSelf ℝ BoundaryCoord) (I' := 𝓡 3))
  have hv := hc.symm.trans he
  change incomingFixedBoundaryTangent j (incomingFixedTransition i j u)
      (mfderiv (modelWithCornersSelf ℝ BoundaryCoord) (modelWithCornersSelf ℝ BoundaryCoord)
        (incomingFixedTransition i j) u v) = incomingFixedBoundaryTangent i u v at hv
  rw [mfderiv_eq_fderiv] at hv
  exact hv

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hn : 0 < n)

/-- Both actual inverse-chart tangent slots transform together for the same native gY. -/
theorem incomingFixedBoundaryForm_covariance (i j : IncomingChartIndex)
    (u v w : BoundaryCoord) (hu : u ∈ incomingFixedOverlap i j) :
    incomingFixedBoundaryForm x d S hn i u v w =
      incomingFixedBoundaryForm x d S hn j (incomingFixedTransition i j u)
        (fderiv ℝ (incomingFixedTransition i j) u v)
        (fderiv ℝ (incomingFixedTransition i j) u w) := by
  simp only [incomingFixedBoundaryForm_apply,
    incomingFixedBoundaryTangent_transition i j u v hu,
    incomingFixedBoundaryTangent_transition i j u w hu]
  exact congrArg (fun y : UnitS3 => incomingNativeBoundaryTensor x d S hn y
    (incomingFixedBoundaryTangent i u v) (incomingFixedBoundaryTangent i u w))
    (incomingFixedTransition_inverse i j u hu).symm

#print axioms incomingFixedBoundaryTangent_transition
#print axioms incomingFixedBoundaryForm_covariance

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
