import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBallInclusionSmooth
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

/-- Original ball OPEN-subtype inclusion has bijective tangent map even at
the ball boundary. The older boundaryless-only helper is NOT used here. -/
theorem actualBall_openSubtype_tangent_bijective (U : TopologicalSpace.Opens ClosedBall4)
    (p : U) :
    Bijective (mfderiv (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersEuclideanHalfSpace 4) (Subtype.val : U → ClosedBall4) p) := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ E4
  have hp : p.val ∈ (chartAt (EuclideanHalfSpace 4) p.val).source := mem_chart_source _ p.val
  have hu : p ∈ (chartAt (EuclideanHalfSpace 4) p).source := mem_chart_source _ p
  have hpe : p.val ∈ (extChartAt I p.val).source := by
    simpa only [extChartAt,OpenPartialHomeomorph.extend_source] using hp
  have hue : p ∈ (extChartAt I p).source := by
    simpa only [extChartAt,OpenPartialHomeomorph.extend_source] using hu
  have hparent := isInvertible_mfderiv_extChartAt (I := I) hpe
  have hopen := isInvertible_mfderiv_extChartAt (I := I) hue
  have hci : ContMDiff I I ∞ (Subtype.val : U → ClosedBall4) := contMDiff_subtype_val
  have hd := (hci p).mdifferentiableAt (by simp)
  have ho := (mdifferentiableOn_extChartAt (I := I) (x := p.val) p.val hp).mdifferentiableAt
    ((chartAt (EuclideanHalfSpace 4) p.val).open_source.mem_nhds hp)
  have hc := ho.hasMFDerivAt.comp p hd.hasMFDerivAt
  have he : mfderiv I J (extChartAt I p) p =
      (mfderiv I J (extChartAt I p.val) p.val).comp
        (mfderiv I I (Subtype.val : U → ClosedBall4) p) := hc.mfderiv
  constructor
  · intro a b hab
    apply hopen.injective
    have h := congrArg (mfderiv I J (extChartAt I p.val) p.val) hab
    have ha := congrArg (fun L => L a) he
    have hb := congrArg (fun L => L b) he
    exact ha.trans (h.trans hb.symm)
  · intro v
    obtain ⟨a,ha⟩ := hopen.surjective (mfderiv I J (extChartAt I p.val) p.val v)
    refine ⟨a,hparent.injective ?_⟩
    have h := congrArg (fun L => L a) he
    exact h.symm.trans ha

#print axioms actualBall_openSubtype_tangent_bijective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
