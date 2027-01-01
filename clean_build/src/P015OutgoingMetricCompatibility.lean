import P015FixedProductGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
open Set Function Topology Filter
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 GG41Product GG41ProductMeasure
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- Both coordinate descriptions are the same original cap point, and their
actual inverse-chart derivatives satisfy the exact transition chain rule. -/
theorem outgoingBoundaryParameter_transition
    (i j : OutgoingChartIndex x d n hn) (p : BoundaryCoord)
    (hp : p ∈ ((outgoingFixedBoundaryChart x d n hn i).symm.trans
      (outgoingFixedBoundaryChart x d n hn j)).source) :
    let T := fun u => outgoingFixedBoundaryChart x d n hn j
      ((outgoingFixedBoundaryChart x d n hn i).symm u)
    outgoingBoundaryParameter x d n hn j (T p) = outgoingBoundaryParameter x d n hn i p ∧
    (outgoingBoundaryParameterTangent x d n hn j (T p)).comp (fderiv ℝ T p) =
      outgoingBoundaryParameterTangent x d n hn i p := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  let J := modelWithCornersSelf ℝ BoundaryCoord
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := actualBoundaryPartialChart x d n hn i.val
  let f := actualBoundaryPartialChart x d n hn j.val
  let T := fun u => f (e.symm u)
  have hp' : p ∈ (e.symm.trans f).source := by
    simpa only [outgoingFixedBoundaryChart,outgoingBoundaryChart_overlap] using hp
  have hTp : T p ∈ f.target := f.map_source hp'.2
  have heq_point : outgoingBoundaryParameter x d n hn j (T p) =
      outgoingBoundaryParameter x d n hn i p := by
    exact congrArg Subtype.val (f.left_inv hp'.2)
  have hf : f.MDifferentiable J J := mdifferentiable_chart (I := J) j.val
  have hparam : MDifferentiableAt J I (outgoingBoundaryParameter x d n hn j) (T p) :=
    (((actualBoundary_inclusion_smooth x d n hn) (f.symm (T p))).mdifferentiableAt (by simp)).comp
      (T p) (hf.symm.mdifferentiableAt hTp)
  have ht : DifferentiableAt ℝ T p :=
    ((actualBoundaryPartialChart_transition_smooth x d n hn i.val j.val).differentiableOn
      (by simp)).differentiableAt ((e.symm.trans f).open_source.mem_nhds hp')
  have hchain := hparam.hasMFDerivAt.comp p ht.hasFDerivAt.hasMFDerivAt
  have heq : outgoingBoundaryParameter x d n hn i =ᶠ[𝓝 p]
      (fun u => outgoingBoundaryParameter x d n hn j (T u)) := by
    filter_upwards [(e.symm.trans f).open_source.mem_nhds hp'] with u hu
    exact (congrArg Subtype.val (f.left_inv hu.2)).symm
  have hder := (hchain.congr_of_eventuallyEq heq).mfderiv
  dsimp only
  rw [show (fun u => outgoingFixedBoundaryChart x d n hn j
      ((outgoingFixedBoundaryChart x d n hn i).symm u)) = T from
    outgoingBoundaryChart_transition x d n hn i.val j.val]
  exact ⟨heq_point,hder.symm⟩

/-- The fixed-chart tensor is one actual global boundary metric, in both slots. -/
theorem outgoingFixedBoundaryForm_transition
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (i j : OutgoingChartIndex x d n hn) (p u v : BoundaryCoord)
    (hp : p ∈ ((outgoingFixedBoundaryChart x d n hn i).symm.trans
      (outgoingFixedBoundaryChart x d n hn j)).source) :
    let T := fun z => outgoingFixedBoundaryChart x d n hn j
      ((outgoingFixedBoundaryChart x d n hn i).symm z)
    outgoingFixedBoundaryForm x d n hn g j (T p) (fderiv ℝ T p u) (fderiv ℝ T p v) =
      outgoingFixedBoundaryForm x d n hn g i p u v := by
  dsimp only
  obtain ⟨heq,hD⟩ := outgoingBoundaryParameter_transition x d n hn i j p hp
  have hu := congrArg (fun L : BoundaryCoord →L[ℝ] E4 => L u) hD
  have hv := congrArg (fun L : BoundaryCoord →L[ℝ] E4 => L v) hD
  simp only [ContinuousLinearMap.comp_apply] at hu hv
  simp only [outgoingFixedBoundaryForm_apply]
  rw [heq,hu,hv]

#print axioms outgoingBoundaryParameter_transition
#print axioms outgoingFixedBoundaryForm_transition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
