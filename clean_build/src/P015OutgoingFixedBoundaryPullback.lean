import P015OutgoingBoundaryMetricPullback
import P015FixedMetricSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceSmoothTensorPullback
open KnotHolonomy.Dots.SharedGeometry
open GG41Product GG41ProductMeasure
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- Literal cap parameter underlying the transported original finite chart. -/
theorem outgoingFixedBoundary_cap_parameter (i : OutgoingChartIndex x d n hn) :
    (fun q : BoundaryCoord => ((outgoingFixedBoundaryChart x d n hn i).symm q).val.1) =
      outgoingBoundaryParameter x d n hn i := by
  funext q
  exact (GG40OriginalCollar.gc01ActualBoundaryOriginalGG25Homeomorph_symm_cap x d n hn
    ((outgoingFixedBoundaryChart x d n hn i).symm q)).symm.trans
      (outgoingBoundaryParameter_sameGG25 x d n hn i q)

/-- Fixed-chart readback uses the actual inverse derivative in BOTH slots. -/
theorem outgoingFixedBoundaryForm_native_pullback
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (i : OutgoingChartIndex x d n hn) (q u v : BoundaryCoord) :
    letI := outgoingBoundaryChartedSpace x d n hn
    MDifferentiableAt (modelWithCornersSelf ℝ BoundaryCoord) (modelWithCornersSelf ℝ BoundaryCoord)
      (outgoingFixedBoundaryChart x d n hn i).symm q →
    outgoingBoundaryMetric x d n hn g ((outgoingFixedBoundaryChart x d n hn i).symm q)
      (mfderiv (modelWithCornersSelf ℝ BoundaryCoord) (modelWithCornersSelf ℝ BoundaryCoord)
        (outgoingFixedBoundaryChart x d n hn i).symm q u)
      (mfderiv (modelWithCornersSelf ℝ BoundaryCoord) (modelWithCornersSelf ℝ BoundaryCoord)
        (outgoingFixedBoundaryChart x d n hn i).symm q v) =
      outgoingFixedBoundaryForm x d n hn g i q u v := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  intro he
  let J := modelWithCornersSelf ℝ BoundaryCoord
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := outgoingFixedBoundaryChart x d n hn i
  let f := fun y : OutgoingBoundary x d n => y.val.1
  have hf := (outgoingBoundary_cap_smooth x d n hn).mdifferentiable (by simp)
  have hD := mfderiv_comp q (hf (e.symm q)) he
  have heq : f ∘ e.symm = outgoingBoundaryParameter x d n hn i :=
    outgoingFixedBoundary_cap_parameter x d n hn i
  rw [heq] at hD
  have hDu : outgoingBoundaryParameterTangent x d n hn i q u =
      mfderiv J I f (e.symm q) (mfderiv J J e.symm q u) := congrArg (fun L => L u) hD
  have hDv : outgoingBoundaryParameterTangent x d n hn i q v =
      mfderiv J I f (e.symm q) (mfderiv J J e.symm q v) := congrArg (fun L => L v) hD
  have h := congrArg (fun T => T (e.symm q) (mfderiv J J e.symm q u) (mfderiv J J e.symm q v))
    (outgoingBoundaryMetric_pullback x d n hn g)
  change _ = g (f (e.symm q))
    (mfderiv J I f (e.symm q) (mfderiv J J e.symm q u))
    (mfderiv J I f (e.symm q) (mfderiv J J e.symm q v)) at h
  have hpt : f (e.symm q) = outgoingBoundaryParameter x d n hn i q := congrFun heq q
  rw [hpt] at h
  exact h.trans (congrArg₂ (fun a b : E4 => g (outgoingBoundaryParameter x d n hn i q) a b)
    hDu.symm hDv.symm)

#print axioms outgoingFixedBoundaryForm_native_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
