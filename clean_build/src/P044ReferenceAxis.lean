import ReferenceFields
import P044AxisLimit
import P044OriginalReferenceTails

/-! PH04 existence, exact physical recovery, and only then uniqueness;
PH05 per-original-a compensated-axis tail control. The actual canonical
reference choice is reused from each original solution, and no relation
or tail-zero condition is introduced as a new input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ReferenceAxis
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020
open KnotHolonomy.ContractRevision20261025
open NativeAxisCurvatureUniqueness NativeSurfaceEndRegularity
open NativeOriginalSolutionCurvature PositiveWeightSupply
open P044Recovery P044Compensated P044AxisLimit P044NativeScalar
open P037SameWitness

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- Both literal tangent slots in every original chart recover the physical
projected-minus-normal reference value. -/
theorem coverTensor_axis_readback
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (s p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (S.atlas.charts s).chart.chart.target) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    let C := (S.atlas.charts s).chart
    let coord := fun r : Completion.Surface d => C.chart.symm (Completion.surfaceMap d r)
    ∀ (v : Fin 2 → TangentSpace (𝓡 2) p),
      modelMatrix (coverTensor S hS s (coord p)
        (fun i => mfderiv (𝓡 2) 𝓘(ℝ, Model 4) coord p (v i))) 0 0 =
          referenceAxisCurvature S hS p v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  dsimp only
  intro v
  let C := (S.atlas.charts s).chart
  let coord := fun r : Completion.Surface d => C.chart.symm (Completion.surfaceMap d r)
  let u := fun i => mfderiv (𝓡 2) 𝓘(ℝ, Model 4) coord p (v i)
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  have hu : u = ![u 0,u 1] := by ext i; fin_cases i <;> rfl
  have him : (modelMatrix (coverTensor S hS s (coord p) u) 0 0).im =
      physicalSurfaceProjectedCurvature S hS p v -
        omega * NativeNormalCurvatureGluing.actualNormalCurvature S p v := by
    rw [hu]
    conv_rhs => rw [hv]
    exact coverTensor_axis_im_readback S hS F hF s p hp (v 0) (v 1)
  calc
    modelMatrix (coverTensor S hS s (coord p) u) 0 0 =
      Complex.I * (((modelMatrix (coverTensor S hS s (coord p) u) 0 0).im : ℝ) : ℂ) :=
        modelMatrix_zero_zero_pure _
    _ = referenceAxisCurvature S hS p v := by
      rw [him]
      exact (referenceAxisCurvature_apply S hS p v).symm

/-- Literal GG32 retained bilinear curvature, in every original axis chart. -/
theorem retainedBilinear_axis_readback
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (s p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (S.atlas.charts s).chart.chart.target) :
    letI := S.completion.ambientCharts
    letI := S.completion.surfaceCharts
    let coord := fun r : Completion.Surface d =>
      (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap d r)
    ∀ (v w : TangentSpace (𝓡 2) p),
      modelMatrix (Geometry.GG32Original.retainedBilinear S hS s (coord p)
        (mfderiv (𝓡 2) 𝓘(ℝ, Model 4) coord p v)
        (mfderiv (𝓡 2) 𝓘(ℝ, Model 4) coord p w)) 0 0 =
          referenceAxisCurvature S hS p ![v,w] := by
  letI := S.completion.ambientCharts
  letI := S.completion.surfaceCharts
  dsimp only
  intro v w
  have h := coverTensor_axis_readback S hS F hF s p hp ![v,w]
  simpa only [P044AxisLimit.map_pair, coverTensor,
    Geometry.GG32Original.retainedBilinear,
    NativeCoverCoefficientCurvature.recoveredCoverTensor,
    NativeCoverCoefficientCurvature.uncurryModelTwo_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h

/-- Genuine AxisCurvatureRelation existence for every represented original
reference, obtained from native recovery and actual physical readback. -/
theorem represented_reference_axis_relation
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F) :
    AxisCurvatureRelation S F (referenceAxisCurvature S hS) := by
  intro s
  refine ⟨coverTensor S hS s, coverTensor_continuous S hS s, ?_, ?_⟩
  · exact coverTensor_readback S hS F hF s
  · intro p hp
    exact ⟨surfaceChartCoordinates_contMDiffAt S.completion (S.atlas.charts s).chart p hp,
      coverTensor_axis_readback S hS F hF s p hp⟩

/-- The previously proved uniqueness is used after existence, without
choosing an arbitrary or unrepresented axis value. -/
theorem represented_axis_eq_reference
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (Omega : SurfaceCurvature S.completion) (hOmega : AxisCurvatureRelation S F Omega) :
    Omega = referenceAxisCurvature S hS :=
  axisCurvatureRelation_unique S F Omega (referenceAxisCurvature S hS) hOmega
    (represented_reference_axis_relation S hS F hF)

/-- The exact pre-existing original reference curvature for each actual a
has the physical compensated reference axis relation. -/
theorem original_reference_axis_relation
    (a : Knot036.ReferenceFields.OriginalSolution S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order) :
    AxisCurvatureRelation S
      (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order a) (referenceAxisCurvature S hS) :=
  represented_reference_axis_relation S hS _
    (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order a)

/-- Every actual represented axis for the same original a is precisely
this recovered physical form, including its full compensation. -/
theorem original_axis_eq_reference
    (a : Knot036.ReferenceFields.OriginalSolution S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order)
    (Omega : SurfaceCurvature S.completion)
    (hOmega : AxisCurvatureRelation S
      (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order a) Omega) :
    Omega = referenceAxisCurvature S hS :=
  axisCurvatureRelation_unique S _ Omega (referenceAxisCurvature S hS) hOmega
    (original_reference_axis_relation S hS a)

include hS in
/-- The represented compensated axis vanishes on the original strict tail,
for each actual a. PH04 supplies the relation internally. -/
theorem original_axis_strict_tail_zero (hAb : AbelianBoundary S)
    (a : Knot036.ReferenceFields.OriginalSolution S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order)
    (p : Completion.Surface d)
    (ht : 1 < actualAttachedTime d (Completion.surfaceMap d p)) :
    referenceAxisCurvature S hS p = 0 :=
  represented_axis_strict_tail_zero S hS hAb _
    (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order a)
    (referenceAxisCurvature S hS) (original_reference_axis_relation S hS a) p ht

include hS in
/-- Both original signed surface-end parametrizations have zero compensated
axis form for every actual a at the exact strict physical time t > 1. -/
theorem original_axis_surfaceEnd_zero (hAb : AbelianBoundary S)
    (a : Knot036.ReferenceFields.OriginalSolution S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order)
    (side : Bool) (z : Model 2) (ht : 1 < z 1) :
    referenceAxisCurvature S hS (surfaceEndParam d side z) = 0 := by
  apply original_axis_strict_tail_zero S hS hAb a
  rw [surfaceEndParam_eq_originalEnd (d := d) side
    ⟨z, lt_trans zero_lt_one ht⟩, actualAttachedTime_openSurfaceEnd]
  exact ht

variable (x : TargetSpectralPoint) (disk : SourceWorkingDisk x) (N : ℕ) (hn : 0 < N)
  (T : ASDSetup.Raw.{u} disk.disk N x.omega) (hT : T.GeometryConditions)
  (hTAb : AbelianBoundary T) (anchor : Circle)
  (paired : Paired x disk N T hn anchor)

include hTAb in
/-- The omitted physical surface part of the SAME Q/B retained region has
zero compensated reference curvature for each exact original solution. -/
theorem original_axis_omitted_zero
    (a : Knot036.ReferenceFields.OriginalSolution T.bundle T.adjoint T.atlas
      T.metricData.metric T.measure T.reference T.nativeAdjoint T.order)
    (p : Completion.Surface disk.disk)
    (hp : Completion.surfaceMap disk.disk p ∉
      P044Retained.retainedAmbient x disk N hn T anchor paired) :
    referenceAxisCurvature T hT p = 0 :=
  original_axis_strict_tail_zero T hT hTAb a p
    (P044Retained.omitted_original_strict_tail x disk N hn T anchor paired
      (Completion.surfaceMap disk.disk p) hp)

#print axioms represented_reference_axis_relation
#print axioms original_reference_axis_relation
#print axioms original_axis_eq_reference
#print axioms original_axis_strict_tail_zero
#print axioms original_axis_omitted_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ReferenceAxis
