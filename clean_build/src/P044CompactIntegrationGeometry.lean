import P044CompactSurfaceSourceGeometry
import P044CompactCoreEndPullback
import P044OriginalSurfaceCoverage
import P044SurfaceSeamMeasure

/-! The actual GP03 orientation and full original-source geometry used
by compact-surface integration. Every datum is produced from the frozen
original geometry, including the original source measures and true
angular-seam pullback. No ambient measure is restricted to the divisor. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044IntegrationGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeSurfaceEndRegularity PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GP031045V2 GP031047 GP031050 GP031052 P044SurfaceExtension P044CompactSource
open P044OriginalCoverage P044SurfaceSeams
open _root_.Topology
attribute [local instance] quotientTopology
local notation "I2" => 𝓡 2
local notation "IHalf" => modelWithCornersEuclideanHalfSpace 2
local notation "V2" => EuclideanSpace ℝ (Fin 2)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance originalSourceCharts : ChartedSpace (EuclideanHalfSpace 2) (PuncturedSource d.disk) :=
  puncturedSource_chartedSpace d.disk

/-- In the inherited original open charts, the subtype differential is
literally the identity. This proves the tangent identification used in
the frozen GP03 retained orientation law. -/
theorem original_surface_subtype_derivative (z : Retained x d n S) :
    surfaceSubtypeDerivative x d n S z = ContinuousLinearMap.id ℝ V2 := by
  letI := S.completion.surfaceCharts
  have hs : ContMDiff I2 I2 ∞ (fun w : Retained x d n S => w.val) := contMDiff_subtype_val
  have hd : MDifferentiableAt I2 I2 (fun w : Retained x d n S => w.val) z :=
    hs.contMDiffAt.mdifferentiableAt (by simp)
  have he : writtenInExtChartAt I2 I2 z (fun w : Retained x d n S => w.val) =ᶠ[
      𝓝 ((extChartAt I2 z) z)] id := by
    have h := (originalSurfacePortion x d S.completion).chartAt_subtype_val_symm_eventuallyEq
      (x := z) (H := V2)
    have ht : ∀ᶠ q in 𝓝 ((chartAt V2 z.val) z.val), q ∈ (chartAt V2 z.val).target :=
      (chartAt V2 z.val).open_target.mem_nhds (mem_chart_target V2 z.val)
    change (fun q => (chartAt V2 z.val) (((chartAt V2 z).symm q).val)) =ᶠ[
      𝓝 ((chartAt V2 z.val) z.val)] id
    filter_upwards [h,ht] with q hq htarget
    change (chartAt V2 z.val) (((chartAt V2 z).symm q).val) = q
    change (chartAt V2 z.val).symm q = ((chartAt V2 z).symm q).val at hq
    rw [← hq]
    exact (chartAt V2 z.val).right_inv htarget
  change mfderiv I2 I2 (fun w : Retained x d n S => w.val) z = _
  rw [hd.mfderiv_abuse]
  rw [ModelWithCorners.range_eq_univ,fderivWithin_univ,he.fderiv_eq,fderiv_id]

/-- The actual retained-to-Sigma derivative agrees with its canonical
local extension in the same original tangent slots. -/
theorem local_surface_derivative_eq_retained (z : Retained x d n S) :
    localSurfaceDerivative x d n S z = retainedDerivative x d n S z := by
  letI := S.completion.surfaceCharts
  have h := localLift_derivative_inverse x d n S z
  rw [original_surface_subtype_derivative,ContinuousLinearMap.id_comp] at h
  rw [localSurfaceDerivative_eq,h]
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- The actual GP03 compact orientation, selected from its proved native
positive orientation law on this SAME completion. -/
def compactOrientation :
    letI := originalSigmaChartedSpace x d S.completion
    SmoothOrientation (n := 2) (Sigma x d n S) := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  exact Classical.choose (GP031067.actual_positive_orientation_law x d n S)

/-- Frozen GP03 retained orientation compatibility, in the actual two
tangent slots of its genuine retained embedding. -/
theorem compact_orientation_retained (z : Retained x d n S) (v : Fin 2 → V2) :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    0 < (compactOrientation x d n S).topForm (retainedInDivisor x d S.completion z)
        (fun i => retainedDerivative x d n S z (v i)) ↔
      0 < S.completion.surfaceOrientation.topForm z.val v := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  exact (Classical.choose_spec (GP031067.actual_positive_orientation_law x d n S)).2.2.1 z v

/-- The local derivative used by the integral preserves exactly the
actual original orientation, rather than an independently chosen sign. -/
theorem compact_orientation_original (z : Retained x d n S) (v : Fin 2 → V2) :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    0 < (compactOrientation x d n S).topForm (retainedInDivisor x d S.completion z)
        (fun i => localSurfaceDerivative x d n S z (v i)) ↔
      0 < S.completion.surfaceOrientation.topForm z.val v := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  rw [local_surface_derivative_eq_retained]
  exact compact_orientation_retained x d n S z v

/-- Native closedness, smooth manifold structure and complete three-piece
coverage are read directly from the original GP03 fixed geometry. -/
theorem actual_closed_surface : GP031067.ClosedSurfaceLaw x d n S :=
  GP031067.actual_closed_surface_law x d n S

/-- The half-open angular fundamental domain adds only the genuine
angle-zero seam to the original integration domain. -/
def endFundamentalDomain : Set (Model 2) :=
  {z | 0 ≤ z 0 ∧ z 0 < 2 * Real.pi ∧ 0 < z 1}

/-- The preimage of the actual surface angular seam in a single-copy
end parameter domain is precisely its true angle-zero line. -/
theorem actual_angular_seam_preimage {K : Representative} {d0 : ImmersedDisk K}
    (G : Completion.Geometry d0) (side : Bool) (z : Model 2)
    (hz : z ∈ endFundamentalDomain) :
    surfaceEndParam d0 side z ∈ originalAngularSeam d0 side ↔ z 0 = 0 := by
  constructor
  · rintro ⟨t,ht⟩
    have he : originalEndCoordinates (⟨z,hz.2.2⟩ : positiveSurfaceParameter) = (1,t) := by
      apply original_open_end_injective G side
      rw [← surfaceEndParam_eq_originalEnd (d := d0) side ⟨z,hz.2.2⟩]
      exact ht.symm
    have ha : Circle.exp (z 0) = Circle.exp 0 := by
      have ha := congrArg Prod.fst he
      change Circle.exp (z 0) = 1 at ha
      simpa only [Circle.exp_zero] using ha
    exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
      ⟨hz.1,hz.2.1⟩ ⟨le_rfl,by linarith [Real.pi_pos]⟩ ha
  · intro he
    refine ⟨⟨z 1,hz.2.2⟩,?_⟩
    rw [surfaceEndParam_eq_originalEnd (d := d0) side ⟨z,hz.2.2⟩]
    change actualOpenSurfaceEnd d0 side (1,⟨z 1,hz.2.2⟩) = _
    apply congrArg (actualOpenSurfaceEnd d0 side)
    apply Prod.ext
    · change 1 = Circle.exp (z 0)
      rw [he,Circle.exp_zero]
    · rfl

/-- Null transfer for the ACTUAL surface seam, in the exact signed end
source parameter measure used by the integral. The conclusion is a
preimage-null statement, requiring no ambient or divisor measure. -/
theorem actual_angular_seam_source_null {K : Representative} {d0 : ImmersedDisk K}
    (G : Completion.Geometry d0) (side : Bool) :
    volume (endFundamentalDomain ∩ (surfaceEndParam d0 side) ⁻¹'
      originalAngularSeam d0 side) = 0 := by
  apply measure_mono_null _ (coordinate_line_volume_zero 0 0)
  intro z hz
  exact (actual_angular_seam_preimage G side z hz.1).mp hz.2

/-- Any actual physical attached-time cut has null preimage in the same
original signed parameter measure; this includes every finite Q/B cut. -/
theorem actual_time_cut_source_null (side : Bool) (t : ℝ) :
    volume (endParameterRegion ∩ (fun z : Model 2 =>
      actualAttachedTime d.disk (Completion.surfaceMap d.disk (surfaceEndParam d.disk side z))) ⁻¹' {t}) = 0 := by
  apply measure_mono_null _ (time_cut_volume_zero t)
  intro z hz
  change z 1 = t
  have he := hz.2
  change actualAttachedTime d.disk (Completion.surfaceMap d.disk (surfaceEndParam d.disk side z)) = t at he
  rw [original_end_time x d side z hz.1.2.2] at he
  exact he

/-- The actual original positive source frames remain positive after
both actual core-to-surface and surface-to-Sigma derivatives. -/
theorem compact_core_source_positive (p : PuncturedSource d.disk) (v : Fin 2 → V2)
    (hv : Completion.PositiveSourceFrame d.disk p v) :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    0 < (compactOrientation x d n S).topForm (coreInSigma x d n S p)
      (fun i => mfderiv IHalf I2 (coreInSigma x d n S) p (v i)) := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  rw [coreInSigma_derivative]
  exact (compact_orientation_original x d n S (coreLift x d n S p)
    (fun i => mfderiv IHalf I2 (Completion.surfaceCore d.disk) p (v i))).mpr
      (S.completion.surfaceOrientation_core p v hv)

/-- Both signed end Jacobians preserve the exact original orientation
sign used in the unchanged end density. -/
theorem compact_end_source_orientation (side : Bool) (z : Model 2) (hzpos : 0 < z 1)
    (hz : surfaceEndParam d.disk side z ∈ originalSurfacePortion x d S.completion)
    (v : Fin 2 → V2) :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    0 < (compactOrientation x d n S).topForm
      (endInSigmaAround x d n S side z hz z)
      (fun i => mfderiv I2 I2 (endInSigmaAround x d n S side z hz) z (v i)) ↔
    0 < S.completion.surfaceOrientation.topForm (surfaceEndParam d.disk side z)
      (fun i => mfderiv I2 I2 (surfaceEndParam d.disk side) z (v i)) := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  rw [endInSigmaAround_at_retained x d n S side z hz z hz,
    endInSigmaAround_derivative x d n S side z hzpos hz]
  exact compact_orientation_original x d n S ⟨surfaceEndParam d.disk side z,hz⟩
    (fun i => mfderiv I2 I2 (surfaceEndParam d.disk side) z (v i))

/-- Full actual compact integration geometry. The certificate combines
original GP03 closedness and orientation, actual source coverage and
injectivity, genuine source measures, all source seams, and the original
same-Q/B retained mask. Every field is constructed below with no extra
input assumptions. -/
structure IntegrationGeometry : Prop where
  closedSurface : GP031067.ClosedSurfaceLaw x d n S
  retainedOrientation :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    ∀ z : Retained x d n S, ∀ v : Fin 2 → V2,
      0 < (compactOrientation x d n S).topForm (retainedInDivisor x d S.completion z)
          (fun i => localSurfaceDerivative x d n S z (v i)) ↔
        0 < S.completion.surfaceOrientation.topForm z.val v
  coreSourceOrientation :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    ∀ p : PuncturedSource d.disk, ∀ v : Fin 2 → V2,
      Completion.PositiveSourceFrame d.disk p v →
      0 < (compactOrientation x d n S).topForm (coreInSigma x d n S p)
        (fun i => mfderiv IHalf I2 (coreInSigma x d n S) p (v i))
  endSourceOrientation :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    ∀ side : Bool, ∀ z : Model 2, ∀ hzpos : 0 < z 1,
      ∀ hz : surfaceEndParam d.disk side z ∈ originalSurfacePortion x d S.completion,
      ∀ v : Fin 2 → V2,
      0 < (compactOrientation x d n S).topForm (endInSigmaAround x d n S side z hz z)
          (fun i => mfderiv I2 I2 (endInSigmaAround x d n S side z hz) z (v i)) ↔
        0 < S.completion.surfaceOrientation.topForm (surfaceEndParam d.disk side z)
          (fun i => mfderiv I2 I2 (surfaceEndParam d.disk side) z (v i))
  threePieceCoverage : ∀ y : Sigma x d n S,
    (∃ z : GP031049.outgoingParameterOpen x d,
      GP031049.pushedOutgoingToFull x d S.completion z = y) ∨
    (∃ z : GP031048.physicalIncomingDisk,
      GP031048.incomingDiskInDivisor x d S.completion z = y) ∨
    (∃ z : Retained x d n S, retainedInDivisor x d S.completion z = y)
  originalCoverage : ∀ p : Completion.Surface d.disk,
    p ∈ range (Completion.surfaceCore d.disk) ∨
      (∃ side : Bool, ∃ z : Model 2,
        z ∈ endParameterRegion ∧ surfaceEndParam d.disk side z = p) ∨
      (∃ side : Bool, p ∈ originalAngularSeam d.disk side)
  coreInjective : Injective (Completion.surfaceCore d.disk)
  endsInjective : ∀ side : Bool, InjOn (surfaceEndParam d.disk side) endParameterRegion
  coreEndsDisjoint : ∀ side : Bool,
    Disjoint (range (Completion.surfaceCore d.disk)) (range (actualOpenSurfaceEnd d.disk side))
  endsDisjoint : Disjoint (range (actualOpenSurfaceEnd d.disk false))
    (range (actualOpenSurfaceEnd d.disk true))
  sourceBoundaryNull : properSourceAreaMeasure d.disk (Completion.SourceBoundary d.disk) = 0
  angularSeamSourceNull : ∀ side : Bool,
    volume (endFundamentalDomain ∩ (surfaceEndParam d.disk side) ⁻¹'
      originalAngularSeam d.disk side) = 0
  angularEndpointsNull :
    volume ({z : Model 2 | z 0 = 0} ∪ {z : Model 2 | z 0 = 2 * Real.pi}) = 0
  timeCutSourceNull : ∀ side : Bool, ∀ t : ℝ,
    volume (endParameterRegion ∩ (fun z : Model 2 =>
      actualAttachedTime d.disk (Completion.surfaceMap d.disk (surfaceEndParam d.disk side z))) ⁻¹' {t}) = 0
  retainedMaskInSigma : ∀ hn : 0 < n, ∀ anchor : Circle,
    ∀ paired : P037SameWitness.Paired x d n S hn anchor,
    ∀ p : Completion.Surface d.disk,
      Completion.surfaceMap d.disk p ∈ P044Retained.retainedAmbient x d n hn S anchor paired →
      p ∈ originalSurfacePortion x d S.completion

/-- The geometry certificate consumed by PH06, supplied entirely by the
fixed original completion and actual GP03 theorems. -/
def IntegrationGeometry.ofOriginal : IntegrationGeometry x d n S where
  closedSurface := actual_closed_surface x d n S
  retainedOrientation := compact_orientation_original x d n S
  coreSourceOrientation := compact_core_source_positive x d n S
  endSourceOrientation := compact_end_source_orientation x d n S
  threePieceCoverage := actual_three_piece_cover x d n S
  originalCoverage := original_surface_signed_parameter_cover d.disk
  coreInjective := original_core_injective d.disk
  endsInjective := original_signed_parameter_injective S.completion
  coreEndsDisjoint := original_core_positive_end_disjoint d.disk
  endsDisjoint := original_positive_ends_disjoint d.disk
  sourceBoundaryNull := original_source_boundary_area_zero d.disk
  angularSeamSourceNull := actual_angular_seam_source_null S.completion
  angularEndpointsNull := angular_seams_volume_zero
  timeCutSourceNull := actual_time_cut_source_null x d
  retainedMaskInSigma := fun hn anchor paired p hp =>
    paired_retained_surface x d n hn S anchor paired p hp

#print axioms original_surface_subtype_derivative
#print axioms compact_orientation_original
#print axioms compact_core_source_positive
#print axioms compact_end_source_orientation
#print axioms actual_angular_seam_source_null
#print axioms actual_time_cut_source_null
#print axioms IntegrationGeometry.ofOriginal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044IntegrationGeometry
