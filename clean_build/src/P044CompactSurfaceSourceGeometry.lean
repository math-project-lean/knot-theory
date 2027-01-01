import P044SurfaceExtensionLaws
import P044SurfaceCapGeometry
import P044ReferenceAxis

/-! Actual original-source geometry for integrating the compact GP03
surface form.  Core and both signed end points use the literal retained
embedding. Its local extension is used only inside its open domain, and
its derivative is proved to recover the genuine retained derivative in
both independent tangent slots. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044CompactSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeSurfaceEndRegularity PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GP031045V2 GP031047 GP031050 GP031052 P044SurfaceExtension
open _root_.Topology
attribute [local instance] quotientTopology
local notation "I2" => 𝓡 2
local notation "V2" => EuclideanSpace ℝ (Fin 2)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

/-- The whole original time-at-most-two region is in the literal GP03
surface domain, including the complete compact source and both ends. -/
theorem retained_of_time_le_two (p : Completion.Surface d.disk)
    (hp : actualAttachedTime d.disk (Completion.surfaceMap d.disk p) ≤ 2) :
    p ∈ originalSurfacePortion x d S.completion := by
  change actualAttachedTime d.disk (Completion.surfaceMap d.disk p) <
    (1 + capAttachmentWidth x d) + 1
  linarith [capAttachmentWidth_pos x d]

theorem omitted_surface_gt_two (p : Completion.Surface d.disk)
    (hp : p ∉ originalSurfacePortion x d S.completion) :
    2 < actualAttachedTime d.disk (Completion.surfaceMap d.disk p) :=
  lt_of_not_ge (fun h => hp (retained_of_time_le_two x d n S p h))

theorem original_core_retained (p : PuncturedSource d.disk) :
    Completion.surfaceCore d.disk p ∈ originalSurfacePortion x d S.completion := by
  apply retained_of_time_le_two x d n S
  change (0 : ℝ) ≤ 2
  norm_num

theorem original_end_time (side : Bool) (z : Model 2) (hz : 0 < z 1) :
    actualAttachedTime d.disk (Completion.surfaceMap d.disk (surfaceEndParam d.disk side z)) = z 1 := by
  rw [surfaceEndParam_eq_originalEnd (d := d.disk) side ⟨z,hz⟩,
    actualAttachedTime_openSurfaceEnd]
  rfl

theorem original_end_retained (side : Bool) (z : Model 2) (hz : 0 < z 1)
    (ht : z 1 ≤ 2) :
    surfaceEndParam d.disk side z ∈ originalSurfacePortion x d S.completion := by
  apply retained_of_time_le_two x d n S
  rw [original_end_time x d side z hz]
  exact ht

/-- The original compact source has its literal lift into the retained
surface, including its intrinsic boundary. -/
def coreLift (p : PuncturedSource d.disk) : Retained x d n S :=
  ⟨Completion.surfaceCore d.disk p,original_core_retained x d n S p⟩

def coreInSigma (p : PuncturedSource d.disk) : Sigma x d n S :=
  retainedInDivisor x d S.completion (coreLift x d n S p)

/-- A local extension of the actual open-domain lift. Its value outside
the domain does not enter any curvature or integral. -/
def localSurfaceLift (z : Retained x d n S) (p : Completion.Surface d.disk) :
    Retained x d n S := by
  classical
  exact if hp : p ∈ originalSurfacePortion x d S.completion then ⟨p,hp⟩ else z

theorem localSurfaceLift_at_retained (z w : Retained x d n S) :
    localSurfaceLift x d n S z w.val = w := by
  classical
  simp [localSurfaceLift,w.property]

/-- The actual compact-surface map, locally extended from its open
original domain using an already retained base point. -/
def localSurfaceInSigma (z : Retained x d n S) : Completion.Surface d.disk → Sigma x d n S :=
  retainedInDivisor x d S.completion ∘ localSurfaceLift x d n S z

theorem localSurfaceInSigma_at_retained (z w : Retained x d n S) :
    localSurfaceInSigma x d n S z w.val = retainedInDivisor x d S.completion w := by
  simp only [localSurfaceInSigma,Function.comp_apply,localSurfaceLift_at_retained]

def localSurfaceDerivative (z : Retained x d n S) : V2 →L[ℝ] V2 := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  exact mfderiv I2 I2 (localSurfaceInSigma x d n S z) z.val

theorem localSurfaceLift_smoothAt (z : Retained x d n S) :
    letI := S.completion.surfaceCharts
    ContMDiffAt I2 I2 ∞ (localSurfaceLift x d n S z) z.val := by
  letI := S.completion.surfaceCharts
  have he : (fun w : Retained x d n S => localSurfaceLift x d n S z w.val) = id := by
    funext w
    exact localSurfaceLift_at_retained x d n S z w
  have hs : ContMDiffAt I2 I2 ∞
      (fun w : Retained x d n S => localSurfaceLift x d n S z w.val) z := by
    rw [he]
    exact contMDiffAt_id
  exact contMDiffAt_subtype_iff.mp hs

theorem localSurfaceInSigma_smoothAt (z : Retained x d n S) :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    ContMDiffAt I2 I2 ∞ (localSurfaceInSigma x d n S z) z.val := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  exact (retainedInSigma_smooth x d S.completion
    (GP031044Record.actual_same_completion x d n S)).contMDiffAt.comp z.val
      (localSurfaceLift_smoothAt x d n S z)

/-- The local open lift is an actual right inverse at the differential
level; the equation includes the original surface subtype differential. -/
theorem localLift_derivative_inverse (z : Retained x d n S) :
    letI := S.completion.surfaceCharts
    (surfaceSubtypeDerivative x d n S z).comp
      (mfderiv I2 I2 (localSurfaceLift x d n S z) z.val) = ContinuousLinearMap.id ℝ V2 := by
  letI := S.completion.surfaceCharts
  have hs := (localSurfaceLift_smoothAt x d n S z).mdifferentiableAt (by simp)
  have hvsm : ContMDiff I2 I2 ∞ (fun w : Retained x d n S => w.val) := contMDiff_subtype_val
  have hv : MDifferentiableAt I2 I2 (fun w : Retained x d n S => w.val) z :=
    hvsm.contMDiffAt.mdifferentiableAt (by simp)
  have he : ((fun w : Retained x d n S => w.val) ∘ localSurfaceLift x d n S z) =ᶠ[𝓝 z.val] id := by
    filter_upwards [(originalSurfacePortion x d S.completion).isOpen.mem_nhds z.property] with p hp
    change (localSurfaceLift x d n S z p).val = p
    exact congrArg Subtype.val (localSurfaceLift_at_retained x d n S z ⟨p,hp⟩)
  have hcomp := mfderiv_comp z.val (by simpa only [localSurfaceLift_at_retained] using hv) hs
  have hd := he.mfderiv_eq (I := I2) (I' := I2)
  rw [hcomp,mfderiv_id] at hd
  have hz := localSurfaceLift_at_retained x d n S z z
  rw [hz] at hd
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L : V2 →L[ℝ] V2 => L v) hd
  exact hv

theorem localSurfaceDerivative_eq (z : Retained x d n S) :
    letI := S.completion.surfaceCharts
    localSurfaceDerivative x d n S z = (retainedDerivative x d n S z).comp
      (mfderiv I2 I2 (localSurfaceLift x d n S z) z.val) := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  have h := mfderiv_comp z.val
    ((retainedInSigma_smooth x d S.completion
      (GP031044Record.actual_same_completion x d n S)).contMDiffAt.mdifferentiableAt (by simp))
    ((localSurfaceLift_smoothAt x d n S z).mdifferentiableAt (by simp))
  have hz := localSurfaceLift_at_retained x d n S z z
  rw [hz] at h
  exact h

/-- Exact all-slot pullback to the original surface. This is the actual
compact GP03 map derivative, with no substitute surface parameter. -/
theorem extend_local_surface_pullback
    (Omega : SurfaceCurvature S.completion) (z : Retained x d n S) (v : Fin 2 → V2) :
    extend x d n S Omega (retainedInDivisor x d S.completion z)
      (fun i => localSurfaceDerivative x d n S z (v i)) = -(Omega z.val v) := by
  letI := S.completion.surfaceCharts
  rw [localSurfaceDerivative_eq]
  change extend x d n S Omega (retainedInDivisor x d S.completion z)
      (fun i => retainedDerivative x d n S z
        (mfderiv I2 I2 (localSurfaceLift x d n S z) z.val (v i))) = _
  rw [extend_retained_pullback]
  have hv : (fun i => surfaceSubtypeDerivative x d n S z
      (mfderiv I2 I2 (localSurfaceLift x d n S z) z.val (v i))) = v := by
    funext i
    exact congrArg (fun L : V2 →L[ℝ] V2 => L (v i)) (localLift_derivative_inverse x d n S z)
  rw [hv]

/-- Normalized compact-form readback in the same actual original slots. -/
theorem normalized_local_surface_pullback
    (Omega : SurfaceCurvature S.completion) (z : Retained x d n S) (v : Fin 2 → V2) :
    normalized x d n S Omega (retainedInDivisor x d S.completion z)
      (fun i => localSurfaceDerivative x d n S z (v i)) =
        Complex.I * (-(Omega z.val v)) / (2 * (Real.pi : ℂ)) := by
  rw [normalized_apply,extend_local_surface_pullback]

/-- Literal full three-piece coverage of the compact surface. -/
theorem actual_three_piece_cover (y : Sigma x d n S) :
    (∃ z : GP031049.outgoingParameterOpen x d, GP031049.pushedOutgoingToFull x d S.completion z = y) ∨
    (∃ z : GP031048.physicalIncomingDisk, GP031048.incomingDiskInDivisor x d S.completion z = y) ∨
    (∃ z : Retained x d n S, retainedInDivisor x d S.completion z = y) := by
  obtain ⟨z,hz⟩ := surfacePiecePoint_surjective x d S.completion y
  rcases z with (z | z) | z
  · exact Or.inl ⟨z,hz⟩
  · exact Or.inr (Or.inl ⟨z,hz⟩)
  · exact Or.inr (Or.inr ⟨z,hz⟩)

theorem outgoing_point_in_cap_range (z : GP031049.outgoingParameterOpen x d) :
    (GP031049.pushedOutgoingToFull x d S.completion z).val ∈
      range (leftInclusion (actualTwoCapOverlap x d S.completion)) :=
  ⟨Sum.inl ((GP031049.outgoingSurfaceHomeomorph x d z).val),rfl⟩

theorem incoming_point_in_cap_range (z : GP031048.physicalIncomingDisk) :
    (GP031048.incomingDiskInDivisor x d S.completion z).val ∈
      range (leftInclusion (actualTwoCapOverlap x d S.completion)) :=
  ⟨Sum.inr ((GP031048.incomingPlaneDiskHomeomorph z).val),rfl⟩

#print axioms original_core_retained
#print axioms original_end_retained
#print axioms extend_local_surface_pullback
#print axioms actual_three_piece_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044CompactSource
