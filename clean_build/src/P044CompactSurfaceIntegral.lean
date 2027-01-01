import ReferenceFields
import P044CompactSurfaceSourceGeometry
import P044GlobalColourSurface
import P044GlobalColourFormProperties
import P044CompensatedSurfaceIntegrability
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Heat.PH04

/-!
Integration on the literal compact GP03 surface for forms vanishing on
both full cap pieces. This is a support-specific top-form integration
functional, defined independently of theta curvature and J_ref.

The actual three-piece cover is retained + incoming Seifert cap + outgoing
Seifert cap. A form in SupportedSigmaForm is zero on both full cap pieces,
so those pieces and all overlaps contribute zero. Its remaining integral
is the genuine retained-map pullback on the original compact source plus
BOTH entire signed end parameter spaces, extended by zero off the actual
retained open set. The original area and Lebesgue measures are used. No
ambient divisor restriction, substitute planar Seifert cap, or square of
a partition weight is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044CompactIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry EndpointIndexContracts
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceOpenCollarGluing SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open P044SurfaceExtension P044CompactSource P044GlobalColour P044Compensated
open GP031045V2 GP031047 GP031050
open _root_.Topology
attribute [local instance] quotientTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local instance : ChartedSpace (EuclideanHalfSpace 2) (PuncturedSource d.disk) := puncturedSource_chartedSpace d.disk

/-- The supported differential forms whose integral is computed in the
actual retained piece. The full cap condition is a proved property of the
form, not a zero-curvature assumption in the final PH06 input. -/
structure SupportedSigmaForm where
  form : SigmaCurvature x d n S
  diagonalZero : ∀ y v, v 0 = v 1 → form y v = 0
  realValued : ∀ y v, (form y v).im = 0
  capsZero : ∀ y : Sigma x d n S,
    y.val ∈ range (leftInclusion (actualTwoCapOverlap x d S.completion)) → form y = 0

/-- Actual two-slot pullback through the original retained embedding,
with a zero extension only outside its literal open domain. -/
def retainedPullback (B : SigmaCurvature x d n S) : SurfaceCurvature S.completion := by
  letI := S.completion.surfaceCharts
  classical
  intro p
  exact if hp : p ∈ originalSurfacePortion x d S.completion then
    (B (retainedInDivisor x d S.completion ⟨p,hp⟩)).compContinuousLinearMap
      (fun _ => localSurfaceDerivative x d n S ⟨p,hp⟩)
  else 0

def coreDensity (B : SigmaCurvature x d n S) (p : PuncturedSource d.disk) : ℝ := by
  letI := S.completion.surfaceCharts
  let v := fun i => mfderiv (modelWithCornersEuclideanHalfSpace 2) (𝓡 2)
    (Completion.surfaceCore d.disk) p (sourceBasis p i)
  exact (retainedPullback x d n S B (Completion.surfaceCore d.disk p) v).re /
    properSourceReferenceArea d.disk p (sourceBasis p)

def endDensity (B : SigmaCurvature x d n S) (side : Bool) (z : Model 2) : ℝ := by
  letI := S.completion.surfaceCharts
  let p := surfaceEndParam d.disk side z
  let v := fun i => mfderiv (𝓡 2) (𝓡 2) (surfaceEndParam d.disk side) z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  exact (if 0 < S.completion.surfaceOrientation.topForm p v then 1 else -1) *
    (retainedPullback x d n S B p v).re

def IntegrableForm (B : SupportedSigmaForm x d n S) : Prop :=
  Integrable (coreDensity x d n S B.form) (properSourceAreaMeasure d.disk) ∧
    ∀ side : Bool, IntegrableOn (endDensity x d n S B.form side) endParameterRegion volume

/-- The full compact-surface integral on the cap-vanishing form space.
Three-piece coverage and cap-zero make restriction to the genuine
retained piece exact; both complete signed end measures remain present. -/
def integral_Sigma (B : SupportedSigmaForm x d n S) : ℝ :=
  (∫ p, coreDensity x d n S B.form p ∂properSourceAreaMeasure d.disk) +
    ∑ side : Bool, ∫ z in endParameterRegion, endDensity x d n S B.form side z

theorem retainedPullback_apply (B : SigmaCurvature x d n S)
    (r : Retained x d n S) (v : Fin 2 → V2) :
    retainedPullback x d n S B r.val v =
      B (retainedInDivisor x d S.completion r)
        (fun i => localSurfaceDerivative x d n S r (v i)) := by
  letI := S.completion.surfaceCharts
  unfold retainedPullback
  split_ifs with hp
  · rfl
  · exact (hp r.property).elim

/-- The whole compact supported form is determined by its genuine retained
values: there is no unobserved cap contribution in this functional. -/
theorem supportedForm_ext (B C : SupportedSigmaForm x d n S)
    (h : ∀ r : Retained x d n S,
      B.form (retainedInDivisor x d S.completion r) =
        C.form (retainedInDivisor x d S.completion r)) : B.form = C.form := by
  funext y
  by_cases hcap : y.val ∈ range (leftInclusion (actualTwoCapOverlap x d S.completion))
  · rw [B.capsZero y hcap,C.capsZero y hcap]
  · rcases actual_three_piece_cover x d n S y with ⟨z,hz⟩ | ⟨z,hz⟩ | ⟨z,hz⟩
    · exfalso
      apply hcap
      subst y
      exact P044CompactSource.outgoing_point_in_cap_range x d n S z
    · exfalso
      apply hcap
      subst y
      exact P044CompactSource.incoming_point_in_cap_range x d n S z
    · simpa only [hz] using h z

variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S)

def chernForm : SupportedSigmaForm x d n S where
  form := c_form x d n S hS
  diagonalZero := c_form_diagonal_zero x d n S hS
  realValued := c_form_real x d n S hS
  capsZero := normalized_caps_zero x d n S hS hAb

/-- C is defined by the actual global Chern form's compact-surface
integral, independently of the late represented solution and J_ref. -/
def C : ℝ := integral_Sigma x d n S (chernForm x d n S hS hAb)

include hAb

theorem chern_retained_full_readback (a : (Knot036.ReferenceFields.Solution S))
    (p : Completion.Surface d.disk) (v : Fin 2 → V2) :
    retainedPullback x d n S (c_form x d n S hS) p v =
      Complex.I * (-(referenceAxisCurvature S hS p v)) / (2 * (Real.pi : ℂ)) := by
  letI := S.completion.surfaceCharts
  classical
  by_cases hp : p ∈ originalSurfacePortion x d S.completion
  · rw [retainedPullback_apply x d n S _ ⟨p,hp⟩ v]
    change normalized x d n S (P044NativeSurface.nativeOriginalSurfaceCurvature x d n S hS)
      (retainedInDivisor x d S.completion ⟨p,hp⟩)
      (fun i => localSurfaceDerivative x d n S ⟨p,hp⟩ (v i)) = _
    rw [normalized_local_surface_pullback]
    rw [(PH04Data.ofOriginal x d n S hS).nativeAxisMatch a]
  · have ht : 1 < actualAttachedTime d.disk
        (Completion.surfaceMap d.disk p) :=
      lt_trans (by norm_num) (omitted_surface_gt_two x d n S p hp)
    have hz := P044ReferenceAxis.original_axis_strict_tail_zero S hS hAb a p ht
    simp [retainedPullback,hp,hz]

theorem coreDensity_eq_original (a : (Knot036.ReferenceFields.Solution S)) :
    coreDensity x d n S (c_form x d n S hS) =
      P044OriginalSurface.cFormCoreDensity S.completion (fun p => -referenceAxisCurvature S hS p) := by
  letI := S.completion.surfaceCharts
  funext p
  unfold coreDensity P044OriginalSurface.cFormCoreDensity
  dsimp only
  rw [chern_retained_full_readback x d n S hS hAb a]
  rfl

theorem endDensity_eq_original (a : (Knot036.ReferenceFields.Solution S)) (side : Bool) :
    endDensity x d n S (c_form x d n S hS) side =
      P044OriginalSurface.cFormEndDensity S.completion (fun p => -referenceAxisCurvature S hS p) side := by
  letI := S.completion.surfaceCharts
  funext z
  unfold endDensity P044OriginalSurface.cFormEndDensity
  dsimp only
  rw [chern_retained_full_readback x d n S hS hAb a]
  rfl

theorem actual_chernForm_integrable (pos : PositiveNormalConvention S) (a : (Knot036.ReferenceFields.Solution S)) :
    IntegrableForm x d n S (chernForm x d n S hS hAb) := by
  have h := P044CompensatedSurface.each_original_reference_CFormIntegrable S hS pos hAb a
  constructor
  · change Integrable (coreDensity x d n S (c_form x d n S hS)) _
    rw [coreDensity_eq_original x d n S hS hAb a]
    exact h.1
  · intro side
    change IntegrableOn (endDensity x d n S (c_form x d n S hS) side) _ _
    rw [endDensity_eq_original x d n S hS hAb a side]
    exact h.2 side

theorem compact_integral_eq_original (a : (Knot036.ReferenceFields.Solution S)) :
    integral_Sigma x d n S (chernForm x d n S hS hAb) =
      P044OriginalSurface.originalCFormIntegral S.completion
        (fun p => -referenceAxisCurvature S hS p) := by
  unfold integral_Sigma P044OriginalSurface.originalCFormIntegral
  change (∫ p, coreDensity x d n S (c_form x d n S hS) p ∂properSourceAreaMeasure d.disk) +
    (∑ side : Bool, ∫ z in endParameterRegion, endDensity x d n S (c_form x d n S hS) side z) = _
  rw [coreDensity_eq_original x d n S hS hAb a]
  congr 1
  apply Finset.sum_congr rfl
  intro side _
  rw [endDensity_eq_original x d n S hS hAb a side]

theorem compact_integral_eq_half_reference (a : (Knot036.ReferenceFields.Solution S)) :
    integral_Sigma x d n S (chernForm x d n S hS hAb) =
      fullSurfaceMonopoleIntegral S.completion (referenceAxisCurvature S hS) / 2 := by
  rw [compact_integral_eq_original x d n S hS hAb a]
  exact P044OriginalSurface.originalCFormIntegral_eq_half S.completion _
#print axioms actual_chernForm_integrable
#print axioms compact_integral_eq_half_reference
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044CompactIntegral
