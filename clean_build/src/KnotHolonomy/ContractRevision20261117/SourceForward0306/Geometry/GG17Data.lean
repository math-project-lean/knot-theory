import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalParallel
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalEndpointReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PositiveTransport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalLoopReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16 Geometry.GG17
open Geometry.GG13CoverLift
open Geometry.GG17PhysicalEndpoint Geometry.GG17PhysicalConnection Geometry.GG17PhysicalParallel
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The internally produced actual local positive-meridian packet. Its return
map is defined below by physical fibre transport/cast, never by the predicted
inverse character. All public physical laws are proved methods of this data. -/
structure GG17Data (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
    (z : Model 4) (hz : z∈actualStrictTail S p) (haxis : normalProjection z=0) where
  radius : ℝ
  radius_pos : 0<radius
  radius_le : radius≤actualFlatMetricRadius S hS hAb p z hz
  normal : E2
  normal_ne : normal≠0
  normal_bound : ‖normal‖≤axisNormalRadius radius
  endpoint : ∀ (y : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hy : y.val∈fixedNativeBox z radius) (γ : ℝ→Model 4)
    (hstart : γ 0=y.val) (hend : γ 1=deckCoordinates nu 1 y.val),
    ∀a, originalNormalizedReadback S hS hAb p z hz y (fixedNativeBox_mono z radius_le hy)
      (actualOriginalCurveEndpoint S p hS hAb z hz γ y hstart (fixedNativeBox_mono z radius_le hy)
        (originalNormalizedStart S hS hAb p z hz y (fixedNativeBox_mono z radius_le hy) a)) =
      ((S.atlas.charts p).isotropy 1).symm a

namespace GG17Data
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z : Model 4) (hz : z∈actualStrictTail S p) (haxis : normalProjection z=0)

def ofActual : GG17Data S hS hAb p z hz haxis := by
  classical
  apply Classical.choice
  obtain ⟨r,hr,hrle,hsub,hmap,he⟩ :=
    exists_original_curve_endpoint_dictionary S hS hAb p z hz haxis
  obtain ⟨v,hv0,hv⟩ := exists_nonzero_small_normal hr
  exact ⟨⟨r,hr,hrle,v,hv0,hv,fun y hy γ hs he' => (he y hy γ hs he').1⟩⟩

variable {S hS hAb p z hz haxis} (D : GG17Data S hS hAb p z hz haxis)

def lift : ℝ→Model 4 := actualPositiveNativeLift nu (z+normalInclusion D.normal)
theorem lift_offAxis (t : ℝ) : D.lift t∈OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart :=
  actualPositiveNativeLift_offAxis S hS hAb p z hz haxis D.radius D.radius_pos D.radius_le
    D.normal D.normal_bound D.normal_ne t

def start : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart := ⟨D.lift 0,D.lift_offAxis 0⟩
theorem start_small : D.start.val∈fixedNativeBox z D.radius :=
  actualPositiveNativeLift_stays_in_box nu z haxis D.radius_pos D.normal D.normal_bound 0

theorem lift_terminal : D.lift 1=deckCoordinates nu 1 D.start.val := by
  simp only [lift,start,actualPositiveNativeLift_initial,actualPositiveNativeLift_terminal]

def positiveReturn (a : AdjointModel) : AdjointModel :=
  originalNormalizedReadback S hS hAb p z hz D.start (fixedNativeBox_mono z D.radius_le D.start_small)
    (actualOriginalCurveEndpoint S p hS hAb z hz D.lift D.start rfl
      (fixedNativeBox_mono z D.radius_le D.start_small)
      (originalNormalizedStart S hS hAb p z hz D.start
        (fixedNativeBox_mono z D.radius_le D.start_small) a))

theorem positiveReturn_eq_inverse (a : AdjointModel) :
    D.positiveReturn a=((S.atlas.charts p).isotropy 1).symm a :=
  D.endpoint D.start D.start_small D.lift rfl D.lift_terminal a

theorem positiveReturn_lower (c : ℂ) : D.positiveReturn (originalNativeLowerRoot c)=
    originalNativeLowerRoot ((lowerGeneratorCharacter omega)⁻¹*c) := by
  rw [D.positiveReturn_eq_inverse,actual_inverse_generator_originalLowerRoot S.bundle (S.atlas.charts p)]
theorem positiveReturn_H : D.positiveReturn originalNativeH=originalNativeH := by
  rw [D.positiveReturn_eq_inverse,actual_inverse_generator_fixes_originalH S.bundle (S.atlas.charts p)]

def physicalPath : ℝ→Complement S.completion := physicalCurve S p D.lift D.lift_offAxis

theorem physicalPath_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ D.physicalPath :=
  actualPositivePhysicalCurve_contMDiff S hS hAb p z hz haxis D.radius D.radius_pos D.radius_le
    D.normal D.normal_bound D.normal_ne

theorem physicalPath_closed : D.physicalPath 1=D.physicalPath 0 :=
  actualPositivePhysicalCurve_closed S hS hAb p z hz haxis D.radius D.radius_pos D.radius_le
    D.normal D.normal_bound D.normal_ne

theorem lift_domain (t : ℝ) : D.lift t∈fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz) :=
  actualPositiveLift_in_frame_domain S hS hAb p z hz haxis D.radius D.radius_pos D.radius_le
    D.normal D.normal_bound t

theorem lift_derivative (t : ℝ) : HasDerivAt D.lift (deriv D.lift t) t :=
  ((actualPositiveNativeLift_contDiff nu (z+normalInclusion D.normal)).differentiable (by simp) t).hasDerivAt

def physicalTransport (a : AdjointModel) (t : ℝ) : Fiber S.bundle (D.physicalPath t) :=
  actualPhysicalTransport S hS hAb p z hz D.lift D.lift_offAxis 0 (D.lift_domain 0) a t

theorem physicalTransport_parallel (a : AdjointModel) (t : ℝ)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    HasDerivAt (fun s=>inner ℝ (D.physicalTransport a s) (T (D.physicalPath s)))
      (inner ℝ (D.physicalTransport a t)
        (S.nativeAdjoint.val T (D.physicalPath t)
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) D.physicalPath t
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)))) t :=
  actualPhysicalTransport_metric_dual_parallel S hS hAb p z hz D.lift D.lift_offAxis 0
    (D.lift_domain 0) a t (deriv D.lift t) (D.lift_derivative t) (D.lift_domain t) T hT


/- Forward stabilizer character is rho, with the SAME original H fixed. -/
include D in
theorem original_generator_lower (c : ℂ) :
    (S.atlas.charts p).isotropy 1 (originalNativeLowerRoot c)=
      originalNativeLowerRoot (lowerGeneratorCharacter omega*c) :=
  actual_generator_originalLowerRoot S.bundle (S.atlas.charts p) c

include D in
theorem original_generator_H : (S.atlas.charts p).isotropy 1 originalNativeH=originalNativeH :=
  actual_generator_fixes_originalH S.bundle (S.atlas.charts p)

/- ALL original integer deck elements, no primitive/distinct-eigenvalue assumption. -/
include D in
theorem local_frame_deck (k : ℤ) :
    ∃ δ : ℝ, 0<δ ∧ δ≤actualFlatMetricRadius S hS hAb p z hz ∧
      fixedNativeBox z δ ⊆ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz) ∧
      MapsTo (deckCoordinates nu k) (fixedNativeBox z δ)
        (fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) ∧
      ∀x∈fixedNativeBox z δ, ∀a : AdjointModel,
        actualLocalColourField S hS p z (deckCoordinates nu k x) ((S.atlas.charts p).isotropy k a)=
        (S.atlas.charts p).isotropy k (actualLocalColourField S hS p z x a) :=
  Geometry.GG17DeckFrame.exists_actual_deck_frame_equivariance S hS p hAb z hz k haxis

theorem physicalPath_original_readback (t : unitInterval) :
    (D.physicalPath t.val).val=(S.atlas.charts p).chart.chart
      (z+normalInclusion (KnotHolonomy.ContractRevision20261109.SourceNativePositiveMeridianLift.nativePositiveNormalLoop
        (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap nu D.normal) t)) :=
  actualPositivePhysicalCurve_original_readback S hS hAb p z hz haxis D.radius D.radius_pos D.radius_le
    D.normal D.normal_bound D.normal_ne t

theorem physicalPath_original_source (t : unitInterval) :
    z+normalInclusion (KnotHolonomy.ContractRevision20261109.SourceNativePositiveMeridianLift.nativePositiveNormalLoop
        (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap nu D.normal) t)∈
      (S.atlas.charts p).chart.chart.source :=
  actualPositivePhysicalCurve_original_source S hS hAb p z hz haxis D.radius D.radius_pos D.radius_le
    D.normal D.normal_bound D.normal_ne t

theorem original_connection_along (t : ℝ) (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    (S.atlas.charts p).fiberIsometry ⟨D.lift t,D.lift_offAxis t⟩
      (S.nativeAdjoint.val T (D.physicalPath t)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) D.physicalPath t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))) =
      deriv (fun s=>localLift S.bundle (S.atlas.charts p) T (D.lift s)) t +
        actualReferenceCoverCoefficients S hS p (D.lift t) (deriv D.lift t)
          (localLift S.bundle (S.atlas.charts p) T (D.lift t)) :=
  original_section_along_curve S hS p D.lift D.lift_offAxis t (deriv D.lift t) (D.lift_derivative t) T hT

private theorem endpointCast_eq
    (y x : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hx : x=Geometry.GG17ConnectionDeck.actualDeckPoint S p 1 y)
    (hb : coverPoint nu (S.atlas.charts p).chart x=coverPoint nu (S.atlas.charts p).chart y)
    (a : AdjointModel) : originalEndpointReturn S p 1 y a =
      (show Fiber S.bundle (coverPoint nu (S.atlas.charts p).chart y) from
        hb ▸ ((S.atlas.charts p).fiberIsometry x).symm a) := by
  subst x
  rfl

/-- Exact kernel bridge between the metric-dual parallel physical path and
its normalized same-fibre returned coefficient. The initial coefficient is
THE actual initial frame applied to a, not a redefined inverse character. -/
theorem positiveReturn_physical_endpoint (a : AdjointModel) :
    D.positiveReturn a =
      originalNormalizedReadback S hS hAb p z hz D.start
        (fixedNativeBox_mono z D.radius_le D.start_small)
        (show Fiber S.bundle (D.physicalPath 0) from D.physicalPath_closed ▸ D.physicalTransport
          (GG17FrameInput.actualFrame S hS hAb p z hz D.start.val
            (fixedNativeBox_mono z D.radius_le D.start_small) a) 1) := by
  unfold positiveReturn actualOriginalCurveEndpoint originalNormalizedStart
  simp only [LinearIsometryEquiv.apply_symm_apply]
  apply congrArg (originalNormalizedReadback S hS hAb p z hz D.start
    (fixedNativeBox_mono z D.radius_le D.start_small))
  have hx : (⟨D.lift 1,D.lift_offAxis 1⟩ : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) =
      Geometry.GG17ConnectionDeck.actualDeckPoint S p 1 D.start :=
    Subtype.ext D.lift_terminal
  exact endpointCast_eq D.start ⟨D.lift 1,D.lift_offAxis 1⟩ hx D.physicalPath_closed _

end GG17Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17Data.ofActual
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17Data.positiveReturn_eq_inverse
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17Data.positiveReturn_lower
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17Data.physicalTransport_parallel

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17Data.local_frame_deck
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17Data.original_connection_along

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG17Data.positiveReturn_physical_endpoint
