import P044NativeSurface
import P044SurfaceCapGeometry

/-! The actual global half colour-root curvature on GP03's literal compact
surface.  The entire original retained surface, both actual caps, and all
original native charts use one intrinsic form. No late solution enters
the construction or its gluing and support proofs. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044GlobalColour
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry EndpointIndexContracts
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCoverCoefficientCurvature
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG13Physical P026OriginalContext GG28Construction P026Connection P030Original
open P044NativeSurface P044SurfaceExtension P044NativeColour P044Recovery
open GP031045V2 GP031050
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
local notation "V2" => EuclideanSpace ℝ (Fin 2)

/-- The actual half colour-root form, with the original negative-root
convention, on the literal compact fixed surface. -/
def Omega_cp : SigmaCurvature x d n S :=
  extend x d n S (nativeOriginalSurfaceCurvature x d n S hS)

/-- The required Chern normalization of the identical global form. -/
def c_form : SigmaCurvature x d n S :=
  normalized x d n S (nativeOriginalSurfaceCurvature x d n S hS)

theorem normalization (y : Sigma x d n S) (v : Fin 2 → V2) :
    c_form x d n S hS y v =
      Complex.I * Omega_cp x d n S hS y v / (2 * (Real.pi : ℂ)) :=
  normalized_apply x d n S _ y v

/-- Full retained original readback, with the real retained embedding
and both actual original surface tangent derivatives. -/
theorem retained_negative_native (r : Retained x d n S) (v : Fin 2 → V2) :
    Omega_cp x d n S hS (retainedInDivisor x d S.completion r)
      (fun j => retainedDerivative x d n S r (v j)) =
      -(nativeOriginalSurfaceCurvature x d n S hS r.val
        (fun j => surfaceSubtypeDerivative x d n S r (v j))) :=
  extend_retained_pullback x d n S _ r v

/-- Every point of both actual geometric cap pieces has zero global form.
Any retained preimage is proved to lie at literal time 2+s > 1. -/
theorem caps_zero (hAb : AbelianBoundary S) (y : Sigma x d n S)
    (hy : y.val ∈ Set.range (leftInclusion (actualTwoCapOverlap x d S.completion))) :
    Omega_cp x d n S hS y = 0 := by
  apply extend_zero_of_preimage_zero
  intro r hr
  obtain ⟨c,hc⟩ := hy
  apply native_surface_strict_tail_zero x d n S hS hAb r.val
  apply retained_cap_intersection_strict_tail x d n S r c
  exact (congrArg Subtype.val hr).trans hc.symm

theorem normalized_caps_zero (hAb : AbelianBoundary S) (y : Sigma x d n S)
    (hy : y.val ∈ Set.range (leftInclusion (actualTwoCapOverlap x d S.completion))) :
    c_form x d n S hS y = 0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [normalization, caps_zero x d n S hS hAb y hy]
  simp

/-- The original all-chart Cartan readback on the actual compact surface.
It is a statement about every original chart and both arbitrary tangents. -/
theorem all_original_chart_readback (s : Completion.Surface d.disk)
    (r : Retained x d n S)
    (hp : Completion.surfaceMap d.disk r.val ∈ (S.atlas.charts s).chart.chart.target)
    (v : Fin 2 → V2) :
    Omega_cp x d n S hS (retainedInDivisor x d S.completion r)
      (fun j => retainedDerivative x d n S r (v j)) =
      -modelMatrix (coverTensor S hS s (surfaceCoordinate x d n S s r.val)
        (fun j => surfaceCoordinateDerivative x d n S s r.val
          (surfaceSubtypeDerivative x d n S r (v j)))) 0 0 := by
  rw [retained_negative_native]
  exact congrArg Neg.neg
    (all_chart_readback x d n S hS s r.val hp
      (fun j => surfaceSubtypeDerivative x d n S r (v j))).symm

variable (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)

/-- Every retained chart in the actual selected theta family reads the
same global compact-surface form with the true normalization in both slots. -/
theorem all_selected_native_readback (i : Q.D7.native.Chart)
    (s : Completion.Surface d.disk) (a : retained949Domain x d n S s)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨s,a⟩)))
    (r : Retained x d n S)
    (hp : Completion.surfaceMap d.disk r.val ∈ (S.atlas.charts s).chart.chart.target)
    (v : Fin 2 → V2)
    (hz : retained950NativeGauge (retained984Weight x d n S s a.val)
      (surfaceCoordinate x d n S s r.val) ∈ Q.D7.native.domain i) :
    Omega_cp x d n S hS (retainedInDivisor x d S.completion r)
      (fun j => retainedDerivative x d n S r (v j)) =
      colourOmega x d n S hS hAb pos anchor hn Q hReduction D38 i
        (retained950NativeGauge (retained984Weight x d n S s a.val)
          (surfaceCoordinate x d n S s r.val))
        (fun j => retained950NativeGauge (retained984Weight x d n S s a.val)
          (surfaceCoordinateDerivative x d n S s r.val
            (surfaceSubtypeDerivative x d n S r (v j)))) := by
  rw [all_original_chart_readback x d n S hS s r hp v]
  have h := colourOmega_original_two_slots x d n S hS hAb pos anchor hn Q hReduction D38
    i s a hi (surfaceCoordinate x d n S s r.val)
    (fun j => surfaceCoordinateDerivative x d n S s r.val
      (surfaceSubtypeDerivative x d n S r (v j))) hz
  simpa only [coverTensor, Geometry.GG32Original.retainedBilinear,
    recoveredCoverTensor, uncurryModelTwo_apply] using h.symm

#print axioms caps_zero
#print axioms all_original_chart_readback
#print axioms all_selected_native_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044GlobalColour
