import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ChartPositivePairMapTransfer
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OriginalPhysicalPositiveTransition
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives

/-- Read the literal original cycle in any genuine chart agreeing locally
with its own positive affine source scaling, with Σ not in this theorem. -/
theorem ct08_native_original_affine_source_read {K : Representative}
    (d : ImmersedDisk K) (p : PuncturedSource d) (z : Chain 2 (PuncturedSource d))
    (orig : SourceFundamentalCycle d z)
    (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    ∃ r : ℝ, ∃ _hr : 0 < r,
      ∀ (e : OpenPartialHomeomorph (PuncturedSource d) E2) (U : Set (PuncturedSource d)),
      IsOpen U → ∀ (pu : p ∈ U) (es : U ⊆ e.source),
      EqOn e (sourceChartScale p r) U →
      physicalChartToZero 2 e p (es pu)
        (originalRelativeTwoClass ({p}ᶜ) z (original_source_boundary_avoids_interior d z orig p hp)) =
        literalPlaneTwo := by
  obtain ⟨r,hr,h⟩ := original_source_has_literal_positive_point_class d z orig p hp
  refine ⟨r,hr,?_⟩
  intro e U o pu es agree
  let f := sourceChartScale p r
  have f0 : f p = 0 := by change r⁻¹ • (p.val-p.val) = 0; rw [sub_self,smul_zero]
  exact (ct08_centered_continuous_pair_map_chart_readback 2 f p f0 e U o pu es agree
    (sourceChartScale_avoids p hr) _).trans h

#print axioms ct08_native_original_affine_source_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 PD05 PD06 GC11
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Y" => OriginalSigma x d G
local notation "P" => PuncturedSource d.disk

/-- The checked positive actual chart overlap and its exact agreements,
separated from any homology underneath the physical geometry. -/
theorem ct08_actual_positive_chart_pair_inputs (P0 : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    letI := originalSigmaIsManifold x d G P0
    letI := originalSigmaHausdorff x d G
    ∀ (O : SmoothOrientation (n:=2) Y),
      (∀ q w,0 < O.topForm q w ↔ actualSigmaRay x d G P0 q w) →
      ∀ (r : ℝ), 0 < r →
      let p := ct08ParamCorePoint x d
      let U := ct08OriginalPlaneInterior x d
      let f := actual_CT08_whole_original_source_to_Sigma x d G
      let q := f p
      ∃ (e : OpenPartialHomeomorph P E2) (c : OpenPartialHomeomorph P Y),
        p ∈ U ∧ IsOpen U ∧ U ⊆ e.source ∧ U ⊆ c.source ∧
        EqOn e (sourceChartScale p r) U ∧ EqOn c f U ∧
        DifferentiableAt ℝ (actualRelativeChartOverlap e (c.trans (surfacePointChart O q))) (e p) ∧
        0 < (fderiv ℝ (actualRelativeChartOverlap e (c.trans (surfacePointChart O q))) (e p)).det := by
  letI := originalSigmaChartedSpace x d G
  letI := originalSigmaIsManifold x d G P0
  letI := originalSigmaHausdorff x d G
  intro O orient r hr
  let p := ct08ParamCorePoint x d
  have hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p :=
    ct08_incoming_polar_is_original_interior x d (ct08ActualIncomingPolarSeed x d)
  obtain ⟨e,c,hpU,o,es,cs,ea,ca⟩ := ct08_actual_source_local_charts x d G p hp r hr
  have θ := ct08_actual_original_physical_positive_transition x d G P0 O orient r hr e c es cs ea ca
  exact ⟨e,c,hpU,o,es,cs,ea,ca,θ.1,θ.2⟩

#print axioms ct08_actual_positive_chart_pair_inputs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
