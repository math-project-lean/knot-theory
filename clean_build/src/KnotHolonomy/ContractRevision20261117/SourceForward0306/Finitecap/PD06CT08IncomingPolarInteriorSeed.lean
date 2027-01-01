import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03ActualSigmaEmbeddedRank
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOriginalCoreSeed
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Manifold Function
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261021.ActualEndOrientationPropagation
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarOrientation
open KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 Geometry.GG01.IncomingSign
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Ih" => modelWithCornersEuclideanHalfSpace 2
local notation "I2" => 𝓡 2
local notation "A" => SurfaceAngleTimeModel

def ct08ActualIncomingPolarSeed : ℝ × negativeSeamTimeOpen d.disk :=
  (0,⟨-(globalCollarWidth d.disk)/2,by
    constructor <;> linarith [(globalCollarWidth_properties d.disk).1]⟩)

/-- The literal polar collar parameter lies inside the original compact
source (not on its seam) whenever its original negative clock is strict. -/
theorem ct08_incoming_polar_is_original_interior
    (t : ℝ × negativeSeamTimeOpen d.disk) :
    (Ih).IsInteriorPoint (originalNegativeSurfaceCollar d.disk t) := by
  apply ((Ih).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  intro hb
  change innerSourceCollar d.disk (Circle.exp t.1,
    globalCollarTimeInclusion d.disk (negativeSeamToCollar d.disk t.2))
      ∈ (Ih).boundary (PuncturedSource d.disk) at hb
  have q := (innerSourceCollar_boundary_iff_zero d.disk _).mp hb
  change -t.2.val = 0 at q
  have nt : t.2.val < 0 := t.2.property.2
  linarith

/-- The ordered time/negative-angle frame is read positively by the physical
Σ top form on the SAME original incoming-side polar parameter. -/
theorem ct08_incoming_polar_push_is_positive
    (P : GP01Data x d G)
    (t : ℝ × negativeSeamTimeOpen d.disk) :
    letI := G.surfaceCharts
    letI := originalSigmaChartedSpace x d G
    let p := originalNegativeSurfaceCollar d.disk t
    let s : sigmaCT08RetainedSourceOpen x d G := ⟨p,actual_CT08_whole_original_core_retained x d G p⟩
    let q := sigmaCT08RetainedSourceLift x d G s
    actualSigmaRay x d G P (retainedInDivisor x d G q)
      (fun i => mfderiv I2 I2 (retainedInDivisor x d G) q
        (mfderiv Ih I2 (surfaceCore d.disk) p
          (mfderiv A Ih (originalNegativeSurfaceCollar d.disk) t (originalSurfaceTimeAngularFrame i)))) := by
  exact sigmaCT08_actual_source_positive_ray x d G P
    ⟨originalNegativeSurfaceCollar d.disk t,actual_CT08_whole_original_core_retained x d G _⟩ _
    (originalNegativeSurfaceCollar_positive_frame d.disk t)

/-- The actual source-to-Σ map used in the pointed-chain equality is smooth
with the original source and Σ structures. No reparametrized cycle is used. -/
theorem ct08_whole_original_source_to_Sigma_smooth (P : GP01Data x d G) :
    letI := G.surfaceCharts
    letI := originalSigmaChartedSpace x d G
    ContMDiff Ih I2 ∞ (actual_CT08_whole_original_source_to_Sigma x d G) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := originalSigmaChartedSpace x d G
  letI := originalSigmaIsManifold x d G P
  let L := ct08OriginalCoreLift x d G
  have hL : ContMDiff Ih I2 ∞ L := by
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    exact G.surfaceCore_smooth
  exact (retainedInSigma_smooth x d G P).comp hL

#print axioms ct08_whole_original_source_to_Sigma_smooth
#print axioms ct08_incoming_polar_is_original_interior
#print axioms ct08_incoming_polar_push_is_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
