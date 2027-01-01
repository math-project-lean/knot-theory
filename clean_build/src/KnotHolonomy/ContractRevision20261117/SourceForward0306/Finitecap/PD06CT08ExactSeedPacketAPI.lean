import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08NativePositiveSeedInputs
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05 DG01.RationalCap
variable {X Y E : Type} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def ExactSeedSourceInput (n : ℕ) (p : X) (g : ℝ → C(X,E))
    (z : integralLocalHomology n p) (mu : integralLocalHomology n (0:E)) : Prop :=
  ∃ r : ℝ, ∃ _hr : 0 < r,
    ∀ (a : OpenPartialHomeomorph X E) (W : Set X), IsOpen W →
      ∀ wp : p ∈ W, ∀ asrc : W ⊆ a.source,
      EqOn a (g r) W → physicalChartToZero n a p (asrc wp) z = mu

def ExactSeedGeometryInput (p : X) (U : Set X) (g : ℝ → C(X,E)) (f : C(X,Y))
    (b : OpenPartialHomeomorph Y E) : Prop :=
  ∀ r : ℝ, 0 < r →
    ∃ (a : OpenPartialHomeomorph X E) (c : OpenPartialHomeomorph X Y),
      p ∈ U ∧ IsOpen U ∧ U ⊆ a.source ∧ U ⊆ c.source ∧ EqOn a (g r) U ∧ EqOn c f U ∧
      DifferentiableAt ℝ (actualRelativeChartOverlap a (c.trans b)) (a p) ∧
      0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap a (c.trans b)) (a p)).toLinearMap

def ExactSeedRationalReadback (n : ℕ) (p : X) (f : C(X,Y))
    (mf : MapsTo f ({p}ᶜ) ({f p}ᶜ))
    (b : OpenPartialHomeomorph Y E) (bsrc : f p ∈ b.source)
    (z : integralLocalHomology n p) (mu : integralLocalHomology n (0:E)) : Prop :=
  (integerToRationalRelativeH ({f p}ᶜ) n).hom (integralRelativeHomologyMap n f mf z) =
    (integerToRationalRelativeH ({f p}ᶜ) n).hom
      ((actualPhysicalChartNormalizingIso n b (f p) bsrc).inv.hom mu)

theorem ct08_exact_seed_packet_readback
    (j : ℕ) (dim : Module.finrank ℝ E = j+1)
    (f : C(X,Y)) (p : X) (U : Set X) (g : ℝ → C(X,E))
    (mf : MapsTo f ({p}ᶜ) ({f p}ᶜ))
    (b : OpenPartialHomeomorph Y E) (bsrc : f p ∈ b.source)
    (v : integralLocalHomology (j+1) p) (mu : integralLocalHomology (j+1) (0:E))
    (orig : ExactSeedSourceInput (j+1) p g v mu)
    (geo : ExactSeedGeometryInput p U g f b) :
    ExactSeedRationalReadback (j+1) p f mf b bsrc v mu := by
  obtain ⟨r,hr,org⟩ := orig
  obtain ⟨a,c,ps,op,asrc,csrc,aeq,ceq,bd,bp⟩ := geo r hr
  exact congrArg (integerToRationalRelativeH ({f p}ᶜ) (j+1)).hom
    (ct08_positive_chart_pair_map_transfer j dim f p U op ps a c asrc csrc ceq mf b bsrc
      bd bp v mu (org a U op ps asrc aeq))

open PD04
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives

theorem ct08_original_source_exact_seed_packet {K : Representative}
    (d : ImmersedDisk K) (p : PuncturedSource d) (z : Chain 2 (PuncturedSource d))
    (orig : SourceFundamentalCycle d z)
    (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    ExactSeedSourceInput 2 p (sourceChartScale p)
      (originalRelativeTwoClass ({p}ᶜ) z (original_source_boundary_avoids_interior d z orig p hp))
      literalPlaneTwo :=
  ct08_native_original_affine_source_read d p z orig hp

#print axioms ct08_exact_seed_packet_readback
#print axioms ct08_original_source_exact_seed_packet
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

theorem ct08_original_sigma_exact_seed_geometry_packet (P0 : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    letI := originalSigmaIsManifold x d G P0
    letI := originalSigmaHausdorff x d G
    ∀ (O : SmoothOrientation (n:=2) Y),
      (∀ q w,0 < O.topForm q w ↔ actualSigmaRay x d G P0 q w) →
      let p := ct08ParamCorePoint x d
      let f := actual_CT08_whole_original_source_to_Sigma x d G
      ExactSeedGeometryInput p (ct08OriginalPlaneInterior x d) (sourceChartScale p) f
        (surfacePointChart O (f p)) := by
  letI := originalSigmaChartedSpace x d G
  letI := originalSigmaIsManifold x d G P0
  letI := originalSigmaHausdorff x d G
  intro O ray
  exact ct08_actual_positive_chart_pair_inputs x d G P0 O ray

#print axioms ct08_original_sigma_exact_seed_geometry_packet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
