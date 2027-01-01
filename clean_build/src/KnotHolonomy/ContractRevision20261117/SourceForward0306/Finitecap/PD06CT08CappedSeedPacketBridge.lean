import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OriginalPointPositiveClass
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01.RationalCap PD05
variable {X Y E : Type} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def CappedRawSeedReadback (n : ℕ) (p : X) (f : C(X,Y))
    (mf : MapsTo f ({p}ᶜ) ({f p}ᶜ))
    (v : integralLocalHomology n p) (w : AbsoluteH Y n) : Prop :=
  (absoluteRestriction Y n {f p}).hom w =
    (integerToRationalRelativeH ({f p}ᶜ) n).hom (integralRelativeHomologyMap n f mf v)

def CappedPositiveSeedReadback (n : ℕ) (q : Y) (b : OpenPartialHomeomorph Y E)
    (bsrc : q ∈ b.source) (mu : integralLocalHomology n (0:E)) (w : AbsoluteH Y n) : Prop :=
  (absoluteRestriction Y n {q}).hom w =
    (integerToRationalRelativeH ({q}ᶜ) n).hom
      ((actualPhysicalChartNormalizingIso n b q bsrc).inv.hom mu)

theorem capped_positive_seed_from_packets (n : ℕ) (p : X) (f : C(X,Y))
    (mf : MapsTo f ({p}ᶜ) ({f p}ᶜ))
    (b : OpenPartialHomeomorph Y E) (bsrc : f p ∈ b.source)
    (z : integralLocalHomology n p) (mu : integralLocalHomology n (0:E))
    (w : AbsoluteH Y n)
    (a : CappedRawSeedReadback n p f mf z w)
    (c : ExactSeedRationalReadback n p f mf b bsrc z mu) :
    CappedPositiveSeedReadback n (f p) b bsrc mu w := by
  unfold CappedPositiveSeedReadback
  unfold CappedRawSeedReadback at a
  unfold ExactSeedRationalReadback at c
  exact a.trans c

theorem capped_positive_seed_agreement (n : ℕ) (q : Y) (b : OpenPartialHomeomorph Y E)
    (bsrc : q ∈ b.source) (mu : integralLocalHomology n (0:E))
    (a c : AbsoluteH Y n)
    (p : CappedPositiveSeedReadback n q b bsrc mu a)
    (r : CappedPositiveSeedReadback n q b bsrc mu c) :
    (absoluteRestriction Y n {q}).hom a = (absoluteRestriction Y n {q}).hom c := by
  unfold CappedPositiveSeedReadback at p r
  exact p.trans r.symm

#print axioms capped_positive_seed_from_packets
#print axioms capped_positive_seed_agreement
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open Geometry.GP01 Geometry.GP02 PD06 PD05
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "P" => PuncturedSource d.disk
local notation "Y" => OriginalSigma x d G
local notation "Ih" => modelWithCornersEuclideanHalfSpace 2

theorem ct08_native_capped_raw_seed_packet
    (z : Chain 2 P) (orig : SourceFundamentalCycle d.disk z)
    (p : P) (hp : (Ih).IsInteriorPoint p)
    (c : Chain 2 (originalSurfacePortion x d G)) (i : Chain 2 physicalIncomingDisk)
    (o : Chain 2 (outgoingParameterOpen x d))
    (cy : (integralSingularChains Y).d 2 1 (sigmaCT08ClosedChain x d G c i o) = 0)
    (chain_eq : let q := actual_CT08_whole_original_source_to_Sigma x d G p
      let proj := (sigmaCT08IntegralProjection x d G ({q}ᶜ)).f 2
      proj.hom (sigmaCT08ClosedChain x d G c i o) =
        proj.hom ((integralSingularChainMap (actual_CT08_whole_original_source_to_Sigma x d G)).f 2 z)) :
    letI := originalSigmaHausdorff x d G
    CappedRawSeedReadback 2 p (actual_CT08_whole_original_source_to_Sigma x d G)
      (ct08_original_source_to_sigma_complement x d G p)
      (originalRelativeTwoClass ({p}ᶜ) z (original_source_boundary_avoids_interior d.disk z orig p hp))
      (sigmaCT08AbsoluteClass x d G c i o cy) :=
  ct08_signed_cycle_point_is_original_native_relative_map x d G z orig p hp c i o cy chain_eq

#print axioms ct08_native_capped_raw_seed_packet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
