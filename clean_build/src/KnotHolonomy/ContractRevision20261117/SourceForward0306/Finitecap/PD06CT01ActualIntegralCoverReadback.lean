import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT01ActualSigmaOpenCover
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT01IntegralSmallCover
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology TauCeti
open scoped Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualCapInteriorCollar SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
open Geometry.GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open DG08.CurrentMVShortExact
local notation "Y" => TopCat.of (OriginalSigma x d G)
local notation "A" => ct01ActualRetained x d G
local notation "B" => (ct01ActualIncoming x d G ∪ ct01ActualOutgoing x d G)
local notation "N" => ![A,B]
local notation "Z" => integralSingularCoefficients

def IntegralSigmaSmallCoverExact (X : TopCat.{0}) (U V : Set X) : Prop :=
  (signedPushoutComplex (currentIntegralSmallCoverChainPushout (X:=X) U V).toCommSq).ShortExact

private theorem integral_sigma_small_cover_exact (X : TopCat.{0}) (U V : Set X) :
    IntegralSigmaSmallCoverExact X U V := currentIntegralSmallCoverChainShortExact (X:=X) U V

/-- Integral signed Mayer–Vietoris on the exact native open cover of
OriginalSigma, without replacing any closed source through a sphere model. -/
theorem ct01_actual_sigma_integral_small_exact : IntegralSigmaSmallCoverExact Y A B :=
  integral_sigma_small_cover_exact Y A B

private theorem ct01_actual_sigma_family_open : ∀ j : Fin 2, IsOpen (N j) := by
  intro j; fin_cases j
  · exact (ct01_actual_sigma_open_cover x d G).1
  · exact (ct01_actual_sigma_open_cover x d G).2.1.union (ct01_actual_sigma_open_cover x d G).2.2.1

private theorem ct01_actual_sigma_family_cover : (⋃ j : Fin 2,N j) = (univ : Set (OriginalSigma x d G)) := by
  apply eq_univ_of_forall
  intro p
  have h : p ∈ A ∪ B := by rw [(ct01_actual_sigma_open_cover x d G).2.2.2.2]; trivial
  rcases h with h|h
  · exact mem_iUnion.mpr ⟨0,h⟩
  · exact mem_iUnion.mpr ⟨1,h⟩

def ct01_actual_sigma_subdivision_comparison (j : ℕ) :
    (((Y).smallSingularSubcomplex N).toSSet.chainComplex Z).homology j ≅
      (integralSingularChains (OriginalSigma x d G)).homology j :=
  smallSingularHomologyIso Z _ (ct01_actual_sigma_family_open x d G) (ct01_actual_sigma_family_cover x d G) j

theorem ct01_actual_sigma_subdivision_comparison_hom (j : ℕ) :
    (ct01_actual_sigma_subdivision_comparison x d G j).hom =
      HomologicalComplex.homologyMap (SSet.chainComplexMap ((Y).smallSingularSubcomplex N).ι Z) j :=
  smallSingularHomologyIso_hom Z _ _ _ j

#print axioms ct01_actual_sigma_integral_small_exact
#print axioms ct01_actual_sigma_subdivision_comparison_hom
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
