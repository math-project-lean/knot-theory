import KnotHolonomy.ContractRevision20261109.SourceCapFullDiskTransition
import KnotHolonomy.ContractRevision20261109.SourceCapBranchedTopology
import SC30OriginalFilledCapH2Rank
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20ActualCoefficientCarrier
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Physical
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapNativeCoverTransition
open SourceCapBranchedTopology SourceCapFullDiskTransition
open CurrentCoefficients DG08 SC20Actual
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "F" => CapFilledCarrier x d (p+1)
local notation "K" => LinearMap.ker (physicalSheetTotal x d p (Fin 2 → ℚ))
local notation "QF" => (rationalH 2).obj (TopCat.of F)
def physicalTensorBalanced :
    complexify.obj (ModuleCat.of ℚ K) ≅ currentH2CObject F :=
  complexify.mapIso (LinearEquiv.toModuleIso (actualFilledCapH2Equiv x d p)) ≪≫
    filledH2CoefficientExtension x d (p+1)
theorem physicalTensorBalanced_pure (a : ℂ) (z : K) :
    (physicalTensorBalanced x d p).hom (a ⊗ₜ[ℚ] z) =
      (filledH2CoefficientExtension x d (p+1)).hom
        (a ⊗ₜ[ℚ] (balancedBandLift x d p z : QF)) := rfl

/-- Naturality at the actual original filled cap map, not a freely chosen
identification between spaces of the same complex dimension. -/
theorem physicalTensorBalanced_map (f : C(F,F)) (a : ℂ) (z : K) :
    (complexH 2).map (TopCat.ofHom f) ((physicalTensorBalanced x d p).hom (a ⊗ₜ[ℚ] z)) =
    (filledH2CoefficientExtension x d (p+1)).hom
      (a ⊗ₜ[ℚ] ((rationalH 2).map (TopCat.ofHom f)) (balancedBandLift x d p z)) :=
  tensorSingular_naturality_on_classes (TopCat.ofHom f) 2 a (balancedBandLift x d p z)
#print axioms physicalTensorBalanced
#print axioms physicalTensorBalanced_map
theorem capFilledPositiveDeck_continuous (n : ℕ) (hn : 0<n) :
    Continuous (capFilledPositiveDeck x d n) := by
  apply (continuous_from_capFilled_iff x d n _).mpr
  constructor
  · exact (capCoverInclusion_continuous x d n).comp (capPositiveDeck x d n).continuous
  · intro p
    have hc : Continuous (fun q : CapFullChartDomain x d p =>
        (q.1,nativeFullDiskPositiveDeck n (SourceActualCapLocalNativeTube.capLocalNativeRadius x d) q.2)) :=
      continuous_fst.prodMk
        (((nativeNormalRotation (SourceFiniteFourier.deckRoot n)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
    have he : capFilledPositiveDeck x d n ∘ capFullChartMap x d n p=
        capFullChartMap x d n p ∘ (fun q : CapFullChartDomain x d p =>
          (q.1,nativeFullDiskPositiveDeck n (SourceActualCapLocalNativeTube.capLocalNativeRadius x d) q.2)) :=
      funext (fun q => capFilledPositiveDeck_chart x d n hn p q.1 q.2)
    rw [he]
    exact (capFullChartMap_continuous x d n p).comp hc

def capFilledPositiveDeckMap (n : ℕ) (hn : 0<n) :
    C(CapFilledCarrier x d n,CapFilledCarrier x d n) :=
  ⟨capFilledPositiveDeck x d n,capFilledPositiveDeck_continuous x d n hn⟩

theorem balancedPositiveDeck_complexification (a : ℂ) (z : K) :
    let f := capFilledPositiveDeckMap x d (p+1) (Nat.zero_lt_succ p)
    (complexH 2).map (TopCat.ofHom f) ((physicalTensorBalanced x d p).hom (a ⊗ₜ[ℚ] z)) =
      (filledH2CoefficientExtension x d (p+1)).hom
        (a ⊗ₜ[ℚ] ((rationalH 2).map (TopCat.ofHom f)) (balancedBandLift x d p z)) :=
  physicalTensorBalanced_map x d p _ a z
#print axioms balancedPositiveDeck_complexification
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Physical
