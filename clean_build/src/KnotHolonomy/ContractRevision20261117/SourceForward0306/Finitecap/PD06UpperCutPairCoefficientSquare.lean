import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06SignedCutHasUpperFundamentalClass
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualAllCutExcision
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 DG01.RationalCap PD04 PD05 GC01
private theorem equalCoefficientImage {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Z)) (g : C(Y,Z)) {A : Set X} {B : Set Y} {D : Set Z} (hf : MapsTo f A D) (hg : MapsTo g B D) (k : ℕ)
    (u : integralRelativeHomology k A) (v : integralRelativeHomology k B)
    (eq : integralRelativeHomologyMap k f hf u = integralRelativeHomologyMap k g hg v) :
    (TopPair.singularHomologyMap (subsetMap f hf) coeff k).hom ((integerToRationalRelativeH A k).hom u) =
    (TopPair.singularHomologyMap (subsetMap g hg) coeff k).hom ((integerToRationalRelativeH B k).hom v) :=
  (actual_integral_pair_map_readback f hf k u).trans ((congrArg (integerToRationalRelativeH D k).hom eq).trans (actual_integral_pair_map_readback g hg k v).symm)
variable {X : Type} [TopologicalSpace X] (B : Set X) (T : Set (GC01.Double B))
local notation "N" => range (GC01.inclusion B false)
local notation "A" => cutDenom B ((GC01.inclusion B true) ⁻¹' T)
abbrev qSignedShadowMap := subsetMap (ContinuousMap.id (GC01.Double B))
  (show MapsTo (ContinuousMap.id (GC01.Double B)) Tᶜ ((N) ∪ Tᶜ) from fun _ h => Or.inr h)
abbrev qSignedUpperMap := subsetMap (physicalIncl B) (physicalIncl_cut_mapsTo B T)
theorem cutRationalSignedImagesEqual (w : integralRelativeHomology 4 Tᶜ) (v : integralRelativeHomology 4 (A))
    (hw : (HomologicalComplex.homologyMap (cutShadowMap (N) T) 4).hom w = (HomologicalComplex.homologyMap (cutUpperMap B T) 4).hom v) :
    (TopPair.singularHomologyMap (qSignedShadowMap B T) coeff 4).hom ((integerToRationalRelativeH Tᶜ 4).hom w) =
    (TopPair.singularHomologyMap (qSignedUpperMap B T) coeff 4).hom ((integerToRationalRelativeH (A) 4).hom v) :=
  equalCoefficientImage (ContinuousMap.id (GC01.Double B)) (physicalIncl B)
    (show MapsTo (ContinuousMap.id (GC01.Double B)) Tᶜ ((N) ∪ Tᶜ) from fun _ h => Or.inr h)
    (physicalIncl_cut_mapsTo B T) 4 w v hw
#print axioms cutRationalSignedImagesEqual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
