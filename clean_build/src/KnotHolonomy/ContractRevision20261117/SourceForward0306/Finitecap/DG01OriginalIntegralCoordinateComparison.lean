import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalPairNaturality
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01CoordinateNormalizationCompare
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open GC01 RationalCap
theorem actual_integral_pair_map_readback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {A : Set X} {B : Set Y} (h : MapsTo f A B) (k : ℕ) (z : integralRelativeHomology k A) :
    (TopPair.singularHomologyMap (subsetMap f h) coeff k).hom ((integerToRationalRelativeH A k).hom z) =
      (integerToRationalRelativeH B k).hom (integralRelativeHomologyMap k f h z) :=
  (ConcreteCategory.congr_hom (integerToRationalRelativeH_natural f h k) z).symm
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
abbrev intChartLocal (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) :=
  integralLocalHomology 4 (localCoordOrigin x d n hn p hp)

theorem excised_integral_coordinate_normalization (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn)
    (Z : (awQChains (doubleTop x d n hn)).homology 4)
    (a : intChartLocal x d n hn p hp) :
    let aQ := (integerToRationalRelativeH ({localCoordOrigin x d n hn p hp}ᶜ) 4).hom a
    (TopPair.singularHomologyMap (capLocalize x d n hn p hp) coeff 4).hom ((exciseH4 x d n hn).hom Z) =
        (TopPair.singularHomologyMap (coordCapLocalMap x d n hn p hp) coeff 4).hom aQ ↔
    (TopPair.singularHomologyMap (doubleLocalize x d n hn p hp) coeff 4).hom
        ((HomologicalComplex.homologyMap (forgetChain (actualDoublePair x d n hn)) 4).hom Z) =
        (TopPair.singularHomologyMap (coordDoubleLocalMap x d n hn p hp) coeff 4).hom aQ :=
  excised_coordinate_value_iff x d n hn p hp Z _
#print axioms actual_integral_pair_map_readback
#print axioms excised_integral_coordinate_normalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
