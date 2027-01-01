import KnotHolonomy.ContractRevision20261109.SourceUnknotMeridianHomotopy
import KnotHolonomy.ContractRevision20261031.NativeActualMeridianFrozenTransport

/-!
The SAME frozen incoming meridian generates the genuine based fundamental
group. This follows from the explicit original-frame homotopy equivalence
and the already normalized actual circle fundamental group. No winding,
orientation comparison, presentation or cyclicity premise is added.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology Manifold unitInterval

namespace KnotHolonomy.ContractRevision20261109.SourceUnknotMeridianGenerator
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261031.NativeActualMeridianCircle
open KnotHolonomy.ContractRevision20261031.NativeActualMeridianFrozenTransport
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceUnknotRetraction SourceUnknotMeridianHomotopy

theorem circle_class_is_positive_zpower (g : FundamentalGroup Circle (1 : Circle)) :
    ∃ n : ℤ, positiveClass ^ n = g := by
  let n := Multiplicative.toAdd (circlePi1EquivInt g)
  refine ⟨n, ?_⟩
  apply circlePi1EquivInt.injective
  rw [map_zpow, positive_generator_normalization]
  apply Multiplicative.toAdd.injective
  change n • (1 : ℤ) = Multiplicative.toAdd (circlePi1EquivInt g)
  simp [n]

def incomingMeridianGroupEquiv (r : TubeRadial unknotRepresentative) :
    FundamentalGroup Circle (1 : Circle) ≃*
      FundamentalGroup IncomingComplement (nativeActualMeridianCircle unknotRepresentative 1 r 1) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
    (incomingNativeMeridianHomotopyEquiv r)).fullyFaithfulFunctor.mulEquivEnd
      (FundamentalGroupoid.mk (1 : Circle))

theorem incomingMeridianGroupEquiv_apply (r : TubeRadial unknotRepresentative)
    (g : FundamentalGroup Circle (1 : Circle)) :
    incomingMeridianGroupEquiv r g =
      FundamentalGroup.map (nativeActualMeridianCircle unknotRepresentative 1 r) 1 g := rfl

theorem incoming_native_meridian_generates (r : TubeRadial unknotRepresentative)
    (g : FundamentalGroup IncomingComplement
      (nativeActualMeridianCircle unknotRepresentative 1 r 1)) :
    ∃ n : ℤ,
      (FundamentalGroup.map (nativeActualMeridianCircle unknotRepresentative 1 r) 1 positiveClass)^n = g := by
  obtain ⟨c, hc⟩ := (incomingMeridianGroupEquiv r).surjective g
  obtain ⟨n, hn⟩ := circle_class_is_positive_zpower c
  refine ⟨n, ?_⟩
  rw [← map_zpow, hn]
  exact hc

def incomingReferenceRadius : TubeRadial unknotRepresentative :=
  ⟨tubeRadius unknotRepresentative / 2, half_pos (tubeRadius_pos _),
    half_lt_self (tubeRadius_pos _)⟩

/-- Exact original frozen class and exact original frozen basepoint. -/
theorem incoming_frozen_meridian_generates
    (g : FundamentalGroup IncomingComplement (boundaryComplementMap unknotRepresentative 1)) :
    ∃ n : ℤ, (complementMeridian unknotRepresentative)^n = g := by
  let r := incomingReferenceRadius
  let p := (nativeActualMeridianCircle_frozenHomotopy unknotRepresentative r).evalAt 1
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  obtain ⟨n, hn⟩ := incoming_native_meridian_generates r (e.symm g)
  refine ⟨n, ?_⟩
  have h := congrArg e hn
  rw [map_zpow, e.apply_symm_apply] at h
  have hgen : e (FundamentalGroup.map
      (nativeActualMeridianCircle unknotRepresentative 1 r) 1 positiveClass) =
      complementMeridian unknotRepresentative :=
    nativeActualMeridianCircle_frozenTransport unknotRepresentative r
  rw [hgen] at h
  exact h

#print axioms circle_class_is_positive_zpower
#print axioms incomingMeridianGroupEquiv_apply
#print axioms incoming_native_meridian_generates
#print axioms incoming_frozen_meridian_generates
end KnotHolonomy.ContractRevision20261109.SourceUnknotMeridianGenerator
