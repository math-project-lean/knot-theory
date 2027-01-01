import KnotHolonomy.ContractRevision20261109.SourceCurtainFilledHomology
import KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisKernel

/-! The SAME filled cap H2 is the kernel of the ACTUAL signed overlap map.
Its whole-curtain cover and both H2 vanishing statements are now supplied
internally from the original cap, not assumed in the conclusion's input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory Limits AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapH2Kernel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceHomology
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFilledSlitHomology SourceCurtainFilledOpenCover SourceCurtainFilledHomology
open SourceRationalMayerVietoris SourceRationalMayerVietorisKernel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def actualCapBoundary : H2Object (CapFilledCarrier x d n) ⟶
    H1Object ↥(capFilledSlitSet x d n ∩ curtainFilledNeighborhood x d n) :=
  rationalBoundary (X:=TopCat.of (CapFilledCarrier x d n))
    (capFilledSlitSet_isOpen x d n) (curtainFilledNeighborhood_isOpen x d n)
    (curtainFilledNeighborhood_cover x d n)

def actualCapH2KernelEquiv : H2Object (CapFilledCarrier x d n) ≃ₗ[ℚ]
    LinearMap.ker (rationalIntersectionMap (X:=TopCat.of (CapFilledCarrier x d n))
      (capFilledSlitSet x d n) (curtainFilledNeighborhood x d n)).hom :=
  rationalBoundaryKernelEquiv (X:=TopCat.of (CapFilledCarrier x d n))
    (capFilledSlitSet_isOpen x d n) (curtainFilledNeighborhood_isOpen x d n)
    (curtainFilledNeighborhood_cover x d n)
    (capFilledSlitHomology_isZero x d rationalCoefficient n 2 (by decide))
    (curtainFilled_homologyTwo_isZero x d n hn rationalCoefficient)

theorem actualCapH2KernelEquiv_value (z : H2Object (CapFilledCarrier x d n)) :
    (actualCapH2KernelEquiv x d n hn z).val=(actualCapBoundary x d n).hom z := rfl

include hn in theorem actualCapBoundary_mono : Mono (actualCapBoundary x d n) :=
  rationalBoundary_mono (X:=TopCat.of (CapFilledCarrier x d n))
    (capFilledSlitSet_isOpen x d n) (curtainFilledNeighborhood_isOpen x d n)
    (curtainFilledNeighborhood_cover x d n)
    (capFilledSlitHomology_isZero x d rationalCoefficient n 2 (by decide))
    (curtainFilled_homologyTwo_isZero x d n hn rationalCoefficient)

#print axioms actualCapH2KernelEquiv
#print axioms actualCapBoundary_mono
end KnotHolonomy.ContractRevision20261109.SourceActualCapH2Kernel
