import P040DG11IntegralSupportBridge
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalFourCubePrimitive
import P040DG11CoefficientContribution

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open Coefficient DG01 DG01.RationalCap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Literal coefficient change on the very same relative support pair. -/
def rationalizeSupport (k : ℕ) (K : Set X) :
    supportH integralSingularCoefficients k K →ₗ[ℤ] supportH coeff k K :=
  (integerToRationalRelativeH Kᶜ k).hom.comp (literalRelativeHIso k Kᶜ).hom.hom

theorem rationalizeSupport_natural (k : ℕ) (A : Set X) (B : Set Y)
    (f : C(X,Y)) (h : MapsTo f Aᶜ Bᶜ) (a : supportH integralSingularCoefficients k A) :
    rationalizeSupport k B (supportMap integralSingularCoefficients k A B f h a) =
      supportMap coeff k A B f h (rationalizeSupport k A a) := by
  exact (congrArg (integerToRationalRelativeH Bᶜ k).hom
    (literalRelativeHIso_natural k Aᶜ Bᶜ f h a)).trans
      (DG01.actual_integral_pair_map_readback f h k ((literalRelativeHIso k Aᶜ).hom.hom a)).symm

/-- The canonical positive generator is the fixed PD04 literal cube, on the
native integral quotient used throughout finite localization. -/
def nativePositiveFour : supportH integralSingularCoefficients 4 ({(0:KnotHolonomy.Dots.SharedGeometry.E4)} : Set _) :=
  (literalRelativeHIso 4 _).inv.hom PD04.literalFourClass

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
