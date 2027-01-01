import P029TotalIntegration
import P029AbsoluteFiltration
import P029AD05AugmentationRows
import P029RelativeAugmentationCoordinates

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AugmentationSquare
open SC01 DR01 SC20Actual SC22 AD05H1051 AD05T1059 P022Homological
open P029AD05Dual P022SelectedOrdered P029Ordered
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "U" => P022SelectedOrdered.cover x d n hn raw
local notation "K" => filledSmoothSingular x d n hn
local notation "Labels" => Fin (count x d n hn raw)

/-- The global original SC22 integral and the unchanged AD05 augmentation
form the same square as literal integration of the original DR02 inclusion. -/
theorem absolute (N : ℕ) (a : OmegaF x d n hn N) :
    P029TotalIntegration.absoluteIntegral x d n hn raw N
      (P029Absolute.inclusion x d n hn raw N a) =
    (absoluteAugmentation x d n hn raw).f N ≫
      P029Global.absoluteIntegralLinear x d n hn N a := by
  apply (P029CochainTotal.absoluteOriginalRows x d n hn raw N).injective
  rw [P029TotalIntegration.absolute_readback]
  funext b l
  change P029LocalComplex.absolute x d n hn (W x d n hn raw (indexSet x d n hn raw l))
    b.val.2 ((P029Absolute.inclusion x d n hn raw N a).val.val b.val.2
      (indexSet x d n hn raw l)) =
    originalCellCochainEquiv x d n hn raw l b.val.2
      (totalRowCochainEquiv K U ℂ complexCoeff N
        ((absoluteAugmentation x d n hn raw).f N ≫
          P029Global.absoluteIntegralLinear x d n hn N a) b l)
  by_cases hp : b.val.1=0
  · have hq : b.val.2=N := by have h := b.property; omega
    have hb : b=actualDiagonalZero N := Subtype.ext (Prod.ext hp hq)
    subst b
    erw [absoluteAugmentation_original_row_zero]
    have hs : (indexSet x d n hn raw l).card=1 := indexSet_card x d n hn raw l
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hs
    change P029LocalComplex.absolute x d n hn (W x d n hn raw (indexSet x d n hn raw l))
      N ((P029Absolute.inclusion x d n hn raw N a).val.val N
        (indexSet x d n hn raw l)) =
      (SSet.chainComplexMap
        (P023OriginalLocalIntegration.intoCapPair x d n hn
          (W x d n hn raw (indexSet x d n hn raw l))).right rationalCoeff).f N ≫
        P029Global.absoluteIntegralLinear x d n hn N a
    rw [hi, P029Absolute.inclusion_singleton]
    exact (P023OriginalLocalIntegration.absolute_global x d n hn
      (W x d n hn raw {i}) N a).symm
  · erw [absoluteAugmentation_original_row_positive x d n hn raw N
      (P029Global.absoluteIntegralLinear x d n hn N a) b hp l]
    rw [P029Absolute.inclusion_card_ne x d n hn raw N a b.val.2
      (indexSet x d n hn raw l) (by rw [indexSet_card]; omega), LinearMap.map_zero]

/-- The same literal square on the actual relative quotient. The native
AD05 quotient and the original SC22 quotient occur without replacement. -/
theorem relative (N : ℕ) (a : Erel x d n hn N) :
    P029TotalIntegration.relativeIntegral x d n hn raw N
      (P029RelativeCoordinates.inclusion x d n hn raw N a) =
    (relativeAugmentation x d n hn raw).f N ≫
      P029Global.relativeIntegralLinear x d n hn N a := by
  apply (relativeTotalRowCochainEquiv x d n hn raw N).injective
  rw [P029TotalIntegration.relative_readback]
  funext b l
  change P029LocalComplex.relative x d n hn (W x d n hn raw (indexSet x d n hn raw l))
    b.val.2 ((P029RelativeCoordinates.inclusion x d n hn raw N a).val.val b.val.2
      (indexSet x d n hn raw l)) =
    relativeTotalRowCochainEquiv x d n hn raw N
      ((relativeAugmentation x d n hn raw).f N ≫
        P029Global.relativeIntegralLinear x d n hn N a) b l
  by_cases hp : b.val.1=0
  · have hq : b.val.2=N := by have h := b.property; omega
    have hb : b=actualDiagonalZero N := Subtype.ext (Prod.ext hp hq)
    subst b
    erw [relativeAugmentation_original_row_zero]
    have hs : (indexSet x d n hn raw l).card=1 := indexSet_card x d n hn raw l
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hs
    change P029LocalComplex.relative x d n hn (W x d n hn raw (indexSet x d n hn raw l))
      N ((P029RelativeCoordinates.inclusion x d n hn raw N a).val.val N
        (indexSet x d n hn raw l)) =
      (SSetPair.chainComplexMap
        (P023OriginalLocalIntegration.intoCapPair x d n hn
          (W x d n hn raw (indexSet x d n hn raw l))) rationalCoeff).f N ≫
        P029Global.relativeIntegralLinear x d n hn N a
    rw [hi, P029RelativeCoordinates.inclusion_singleton]
    exact (P023OriginalLocalIntegration.relative_global x d n hn
      (W x d n hn raw {i}) N a).symm
  · erw [relativeAugmentation_original_row_positive x d n hn raw N
      (P029Global.relativeIntegralLinear x d n hn N a) b hp l]
    rw [P029RelativeCoordinates.inclusion_card_ne x d n hn raw N a b.val.2
      (indexSet x d n hn raw l) (by rw [indexSet_card]; omega), LinearMap.map_zero]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AugmentationSquare
