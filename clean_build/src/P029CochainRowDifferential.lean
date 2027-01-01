import P029CochainDifferential
import P029AD05RowDifferential

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029CochainTotal
open SC20Actual SC22 AD05H1051 AD05T1059 P022Homological P029AD05Dual
open P022SelectedOrdered P029Ordered P009Relative P009Applications
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Labels" => Fin (count x d n hn raw)
local notation "U" => P022SelectedOrdered.cover x d n hn raw
local notation "K" => filledSmoothSingular x d n hn
local notation "β" => subsetSingularInclusion (filledBoundary x d n hn)

theorem absoluteD_row_mixed (N : ℕ) (f : AbsTotal x d n hn raw (N+1))
    (a : actualDiagonal N) (l : actualOrderedLabels (ι:=Labels) (a.val.1+2)) :
    (absoluteD x d n hn raw (N+1) f).val.val (a.val.2+1) (indexSet x d n hn raw l) =
    (∑ j : Fin (a.val.1+2), ((-1 : ℤ)^j.val) •
      ((SSet.chainComplexMap
        (P023LocalIntegration.originalRestriction x d n hn
          (orderedOpen x d n hn raw (actualDeleteLabel l j)) (orderedOpen x d n hn raw l)
          (face_open_readback x d n hn raw l j)).right rationalCoeff).f (a.val.2+1) ≫
        f.val.val (a.val.2+1) (indexSet x d n hn raw (actualDeleteLabel l j)))) +
    ((-1 : ℤ)^(a.val.1+1)) •
      ((((P023LocalIntegration.originalPair x d n hn (orderedOpen x d n hn raw l)).right).chainComplex
        rationalCoeff).d (a.val.2+1) a.val.2 ≫
          f.val.val a.val.2 (indexSet x d n hn raw l)) := by
  have h := native_row_mixed K U ℂ complexCoeff N
    (totalRowCochainEquiv K U ℂ complexCoeff (N+1)
      (absoluteEquiv x d n hn raw (N+1) f)) a l
  rw [(totalRowCochainEquiv K U ℂ complexCoeff (N+1)).symm_apply_apply] at h
  have hV : ∀ j : Fin (a.val.1+2),
      originalCellCochainEquiv x d n hn raw (actualDeleteLabel l j) (a.val.2+1)
        (totalRowCochainEquiv K U ℂ complexCoeff (N+1)
          (absoluteEquiv x d n hn raw (N+1) f) (actualDiagonalV a) (actualDeleteLabel l j)) =
      f.val.val (a.val.2+1) (indexSet x d n hn raw (actualDeleteLabel l j)) :=
    fun j => absoluteEquiv_original_row x d n hn raw (N+1) f
      (actualDiagonalV a) (actualDeleteLabel l j)
  have hH : originalCellCochainEquiv x d n hn raw l a.val.2
      (totalRowCochainEquiv K U ℂ complexCoeff (N+1)
        (absoluteEquiv x d n hn raw (N+1) f) (actualDiagonalH a) l) =
      f.val.val a.val.2 (indexSet x d n hn raw l) :=
    absoluteEquiv_original_row x d n hn raw (N+1) f (actualDiagonalH a) l
  have h' := congrArg (originalCellCochainEquiv x d n hn raw l (a.val.2+1)) h
  erw [absoluteD_original_row x d n hn raw (N+1) f
    (actualDiagonalH (actualDiagonalV a)) l] at h'
  simp only [map_add, map_sum, map_zsmul, originalCellCochainEquiv_face,
    originalCellCochainEquiv_d, hV, hH] at h'
  exact h'

theorem absoluteD_row_horizontal_zero (N : ℕ) (f : AbsTotal x d n hn raw N)
    (a : actualDiagonal N) (hq : a.val.2=0)
    (l : actualOrderedLabels (ι:=Labels) (a.val.1+2)) :
    (absoluteD x d n hn raw N f).val.val a.val.2 (indexSet x d n hn raw l) =
    ∑ j : Fin (a.val.1+2), ((-1 : ℤ)^j.val) •
      ((SSet.chainComplexMap
        (P023LocalIntegration.originalRestriction x d n hn
          (orderedOpen x d n hn raw (actualDeleteLabel l j)) (orderedOpen x d n hn raw l)
          (face_open_readback x d n hn raw l j)).right rationalCoeff).f a.val.2 ≫
        f.val.val a.val.2 (indexSet x d n hn raw (actualDeleteLabel l j))) := by
  have h := native_row_horizontal_zero K U ℂ complexCoeff N
    (totalRowCochainEquiv K U ℂ complexCoeff N
      (absoluteEquiv x d n hn raw N f)) a hq l
  rw [(totalRowCochainEquiv K U ℂ complexCoeff N).symm_apply_apply] at h
  have h' := congrArg (originalCellCochainEquiv x d n hn raw l a.val.2) h
  erw [absoluteD_original_row x d n hn raw N f (actualDiagonalH a) l] at h'
  simp only [map_sum, map_zsmul, originalCellCochainEquiv_face,
    absoluteEquiv_original_row] at h'
  exact h'

theorem relativeD_row_mixed (N : ℕ) (f : RelTotal x d n hn raw (N+1))
    (a : actualDiagonal N) (l : actualOrderedLabels (ι:=Labels) (a.val.1+2)) :
    (relativeD x d n hn raw (N+1) f).val.val (a.val.2+1) (indexSet x d n hn raw l) =
    (∑ j : Fin (a.val.1+2), ((-1 : ℤ)^j.val) •
      ((SSetPair.chainComplexMap
        (P023LocalIntegration.originalRestriction x d n hn
          (orderedOpen x d n hn raw (actualDeleteLabel l j)) (orderedOpen x d n hn raw l)
          (face_open_readback x d n hn raw l j)) rationalCoeff).f (a.val.2+1) ≫
        f.val.val (a.val.2+1) (indexSet x d n hn raw (actualDeleteLabel l j)))) +
    ((-1 : ℤ)^(a.val.1+1)) •
      (((P023OriginalLocalIntegration.pair x d n hn (orderedOpen x d n hn raw l)).chainComplex
        rationalCoeff).d (a.val.2+1) a.val.2 ≫
          f.val.val a.val.2 (indexSet x d n hn raw l)) := by
  let g := (P009Relative.relativeTotalπ U (boundaryLE β K)).f (N+1) ≫
    relativeEquiv x d n hn raw (N+1) f
  have h := native_row_mixed K U ℂ complexCoeff N
    (totalRowCochainEquiv K U ℂ complexCoeff (N+1) g) a l
  rw [(totalRowCochainEquiv K U ℂ complexCoeff (N+1)).symm_apply_apply] at h
  dsimp only [g] at h
  simp only [relativeEquiv_absolute_row] at h
  apply relativeCellAsAbsolute_injective x d n hn raw l (a.val.2+1)
  erw [relativeD_absolute_row x d n hn raw (N+1) f (actualDiagonalH (actualDiagonalV a)) l]
  simpa only [map_add, map_sum, map_zsmul, relativeCellAsAbsolute_face,
    relativeCellAsAbsolute_d, actualDiagonalH, actualDiagonalV] using h

theorem relativeD_row_horizontal_zero (N : ℕ) (f : RelTotal x d n hn raw N)
    (a : actualDiagonal N) (hq : a.val.2=0)
    (l : actualOrderedLabels (ι:=Labels) (a.val.1+2)) :
    (relativeD x d n hn raw N f).val.val a.val.2 (indexSet x d n hn raw l) =
    ∑ j : Fin (a.val.1+2), ((-1 : ℤ)^j.val) •
      ((SSetPair.chainComplexMap
        (P023LocalIntegration.originalRestriction x d n hn
          (orderedOpen x d n hn raw (actualDeleteLabel l j)) (orderedOpen x d n hn raw l)
          (face_open_readback x d n hn raw l j)) rationalCoeff).f a.val.2 ≫
        f.val.val a.val.2 (indexSet x d n hn raw (actualDeleteLabel l j))) := by
  let g := (P009Relative.relativeTotalπ U (boundaryLE β K)).f N ≫ relativeEquiv x d n hn raw N f
  have h := native_row_horizontal_zero K U ℂ complexCoeff N
    (totalRowCochainEquiv K U ℂ complexCoeff N g) a hq l
  rw [(totalRowCochainEquiv K U ℂ complexCoeff N).symm_apply_apply] at h
  apply relativeCellAsAbsolute_injective x d n hn raw l a.val.2
  erw [relativeD_absolute_row x d n hn raw N f (actualDiagonalH a) l]
  simpa only [map_sum, map_zsmul, relativeCellAsAbsolute_face,
    ← relativeEquiv_absolute_row] using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029CochainTotal
