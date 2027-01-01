import HSPair
import KnotHolonomy.ContractRevision20261030.RealHilbertCompactFredholmTransfer
import Mathlib.Algebra.Module.LinearMap.Index

/-! Fredholm excision under compact discrepancies of the actual maps. -/

namespace Knot036.Excision

open Set Function Topology ContinuousLinearMap
open KnotHolonomy.ContractRevision20261030.RealHilbertCompactFredholmTransfer

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false

variable {X Y X' Y' : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [innerY : InnerProductSpace ℝ Y] [completeY : CompleteSpace Y]
  [NormedAddCommGroup X'] [innerX' : InnerProductSpace ℝ X'] [completeX' : CompleteSpace X']
  [NormedAddCommGroup Y'] [InnerProductSpace ℝ Y'] [CompleteSpace Y']

include innerY completeY innerX' completeX' in
theorem index_excision_dense (D : X →L[ℝ] Y) (E : X' →L[ℝ] Y')
    (hD : D.IsFredholm) (hE : E.IsFredholm) (U : X ≃L[ℝ] X') (V : Y →L[ℝ] Y')
    (hV : Function.Injective V) (hd : DenseRange V)
    (hcompact : IsCompactOperator (E.comp (U : X →L[ℝ] X') - V.comp D)) :
    E.toLinearMap.index = D.toLinearMap.index := by
  let L : X →L[ℝ] Y' := V.comp D
  let R : X →L[ℝ] Y' := E.comp (U : X →L[ℝ] X')
  have hR : R.IsFredholm := hE.comp U.isFredholm
  have hReverse : IsCompactOperator (-(R - L)) := hcompact.neg
  obtain ⟨hL, hIndex⟩ :=
    realHilbert_fredholm_add_compact_index R (-(R - L)) hR hReverse
  have hDifference : R + -(R - L) = L := by abel
  rw [hDifference] at hL hIndex
  have hVFredholm : V.IsFredholm := (hD.comp_iff_left (f' := V)).mp hL
  have hVClosed : IsClosed (Set.range V) := hVFredholm.isClosed_range
  have hVSurjective : Surjective V := by
    intro y
    change y ∈ Set.range V
    rw [← hVClosed.closure_eq]
    exact hd y
  have hVIndex : V.toLinearMap.index = 0 :=
    LinearMap.index_of_bijective ⟨hV, hVSurjective⟩
  have hUIndex : (U : X →L[ℝ] X').toLinearMap.index = 0 :=
    LinearMap.index_of_bijective U.bijective
  calc
    E.toLinearMap.index = R.toLinearMap.index := by
      change _ = (E.comp (U : X →L[ℝ] X')).toLinearMap.index
      rw [hE.index_comp U.isFredholm, hUIndex, add_zero]
    _ = L.toLinearMap.index := hIndex.symm
    _ = D.toLinearMap.index := by
      change (V.comp D).toLinearMap.index = _
      rw [hVFredholm.index_comp hD, hVIndex, zero_add]

include innerY completeY innerX' completeX' in
theorem index_excision_equiv (D : X →L[ℝ] Y) (E : X' →L[ℝ] Y')
    (hD : D.IsFredholm) (U : X ≃L[ℝ] X') (V : Y ≃L[ℝ] Y')
    (hcompact : IsCompactOperator
      (E.comp (U : X →L[ℝ] X') - (V : Y →L[ℝ] Y').comp D)) :
    E.IsFredholm ∧ E.toLinearMap.index = D.toLinearMap.index := by
  let L : X →L[ℝ] Y' := (V : Y →L[ℝ] Y').comp D
  let R : X →L[ℝ] Y' := E.comp (U : X →L[ℝ] X')
  have hL : L.IsFredholm := V.isFredholm.comp hD
  obtain ⟨hR, hIndex⟩ :=
    realHilbert_fredholm_add_compact_index L (R - L) hL hcompact
  have hDifference : L + (R - L) = R := by abel
  rw [hDifference] at hR hIndex
  have hE : E.IsFredholm := (U.isFredholm.comp_iff_left (f' := E)).mp hR
  have hVIndex : (V : Y →L[ℝ] Y').toLinearMap.index = 0 :=
    LinearMap.index_of_bijective V.bijective
  have hUIndex : (U : X →L[ℝ] X').toLinearMap.index = 0 :=
    LinearMap.index_of_bijective U.bijective
  refine ⟨hE, ?_⟩
  calc
    E.toLinearMap.index = R.toLinearMap.index := by
      change _ = (E.comp (U : X →L[ℝ] X')).toLinearMap.index
      rw [hE.index_comp U.isFredholm, hUIndex, add_zero]
    _ = L.toLinearMap.index := hIndex
    _ = D.toLinearMap.index := by
      change ((V : Y →L[ℝ] Y').comp D).toLinearMap.index = _
      rw [V.isFredholm.index_comp hD, hVIndex, zero_add]

#print axioms index_excision_dense
#print axioms index_excision_equiv

end Knot036.Excision
