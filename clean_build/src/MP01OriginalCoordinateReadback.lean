import MP01LiteralComplexSheetRead
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open CategoryTheory
open scoped TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Port
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier CurrentCoefficients SC20Actual DG08 DG08.NativeCut MP01Physical SheetSum
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "F" => CapFilledCarrier x d (p+1)
local notation "K" => LinearMap.ker (physicalSheetTotal x d p (Fin 2 → ℚ))
local notation "N" => p+1
local notation "hn" => Nat.zero_lt_succ p
local notation "B" => nativeAdjacentBasis x d p
local notation "H" => currentH2CObject F
local notation "T" => physicalTensorBalanced x d p
def adjacentUnit {n : ℕ} (k : Fin n) (v : CapVector) : Fin n→CapVector :=
  fun j=>if j=k then v else 0

theorem sheetAt_adjacentUnit {n : ℕ} (k : Fin n) (v : CapVector) (j : ℕ) :
    sheetAt (adjacentUnit k v) j=if j=k.val then v else 0 := by
  by_cases hj : j<n
  · rw [sheetAt_of_lt _ hj]
    simp only [adjacentUnit,Fin.ext_iff]
  · have he : j≠k.val := by intro h;apply hj;exact h.symm ▸ k.isLt
    simp [sheetAt,hj,he]

theorem adjacentBoundary_unit {n : ℕ} (k : Fin n) (hk : 0<k.val) (v : CapVector) :
    adjacentBoundary (adjacentUnit k v)=(fun j => (if j=k then v else 0) - (if j=currentPreviousSheet n k then v else 0)) := by
  funext j
  change sheetAt (adjacentUnit k v) j.val-sheetAt (adjacentUnit k v) (j.val+1)=_
  rw [sheetAt_adjacentUnit,sheetAt_adjacentUnit]
  have he : j.val+1=k.val ↔ j=currentPreviousSheet n k := by
    rw [Fin.ext_iff]
    change j.val+1=k.val ↔ j.val=k.val-1
    omega
  have he' : j.val=k.val ↔ j=k := Fin.ext_iff.symm
  change (if j.val=k.val then v else 0)-(if j.val+1=k.val then v else 0)=
    (if j=k then v else 0)-(if j=currentPreviousSheet n k then v else 0)
  simp only [he,he']


theorem nativeRelEquiv_named_succ (ji : Fin p × Fin 2) :
    (nativeRelEquiv x d p ((B) ji)).val = adjacentUnit ji.1.succ (Pi.single ji.2 1) := by
  funext j i
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [nativeRelEquiv,nativeAdjacentCoordinates,adjacentUnit,Ne.symm (Fin.succ_ne_zero ji.1)]
  · change (B).repr ((B) ji) (j,i) = _
    rcases ji with ⟨k,l⟩
    by_cases hj : j=k <;> by_cases hi : i=l <;>
      simp [Module.Basis.repr_self,adjacentUnit,hj,hi]

/-- Independently scalar-extended MV sheet evaluation agrees with the old
adjacent-boundary operator on every class, not just a statement of rank. -/
theorem actualComplexSheetRead_boundary :
    actualComplexFiniteSheetRead x d p =
    ((sheetSumKernel N).subtype.comp ((adjacentBoundaryMap N hn).comp
      (nativeRelEquiv x d p).toLinearMap)) := by
  apply (B).ext
  intro ji
  change actualComplexFiniteSheetRead x d p ((B) ji) =
    adjacentBoundary (nativeRelEquiv x d p ((B) ji)).val
  rw [nativeRelEquiv_named_succ,adjacentBoundary_unit ji.1.succ (by simp)]
  rw [nativeAdjacentBasis_value,actualComplexFiniteSheetRead_named]
  rfl

def actualComplexFiniteSheetEquiv : H ≃ₗ[ℂ] sheetSumKernel N :=
  (nativeRelEquiv x d p).trans (adjacentSheetEquiv N hn)

theorem actualComplexFiniteSheetEquiv_value (z : H) :
    (actualComplexFiniteSheetEquiv x d p z).val = actualComplexFiniteSheetRead x d p z :=
  (DFunLike.congr_fun (actualComplexSheetRead_boundary x d p) z).symm

-- This composition is the retained finite-sheet-to-adjacent formula.
def actualComplexAdjacentCoordinates : H ≃ₗ[ℂ] relativeCoordinates N hn :=
  (actualComplexFiniteSheetEquiv x d p).trans (adjacentSheetEquiv N hn).symm

theorem actualComplexAdjacentCoordinates_physical (z : H) :
    (actualComplexAdjacentCoordinates x d p z).val = nativeAdjacentCoordinates x d p z := by
  change ((adjacentSheetEquiv N hn).symm ((adjacentSheetEquiv N hn) _)).val = _
  rw [LinearEquiv.symm_apply_apply];rfl
theorem actualComplexAdjacentCoordinates_value (z : H) :
    (actualComplexAdjacentCoordinates x d p z).val =
      prefixCoordinates (actualComplexFiniteSheetRead x d p z) := by
  rw [←actualComplexFiniteSheetEquiv_value]
  exact adjacentSheetEquiv_inverse_value N hn _
#print axioms actualComplexSheetRead_boundary
#print axioms actualComplexAdjacentCoordinates_physical
#print axioms actualComplexAdjacentCoordinates_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Port
