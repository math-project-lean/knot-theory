import MP01ReelaboratedOriginalSheetSum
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
def sheetReadAtQ : K →ₗ[ℚ] (Fin N → CapVector) where
  toFun a j i := (a.val (currentNumberedRadialSheet x d N hn j) i : ℂ)
  map_add' a b := by ext j i; simp
  map_smul' c a := by ext j i; simp [Algebra.smul_def]
def actualComplexFiniteSheetRead : H →ₗ[ℂ] (Fin N → CapVector) :=
  (LinearMap.liftBaseChange ℂ (sheetReadAtQ x d p)).comp (T).toLinearEquiv.symm.toLinearMap
theorem actualComplexFiniteSheetRead_pure (a : ℂ) (z : K) :
  actualComplexFiniteSheetRead x d p ((T).hom (a ⊗ₜ[ℚ] z)) = a • sheetReadAtQ x d p z := by
  change LinearMap.liftBaseChange ℂ (sheetReadAtQ x d p) ((T).toLinearEquiv.symm ((T).toLinearEquiv _)) = _
  rw [LinearEquiv.symm_apply_apply,LinearMap.liftBaseChange_tmul]
def unitArray (j : Fin N) (i : Fin 2) : Fin N → CapVector :=
  fun k => if k=j then Pi.single i 1 else 0
theorem actualComplexFiniteSheetRead_named (j : Fin N) (i : Fin 2) :
    actualComplexFiniteSheetRead x d p (currentFilledComplexMembrane x d N hn j i) =
      unitArray p j i - unitArray p (currentPreviousSheet N j) i := by
  rw [←complexAdjacentBand_isNamedMembrane,actualComplexFiniteSheetRead_pure,one_smul]
  ext k l
  change ((physicalAdjacentBandArray x d p j i (currentNumberedRadialSheet x d N hn k) l : ℚ) : ℂ) = _
  have eq (r : Fin N) : ((physicalUnitBand x d p r i (currentNumberedRadialSheet x d N hn k) l : ℚ) : ℂ) =
      unitArray p r i k l := by
    by_cases h : k=r <;> by_cases hi : l=i <;>
      simp [physicalUnitBand,unitArray,Pi.single_apply,h,hi]
  change (((physicalUnitBand x d p j i _ l - physicalUnitBand x d p (currentPreviousSheet N j) i _ l : ℚ) : ℂ)) = _
  rw [Rat.cast_sub,eq,eq]; rfl
def nativeRelEquiv :
    H ≃ₗ[ℂ] relativeCoordinates N hn where
  toFun z := ⟨nativeAdjacentCoordinates x d p z,rfl⟩
  invFun a := ∑ j : Fin N, ∑ i : Fin 2, a.val j i • currentFilledComplexMembrane x d N hn j i
  left_inv z := nativeAdjacent_expansion x d p z
  right_inv a := Subtype.ext (nativeAdjacent_coordinates_unique x d p _ a.val a.property rfl).symm
  map_add' a b := by
    apply Subtype.ext
    funext k i
    refine Fin.cases (by simp [nativeAdjacentCoordinates]) (fun j => ?_) k
    change (B).repr (a+b) (j,i) = (B).repr a (j,i) + (B).repr b (j,i)
    simp
  map_smul' c a := by
    apply Subtype.ext
    funext k i
    refine Fin.cases (by simp [nativeAdjacentCoordinates]) (fun j => ?_) k
    change (B).repr (c • a) (j,i) = c • (B).repr a (j,i)
    simp
#print axioms actualComplexFiniteSheetRead_named
#print axioms nativeRelEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Port
