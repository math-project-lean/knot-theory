import MP01PhysicalAdjacentSpan
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Physical
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier CurrentCoefficients SC20Actual DG08 DG08.NativeCut
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "F" => CapFilledCarrier x d (p+1)
local notation "K" => LinearMap.ker (physicalSheetTotal x d p (Fin 2 → ℚ))
local notation "B" => orderedPhysicalQBasis x d p
local notation "T" => physicalTensorBalanced x d p

private abbrev mem (j : Fin (p+1)) (i : Fin 2) := currentFilledComplexMembrane x d (p+1) (Nat.zero_lt_succ p) j i
private abbrev succMem (ji : Fin p × Fin 2) := mem x d p ji.1.succ ji.2
theorem namedMembrane_zeroSlot (i : Fin 2) : mem x d p 0 i = 0 := by
  unfold mem
  rw [←complexAdjacentBand_isNamedMembrane x d p 0 i]
  have h : (⟨physicalAdjacentBandArray x d p 0 i,physicalAdjacentBandArray_balanced x d p 0 i⟩ : K) = 0 := by
    apply Subtype.ext
    change physicalUnitBand x d p 0 i - physicalUnitBand x d p (currentPreviousSheet (p+1) 0) i = 0
    change physicalUnitBand x d p 0 i - physicalUnitBand x d p 0 i = 0
    exact sub_self _
  rw [h,TensorProduct.tmul_zero,map_zero]
private theorem top_le_nonzeroAdjacent :
    ⊤ ≤ Submodule.span ℂ (Set.range (succMem x d p)) := by
  rw [←physicalNamedAdjacent_span_complex x d p]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j,i⟩,rfl⟩
  refine Fin.cases ?_ (fun k => ?_) j
  · change mem x d p 0 i ∈ _
    rw [namedMembrane_zeroSlot]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨(k,i),rfl⟩
def nativeAdjacentBasis : Module.Basis (Fin p × Fin 2) ℂ (currentH2CObject F) :=
  basisOfTopLeSpanOfCardEqFinrank (succMem x d p) (top_le_nonzeroAdjacent x d p)
    (by rw [physicalFilledComplexDimension];simp)
theorem nativeAdjacentBasis_value (ji : Fin p × Fin 2) :
    nativeAdjacentBasis x d p ji = mem x d p ji.1.succ ji.2 :=
  congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) ji
def nativeAdjacentCoordinates (z : currentH2CObject F) (j : Fin (p+1)) (i : Fin 2) : ℂ :=
  Fin.cases 0 (fun k => (nativeAdjacentBasis x d p).repr z (k,i)) j
theorem nativeAdjacent_expansion (z : currentH2CObject F) :
    (∑ j : Fin (p+1), ∑ i : Fin 2, nativeAdjacentCoordinates x d p z j i • mem x d p j i) = z := by
  rw [Fin.sum_univ_succ]
  simp only [nativeAdjacentCoordinates,Fin.cases_zero,zero_smul,Finset.sum_const_zero,zero_add,Fin.cases_succ]
  have h := (nativeAdjacentBasis x d p).sum_repr z
  rw [Fintype.sum_prod_type] at h
  simpa only [nativeAdjacentBasis_value] using h
theorem nativeAdjacent_coordinates_unique (z : currentH2CObject F)
    (c : Fin (p+1) → Fin 2 → ℂ) (h0 : c 0 = 0)
    (hz : (∑ j : Fin (p+1), ∑ i : Fin 2, c j i • mem x d p j i) = z) :
    c = nativeAdjacentCoordinates x d p z := by
  funext j i
  refine Fin.cases ?_ (fun k => ?_) j
  · change c 0 i = 0
    rw [h0];rfl
  · change c k.succ i = (nativeAdjacentBasis x d p).repr z (k,i)
    rw [←hz,Fin.sum_univ_succ]
    simp only [h0,Pi.zero_apply,zero_smul,Finset.sum_const_zero,zero_add]
    rw [show (∑ j : Fin p, ∑ i : Fin 2, c j.succ i • mem x d p j.succ i) =
      ∑ v : Fin p × Fin 2, c v.1.succ v.2 • nativeAdjacentBasis x d p v from by
        rw [Fintype.sum_prod_type]; simp only [nativeAdjacentBasis_value]]
    simp [Finsupp.single_apply,Finset.sum_ite_eq']
#print axioms nativeAdjacent_expansion
#print axioms nativeAdjacent_coordinates_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Physical
