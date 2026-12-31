import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Actual integer and rational coordinates of the abelianized free group on
an arbitrary finite generator type. This is a pure algebra supplier; it makes
no assertion identifying a graph fundamental group or singular homology. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u v
namespace KnotHolonomy.Topology.FiniteFreeHomologyAlgebra

abbrev FreeAbelianModule (ι : Type u) := Additive (Abelianization (FreeGroup ι))
abbrev FreeTensor (ι : Type u) := ℚ ⊗[ℤ] FreeAbelianModule ι

def abelianGenerator {ι : Type u} (i : ι) : FreeAbelianModule ι :=
  Additive.ofMul (Abelianization.of (FreeGroup.of i))
def tensorGenerator {ι : Type u} (i : ι) : FreeTensor ι :=
  (1 : ℚ) ⊗ₜ[ℤ] abelianGenerator i

section Coordinates
variable (ι : Type u) [Fintype ι] [DecidableEq ι]

def integerCoordinates : FreeAbelianModule ι ≃ₗ[ℤ] (ι → ℤ) :=
  (FreeAbelianGroup.equivFinsupp ι).toIntLinearEquiv.trans
    (Finsupp.linearEquivFunOnFinite ℤ ℤ ι)

@[simp] theorem integerCoordinates_generator (i : ι) :
    integerCoordinates ι (abelianGenerator i) = Pi.single i (1 : ℤ) := by
  change Finsupp.linearEquivFunOnFinite ℤ ℤ ι
    (FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of i)) = _
  rw [FreeAbelianGroup.toFinsupp_of,Finsupp.linearEquivFunOnFinite_single]

@[simp] theorem integerCoordinates_generator_smul (n : ℤ) (i : ι) :
    integerCoordinates ι (n • abelianGenerator i) = Pi.single i n := by
  rw [map_smul,integerCoordinates_generator]
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

@[simp] theorem integerCoordinates_symm_single (n : ℤ) (i : ι) :
    (integerCoordinates ι).symm (Pi.single i n) = n • abelianGenerator i := by
  apply (integerCoordinates ι).injective
  rw [LinearEquiv.apply_symm_apply,integerCoordinates_generator_smul]

theorem integerCoordinates_left_inverse (a : FreeAbelianModule ι) :
    (integerCoordinates ι).symm (integerCoordinates ι a) = a :=
  (integerCoordinates ι).symm_apply_apply a

theorem integerCoordinates_right_inverse (a : ι → ℤ) :
    integerCoordinates ι ((integerCoordinates ι).symm a) = a :=
  (integerCoordinates ι).apply_symm_apply a

def finiteFreeTensorEquiv : FreeTensor ι ≃ₗ[ℚ] (ι → ℚ) :=
  ((integerCoordinates ι).baseChange ℤ ℚ).trans
    (TensorProduct.piScalarRight ℤ ℚ ℚ ι)

@[simp] theorem finiteFreeTensorEquiv_tmul (q : ℚ) (a : FreeAbelianModule ι) :
    finiteFreeTensorEquiv ι (q ⊗ₜ[ℤ] a) = fun j => integerCoordinates ι a j • q := by
  simp [finiteFreeTensorEquiv]

@[simp] theorem finiteFreeTensorEquiv_generator (q : ℚ) (i : ι) :
    finiteFreeTensorEquiv ι
      (q ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (FreeGroup.of i))) = Pi.single i q := by
  change finiteFreeTensorEquiv ι (q ⊗ₜ[ℤ] abelianGenerator i) = Pi.single i q
  rw [finiteFreeTensorEquiv_tmul,integerCoordinates_generator]
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

@[simp] theorem finiteFreeTensorEquiv_abelianGenerator (q : ℚ) (i : ι) :
    finiteFreeTensorEquiv ι (q ⊗ₜ[ℤ] abelianGenerator i) = Pi.single i q :=
  finiteFreeTensorEquiv_generator ι q i
@[simp] theorem finiteFreeTensorEquiv_tensorGenerator (i : ι) :
    finiteFreeTensorEquiv ι (tensorGenerator i) = Pi.single i (1 : ℚ) :=
  finiteFreeTensorEquiv_generator ι 1 i

@[simp] theorem finiteFreeTensorEquiv_symm_single (q : ℚ) (i : ι) :
    (finiteFreeTensorEquiv ι).symm (Pi.single i q) = q ⊗ₜ[ℤ] abelianGenerator i := by
  apply (finiteFreeTensorEquiv ι).injective
  rw [LinearEquiv.apply_symm_apply,finiteFreeTensorEquiv_abelianGenerator]

theorem finiteFreeTensorEquiv_left_inverse (x : FreeTensor ι) :
    (finiteFreeTensorEquiv ι).symm (finiteFreeTensorEquiv ι x) = x :=
  (finiteFreeTensorEquiv ι).symm_apply_apply x

theorem finiteFreeTensorEquiv_right_inverse (x : ι → ℚ) :
    finiteFreeTensorEquiv ι ((finiteFreeTensorEquiv ι).symm x) = x :=
  (finiteFreeTensorEquiv ι).apply_symm_apply x

theorem integerCoordinates_symm_apply (x : ι → ℤ) :
    (integerCoordinates ι).symm x = ∑ i : ι,x i • abelianGenerator i := by
  apply (integerCoordinates ι).injective
  rw [LinearEquiv.apply_symm_apply,map_sum]
  simp only [integerCoordinates_generator_smul]
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem finiteFreeTensorEquiv_symm_apply (x : ι → ℚ) :
    (finiteFreeTensorEquiv ι).symm x = ∑ i : ι,x i ⊗ₜ[ℤ] abelianGenerator i := by
  apply (finiteFreeTensorEquiv ι).injective
  rw [LinearEquiv.apply_symm_apply,map_sum]
  simp only [finiteFreeTensorEquiv_abelianGenerator]
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

def integerBasis : Module.Basis ι ℤ (FreeAbelianModule ι) :=
  (Pi.basisFun ℤ ι).map (integerCoordinates ι).symm

def tensorBasis : Module.Basis ι ℚ (FreeTensor ι) :=
  (Pi.basisFun ℚ ι).map (finiteFreeTensorEquiv ι).symm

@[simp] theorem integerBasis_apply (i : ι) : integerBasis ι i = abelianGenerator i := by
  simp [integerBasis,integerCoordinates_symm_single]

@[simp] theorem tensorBasis_apply (i : ι) : tensorBasis ι i = tensorGenerator i := by
  simp [tensorBasis,tensorGenerator,finiteFreeTensorEquiv_symm_single]

@[simp] theorem integerBasis_repr (x : FreeAbelianModule ι) (i : ι) :
    (integerBasis ι).repr x i = integerCoordinates ι x i := by
  simp [integerBasis]

@[simp] theorem tensorBasis_repr (x : FreeTensor ι) (i : ι) :
    (tensorBasis ι).repr x i = finiteFreeTensorEquiv ι x i := by
  simp [tensorBasis]

instance freeTensor_finiteDimensional : FiniteDimensional ℚ (FreeTensor ι) :=
  (finiteFreeTensorEquiv ι).symm.finiteDimensional

theorem freeTensor_finrank : Module.finrank ℚ (FreeTensor ι) = Fintype.card ι := by
  rw [(finiteFreeTensorEquiv ι).finrank_eq,Module.finrank_pi]

instance freeAbelianModule_subsingleton [IsEmpty ι] : Subsingleton (FreeAbelianModule ι) :=
  (integerCoordinates ι).injective.subsingleton

instance freeTensor_subsingleton [IsEmpty ι] : Subsingleton (FreeTensor ι) :=
  (finiteFreeTensorEquiv ι).injective.subsingleton

theorem freeTensor_finrank_empty [IsEmpty ι] : Module.finrank ℚ (FreeTensor ι) = 0 := by
  rw [freeTensor_finrank]
  simp

end Coordinates

section Reindex
variable {ι : Type u} {κ : Type v}

def integerModuleReindex (e : ι ≃ κ) : FreeAbelianModule ι ≃ₗ[ℤ] FreeAbelianModule κ :=
  (FreeAbelianGroup.equivOfEquiv e).toIntLinearEquiv

def tensorModuleReindex (e : ι ≃ κ) : FreeTensor ι ≃ₗ[ℚ] FreeTensor κ :=
  (integerModuleReindex e).baseChange ℤ ℚ

@[simp] theorem integerModuleReindex_generator (e : ι ≃ κ) (i : ι) :
    integerModuleReindex e (abelianGenerator i) = abelianGenerator (e i) := by
  change FreeAbelianGroup.map e (FreeAbelianGroup.of i) = FreeAbelianGroup.of (e i)
  rfl

@[simp] theorem tensorModuleReindex_generator (e : ι ≃ κ) (q : ℚ) (i : ι) :
    tensorModuleReindex e (q ⊗ₜ[ℤ] abelianGenerator i) = q ⊗ₜ[ℤ] abelianGenerator (e i) := by
  change q ⊗ₜ[ℤ] integerModuleReindex e (abelianGenerator i) = _
  rw [integerModuleReindex_generator]

def coordinateReindex (R : Type*) [Semiring R] (e : ι ≃ κ) : (ι → R) ≃ₗ[R] (κ → R) :=
  LinearEquiv.funCongrLeft R R e.symm

@[simp] theorem coordinateReindex_apply (R : Type*) [Semiring R] (e : ι ≃ κ)
    (x : ι → R) (j : κ) : coordinateReindex R e x j = x (e.symm j) := rfl

@[simp] theorem coordinateReindex_single (R : Type*) [Semiring R]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (r : R) (i : ι) :
    coordinateReindex R e (Pi.single i r) = Pi.single (e i) r := by
  ext j
  change (Pi.single i r : ι → R) (e.symm j) = (Pi.single (e i) r : κ → R) j
  by_cases h : j = e i
  · subst j; simp
  · have he : e.symm j ≠ i := fun he => h ((e.apply_symm_apply j).symm.trans (congrArg e he))
    simp [h,he]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def reindexedTensorCoordinates (e : ι ≃ κ) : FreeTensor ι ≃ₗ[ℚ] (κ → ℚ) :=
  (finiteFreeTensorEquiv ι).trans (coordinateReindex ℚ e)

@[simp] theorem reindexedTensorCoordinates_generator (e : ι ≃ κ) (q : ℚ) (i : ι) :
    reindexedTensorCoordinates e (q ⊗ₜ[ℤ] abelianGenerator i) = Pi.single (e i) q := by
  change coordinateReindex ℚ e (finiteFreeTensorEquiv ι (q ⊗ₜ[ℤ] abelianGenerator i)) = _
  rw [finiteFreeTensorEquiv_abelianGenerator,coordinateReindex_single]

@[simp] theorem reindexedTensorCoordinates_symm_single (e : ι ≃ κ) (q : ℚ) (i : ι) :
    (reindexedTensorCoordinates e).symm (Pi.single (e i) q) = q ⊗ₜ[ℤ] abelianGenerator i := by
  apply (reindexedTensorCoordinates e).injective
  rw [LinearEquiv.apply_symm_apply,reindexedTensorCoordinates_generator]

theorem tensorModuleReindex_coordinates (e : ι ≃ κ) (x : FreeTensor ι) :
    finiteFreeTensorEquiv κ (tensorModuleReindex e x) = coordinateReindex ℚ e (finiteFreeTensorEquiv ι x) := by
  have hExpand : x = ∑ i : ι,(finiteFreeTensorEquiv ι x) i ⊗ₜ[ℤ] abelianGenerator i :=
    ((finiteFreeTensorEquiv ι).symm_apply_apply x).symm.trans
      (finiteFreeTensorEquiv_symm_apply ι (finiteFreeTensorEquiv ι x))
  calc
    finiteFreeTensorEquiv κ (tensorModuleReindex e x) =
        finiteFreeTensorEquiv κ (tensorModuleReindex e
          (∑ i : ι,(finiteFreeTensorEquiv ι x) i ⊗ₜ[ℤ] abelianGenerator i)) :=
      congrArg (fun y : FreeTensor ι => finiteFreeTensorEquiv κ (tensorModuleReindex e y)) hExpand
    _ = ∑ i : ι,Pi.single (e i) ((finiteFreeTensorEquiv ι x) i) := by
      simp only [map_sum,tensorModuleReindex_generator,finiteFreeTensorEquiv_abelianGenerator]
    _ = coordinateReindex ℚ e (∑ i : ι,Pi.single i ((finiteFreeTensorEquiv ι x) i)) := by
      simp only [map_sum,coordinateReindex_single]
    _ = coordinateReindex ℚ e (finiteFreeTensorEquiv ι x) := by
      congr 1
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
end Reindex

section FiniteIndex
variable (ι : Type u) [Fintype ι] [DecidableEq ι]

def finiteFreeTensorFinEquiv : FreeTensor ι ≃ₗ[ℚ] (Fin (Fintype.card ι) → ℚ) :=
  reindexedTensorCoordinates (Fintype.equivFin ι)

@[simp] theorem finiteFreeTensorFinEquiv_generator (q : ℚ) (i : ι) :
    finiteFreeTensorFinEquiv ι (q ⊗ₜ[ℤ] abelianGenerator i) = Pi.single (Fintype.equivFin ι i) q :=
  reindexedTensorCoordinates_generator (Fintype.equivFin ι) q i

end FiniteIndex
end KnotHolonomy.Topology.FiniteFreeHomologyAlgebra