import P046CompositionBoundaryClifford
import P046SymbolFourier

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped BigOperators

namespace P046.BoundaryExteriorCoordinates
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem cliffordSlots_map (L : V →ₗ[ℝ] W) (t : Fin 3 → ℝ) (a : Slots V) :
    (fun j => L (cliffordSlots t a j)) = cliffordSlots t (fun j => L (a j)) := by
  funext j
  fin_cases j <;> simp [cliffordSlots]

theorem cliffordSlots_coeff_add (s t : Fin 3 → ℝ) (a : Slots V) :
    cliffordSlots (s+t) a = cliffordSlots s a + cliffordSlots t a := by
  funext j
  fin_cases j <;> simp [cliffordSlots, add_smul] <;> abel

theorem cliffordSlots_coeff_smul (r : ℝ) (t : Fin 3 → ℝ) (a : Slots V) :
    cliffordSlots (r • t) a = r • cliffordSlots t a := by
  funext j
  fin_cases j <;> simp [cliffordSlots, smul_add, smul_sub, smul_neg, smul_smul]

theorem cliffordSlots_square_explicit (t : Fin 3 → ℝ) (a : Slots V) :
    cliffordSlots t (cliffordSlots t a) = -(∑ j, t j ^ 2) • a := by
  funext j
  fin_cases j <;>
    simp [cliffordSlots, Fin.sum_univ_succ, smul_add, smul_sub, smul_neg, smul_smul] <;> module

def cliffordEuclidean (t : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24) :=
  ({ toFun := fun a => flattenEuclidean 8 3
        (cliffordSlots t ((flattenEuclidean 8 3).symm a))
     map_add' := by intro a b; simp [cliffordSlots_add]
     map_smul' := by intro r a; simp [cliffordSlots_smul] } :
    EuclideanSpace ℝ (Fin 24) →ₗ[ℝ] EuclideanSpace ℝ (Fin 24)).toContinuousLinearMap

theorem cliffordEuclidean_flatten (t : Fin 3 → ℝ)
    (a : Slots (EuclideanSpace ℝ (Fin 3))) :
    cliffordEuclidean t (flattenEuclidean 8 3 a) = flattenEuclidean 8 3 (cliffordSlots t a) := by
  change flattenEuclidean 8 3 (cliffordSlots t ((flattenEuclidean 8 3).symm
    (flattenEuclidean 8 3 a))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

def cliffordEuclideanCLM : (Fin 3 → ℝ) →L[ℝ]
    (EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24)) :=
  ({ toFun := cliffordEuclidean
     map_add' := by
       intro s t
       ext a : 1
       change flattenEuclidean 8 3 (cliffordSlots (s+t) _) = _
       rw [cliffordSlots_coeff_add, map_add]
       rfl
     map_smul' := by
       intro r t
       ext a : 1
       change flattenEuclidean 8 3 (cliffordSlots (r • t) _) = _
       rw [cliffordSlots_coeff_smul, map_smul]
       rfl } :
    (Fin 3 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24))).toContinuousLinearMap

theorem cliffordEuclidean_square (t : Fin 3 → ℝ) (a : EuclideanSpace ℝ (Fin 24)) :
    cliffordEuclidean t (cliffordEuclidean t a) = -(∑ j, t j ^ 2) • a := by
  change flattenEuclidean 8 3 (cliffordSlots t ((flattenEuclidean 8 3).symm
    (flattenEuclidean 8 3 (cliffordSlots t ((flattenEuclidean 8 3).symm a))))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, cliffordSlots_square_explicit, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]

end P046.BoundaryExteriorCoordinates
