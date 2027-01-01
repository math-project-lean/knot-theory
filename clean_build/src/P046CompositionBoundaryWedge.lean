import P046CompositionBoundaryAdjoint
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open scoped BigOperators

namespace P046.BoundaryExteriorCoordinates
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem wedgeSlots_add (t : Fin 3 → ℝ) (a b : Slots V) :
    wedgeSlots t (a+b) = wedgeSlots t a + wedgeSlots t b := by
  funext j
  fin_cases j <;> simp [wedgeSlots, smul_add] <;> abel

theorem wedgeSlots_smul (t : Fin 3 → ℝ) (r : ℝ) (a : Slots V) :
    wedgeSlots t (r • a) = r • wedgeSlots t a := by
  funext j
  fin_cases j <;> simp [wedgeSlots, smul_add, smul_sub, smul_smul] <;> module

theorem wedgeSlots_map (L : V →ₗ[ℝ] W) (t : Fin 3 → ℝ) (a : Slots V) :
    (fun j => L (wedgeSlots t a j)) = wedgeSlots t (fun j => L (a j)) := by
  funext j
  fin_cases j <;> simp [wedgeSlots]

def wedgeEuclidean (t : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24) :=
  ({ toFun := fun a => flattenEuclidean 8 3 (wedgeSlots t ((flattenEuclidean 8 3).symm a))
     map_add' := by intro a b; simp [wedgeSlots_add]
     map_smul' := by intro r a; simp [wedgeSlots_smul] } :
    EuclideanSpace ℝ (Fin 24) →ₗ[ℝ] EuclideanSpace ℝ (Fin 24)).toContinuousLinearMap

theorem wedgeEuclidean_flatten (t : Fin 3 → ℝ) (a : Slots (EuclideanSpace ℝ (Fin 3))) :
    wedgeEuclidean t (flattenEuclidean 8 3 a) = flattenEuclidean 8 3 (wedgeSlots t a) := by
  change flattenEuclidean 8 3 (wedgeSlots t ((flattenEuclidean 8 3).symm
    (flattenEuclidean 8 3 a))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

def wedgeEuclideanCLM : (Fin 3 → ℝ) →L[ℝ]
    (EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24)) :=
  ({ toFun := wedgeEuclidean
     map_add' := by
       intro s t
       ext a : 1
       change flattenEuclidean 8 3 (wedgeSlots (s+t) _) = _
       have h (v : Slots (EuclideanSpace ℝ (Fin 3))) :
           wedgeSlots (s+t) v = wedgeSlots s v + wedgeSlots t v := by
         funext j; fin_cases j <;> simp [wedgeSlots, add_smul] <;> abel
       rw [h, map_add]
       rfl
     map_smul' := by
       intro r t
       ext a : 1
       change flattenEuclidean 8 3 (wedgeSlots (r • t) _) = _
       have h (v : Slots (EuclideanSpace ℝ (Fin 3))) :
           wedgeSlots (r • t) v = r • wedgeSlots t v := by
         funext j
         fin_cases j <;> simp [wedgeSlots, smul_add, smul_sub, smul_smul]
       rw [h, map_smul]
       rfl } :
    (Fin 3 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24))).toContinuousLinearMap

theorem wedgeEuclidean_pairing (t : Fin 3 → ℝ) (a b : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (wedgeEuclidean t a) b =
      inner ℝ a ((wedgeEuclidean t - cliffordEuclidean t) b) := by
  obtain ⟨a,rfl⟩ := (flattenEuclidean 8 3).surjective a
  obtain ⟨b,rfl⟩ := (flattenEuclidean 8 3).surjective b
  rw [ContinuousLinearMap.sub_apply, wedgeEuclidean_flatten, wedgeEuclidean_flatten,
    cliffordEuclidean_flatten, ← map_sub, flattenEuclidean_inner, flattenEuclidean_inner]
  have h : wedgeSlots t b - cliffordSlots t b = contractSlots t b := by
    rw [cliffordSlots_eq_sub]
    abel
  rw [h]
  exact wedgeSlots_contractSlots_pairing _ _ _

theorem wedgeEuclidean_adjoint (t : Fin 3 → ℝ) :
    (wedgeEuclidean t).adjoint = wedgeEuclidean t - cliffordEuclidean t := by
  ext b : 1
  apply ext_inner_left ℝ
  intro a
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact wedgeEuclidean_pairing t a b

/-- The correct metric normalization gives the literal full graded
Clifford coefficient, without a multiplicity or a square-root factor. -/
theorem wedgeEuclidean_sub_adjoint (t : Fin 3 → ℝ) :
    wedgeEuclidean t - (wedgeEuclidean t).adjoint = cliffordEuclidean t := by
  rw [wedgeEuclidean_adjoint]
  abel

end P046.BoundaryExteriorCoordinates
