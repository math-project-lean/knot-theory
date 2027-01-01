import SC25ThreeSuspension

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open AD01Reentry1014

def suspensionAxis (π : Equiv.Perm (Fin 3)) (i : Fin 4) : Fin 4 → Fin 4 :=
  i.insertNth 0 (fun j => (π j).succ)

def suspensionInverse (π : Equiv.Perm (Fin 3)) (i : Fin 4) (j : Fin 4) : Fin 4 :=
  Fin.cases i (fun k => i.succAbove (π.symm k)) j

def suspensionPermutation (π : Equiv.Perm (Fin 3)) (i : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := suspensionAxis π i
  invFun := suspensionInverse π i
  left_inv := by
    have h : ∀ (ρ : Equiv.Perm (Fin 3)) (j k : Fin 4),
        suspensionInverse ρ j (suspensionAxis ρ j k) = k := by decide
    exact h π i
  right_inv := by
    have h : ∀ (ρ : Equiv.Perm (Fin 3)) (j k : Fin 4),
        suspensionAxis ρ j (suspensionInverse ρ j k) = k := by decide
    exact h π i

theorem suspensionPermutation_bijective :
    Function.Bijective (fun z : Equiv.Perm (Fin 3) × Fin 4 => suspensionPermutation z.1 z.2) := by
  decide

theorem suspensionPermutation_sign (π : Equiv.Perm (Fin 3)) (i : Fin 4) :
    (Equiv.Perm.sign (suspensionPermutation π i) : ℤ) =
      ((-1 : ℤ)^i.val * (Equiv.Perm.sign π : ℤ)) := by
  have h : ∀ (ρ : Equiv.Perm (Fin 3)) (j : Fin 4),
      (Equiv.Perm.sign (suspensionPermutation ρ j) : ℤ) =
        ((-1 : ℤ)^j.val * (Equiv.Perm.sign ρ : ℤ)) := by decide
  exact h π i

theorem suspension_compare_tangent (π : Equiv.Perm (Fin 3)) (i : Fin 4)
    (k : Fin 3) (j : Fin 5) :
    ((suspensionPermutation π i).symm k.succ).val < j.val ↔
      (π.symm k).val < (stairVertex i j).val := by
  have h : ∀ (ρ : Equiv.Perm (Fin 3)) (i : Fin 4) (k : Fin 3) (j : Fin 5),
      ((suspensionPermutation ρ i).symm k.succ).val < j.val ↔
        (ρ.symm k).val < (stairVertex i j).val := by decide
  exact h π i k j

theorem suspension_compare_normal (π : Equiv.Perm (Fin 3)) (i : Fin 4) (j : Fin 5) :
    ((suspensionPermutation π i).symm 0).val < j.val ↔ i.val < j.val := by
  have h : ∀ (ρ : Equiv.Perm (Fin 3)) (i : Fin 4) (j : Fin 5),
      ((suspensionPermutation ρ i).symm 0).val < j.val ↔ i.val < j.val := by decide
  exact h π i j

theorem threeSuspension_cube_vertex (π : Equiv.Perm (Fin 3)) (i : Fin 4) (j : Fin 5) :
    threeSuspensionPoint (if i.val < j.val then 1 else -1)
      (cubeVertex 3 π (stairVertex i j)) = cubeVertex 4 (suspensionPermutation π i) j := by
  apply GC01.tangentNormalSplit4.injective
  rw [threeSuspensionPoint,ContinuousLinearEquiv.apply_symm_apply,GC01.tangentNormalSplit4_apply]
  apply Prod.ext
  · funext k
    change (if (π.symm k).val < (stairVertex i j).val then (1 : ℝ) else -1) =
      if ((suspensionPermutation π i).symm k.succ).val < j.val then 1 else -1
    simp only [suspension_compare_tangent]
  · change (if i.val < j.val then (1 : ℝ) else -1) =
      if ((suspensionPermutation π i).symm 0).val < j.val then 1 else -1
    simp only [suspension_compare_normal]

theorem threeSuspensionPoint_sum (w : StdSimplex ℝ (Fin 5))
    (r : Fin 5 → ℝ) (v : Fin 5 → PD04.V 3) :
    threeSuspensionPoint (∑ j, w.weights j * r j) (∑ j, w.weights j • v j) =
      ∑ j, w.weights j • threeSuspensionPoint (r j) (v j) := by
  apply GC01.tangentNormalSplit4.injective
  simp only [threeSuspensionPoint,map_sum,map_smul,ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext <;> simp [WithLp.ofLp_sum,WithLp.ofLp_smul,Prod.fst_sum,Prod.snd_sum]

theorem stairTime_signed (i : Fin 4) (w : StdSimplex ℝ (Fin 5)) :
    2 * stairTime i (fun j => w.weights j) - 1 =
      ∑ j : Fin 5, w.weights j * (if i.val < j.val then 1 else -1) := by
  rw [stairTime_apply]
  calc
    _ = 2 * (∑ j : Fin 5, if i.val < j.val then w.weights j else 0) -
        (∑ j : Fin 5, w.weights j) := by rw [w.total_of_fintype]
    _ = _ := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring

theorem threeSuspension_simplex (π : Equiv.Perm (Fin 3)) (i : Fin 4) :
    threeSuspensionH.toSSet.toSimplicialObjectHomotopy.h i
      (PD04.simplexOfVertices (cubeVertex 3 π)) =
        PD04.simplexOfVertices (cubeVertex 4 (suspensionPermutation π i)) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of (PD04.V 4)) (Opposite.op ⦋4⦌)).injective
  apply ContinuousMap.ext
  intro w
  rw [P013Staircase.toSSet_staircase_apply]
  change threeSuspensionPoint (2 * stairTime i (fun j => w.weights j) - 1)
      (PD04.vertexMap (cubeVertex 3 π) (StdSimplex.map (stairVertex i) w)) =
        PD04.vertexMap (cubeVertex 4 (suspensionPermutation π i)) w
  rw [PD04.vertexMap_reindex]
  change threeSuspensionPoint (2 * stairTime i (fun j => w.weights j) - 1)
      (∑ j, w.weights j • cubeVertex 3 π (stairVertex i j)) =
        ∑ j, w.weights j • cubeVertex 4 (suspensionPermutation π i) j
  rw [stairTime_signed,threeSuspensionPoint_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [threeSuspension_cube_vertex]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
