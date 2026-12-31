import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Int

/-! Actual finite rational top-dimensional cubical boundary.
Only the Type0 auxiliary lattice is constructed here. Singular-chain geometry
and its arbitrary-u realization are separate later obligations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators

namespace M714MaxSupport

private theorem actual_finsupp_first_basis_shift_invariant_eq_zero
    (c : (Fin 3 → ℤ) →₀ ℚ)
    (h : ∀ k : Fin 3 → ℤ,
      c (k + Pi.single (0 : Fin 3) (1 : ℤ)) = c k) :
    c = 0 := by
  classical
  apply Finsupp.ext
  intro x
  change c x = 0
  by_contra hx
  have hs : c.support.Nonempty :=
    ⟨x, Finsupp.mem_support_iff.mpr hx⟩
  obtain ⟨k, hk, hmax⟩ :=
    Finset.exists_max_image c.support (fun k : Fin 3 → ℤ => k 0) hs
  have hk_ne : c k ≠ 0 := Finsupp.mem_support_iff.mp hk
  have hshift_mem :
      k + Pi.single (0 : Fin 3) (1 : ℤ) ∈ c.support := by
    apply Finsupp.mem_support_iff.mpr
    rw [h k]
    exact hk_ne
  have hle : k 0 + 1 ≤ k 0 := by
    have hmax' := hmax (k + Pi.single (0 : Fin 3) (1 : ℤ)) hshift_mem
    change k 0 + ((Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) 0) ≤ k 0 at hmax'
    simpa only [Pi.single_eq_same] using hmax'
  have hlt : k 0 < k 0 + 1 :=
    lt_add_of_pos_right (k 0) (by decide)
  exact (not_lt_of_ge hle) hlt

end M714MaxSupport

namespace M714CubicalTopBoundarySource

private abbrev Lattice := Fin 3 → ℤ
private abbrev Faces := Fin 3 × Lattice
private abbrev TopChains := Lattice →₀ ℚ
private abbrev FaceChains := Faces →₀ ℚ
private def step (i : Fin 3) : Lattice := Pi.single i 1
private def lowerIndex (i : Fin 3) (k : Lattice) : Faces := (i, k)
private def upperIndex (i : Fin 3) (k : Lattice) : Faces := (i, k + step i)
private def lowerPush (i : Fin 3) : TopChains →ₗ[ℚ] FaceChains :=
  Finsupp.lmapDomain ℚ ℚ (lowerIndex i)
private def upperPush (i : Fin 3) : TopChains →ₗ[ℚ] FaceChains :=
  Finsupp.lmapDomain ℚ ℚ (upperIndex i)
private def signedRow (i : Fin 3) : TopChains →ₗ[ℚ] FaceChains :=
  ((-1 : ℚ) ^ i.val) • (upperPush i - lowerPush i)

/-- Every cube unit contributes its signed upper face minus lower face.
Both pushforwards are actual Finsupp linear maps, so support remains finite. -/
private def boundary : TopChains →ₗ[ℚ] FaceChains :=
  ∑ i : Fin 3, signedRow i

private theorem lowerIndex_injective (i : Fin 3) : Function.Injective (lowerIndex i) := by
  intro a b h
  exact congrArg Prod.snd h

private theorem upperIndex_injective (i : Fin 3) : Function.Injective (upperIndex i) := by
  intro a b h
  have h' := congrArg Prod.snd h
  change a + step i = b + step i at h'
  exact add_right_cancel h'

private theorem lowerPush_same (i : Fin 3) (c : TopChains) (k : Lattice) :
    lowerPush i c (i, k) = c k := by
  change Finsupp.mapDomain (lowerIndex i) c (lowerIndex i k) = c k
  exact Finsupp.mapDomain_apply_of_injective (lowerIndex_injective i) c k

private theorem upperPush_same (i : Fin 3) (c : TopChains) (k : Lattice) :
    upperPush i c (i, k) = c (k - step i) := by
  change Finsupp.mapDomain (upperIndex i) c (i, k) = c (k - step i)
  have hk : upperIndex i (k - step i) = (i, k) := by
    change (i, (k - step i) + step i) = (i, k)
    rw [sub_add_cancel]
  rw [← hk]
  exact Finsupp.mapDomain_apply_of_injective (upperIndex_injective i) c (k - step i)

private theorem lowerPush_off (i j : Fin 3) (hij : i ≠ j) (c : TopChains) (k : Lattice) :
    lowerPush i c (j, k) = 0 := by
  change Finsupp.mapDomain (lowerIndex i) c (j, k) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨a, ha⟩
  exact hij (congrArg Prod.fst ha)

private theorem upperPush_off (i j : Fin 3) (hij : i ≠ j) (c : TopChains) (k : Lattice) :
    upperPush i c (j, k) = 0 := by
  change Finsupp.mapDomain (upperIndex i) c (j, k) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨a, ha⟩
  exact hij (congrArg Prod.fst ha)

private theorem signedRow_same (i : Fin 3) (c : TopChains) (k : Lattice) :
    signedRow i c (i, k) = (-1 : ℚ) ^ i.val * (c (k - step i) - c k) := by
  change (-1 : ℚ) ^ i.val * (upperPush i c (i, k) - lowerPush i c (i, k)) = _
  rw [upperPush_same, lowerPush_same]

private theorem signedRow_off (i j : Fin 3) (hij : i ≠ j) (c : TopChains) (k : Lattice) :
    signedRow i c (j, k) = 0 := by
  change (-1 : ℚ) ^ i.val * (upperPush i c (j, k) - lowerPush i c (j, k)) = 0
  rw [upperPush_off i j hij, lowerPush_off i j hij, sub_self, mul_zero]

/-- Evaluate a varying actual linear map at one chain and one face. -/
private def coefficientEval (c : TopChains) (f : Faces) :
    (TopChains →ₗ[ℚ] FaceChains) →ₗ[ℚ] ℚ where
  toFun g := g c f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem boundary_coefficient (c : TopChains) (i : Fin 3) (k : Lattice) :
    boundary c (i, k) = (-1 : ℚ) ^ i.val * (c (k - Pi.single i 1) - c k) := by
  have h := map_sum (coefficientEval c (i, k)) (fun j : Fin 3 => signedRow j) Finset.univ
  change boundary c (i, k) = ∑ j : Fin 3, signedRow j c (i, k) at h
  calc
    boundary c (i, k) = ∑ j : Fin 3, signedRow j c (i, k) := h
    _ = signedRow i c (i, k) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        exact signedRow_off j i hji c k
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    _ = (-1 : ℚ) ^ i.val * (c (k - Pi.single i 1) - c k) := signedRow_same i c k

private theorem boundary_kernel_eq_zero (c : TopChains) (hc : boundary c = 0) : c = 0 := by
  apply M714MaxSupport.actual_finsupp_first_basis_shift_invariant_eq_zero c
  intro k
  have h : boundary c ((0 : Fin 3), k + step 0) = 0 := by
    rw [hc]
    rfl
  rw [boundary_coefficient] at h
  have hIndex : (k + step 0) - Pi.single (0 : Fin 3) 1 = k := by
    change (k + step 0) - step 0 = k
    simp
  rw [hIndex] at h
  have hsign : (-1 : ℚ) ^ (0 : Fin 3).val = 1 := by decide
  have h' : c k - c (k + step 0) = 0 := by
    simpa only [hsign, one_mul] using h
  exact (sub_eq_zero.mp h').symm

private theorem boundary_injective : Function.Injective boundary := by
  intro c d hcd
  have hzero : boundary (c - d) = 0 := by
    rw [map_sub, hcd, sub_self]
  exact sub_eq_zero.mp (boundary_kernel_eq_zero (c - d) hzero)

end M714CubicalTopBoundarySource

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalTopBoundary
open M714CubicalTopBoundarySource

/-- The literal unit-grid oriented top boundary, with no provider input. -/
theorem actual_cubical_top_boundary :
let L := Fin 3 → ℤ
∃ d3 : (L →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ),
  (∀ (c : L →₀ ℚ) (i : Fin 3) (k : L),
    d3 c (i, k) = (-1 : ℚ) ^ i.val *
      (c (k - Pi.single i 1) - c k)) ∧
  Function.Injective d3
 := by
  dsimp only
  exact ⟨boundary, boundary_coefficient, boundary_injective⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalTopBoundary
