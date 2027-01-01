import SC24AffineNaturality
import SC24CellRealization

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
open Set CategoryTheory Convexity
open scoped Simplicial BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC22R1

def baryMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (Fin (m+1) → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun z i := ∑ j, if f.toOrderHom j = i then z j else 0
  map_add' z w := by
    ext i
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  map_smul' c z := by
    ext i
    simp [Finset.mul_sum,mul_ite]

theorem baryMap_sum {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (z : Fin (m+1) → ℝ) :
    ∑ i, baryMap f z i = ∑ j, z j := by
  change ∑ i, ∑ j, (if f.toOrderHom j = i then z j else 0) = _
  rw [Finset.sum_comm]
  simp

def simplexCoordinateMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (z : IF01.Coordinates m) : IF01.Coordinates n :=
  Fin.tail (baryMap f (IF03.toBarycentric m z))

theorem simplexCoordinateMap_barycentric {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (z : IF01.Coordinates m) :
    IF03.toBarycentric n (simplexCoordinateMap f z) = baryMap f (IF03.toBarycentric m z) := by
  have hs : ∑ i, baryMap f (IF03.toBarycentric m z) i = 1 := by
    rw [baryMap_sum]
    simp [IF03.toBarycentric,Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ] at hs
  ext i
  refine Fin.cases ?_ (fun j => rfl) i
  change 1 - ∑ j : Fin n, baryMap f (IF03.toBarycentric m z) j.succ = _
  linarith

theorem simplexCoordinateMap_mem {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (z : IF01.Coordinates m) (hz : z ∈ IF01.coordinateSimplex m) :
    simplexCoordinateMap f z ∈ IF01.coordinateSimplex n := by
  apply (IF03.toBarycentric_mem_iff n _).mp
  rw [simplexCoordinateMap_barycentric]
  have h := (IF03.toBarycentric_mem_iff m z).mpr hz
  refine ⟨?_, ?_⟩
  · intro i
    change 0 ≤ ∑ j, if f.toOrderHom j = i then IF03.toBarycentric m z j else 0
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact h.1 j
    · exact le_rfl
  · rw [baryMap_sum]
    exact h.2

def simplexCoordinateLinear {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    IF01.Coordinates m →ₗ[ℝ] IF01.Coordinates n where
  toFun z := Fin.tail (baryMap f (IF03.barycentricLinear m z))
  map_add' z w := by ext i; simp only [map_add]; rfl
  map_smul' c z := by ext i; simp only [map_smul]; rfl

def simplexCoordinateDerivative {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    IF01.Coordinates m →L[ℝ] IF01.Coordinates n :=
  (simplexCoordinateLinear f).toContinuousLinearMap

theorem simplexCoordinateMap_affine {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (z : IF01.Coordinates m) :
    simplexCoordinateMap f z = simplexCoordinateMap f 0 + simplexCoordinateDerivative f z := by
  have h : IF03.toBarycentric m z = IF03.toBarycentric m 0 + IF03.barycentricLinear m z := by
    ext i
    refine Fin.cases ?_ (fun j => by simp [IF03.toBarycentric,IF03.barycentricLinear]) i
    simp [IF03.toBarycentric,IF03.barycentricLinear]
    ring
  unfold simplexCoordinateMap
  rw [h,map_add]
  rfl

theorem simplexCoordinateMap_hasFDerivAt {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (z : IF01.Coordinates m) : HasFDerivAt (simplexCoordinateMap f) (simplexCoordinateDerivative f) z := by
  have he : simplexCoordinateMap f = fun y => simplexCoordinateMap f 0 + simplexCoordinateDerivative f y := by
    funext y
    exact simplexCoordinateMap_affine f y
  rw [he]
  exact (simplexCoordinateDerivative f).hasFDerivAt.const_add _

theorem simplexCoordinateMap_smooth {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    ContDiff ℝ ∞ (simplexCoordinateMap f) := by
  have he : simplexCoordinateMap f = fun y => simplexCoordinateMap f 0 + simplexCoordinateDerivative f y := by
    funext y
    exact simplexCoordinateMap_affine f y
  rw [he]
  exact contDiff_const.add (simplexCoordinateDerivative f).contDiff

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
