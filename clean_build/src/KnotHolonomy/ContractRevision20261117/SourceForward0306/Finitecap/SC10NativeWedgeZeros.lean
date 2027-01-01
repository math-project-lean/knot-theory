import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10NativeFilledWedge
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
open Manifold ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open SC01 SC03 SC06
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexGlobalD029 ActualCapComplexLinearDifferential030
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
local notation "NF" => (NativeSmooth (M:=M) I)
local notation "Alt" k => E [⋀^Fin k]→L[ℝ] ℂ

theorem wedgeAlt_zero (k : ℕ) (v : Fin k → E) : (0 : Alt k) v = 0 := rfl

theorem wedgeZeroScalar_left (k : ℕ) (b : Alt k) : complexWedge₀ k (0 : Alt 0) b = 0 := by
  ext v
  change (0 : Alt 0) Fin.elim0 * b v = (0 : Alt k) v
  simp only [wedgeAlt_zero,zero_mul]

theorem wedgeZeroScalar_right (k : ℕ) (a : Alt 0) : complexWedge₀ k a (0 : Alt k) = 0 := by
  ext v
  change (a Fin.elim0) * (0 : Alt k) v = (0 : Alt k) v
  simp only [wedgeAlt_zero,mul_zero]

theorem wedgeZeroOne_left (k : ℕ) (b : Alt k) : complexWedge₁ k (0 : Alt 1) b = 0 := by
  ext v
  simp [complexWedge₁_apply,wedgeAlt_zero]

theorem wedgeZeroOne_right (k : ℕ) (a : Alt 1) : complexWedge₁ k a (0 : Alt k) = 0 := by
  ext v
  simp [complexWedge₁_apply,wedgeAlt_zero]

theorem wedgeZeroMiddle_left (b : Alt 2) : complexWedge₂₂ (0 : Alt 2) b = 0 := by
  ext v
  simp [complexWedge₂₂_apply,wedgeAlt_zero]

theorem wedgeZeroMiddle_right (a : Alt 2) : complexWedge₂₂ a (0 : Alt 2) = 0 := by
  rw [complexWedge₂₂_comm, wedgeZeroMiddle_left]

theorem filledWedgeThree_zero_left (i : Fin 4) (a : NF i.val) (b : NF (3-i.val))
    (p : M) (ha : a.val p = 0) : (filledWedgeThree I i a b).val p = 0 := by
  fin_cases i
  · let A : Alt 0 := a.val p
    let B : Alt 3 := b.val p
    have hz : A = 0 := ha
    change complexWedge₀ (E:=E) 3 A B = 0
    rw [hz,wedgeZeroScalar_left]
  · let A : Alt 1 := a.val p
    let B : Alt 2 := b.val p
    have hz : A = 0 := ha
    change complexWedge₁ (E:=E) 2 A B = 0
    rw [hz,wedgeZeroOne_left]
  · let A : Alt 2 := a.val p
    let B : Alt 1 := b.val p
    have hz : A = 0 := ha
    change complexWedge₁ (E:=E) 2 B A = 0
    rw [hz,wedgeZeroOne_right]
  · let A : Alt 3 := a.val p
    let B : Alt 0 := b.val p
    have hz : A = 0 := ha
    change complexWedge₀ (E:=E) 3 B A = 0
    rw [hz,wedgeZeroScalar_right]

theorem filledWedgeFour_zero_left (i : Fin 5) (a : NF i.val) (b : NF (4-i.val))
    (p : M) (ha : a.val p = 0) : (filledWedgeFour I i a b).val p = 0 := by
  fin_cases i
  · let A : Alt 0 := a.val p
    let B : Alt 4 := b.val p
    have hz : A = 0 := ha
    change complexWedge₀ (E:=E) 4 A B = 0
    rw [hz,wedgeZeroScalar_left]
  · let A : Alt 1 := a.val p
    let B : Alt 3 := b.val p
    have hz : A = 0 := ha
    change complexWedge₁ (E:=E) 3 A B = 0
    rw [hz,wedgeZeroOne_left]
  · let A : Alt 2 := a.val p
    let B : Alt 2 := b.val p
    have hz : A = 0 := ha
    change complexWedge₂₂ (E:=E) A B = 0
    rw [hz,wedgeZeroMiddle_left]
  · let A : Alt 3 := a.val p
    let B : Alt 1 := b.val p
    have hz : A = 0 := ha
    change -(complexWedge₁ (E:=E) 3 B A) = 0
    rw [hz,wedgeZeroOne_right,neg_zero]
  · let A : Alt 4 := a.val p
    let B : Alt 0 := b.val p
    have hz : A = 0 := ha
    change complexWedge₀ (E:=E) 4 B A = 0
    rw [hz,wedgeZeroScalar_right]

theorem filledWedgeFour_zero_right (i : Fin 5) (a : NF i.val) (b : NF (4-i.val))
    (p : M) (hb : b.val p = 0) : (filledWedgeFour I i a b).val p = 0 := by
  fin_cases i
  · let A : Alt 0 := a.val p
    let B : Alt 4 := b.val p
    have hz : B = 0 := hb
    change complexWedge₀ (E:=E) 4 A B = 0
    rw [hz,wedgeZeroScalar_right]
  · let A : Alt 1 := a.val p
    let B : Alt 3 := b.val p
    have hz : B = 0 := hb
    change complexWedge₁ (E:=E) 3 A B = 0
    rw [hz,wedgeZeroOne_right]
  · let A : Alt 2 := a.val p
    let B : Alt 2 := b.val p
    have hz : B = 0 := hb
    change complexWedge₂₂ (E:=E) A B = 0
    rw [hz,wedgeZeroMiddle_right]
  · let A : Alt 3 := a.val p
    let B : Alt 1 := b.val p
    have hz : B = 0 := hb
    change -(complexWedge₁ (E:=E) 3 B A) = 0
    rw [hz,wedgeZeroOne_left,neg_zero]
  · let A : Alt 4 := a.val p
    let B : Alt 0 := b.val p
    have hz : B = 0 := hb
    change complexWedge₀ (E:=E) 4 B A = 0
    rw [hz,wedgeZeroScalar_left]

theorem smoothFirstConj_zero_at (k : ℕ) (a : NF k) (p : M) (ha : a.val p = 0) :
    (smoothFirstConj I k a).val p = 0 := by
  let J := Complex.conjCLE.toContinuousLinearMap
  let b : Alt k := a.val p
  have hz : b = 0 := ha
  change J.compContinuousAlternatingMap b = 0
  rw [hz]
  ext v
  exact J.map_zero

#print axioms filledWedgeThree_zero_left
#print axioms filledWedgeFour_zero_left
#print axioms filledWedgeFour_zero_right
#print axioms smoothFirstConj_zero_at
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
