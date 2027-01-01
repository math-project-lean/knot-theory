import SC24TopWedge
import SC24UniversalPrism
import SC24ShuffleIntegral

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set
open scoped ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC03 Universal

/-- All positive lower total degrees; degree zero is evaluated at a point. -/
inductive LowerSplit
  | s01 | s10 | s02 | s11 | s20 | s03 | s12 | s21 | s30
  deriving DecidableEq, Fintype

def LowerSplit.pred : LowerSplit → ℕ
  | .s01 | .s10 => 0
  | .s02 | .s11 | .s20 => 1
  | .s03 | .s12 | .s21 | .s30 => 2

def LowerSplit.degree (s : LowerSplit) : ℕ := s.pred+1

def LowerSplit.left : LowerSplit → ℕ
  | .s01 | .s02 | .s03 => 0
  | .s10 | .s11 | .s12 => 1
  | .s20 | .s21 => 2
  | .s30 => 3

def LowerSplit.right (s : LowerSplit) : ℕ := s.degree-s.left

theorem LowerSplit.sum_eq (s : LowerSplit) : s.left+s.right = s.degree := by cases s <;> rfl

theorem LowerSplit.left_le (s : LowerSplit) : s.left ≤ s.degree := by cases s <;> decide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lowerWedge (s : LowerSplit) :
    E [⋀^Fin s.left]→L[ℝ] ℂ → E [⋀^Fin s.right]→L[ℝ] ℂ →
      E [⋀^Fin s.degree]→L[ℝ] ℂ :=
  match s with
  | .s01 => complexWedge₀ 1
  | .s10 => fun a b => complexWedge₀ 1 b a
  | .s02 => complexWedge₀ 2
  | .s11 => complexWedge₁ 1
  | .s20 => fun a b => complexWedge₀ 2 b a
  | .s03 => complexWedge₀ 3
  | .s12 => complexWedge₁ 2
  | .s21 => fun a b => complexWedge₁ 2 b a
  | .s30 => fun a b => complexWedge₀ 3 b a

theorem lowerWedge_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : LowerSplit) (a : E [⋀^Fin s.left]→L[ℝ] ℂ)
    (b : E [⋀^Fin s.right]→L[ℝ] ℂ) (L : F →L[ℝ] E) :
    (lowerWedge s a b).compContinuousLinearMap L =
      lowerWedge s (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  cases s
  · exact complexWedge₀_comp 1 a b L
  · exact complexWedge₀_comp 1 b a L
  · exact complexWedge₀_comp 2 a b L
  · exact complexWedge₁_comp 1 a b L
  · exact complexWedge₀_comp 2 b a L
  · exact complexWedge₀_comp 3 a b L
  · exact complexWedge₁_comp 2 a b L
  · exact complexWedge₁_comp 2 b a L
  · exact complexWedge₀_comp 3 b a L

theorem lowerWedge_smooth (s : LowerSplit) {U : Set E}
    (a : E → E [⋀^Fin s.left]→L[ℝ] ℂ)
    (b : E → E [⋀^Fin s.right]→L[ℝ] ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun y => lowerWedge s (a y) (b y)) U := by
  cases s
  · exact complexWedge₀_smooth 1 a b U ha hb
  · exact complexWedge₀_smooth 1 b a U hb ha
  · exact complexWedge₀_smooth 2 a b U ha hb
  · exact complexWedge₁_smooth ha hb
  · exact complexWedge₀_smooth 2 b a U hb ha
  · exact complexWedge₀_smooth 3 a b U ha hb
  · exact complexWedge₁_smooth ha hb
  · exact complexWedge₁_smooth hb ha
  · exact complexWedge₀_smooth 3 b a U hb ha

namespace Euclidean

def pathLeftDimLinear (m r : ℕ) (A : List ℕ) : IF01.Coordinates m →ₗ[ℝ] IF01.Coordinates r where
  toFun z i := ∑ j : Fin m, if horizontalBefore A (j.val+1) = i.val+1 then z j else 0
  map_add' z w := by
    ext i
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  map_smul' c z := by ext i; simp [Finset.mul_sum]

def pathRightDimLinear (m r : ℕ) (A : List ℕ) : IF01.Coordinates m →ₗ[ℝ] IF01.Coordinates r where
  toFun z i := ∑ j : Fin m, if j.val+1-horizontalBefore A (j.val+1) = i.val+1 then z j else 0
  map_add' z w := by
    ext i
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  map_smul' c z := by ext i; simp [Finset.mul_sum]

def pathLeftDim (m r : ℕ) (A : List ℕ) : IF01.Coordinates m →L[ℝ] IF01.Coordinates r :=
  (pathLeftDimLinear m r A).toContinuousLinearMap

def pathRightDim (m r : ℕ) (A : List ℕ) : IF01.Coordinates m →L[ℝ] IF01.Coordinates r :=
  (pathRightDimLinear m r A).toContinuousLinearMap

def pathLowForm (s : LowerSplit)
    (a : IF01.Coordinates s.left → (IF01.Coordinates s.left) [⋀^Fin s.left]→L[ℝ] ℂ)
    (b : IF01.Coordinates s.right → (IF01.Coordinates s.right) [⋀^Fin s.right]→L[ℝ] ℂ)
    (A : List ℕ) : IF01.Coordinates s.degree →
      (IF01.Coordinates s.degree) [⋀^Fin s.degree]→L[ℝ] ℂ :=
  fun z => lowerWedge s
    ((a (pathLeftDim s.degree s.left A z)).compContinuousLinearMap
      (pathLeftDim s.degree s.left A))
    ((b (pathRightDim s.degree s.right A z)).compContinuousLinearMap
      (pathRightDim s.degree s.right A))
end Euclidean
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
