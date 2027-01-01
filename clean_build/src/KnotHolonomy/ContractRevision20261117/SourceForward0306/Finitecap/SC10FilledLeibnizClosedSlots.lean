import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10FilledAllSplitLeibniz
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10NativeWedgeZeros
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open SC01
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
local notation "NF" => (NativeSmooth (M:=M) I)
local notation "D" => nativeD I

abbrev leftExactReindex (i : Fin 4) (b : NF (3-i.val)) : NF (4-i.succ.val) :=
  cast (congrArg (fun j => (↥(NF j) : Type _)) (show 3-i.val = 4-i.succ.val by
    change 3-i.val = 4-(i.val+1)
    omega)) b

abbrev rightExactReindex (i : Fin 4) (a : NF ((3-i.val)+1)) : NF (4-i.castSucc.val) :=
  cast (congrArg (fun j => (↥(NF j) : Type _)) (show (3-i.val)+1 = 4-i.castSucc.val by
    change (3-i.val)+1 = 4-i.val
    have hi := i.isLt
    omega)) a

theorem filledWedgeFour_eq_zero_left (i : Fin 5) (b : NF (4-i.val)) :
    filledWedgeFour I i 0 b = 0 := by
  apply Subtype.ext
  funext p
  exact filledWedgeFour_zero_left I i 0 b p rfl

theorem filledWedgeFour_eq_zero_right (i : Fin 5) (a : NF i.val) :
    filledWedgeFour I i a 0 = 0 := by
  apply Subtype.ext
  funext p
  exact filledWedgeFour_zero_right I i a 0 p rfl

theorem filledClosedRight_leibniz (i : Fin 4) (a : NF i.val) (b : NF (3-i.val))
    (hb : D (3-i.val) b = 0) :
    D 3 (filledWedgeThree I i a b) = filledWedgeFour I i.succ (D i.val a) (leftExactReindex I i b) := by
  have h := filledWedgeThree_leibniz I i a b
  change _ = filledWedgeFour I i.succ (D i.val a) (leftExactReindex I i b) +
    (-1 : ℂ)^i.val • filledWedgeFour I i.castSucc a (rightExactReindex I i (D (3-i.val) b)) at h
  have hz : rightExactReindex I i (0 : NF ((3-i.val)+1)) = 0 := by fin_cases i <;> rfl
  rw [hb, hz, filledWedgeFour_eq_zero_right, smul_zero, add_zero] at h
  exact h

theorem filledClosedLeft_leibniz (i : Fin 4) (a : NF i.val) (b : NF (3-i.val))
    (ha : D i.val a = 0) :
    D 3 (filledWedgeThree I i a b) =
      (-1 : ℂ)^i.val • filledWedgeFour I i.castSucc a (rightExactReindex I i (D (3-i.val) b)) := by
  have h := filledWedgeThree_leibniz I i a b
  change _ = filledWedgeFour I i.succ (D i.val a) (leftExactReindex I i b) +
    (-1 : ℂ)^i.val • filledWedgeFour I i.castSucc a (rightExactReindex I i (D (3-i.val) b)) at h
  rw [ha, filledWedgeFour_eq_zero_left, zero_add] at h
  exact h

#print axioms filledClosedRight_leibniz
#print axioms filledClosedLeft_leibniz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
