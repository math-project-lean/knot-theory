import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10FilledNativeLeibniz
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexGlobalD029 ActualCapComplexLinearDifferential030
open SC01 SC03 SC06
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
local notation "NF" => (NativeSmooth (M:=M) I)
local notation "W₀" => nativeScalarWedge I
local notation "W₁" => smoothOneWedge I
local notation "W₂₂" => smoothMiddleWedge I
local notation "D" => nativeD I

theorem filledMiddleWedge_comm (a b : NF 2) : W₂₂ a b = W₂₂ b a := by
  apply Subtype.ext
  funext p
  exact complexWedge₂₂_comm (a.val p) (b.val p)

theorem filledForms_neg_one_smul (k : ℕ) (a : NF k) : (-1 : ℂ) • a = -a := by
  apply Subtype.ext
  funext p
  ext v
  change (-1 : ℂ) * a.val p v = -(a.val p v)
  exact neg_one_mul _

theorem filledForms_sub_eq_add_neg (k : ℕ) (a b : NF k) : a-b = a+(-b) := by
  apply Subtype.ext
  funext p
  ext v
  change a.val p v - b.val p v = a.val p v + -(b.val p v)
  exact sub_eq_add_neg _ _

theorem filledForms_neg_neg (k : ℕ) (a : NF k) : -(-a) = a := by
  apply Subtype.ext
  funext p
  ext v
  change -(-(a.val p v)) = a.val p v
  exact neg_neg _

theorem filledWedgeThree_leibniz (p : Fin 4) (a : NF p.val) (b : NF (3-p.val)) :
    D 3 (filledWedgeThree I p a b) =
      filledWedgeFour I p.succ (D p.val a)
        (cast (congrArg (fun j : ℕ => (↥(NF j) : Type _)) (show 3-p.val = 4-p.succ.val by
          change 3-p.val = 4-(p.val+1)
          omega)) b) +
      (-1 : ℂ) ^ p.val • filledWedgeFour I p.castSucc a
        (cast (congrArg (fun j : ℕ => (↥(NF j) : Type _)) (show (3-p.val)+1 = 4-p.castSucc.val by
          change (3-p.val)+1 = 4-p.val
          have hp := p.isLt
          omega)) (D (3-p.val) b)) := by
  fin_cases p
  · change D 3 (W₀ 3 a b) = W₁ 3 (D 0 a) b + (-1 : ℂ)^0 • W₀ 4 a (D 3 b)
    rw [pow_zero,one_smul,filled_nativeScalar_leibniz]
  · change D 3 (W₁ 2 a b) = W₂₂ (D 1 a) b + (-1 : ℂ)^1 • W₁ 3 a (D 2 b)
    rw [pow_one,filledForms_neg_one_smul,←filledForms_sub_eq_add_neg,filled_nativeOneTwo_leibniz]
  · change D 3 (W₁ 2 b a) = -W₁ 3 b (D 2 a) + (-1 : ℂ)^2 • W₂₂ a (D 1 b)
    rw [filled_nativeOneTwo_leibniz,neg_sq,one_pow,one_smul,
      filledMiddleWedge_comm I (D 1 b) a, filledForms_sub_eq_add_neg]
    exact add_comm _ _
  · change D 3 (W₀ 3 b a) = W₀ 4 b (D 3 a) + (-1 : ℂ)^3 • -W₁ 3 (D 0 b) a
    have h : (-1 : ℂ)^3 = -1 := by norm_num
    rw [h,filledForms_neg_one_smul,filledForms_neg_neg,filled_nativeScalar_leibniz]
    exact add_comm _ _

#print axioms filledWedgeThree_leibniz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
