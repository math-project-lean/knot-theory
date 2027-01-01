import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03NativeFirstPairingWedges
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075 ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "W₀" => retainedWedge₀ x d n hn
local notation "W₁" => retainedWedge₁ x d n hn
local notation "W₂₂" => retainedWedge₂₂ x d n hn
local notation "D" => capComplexDLinear x d n hn
local notation "W₃" => firstPairingWedge₃ x d n hn
local notation "W₄" => firstPairingWedge₄ x d n hn

theorem retainedForms_neg_one_smul (k : ℕ) (a : Forms k) : (-1 : ℂ) • a = -a := by
  apply Subtype.ext
  funext p
  ext v
  change (-1 : ℂ) * a.val p v = -(a.val p v)
  exact neg_one_mul _

theorem retainedForms_sub_eq_add_neg (k : ℕ) (a b : Forms k) : a-b = a+(-b) := by
  apply Subtype.ext
  funext p
  ext v
  change a.val p v - b.val p v = a.val p v + -(b.val p v)
  exact sub_eq_add_neg _ _

theorem retainedForms_neg_neg (k : ℕ) (a : Forms k) : -(-a) = a := by
  apply Subtype.ext
  funext p
  ext v
  change -(-(a.val p v)) = a.val p v
  exact neg_neg _

theorem firstPairingWedge_Leibniz (p : Fin 4) (a : Forms p.val) (b : Forms (3-p.val)) :
    D 3 (W₃ p a b) =
      W₄ p.succ (D p.val a)
        (cast (congrArg (fun j : ℕ => (↥(Forms j) : Type)) (show 3-p.val = 4-p.succ.val by
          change 3-p.val = 4-(p.val+1)
          omega)) b) +
      (-1 : ℂ) ^ p.val • W₄ p.castSucc a
        (cast (congrArg (fun j : ℕ => (↥(Forms j) : Type)) (show (3-p.val)+1 = 4-p.castSucc.val by
          change (3-p.val)+1 = 4-p.val
          have hp := p.isLt
          omega))
           (D (3-p.val) b)) := by
  fin_cases p
  · change D 3 (W₀ 3 a b) = W₁ 3 (D 0 a) b + (-1 : ℂ)^0 • W₀ 4 a (D 3 b)
    rw [pow_zero,one_smul,retainedWedgeLeibniz₀]
  · change D 3 (W₁ 2 a b) = W₂₂ (D 1 a) b + (-1 : ℂ)^1 • W₁ 3 a (D 2 b)
    rw [pow_one,retainedForms_neg_one_smul,←retainedForms_sub_eq_add_neg,retainedWedgeLeibniz₁₂]
  · change D 3 (W₁ 2 b a) = -W₁ 3 b (D 2 a) + (-1 : ℂ)^2 • W₂₂ a (D 1 b)
    rw [retainedWedgeLeibniz₁₂,neg_sq,one_pow,one_smul,retainedWedge₂₂_comm x d n hn (D 1 b) a,
      retainedForms_sub_eq_add_neg]
    exact add_comm (W₂₂ a (D 1 b)) (-W₁ 3 b (D 2 a))
  · change D 3 (W₀ 3 b a) = W₀ 4 b (D 3 a) + (-1 : ℂ)^3 • -W₁ 3 (D 0 b) a
    have h : (-1 : ℂ)^3 = -1 := by norm_num
    rw [h,retainedForms_neg_one_smul,retainedForms_neg_neg,retainedWedgeLeibniz₀]
    exact add_comm (W₁ 3 (D 0 b) a) (W₀ 4 b (D 3 a))

#print axioms firstPairingWedge_Leibniz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
