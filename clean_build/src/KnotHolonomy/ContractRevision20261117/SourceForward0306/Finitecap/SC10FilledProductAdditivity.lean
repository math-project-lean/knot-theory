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
local notation "AF" k => E [⋀^Fin k]→L[ℝ] ℂ

theorem scalarWedge_add_left (k : ℕ) (a b : AF 0) (c : AF k) :
    complexWedge₀ k (a+b) c = complexWedge₀ k a c + complexWedge₀ k b c := by
  ext v
  change ((a Fin.elim0)+(b Fin.elim0))*c v =
    (a Fin.elim0)*c v + (b Fin.elim0)*c v
  exact add_mul _ _ _

theorem scalarWedge_add_right (k : ℕ) (a : AF 0) (b c : AF k) :
    complexWedge₀ k a (b+c) = complexWedge₀ k a b + complexWedge₀ k a c := by
  ext v
  change a Fin.elim0 * (b v+c v) = a Fin.elim0*b v + a Fin.elim0*c v
  exact mul_add _ _ _

theorem oneWedge_add_left (k : ℕ) (a b : AF 1) (c : AF k) :
    complexWedge₁ k (a+b) c = complexWedge₁ k a c + complexWedge₁ k b c := by
  ext v
  simp [complexWedge₁_apply,add_mul,smul_add, Finset.sum_add_distrib]

theorem oneWedge_add_right (k : ℕ) (a : AF 1) (b c : AF k) :
    complexWedge₁ k a (b+c) = complexWedge₁ k a b + complexWedge₁ k a c := by
  ext v
  simp [complexWedge₁_apply,mul_add,smul_add,Finset.sum_add_distrib]

theorem middleWedge_add_left (a b c : AF 2) :
    complexWedge₂₂ (a+b) c = complexWedge₂₂ a c + complexWedge₂₂ b c := by
  ext v
  simp only [complexWedge₂₂_apply,ContinuousAlternatingMap.add_apply]
  ring

theorem filledWedgeFour_add_left (i : Fin 5) (a b : NF i.val) (c : NF (4-i.val)) :
    filledWedgeFour I i (a+b) c = filledWedgeFour I i a c + filledWedgeFour I i b c := by
  apply Subtype.ext
  funext q
  fin_cases i
  · exact scalarWedge_add_left (E:=E) 4 (a.val q) (b.val q) (c.val q)
  · exact oneWedge_add_left (E:=E) 3 (a.val q) (b.val q) (c.val q)
  · exact middleWedge_add_left (E:=E) (a.val q) (b.val q) (c.val q)
  · let A : AF 3 := a.val q
    let B : AF 3 := b.val q
    let C : AF 1 := c.val q
    change -complexWedge₁ 3 C (A+B) = -complexWedge₁ 3 C A + -complexWedge₁ 3 C B
    rw [oneWedge_add_right]
    ext v
    exact neg_add _ _
  · exact scalarWedge_add_right (E:=E) 4 (c.val q) (a.val q) (b.val q)

theorem smoothFirstConj_add (k : ℕ) (a b : NF k) :
    smoothFirstConj I k (a+b) = smoothFirstConj I k a + smoothFirstConj I k b := by
  apply Subtype.ext
  funext p
  ext v
  exact Complex.conjCLE.toContinuousLinearMap.map_add _ _

#print axioms filledWedgeFour_add_left
#print axioms smoothFirstConj_add
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
