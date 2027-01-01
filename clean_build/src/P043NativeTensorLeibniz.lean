import P043NativeTensorJets

/-! A finite all-order covariant Leibniz estimate.  The input is a bound on
the scalar and colour factor jets of the indicated orders, never the desired
bound on their product. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeTensorAlgebra
open P026TensorAllSlots
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ E]

theorem coefficientL1_jet_reindex
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {p q d : ℕ} (σ : Fin p ≃ Fin q) (s : E → Tensor p E V)
    {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hA : ContDiffOn ℝ ∞ A U)
    (hs : ContDiffOn ℝ ∞ s U) (m : ℕ) (z : E) (hz : z ∈ U) (e : Fin d → E) :
    coefficientL1 e (jet Γ A (fun y => (s y).domDomCongr σ) m z) =
      coefficientL1 e (jet Γ A s m z) := by
  rw [jet_reindex Γ A σ s hU hΓ hA hs m z hz, coefficientL1_reindex]

theorem product_jet_l1_bound
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hA : ContDiffOn ℝ ∞ A U)
    {p q d : ℕ} (a : E → Tensor p E ℝ) (b : E → Tensor q E V)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (m : ℕ) (z : E) (hz : z ∈ U) (e : Fin d → E) (H : ℝ)
    (hbound : ∀ i j : ℕ, i+j=m →
      coefficientL1 e (jet Γ (0 : E → E →L[ℝ] ℝ →L[ℝ] ℝ) a i z) *
        coefficientL1 e (jet Γ A b j z) ≤ H) :
    coefficientL1 e (jet Γ A (fun y => product (a y) (b y)) m z) ≤ 2^m*H := by
  let Z : E → E →L[ℝ] ℝ →L[ℝ] ℝ := 0
  have hZ : ContDiffOn ℝ ∞ Z U := contDiffOn_const
  induction m generalizing p q a b H with
  | zero =>
    simpa only [jet_zero, coefficientL1_product, pow_zero, one_mul] using hbound 0 0 rfl
  | succ m ih =>
    let da := derivative Γ Z a
    let db := derivative Γ A b
    have hda : ContDiffOn ℝ ∞ da U := derivative_smoothOn Γ Z a U hU hΓ hZ ha
    have hdb : ContDiffOn ℝ ∞ db U := derivative_smoothOn Γ A b U hU hΓ hA hb
    let f := fun y => (product (da y) (b y)).domDomCongr (leftInsert p q)
    let g := fun y => (product (a y) (db y)).domDomCongr (rightInsert p q)
    have hf : ContDiffOn ℝ ∞ f U :=
      reindex_smoothOn _ _ (product_smoothOn da b hda hb)
    have hg : ContDiffOn ℝ ∞ g U :=
      reindex_smoothOn _ _ (product_smoothOn a db ha hdb)
    have hstep : EqOn (derivative Γ A (fun y => product (a y) (b y))) (f+g) U := by
      intro y hy
      exact derivative_product Γ A a b y
        ((ha.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
        ((hb.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
    have hleft : coefficientL1 e (jet Γ A (fun y => product (da y) (b y)) m z) ≤ 2^m*H := by
      apply ih da b hda hb H
      intro i j hij
      change coefficientL1 e (jet Γ Z (derivative Γ Z a) i z) *
        coefficientL1 e (jet Γ A b j z) ≤ H
      rw [coefficientL1_jet_shift Γ Z a hU hΓ hZ ha i z hz e]
      exact hbound (i+1) j (by omega)
    have hright : coefficientL1 e (jet Γ A (fun y => product (a y) (db y)) m z) ≤ 2^m*H := by
      apply ih a db ha hdb H
      intro i j hij
      change coefficientL1 e (jet Γ Z a i z) *
        coefficientL1 e (jet Γ A (derivative Γ A b) j z) ≤ H
      rw [coefficientL1_jet_shift Γ A b hU hΓ hA hb j z hz e]
      exact hbound i (j+1) (by omega)
    calc
      _ = coefficientL1 e (jet Γ A (derivative Γ A (fun y => product (a y) (b y))) m z) :=
        (coefficientL1_jet_shift Γ A _ hU hΓ hA (product_smoothOn a b ha hb) m z hz e).symm
      _ = coefficientL1 e (jet Γ A (f+g) m z) :=
        congrArg (coefficientL1 e) (jet_congrOn Γ A _ _ hU hstep m hz)
      _ ≤ coefficientL1 e (jet Γ A f m z) + coefficientL1 e (jet Γ A g m z) := by
        rw [jet_add Γ A f g hU hΓ hA hf hg m z hz]
        exact coefficientL1_add_le e _ _
      _ = coefficientL1 e (jet Γ A (fun y => product (da y) (b y)) m z) +
          coefficientL1 e (jet Γ A (fun y => product (a y) (db y)) m z) := by
        rw [coefficientL1_jet_reindex Γ A (leftInsert p q) _ hU hΓ hA
          (product_smoothOn da b hda hb) m z hz e,
          coefficientL1_jet_reindex Γ A (rightInsert p q) _ hU hΓ hA
          (product_smoothOn a db ha hdb) m z hz e]
      _ ≤ 2^m*H + 2^m*H := add_le_add hleft hright
      _ = 2^(m+1)*H := by rw [pow_succ]; ring

#print axioms product_jet_l1_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeTensorAlgebra
end
