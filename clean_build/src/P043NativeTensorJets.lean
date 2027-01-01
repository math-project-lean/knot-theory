import P043NativeTensorDerivative

/-! Iterated full covariant tensor derivatives, with their exact reindexing
and shift laws.  These are local differential identities, independent of any
compact support or desired operator norm estimate. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeTensorAlgebra
open P026TensorAllSlots
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

def jet (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q : ℕ} (s : E → Tensor q E V) : (m : ℕ) → E → Tensor (q+m) E V
  | 0 => s
  | m+1 => derivative Γ A (jet Γ A s m)

@[simp] theorem jet_zero
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q : ℕ} (s : E → Tensor q E V) : jet Γ A s 0 = s := rfl

@[simp] theorem jet_succ
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q : ℕ} (s : E → Tensor q E V) (m : ℕ) :
    jet Γ A s (m+1) = derivative Γ A (jet Γ A s m) := rfl

theorem derivative_congr_germ
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q : ℕ} (s t : E → Tensor q E V) (z : E) (h : s =ᶠ[𝓝 z] t) :
    derivative Γ A s z = derivative Γ A t z := by
  ext v
  simp only [derivative_apply, h.fderiv_eq, h.self_of_nhds]

theorem jet_congrOn
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q : ℕ} (s t : E → Tensor q E V) {U : Set E} (hU : IsOpen U)
    (h : EqOn s t U) (m : ℕ) : EqOn (jet Γ A s m) (jet Γ A t m) U := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro z hz
    apply derivative_congr_germ
    filter_upwards [hU.mem_nhds hz] with y hy
    exact ih hy

def iterLift {p q : ℕ} (σ : Fin p ≃ Fin q) : (m : ℕ) → Fin (p+m) ≃ Fin (q+m)
  | 0 => σ
  | m+1 => liftEquiv (iterLift σ m)

theorem liftEquiv_finCongr {p q : ℕ} (h : p=q) :
    liftEquiv (finCongr h) = finCongr (show p+1=q+1 by omega) := by
  subst q
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [liftEquiv]

variable [FiniteDimensional ℝ E]

theorem jet_smoothOn
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q : ℕ} (s : E → Tensor q E V) {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hA : ContDiffOn ℝ ∞ A U)
    (hs : ContDiffOn ℝ ∞ s U) (m : ℕ) : ContDiffOn ℝ ∞ (jet Γ A s m) U := by
  induction m with
  | zero => exact hs
  | succ m ih => exact derivative_smoothOn Γ A _ U hU hΓ hA ih

theorem jet_add
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q : ℕ} (s t : E → Tensor q E V) {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hA : ContDiffOn ℝ ∞ A U)
    (hs : ContDiffOn ℝ ∞ s U) (ht : ContDiffOn ℝ ∞ t U) (m : ℕ)
    (z : E) (hz : z ∈ U) :
    jet Γ A (s+t) m z = jet Γ A s m z + jet Γ A t m z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [jet_succ, jet_succ, jet_succ]
    calc
      _ = derivative Γ A (jet Γ A s m + jet Γ A t m) z := by
        apply derivative_congr_germ
        filter_upwards [hU.mem_nhds hz] with y hy
        exact ih y hy
      _ = _ := derivative_add Γ A _ _ z
        (((jet_smoothOn Γ A s hU hΓ hA hs m).contDiffAt
          (hU.mem_nhds hz)).differentiableAt (by simp))
        (((jet_smoothOn Γ A t hU hΓ hA ht m).contDiffAt
          (hU.mem_nhds hz)).differentiableAt (by simp))

theorem jet_reindex
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {p q : ℕ} (σ : Fin p ≃ Fin q) (s : E → Tensor p E V)
    {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hA : ContDiffOn ℝ ∞ A U)
    (hs : ContDiffOn ℝ ∞ s U) (m : ℕ) (z : E) (hz : z ∈ U) :
    jet Γ A (fun y => (s y).domDomCongr σ) m z =
      (jet Γ A s m z).domDomCongr (iterLift σ m) := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [jet_succ, jet_succ]
    calc
      _ = derivative Γ A (fun y => (jet Γ A s m y).domDomCongr (iterLift σ m)) z := by
        apply derivative_congr_germ
        filter_upwards [hU.mem_nhds hz] with y hy
        exact ih y hy
      _ = _ := derivative_reindex Γ A _ _ z
        (((jet_smoothOn Γ A s hU hΓ hA hs m).contDiffAt
          (hU.mem_nhds hz)).differentiableAt (by simp))

theorem jet_shift
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q : ℕ} (s : E → Tensor q E V) {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hA : ContDiffOn ℝ ∞ A U)
    (hs : ContDiffOn ℝ ∞ s U) (m : ℕ) (z : E) (hz : z ∈ U) :
    jet Γ A (derivative Γ A s) m z =
      (jet Γ A s (m+1) z).domDomCongr
        (finCongr (show q+(m+1)=(q+1)+m by omega)) := by
  induction m generalizing z with
  | zero =>
    ext v
    rfl
  | succ m ih =>
    rw [jet_succ]
    calc
      _ = derivative Γ A (fun y => (jet Γ A s (m+1) y).domDomCongr
          (finCongr (show q+(m+1)=(q+1)+m by omega))) z := by
        apply derivative_congr_germ
        filter_upwards [hU.mem_nhds hz] with y hy
        exact ih y hy
      _ = _ := by
        rw [derivative_reindex Γ A _ _ z
          (((jet_smoothOn Γ A s hU hΓ hA hs (m+1)).contDiffAt
            (hU.mem_nhds hz)).differentiableAt (by simp)), liftEquiv_finCongr]
        rfl

theorem coefficientL1_jet_shift
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q d : ℕ} (s : E → Tensor q E V) {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hA : ContDiffOn ℝ ∞ A U)
    (hs : ContDiffOn ℝ ∞ s U) (m : ℕ) (z : E) (hz : z ∈ U) (e : Fin d → E) :
    coefficientL1 e (jet Γ A (derivative Γ A s) m z) =
      coefficientL1 e (jet Γ A s (m+1) z) := by
  rw [jet_shift Γ A s hU hΓ hA hs m z hz, coefficientL1_reindex]

#print axioms jet_reindex
#print axioms jet_shift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeTensorAlgebra
end
