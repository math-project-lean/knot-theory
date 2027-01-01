import P043NativeTensorJets

/-! All-order true covariant naturality on an actual open copy domain.
Only the zeroth field readback and the proved first connection pullback
identities enter. No globally extended uncut core or higher-jet identity is
required. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CovariantLocalNaturality
open P026TensorAllSlots P043NativeTensorAlgebra
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem all_jets
    (Γ Δ : E→E→L[ℝ]E→L[ℝ]E)
    (A : E→E→L[ℝ]V→L[ℝ]V) (B : E→E→L[ℝ]W→L[ℝ]W)
    (f : E→E) (T : E→V→L[ℝ]W)
    {r : ℕ} (s : E→Tensor r E V) (t : E→Tensor r E W)
    (U Q : Set E) (hU : IsOpen U) (hQ : IsOpen Q) (hm : MapsTo f U Q)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hΔ : ContDiffOn ℝ ∞ Δ Q)
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B Q)
    (hf : ContDiffOn ℝ ∞ f U) (hT : ContDiffOn ℝ ∞ T U)
    (hs : ContDiffOn ℝ ∞ s U) (ht : ContDiffOn ℝ ∞ t Q)
    (hread : ∀ z∈U, ∀ a : Fin r→E,
      t (f z) (fun j=>fderiv ℝ f z (a j))=T z (s z a))
    (hcolour : ∀ z∈U, ∀ w v,
      T z (A z w v)=fderiv ℝ T z w v+B (f z) (fderiv ℝ f z w) (T z v))
    (hmetric : ∀ z∈U, ∀ w v,
      fderiv ℝ f z (Γ z w v)=fderiv ℝ (fderiv ℝ f) z w v+
        Δ (f z) (fderiv ℝ f z w) (fderiv ℝ f z v))
    (k : ℕ) (z : E) (hz : z∈U) (a : Fin (r+k)→E) :
    jet Δ B t k (f z) (fun j=>fderiv ℝ f z (a j))=T z (jet Γ A s k z a) := by
  induction k generalizing z with
  | zero=>exact hread z hz a
  | succ k ih=>
    have hfc := hf.contDiffAt (hU.mem_nhds hz)
    have hr : ∀ᶠ y in 𝓝 z, ∀ b : Fin (r+k)→E,
        jet Δ B t k (f y) (fun j=>fderiv ℝ f y (b j))=T y (jet Γ A s k y b) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact ih y hy
    exact direction_natural Γ Δ A B f T (jet Γ A s k) (jet Δ B t k)
      z (a 0) (Fin.tail a)
      (hfc.differentiableAt (by simp))
      ((hfc.fderiv_right (m:=1) (by simp)).differentiableAt (by simp))
      ((hT.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
      (((jet_smoothOn Γ A s hU hΓ hA hs k).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
      (((jet_smoothOn Δ B t hQ hΔ hB ht k).contDiffAt (hQ.mem_nhds (hm hz))).differentiableAt (by simp))
      hr (hcolour z hz (a 0)) (hmetric z hz (a 0))

theorem flat_all_jets
    (Γ Δ : E→E→L[ℝ]E→L[ℝ]E) (f : E→E) (T : V→L[ℝ]W)
    {r : ℕ} (s : E→Tensor r E V) (t : E→Tensor r E W)
    (U Q : Set E) (hU : IsOpen U) (hQ : IsOpen Q) (hm : MapsTo f U Q)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hΔ : ContDiffOn ℝ ∞ Δ Q)
    (hf : ContDiffOn ℝ ∞ f U) (hs : ContDiffOn ℝ ∞ s U) (ht : ContDiffOn ℝ ∞ t Q)
    (hread : ∀ z∈U, ∀ a : Fin r→E,
      t (f z) (fun j=>fderiv ℝ f z (a j))=T (s z a))
    (hmetric : ∀ z∈U, ∀ w v,
      fderiv ℝ f z (Γ z w v)=fderiv ℝ (fderiv ℝ f) z w v+
        Δ (f z) (fderiv ℝ f z w) (fderiv ℝ f z v))
    (k : ℕ) (z : E) (hz : z∈U) (a : Fin (r+k)→E) :
    jet Δ (0 : E→E→L[ℝ]W→L[ℝ]W) t k (f z) (fun j=>fderiv ℝ f z (a j))=
      T (jet Γ (0 : E→E→L[ℝ]V→L[ℝ]V) s k z a) := by
  exact all_jets Γ Δ 0 0 f (fun _=>T) s t U Q hU hQ hm hΓ hΔ
    contDiffOn_const contDiffOn_const hf contDiffOn_const hs ht hread
    (by intro z hz w v; simp) hmetric k z hz a

#print axioms all_jets
#print axioms flat_all_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CovariantLocalNaturality
end
