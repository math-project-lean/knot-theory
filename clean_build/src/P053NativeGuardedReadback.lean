import P053NativeGuardedProfile

/-! Function, jet and support identities for the actual guard-preserving
maps, using the same native chart at every finite order. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 150000
open Set Function Filter
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.NativeGuardedProfile
open P038.Cutoffs P053E28
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (i : A.Chart)
  (ψ : NativeCutoff A i (∅ : Set A.Model)) (f : M → ℝ)
  (hs : ContDiffOn ℝ ∞ (f ∘ A.projection i) (A.domain i))
  (hr : ∀ q, 0 ≤ f q ∧ f q ≤ 1)

theorem inner_coarse : coarseCutoff (inner A i ψ f hs hr) =
    fun q => f q * coarseCutoff ψ q := by
  funext q
  by_cases h : ∃ z ∈ A.domain i, A.projection i z = q
  · obtain ⟨z,hz,rfl⟩ := h
    rw [coarseCutoff_on (inner A i ψ f hs hr) z hz,coarseCutoff_on ψ z hz]
    exact (profile_on A i ψ f z hz).trans (mul_comm _ _)
  · simp only [coarseCutoff,dif_neg h,mul_zero]

variable (g : M → ℝ) (hg : ∀ᶠ q in 𝓝ˢ (tsupport f), g q = 1)

theorem outer_coarse_original_guard (q : M) :
    coarseCutoff (nested A i ψ f g hs hr hg).outer q =
      g q * coarseCutoff (nested A i ψ f g hs hr hg).outer q := by
  by_cases h : ∃ z ∈ A.domain i, A.projection i z = q
  · obtain ⟨z,hz,rfl⟩ := h
    rw [coarseCutoff_on _ z hz]
    exact outer_original_guard A i ψ f g hs hr hg z
  · simp only [coarseCutoff,dif_neg h,mul_zero]

theorem outer_jet_original_guard (m : ℕ) (z : A.Model) :
    iteratedFDeriv ℝ m (nested A i ψ f g hs hr hg).outer.value z =
      iteratedFDeriv ℝ m (fun y => g (A.projection i y) *
        (nested A i ψ f g hs hr hg).outer.value y) z :=
  congrArg (fun F : A.Model → ℝ => iteratedFDeriv ℝ m F z)
    (funext (outer_original_guard A i ψ f g hs hr hg))

theorem outer_jet_support_original (m : ℕ) :
    A.projection i '' tsupport (iteratedFDeriv ℝ m (nested A i ψ f g hs hr hg).outer.value) ⊆
      tsupport g := by
  rintro q ⟨z,hz,rfl⟩
  exact outer_support_original A i ψ f g hs hr hg
    ⟨z,(nested A i ψ f g hs hr hg).outer.derivative_support m hz,rfl⟩

theorem outer_coarse_support_original :
    tsupport (coarseCutoff (nested A i ψ f g hs hr hg).outer) ⊆ tsupport g :=
  (coarseCutoff_support _).trans (outer_support_original A i ψ f g hs hr hg)

theorem nested_finite_jets (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z : A.Model,
      ‖iteratedFDeriv ℝ j (nested A i ψ f g hs hr hg).inner.value z‖ +
      ‖iteratedFDeriv ℝ j (nested A i ψ f g hs hr hg).middle.value z‖ +
      ‖iteratedFDeriv ℝ j (nested A i ψ f g hs hr hg).outer.value z‖ ≤ C := by
  let c := nested A i ψ f g hs hr hg
  have hi : HasCompactSupport c.inner.value :=
    c.inner.compact_carrier.of_isClosed_subset isClosed_closure c.inner.support_subset
  have hm : HasCompactSupport c.middle.value :=
    c.middle.compact_carrier.of_isClosed_subset isClosed_closure c.middle.support_subset
  have ho : HasCompactSupport c.outer.value :=
    c.outer.compact_carrier.of_isClosed_subset isClosed_closure c.outer.support_subset
  obtain ⟨Ci,hCi,hiBound⟩ := hi.exists_bound_iteratedFDeriv c.inner.smooth m
  obtain ⟨Cm,hCm,hmBound⟩ := hm.exists_bound_iteratedFDeriv c.middle.smooth m
  obtain ⟨Co,hCo,hoBound⟩ := ho.exists_bound_iteratedFDeriv c.outer.smooth m
  exact ⟨Ci+Cm+Co,add_nonneg (add_nonneg hCi hCm) hCo,
    fun j hj z => add_le_add (add_le_add (hiBound j hj z) (hmBound j hj z)) (hoBound j hj z)⟩

#print axioms inner_coarse
#print axioms outer_jet_original_guard
#print axioms outer_jet_support_original
#print axioms nested_finite_jets
end P053.NativeGuardedProfile
