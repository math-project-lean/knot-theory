import KnotHolonomy.ContractRevision20261109.SourceNormedSmoothFlow

/-!
Local smoothness supplies the Lipschitz neighborhood needed by actual ODE
uniqueness. Connected time intervals then give uniqueness without a new
global Lipschitz bound on an original, partially defined chart field.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology
open scoped Topology ContDiff NNReal
namespace KnotHolonomy.ContractRevision20261109.SourceLocalODEUniqueness
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original field is used only on its actual open domain. -/
theorem eq_germ_of_smooth_autonomous (v : E → E) {U : Set E}
    (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) {J : Set ℝ} (hJ : IsOpen J)
    (f g : ℝ → E)
    (hf : ∀ t ∈ J, HasDerivAt f (v (f t)) t)
    (hg : ∀ t ∈ J, HasDerivAt g (v (g t)) t)
    (hfm : MapsTo f J U) (hgm : MapsTo g J U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (heq : f t₀ = g t₀) : f =ᶠ[𝓝 t₀] g := by
  have hv0 : ContDiffAt ℝ 1 v (f t₀) :=
    ((hv.contDiffAt (hU.mem_nhds (hfm ht₀))).of_le (by simp))
  obtain ⟨K,V,hV,hLip⟩ := hv0.exists_lipschitzOnWith
  have hfgerm : ∀ᶠ t in 𝓝 t₀, f t ∈ V :=
    (hf t₀ ht₀).continuousAt.preimage_mem_nhds hV
  have hVg : V ∈ 𝓝 (g t₀) := by rw [← heq]; exact hV
  have hggerm : ∀ᶠ t in 𝓝 t₀, g t ∈ V :=
    (hg t₀ ht₀).continuousAt.preimage_mem_nhds hVg
  apply ODE_solution_unique_of_eventually (v := fun _ x => v x) (s := fun _ => V)
      (K := K) (Filter.Eventually.of_forall (fun _ => hLip)) _ _ heq
  · filter_upwards [hJ.mem_nhds ht₀,hfgerm] with t ht hft
    exact ⟨hf t ht,hft⟩
  · filter_upwards [hJ.mem_nhds ht₀,hggerm] with t ht hgt
    exact ⟨hg t ht,hgt⟩

/-- Equal initial values anywhere on one connected open time set force
the two genuine original trajectories to agree throughout that set. -/
theorem eqOn_of_smooth_autonomous (v : E → E) {U : Set E}
    (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) {J : Set ℝ}
    (hJ : IsOpen J) (hconn : IsPreconnected J) (f g : ℝ → E)
    (hf : ∀ t ∈ J, HasDerivAt f (v (f t)) t)
    (hg : ∀ t ∈ J, HasDerivAt g (v (g t)) t)
    (hfm : MapsTo f J U) (hgm : MapsTo g J U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (heq : f t₀ = g t₀) : EqOn f g J := by
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hconn
  let A : Set J := {t | f t.val = g t.val}
  have hfcont : Continuous (fun t : J => f t.val) :=
    continuousOn_iff_continuous_restrict.mp
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
  have hgcont : Continuous (fun t : J => g t.val) :=
    continuousOn_iff_continuous_restrict.mp
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
  have hclosed : IsClosed A := isClosed_eq hfcont hgcont
  have hopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hlocal := eq_germ_of_smooth_autonomous v hU hv hJ f g hf hg hfm hgm t.property ht
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds hlocal
  have hA : A = univ := (show IsClopen A from ⟨hclosed,hopen⟩).eq_univ ⟨⟨t₀,ht₀⟩,heq⟩
  intro t ht
  have hm : (⟨t,ht⟩ : J) ∈ A := by rw [hA]; trivial
  exact hm

#print axioms eq_germ_of_smooth_autonomous
#print axioms eqOn_of_smooth_autonomous
end KnotHolonomy.ContractRevision20261109.SourceLocalODEUniqueness
end
