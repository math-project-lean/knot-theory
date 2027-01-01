import P043NativeScalarJets
import Mathlib.Analysis.Normed.Group.Bounded

/-! A genuine compactness supplier for finite scalar covariant jet bounds.
The intrinsic scalar energy descends through the actual native arrows; its
compact maximum is then converted to the intermediate coefficient ℓ¹ norm.
No scalar derivative bound or multiplier conclusion is an input. -/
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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeScalarJets
open P043NativeTensorAlgebra
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (L : NativeAtlasLaws A)

theorem continuous_of_native_lifts (f : M → ℝ)
    (hf : ∀ i, ContinuousOn (fun z => f (A.projection i z)) (A.domain i)) :
    Continuous f := by
  rw [continuous_def]
  intro U hU
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  obtain ⟨i,z,hz,rfl⟩ := A.covers p
  let V := A.domain i ∩ (fun y => f (A.projection i y)) ⁻¹' U
  have hVo : IsOpen V := (hf i).isOpen_inter_preimage (A.domain_open i) hU
  refine ⟨A.projection i '' V,?_,A.projection_open i V hVo inter_subset_left,
    ⟨z,⟨hz,hp⟩,rfl⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hy.2

include L in
theorem continuous_descent (F : A.Chart → A.Model → ℝ)
    (hF : ∀ a z, z ∈ A.arrowDomain a →
      F (A.targetChart a) (A.arrow a z) = F (A.sourceChart a) z)
    (hc : ∀ i, ContinuousOn (F i) (A.domain i)) :
    ∃ f : M → ℝ, Continuous f ∧
      ∀ i z, z ∈ A.domain i → f (A.projection i z) = F i z := by
  classical
  let h (p : M) := A.covers p
  let f (p : M) := F (h p).choose (h p).choose_spec.choose
  have hr (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
      f (A.projection i z) = F i z := by
    let p := A.projection i z
    let j := (h p).choose
    let y := (h p).choose_spec.choose
    have hy : y ∈ A.domain j := (h p).choose_spec.choose_spec.1
    have hp : A.projection i z = A.projection j y := (h p).choose_spec.choose_spec.2.symm
    obtain ⟨a,hi,hj,ha,he⟩ := L.lift_complete i j z y hz hy hp
    have hh := hF a z ha
    rw [hi,hj,he] at hh
    exact hh
  refine ⟨f,continuous_of_native_lifts A f ?_,hr⟩
  intro i
  exact (hc i).congr (fun z hz => hr i z hz)

variable (g : NativeMetricData A)

def totalEnergy (rho : M → ℝ) (m : ℕ) (i : A.Chart) (z : A.Model) : ℝ :=
  ∑ k ∈ Finset.range (m+1), energy A g rho k i z

theorem energy_le_total (rho : M → ℝ) (m k : ℕ) (hk : k ≤ m)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    energy A g rho k i z ≤ totalEnergy A g rho m i z := by
  unfold totalEnergy
  apply Finset.single_le_sum (fun k _ => energy_nonneg A g rho k i z hz)
  exact Finset.mem_range.mpr (by omega)

include L in
theorem totalEnergy_continuous_descent (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i)) (m : ℕ) :
    ∃ f : M → ℝ, Continuous f ∧ ∀ i z, z ∈ A.domain i →
      f (A.projection i z) = totalEnergy A g rho m i z := by
  apply continuous_descent A L (totalEnergy A g rho m)
  · intro a z hz
    apply Finset.sum_congr rfl
    intro k hk
    exact energy_arrow A g rho hrho k a z hz
  · intro i
    exact (ContDiffOn.sum (fun k (_ : k ∈ Finset.range (m+1)) =>
      energy_smooth A g rho hrho k i)).continuousOn

include L in
theorem compact_scalar_covariant_jets (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i))
    (K : Set M) (hK : IsCompact K) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ m, ∀ i z, z ∈ A.domain i → A.projection i z ∈ K →
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z) (field A g rho k i z) ≤ B := by
  obtain ⟨f,hf,hr⟩ := totalEnergy_continuous_descent A L g rho hrho m
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let D := dimensionBudget A.dimension 0 m
  let N := 1 + max 0 C
  have hD : 1 ≤ D := dimensionBudget_one_le _ _ _
  have hN : 1 ≤ N := by dsimp [N]; have := le_max_left (0:ℝ) C; linarith
  have hDN : 1 ≤ D*N := by nlinarith
  refine ⟨D*N,le_trans (by norm_num) hDN,?_⟩
  intro k hk i z hz hp
  have he : energy A g rho k i z ≤ f (A.projection i z) := by
    rw [hr i z hz]
    exact energy_le_total A g rho m k hk i z hz
  have hfN : f (A.projection i z) ≤ N :=
    (le_abs_self _).trans ((hC _ hp).trans (by dsimp [N]; have := le_max_right (0:ℝ) C; linarith))
  have hsq := coefficientL1_sq_le_energy (Geometry.GG37.nativeMetricFrame A g i z)
    (field A g rho k i z)
  rw [←energy_eq_coefficients A g rho k i z hz] at hsq
  have hdterm : (A.dimension : ℝ)^(0+k) ≤ D := dimensionBudget_term _ _ _ k hk
  have hbig : (coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z)
      (field A g rho k i z))^2 ≤ D*N := by
    exact hsq.trans ((mul_le_mul_of_nonneg_right hdterm (energy_nonneg A g rho k i z hz)).trans
      (mul_le_mul_of_nonneg_left (he.trans hfN) (le_trans (by norm_num) hD)))
  have hsqDN : D*N ≤ (D*N)^2 := by nlinarith
  exact (sq_le_sq₀ (coefficientL1_nonneg _ _) (le_trans (by norm_num) hDN)).mp
    (hbig.trans hsqDN)

include L in
theorem compactSpace_scalar_covariant_jets [CompactSpace M] (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i)) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ m, ∀ i z, z ∈ A.domain i →
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z) (field A g rho k i z) ≤ B := by
  obtain ⟨B,hB,h⟩ := compact_scalar_covariant_jets A L g rho hrho univ isCompact_univ m
  exact ⟨B,hB,fun k hk i z hz => h k hk i z hz (mem_univ _)⟩

#print axioms compact_scalar_covariant_jets
#print axioms compactSpace_scalar_covariant_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeScalarJets
end
