import P043NativeScalarPlateauBounds
import P037DiffeomorphicNativeAtlas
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
set_option maxHeartbeats 180000
open Set Function Filter
open Manifold
open scoped Topology ContDiff BigOperators Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeScalarCoverBounds
open P043NativeTensorAlgebra P043NativeScalarJets
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M)
  (hLift : ∀i j z y,z∈A.domain i→y∈A.domain j→A.projection i z=A.projection j y→
    ∃a,A.sourceChart a=i ∧ A.targetChart a=j ∧ z∈A.arrowDomain a ∧ A.arrow a z=y)

include hLift in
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
    obtain ⟨a,hi,hj,ha,he⟩ := hLift i j z y hz hy hp
    have hh := hF a z ha
    rw [hi,hj,he] at hh
    exact hh
  refine ⟨f,continuous_of_native_lifts A f ?_,hr⟩
  intro i
  exact (hc i).congr (fun z hz => hr i z hz)

variable (g : NativeMetricData A)
include hLift in
theorem totalEnergy_continuous_descent (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i)) (m : ℕ) :
    ∃ f : M → ℝ, Continuous f ∧ ∀ i z, z ∈ A.domain i →
      f (A.projection i z) = totalEnergy A g rho m i z := by
  apply continuous_descent A hLift (totalEnergy A g rho m)
  · intro a z hz
    apply Finset.sum_congr rfl
    intro k hk
    exact energy_arrow A g rho hrho k a z hz
  · intro i
    exact (ContDiffOn.sum (fun k (_ : k ∈ Finset.range (m+1)) =>
      energy_smooth A g rho hrho k i)).continuousOn

include hLift in
theorem compact_scalar_covariant_jets (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i))
    (K : Set M) (hK : IsCompact K) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ m, ∀ i z, z ∈ A.domain i → A.projection i z ∈ K →
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z) (field A g rho k i z) ≤ B := by
  obtain ⟨f,hf,hr⟩ := totalEnergy_continuous_descent A hLift g rho hrho m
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


include hLift in
theorem exterior_bounds (rho : M→ℝ)
    (hrho : ∀i,ContDiffOn ℝ ∞ (fun z=>rho (A.projection i z)) (A.domain i))
    (K : Set M) (hK : IsCompact K) (c : ℝ) (hout : ∀p,p∉K→ rho p=c) (m : ℕ) :
    ∃B : ℝ,0≤B ∧ ∀k≤m,∀i z,z∈A.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z) (field A g rho k i z)≤B := by
  obtain ⟨B,hB,hBound⟩ := compact_scalar_covariant_jets A hLift g rho hrho K hK m
  refine ⟨max B |c|,hB.trans (le_max_left _ _),?_⟩
  intro k hk i z hz
  by_cases hp : A.projection i z∈K
  · exact (hBound k hk i z hz hp).trans (le_max_left _ _)
  · have he : rho=ᶠ[𝓝 (A.projection i z)](fun _=>c) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp] with q hq
      exact hout q hq
    have he' : (fun y=>rho (A.projection i y))=ᶠ[𝓝 z](fun _=>c) :=
      he.comp_tendsto ((A.projection_continuous i).continuousAt ((A.domain_open i).mem_nhds hz))
    unfold field
    rw [scalar_jet_germ (P026LC.nativeLC A g i) _ (fun _=>c) z he' k]
    exact (scalar_constant_coefficient_bound (P026LC.nativeLC A g i)
      (Geometry.GG37.nativeMetricFrame A g i z) c k z).trans (le_max_right _ _)

section Cover
universe v w r
variable {N : Type v} [TopologicalSpace N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H N]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) N (NativeE m) ∞)
  (covers : ∀p : N,∃i,p∈(C i).source)
local notation "Ac" => P037NativeAtlas.ofDiffeomorphicCover I C covers

theorem complete_lifts (i j : (Ac).Chart) (z y : NativeE m)
    (hz : z∈(Ac).domain i) (hy : y∈(Ac).domain j)
    (he : (Ac).projection i z=(Ac).projection j y) :
    ∃a,(Ac).sourceChart a=i ∧ (Ac).targetChart a=j ∧ z∈(Ac).arrowDomain a ∧ (Ac).arrow a z=y := by
  obtain ⟨ha,hmap⟩ := P037NativeAtlas.overlap_covers_same_native_point I C covers i j z y hz hy he
  exact ⟨(i,j),rfl,rfl,ha,hmap⟩
end Cover

#print axioms compact_scalar_covariant_jets
#print axioms exterior_bounds
#print axioms complete_lifts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeScalarCoverBounds
end
