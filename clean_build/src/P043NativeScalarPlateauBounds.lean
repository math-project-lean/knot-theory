import P043NativeScalarCompactBounds

/-! Global true scalar covariant bounds from an actual compact transition
region and constant plateaux outside it. No derivative budget is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeScalarJets
open P026TensorAllSlots P043NativeTensorAlgebra

section Local
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Gamma : E→E→L[ℝ]E→L[ℝ]E)

theorem scalar_constant_derivative (c : ℝ) (z : E) :
    derivative Gamma (0 : E→E→L[ℝ]ℝ→L[ℝ]ℝ) (scalarSeed (fun _=>c)) z=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [derivative_apply]
  simp +unfoldPartialApp only [scalarSeed,fderiv_const_apply,ContinuousLinearMap.zero_apply,
    ContinuousMultilinearMap.zero_apply,Pi.zero_apply,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,sub_zero]

theorem zero_derivative {q : ℕ} (z : E) :
    derivative Gamma (0 : E→E→L[ℝ]ℝ→L[ℝ]ℝ) (fun _=> (0 : Tensor q E ℝ)) z=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [derivative_apply]
  simp only [fderiv_const_apply,ContinuousLinearMap.zero_apply,
    ContinuousMultilinearMap.zero_apply,Pi.zero_apply,Finset.sum_const_zero,
    add_zero,sub_zero]

theorem scalar_constant_positive_jet (c : ℝ) (k : ℕ) (z : E) :
    jet Gamma (0 : E→E→L[ℝ]ℝ→L[ℝ]ℝ) (scalarSeed (fun _=>c)) (k+1) z=0 := by
  induction k generalizing z with
  | zero => exact scalar_constant_derivative Gamma c z
  | succ k ih =>
    rw [jet_succ]
    rw [show jet Gamma (0 : E→E→L[ℝ]ℝ→L[ℝ]ℝ)
      (scalarSeed (fun _=>c)) (k+1)=(fun _=>0) by exact funext ih]
    exact zero_derivative Gamma z

theorem scalar_jet_germ (rho tau : E→ℝ) (z : E) (h : rho=ᶠ[𝓝 z]tau) (k : ℕ) :
    jet Gamma (0 : E→E→L[ℝ]ℝ→L[ℝ]ℝ) (scalarSeed rho) k z=
      jet Gamma (0 : E→E→L[ℝ]ℝ→L[ℝ]ℝ) (scalarSeed tau) k z := by
  induction k generalizing z with
  | zero => exact congrArg (emptyTensor (E:=E)) h.eq_of_nhds
  | succ k ih =>
    rw [jet_succ,jet_succ]
    apply derivative_congr_germ
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact ih y hy

theorem scalar_constant_coefficient_bound {d : ℕ} (e : Fin d→E)
    (c : ℝ) (k : ℕ) (z : E) :
    coefficientL1 e (jet Gamma (0 : E→E→L[ℝ]ℝ→L[ℝ]ℝ)
      (scalarSeed (fun _=>c)) k z)≤|c| := by
  cases k with
  | zero => simp [coefficientL1,scalarSeed,emptyTensor,Real.norm_eq_abs]
  | succ k =>
    rw [scalar_constant_positive_jet Gamma c k z]
    simpa only [coefficientL1,ContinuousMultilinearMap.zero_apply,norm_zero,
      Finset.sum_const_zero] using abs_nonneg c
end Local

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (L : NativeAtlasLaws A) (g : NativeMetricData A)

include L in
theorem compact_transition_covariant_jets (rho : M→ℝ)
    (hrho : ∀i,ContDiffOn ℝ ∞ (fun z=>rho (A.projection i z)) (A.domain i))
    (K : Set M) (hK : IsCompact K) (C : ℝ) (hC : 0≤C)
    (hplateau : ∀p,p∉K→∃c : ℝ,|c|≤C ∧ rho=ᶠ[𝓝 p](fun _=>c)) (m : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∀k≤m,∀i z,z∈A.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z) (field A g rho k i z)≤B := by
  obtain ⟨B,hB,hBound⟩ := compact_scalar_covariant_jets A L g rho hrho K hK m
  refine ⟨max B C,le_trans hB (le_max_left _ _),?_⟩
  intro k hk i z hz
  by_cases hp : A.projection i z∈K
  · exact (hBound k hk i z hz hp).trans (le_max_left _ _)
  · obtain ⟨c,hc,he⟩ := hplateau (A.projection i z) hp
    have he' : (fun y=>rho (A.projection i y))=ᶠ[𝓝 z](fun _=>c) :=
      he.comp_tendsto ((A.projection_continuous i).continuousAt ((A.domain_open i).mem_nhds hz))
    unfold field
    rw [scalar_jet_germ (P026LC.nativeLC A g i) _ (fun _=>c) z he' k]
    exact (scalar_constant_coefficient_bound (P026LC.nativeLC A g i)
      (Geometry.GG37.nativeMetricFrame A g i z) c k z).trans (hc.trans (le_max_right _ _))

#print axioms scalar_constant_positive_jet
#print axioms compact_transition_covariant_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeScalarJets
