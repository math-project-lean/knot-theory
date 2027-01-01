import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02AllChartStageEnergy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativePhysicalWeakAction
open NativeCompactTestStages
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion NativeTargetJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
  (cutoff density : ι → A.Model → ℝ) (μ : ι → Measure A.Model)
  [∀a,IsFiniteMeasureOnCompacts (μ a)]
  (hA : ∀i,ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀i,ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hc : ∀a,Continuous (cutoff a)) (hcompact : ∀a,HasCompactSupport (cutoff a))
  (hsub : ∀a,tsupport (cutoff a) ⊆ A.domain (chart a))
  (hd : ∀a,ContinuousOn (density a) (A.domain (chart a)))
  (hcut : ∀a x,0 ≤ cutoff a x) (hden : ∀a,∀x ∈ A.domain (chart a),0 ≤ density a x)
variable {q : ℕ} (R : NativeOrderedTensorData A V B q) (L : NativeAtlasLaws A)
variable (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) (c : ℝ)
def massKernel (a : ι) := localizedChartEnergy (A.domain (chart a)) (cutoff a) (density a) (fun _ => 1)
local notation "Mker" => massKernel (A := A) chart cutoff density

include hcut hden in
theorem massKernel_nonneg (a : ι) (y : A.Model) : 0 ≤ Mker a y := by
  by_cases hy : y ∈ A.domain (chart a)
  · simp only [massKernel,localizedChartEnergy,Set.indicator_of_mem hy,mul_one]
    exact mul_nonneg (hcut _ _) (hden _ _ hy)
  · simp [massKernel,localizedChartEnergy,hy]

include hc hcompact hsub hd in
theorem massKernel_integrable (a : ι) : Integrable (Mker a) (μ a) :=
  localizedChartEnergy_integrable _ (A.domain_open _) _ _ _ (hc a) (hcompact a) (hd a) continuousOn_const (hsub a) (μ a)

local notation "Form" => finiteNativeJetPreInner (Rq := R) C g 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
local notation "Size" => stageSize R i K hK hU c

include L in
theorem global_stage_coefficient_norm :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : nativeChartStage R.toNativeLinearTransport i K,
      ‖coreInsertion Form (c • s.val)‖ ≤ D * Size s := by
  obtain ⟨D,hD,hbound⟩ := uniform_stage_energy_all_charts R g L i K hK hU c
  let mass := fun a : ι => (A.order (chart a) : ℝ)⁻¹ * ∫ x, Mker a x ∂(μ a)
  have hm (a : ι) : 0 ≤ mass a := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (integral_nonneg (massKernel_nonneg chart cutoff density hcut hden a))
  let D0 := (∑ a, mass a) * D
  have hD0 : 0 ≤ D0 := mul_nonneg (Finset.sum_nonneg fun a _ => hm a) hD
  refine ⟨Real.sqrt D0,Real.sqrt_nonneg _,?_⟩
  intro s
  let t := c • s.val
  let H := D*(Size s)^2
  have hlocal (a : ι) : localJetPairing C g 0 (chart a) (cutoff a) (density a) (μ a) t t ≤ mass a * H := by
    let F := localizedChartEnergy (A.domain (chart a)) (cutoff a) (density a) (nativeJetPairing C g t t 0 (chart a))
    have hpoint (x : A.Model) : F x ≤ Mker a x * H := by
      by_cases hx : x ∈ A.domain (chart a)
      · simp only [F,massKernel,localizedChartEnergy,Set.indicator_of_mem hx,mul_one,nativeJetPairing,zero_add,Finset.sum_range_one,orderedCovariantTensorJet_zero]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hbound s _ x hx) (mul_nonneg (hcut a x) (hden a x hx))
      · simp [F,massKernel,localizedChartEnergy,hx]
    have hle := integral_mono (localJetPairing_integrand_integrable C g 0 _ _ _ _ hA hΓ (hc a) (hcompact a) (hsub a) (hd a) t t)
      ((massKernel_integrable chart cutoff density μ hc hcompact hsub hd a).mul_const H) hpoint
    rw [integral_mul_const] at hle
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (mul_assoc _ _ _).symm
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hlocal a)
  rw [← Finset.sum_mul] at hall
  have hn : ‖coreInsertion Form t‖^2 ≤ (Real.sqrt D0 * Size s)^2 := by
    rw [coreInsertion_norm_sq,mul_pow,Real.sq_sqrt hD0]
    exact hall.trans_eq (by dsimp [D0,H]; ring)
  exact le_of_sq_le_sq hn (mul_nonneg (Real.sqrt_nonneg _) (stageSize_nonneg R i K hK hU c s))
#print axioms global_stage_coefficient_norm
end NativePhysicalWeakAction
end KnotHolonomy.ContractRevision20261117.SourceForward0306
