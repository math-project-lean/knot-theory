import P053NativeBandBounds
import P053RawOriginalFormReadback
import P053NativeTargetLocalizedStage

/-! Compact scalar localization in the exact original global completion.
All finite-jet budgets are constructed by the existing native cutoff proof.
The generic composition lemmas keep geometry out of existential elimination. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativeExteriorJets
namespace P053.OriginalNativeLocalizationBound
private theorem norm_from_square (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a^2 ≤ c*b^2) : a ≤ Real.sqrt c*b := by
  apply (sq_le_sq₀ ha (mul_nonneg (Real.sqrt_nonneg _) hb)).mp
  rw [mul_pow,Real.sq_sqrt hc]
  exact h

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (AL : NativeAtlasLaws A)
  (Lift : RawAtlasScalarDescent.LiftComplete A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (m : ℕ) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (β : M → ℝ)
  (hβ : ∀ j, ContDiffOn ℝ ∞ (fun z => β (A.projection j z)) (A.domain j))
  (hcoord : ∀ z ∈ A.domain i, z ∉ K → β (A.projection i z) = 0)
  (hsupp : tsupport β ⊆ A.projection i '' K)

section Ordered
variable {q : ℕ} (Rq : NativeOrderedTensorData A V B q)
  (rank : ℕ) (coords : NativeOrdered A.dimension q (V i) ≃L[ℝ] NativeE rank)
local notation "Core" => NativeCompactCore.Core A
  (fun j => NativeOrdered A.dimension q (V j)) Rq.toNativeLinearTransport
local notation "F" => NativeFiniteJets.globalFiniteJetPreInner (R := Rq) AL C g hC hΓ hCov m μ
local notation "loc" => NativeLocalizedStage.localize Rq i K β hβ hcoord hsupp

include Lift hK hKU coords in
theorem ordered_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ a : Core,
    ‖coreInsertion F (loc a).val‖ ≤ c * ‖coreInsertion F a‖ := by
  obtain ⟨c,hc,hbound⟩ := NativeBandBounds.localization_global_energy_bound
    B q Rq Lift C g hC hΓ hCov m μ i K hK hKU rank coords β hβ hcoord hsupp
  refine ⟨Real.sqrt c,Real.sqrt_nonneg _,?_⟩
  intro a
  have hl := RawAtlasScalarDescent.globalFiniteJetPreInner_inner_eq_original
    (R := Rq) Lift C g hC hΓ hCov m μ AL (loc a).val (loc a).val
  have hr := RawAtlasScalarDescent.globalFiniteJetPreInner_inner_eq_original
    (R := Rq) Lift C g hC hΓ hCov m μ AL a a
  have he := hl.symm.le.trans ((hbound a).trans_eq (congrArg (fun t : ℝ => c*t) hr))
  exact norm_from_square _ _ c (norm_nonneg _) (norm_nonneg _) hc.le
    ((coreInsertion_norm_sq F (loc a).val).le.trans
      (he.trans_eq (congrArg (fun t : ℝ => c*t) (coreInsertion_norm_sq F a).symm)))

include hK hKU coords in
theorem raw_ordered_bound (r : ℝ≥0∞) : ∃ c : ℝ, 0 ≤ c ∧ ∀ a : Core,
    ‖coreInsertion (RawStageDistribution.orderedForm Lift C g hC hΓ hCov μ Rq r m) (loc a).val‖ ≤
      c * ‖coreInsertion (RawStageDistribution.orderedForm Lift C g hC hΓ hCov μ Rq r m) a‖ := by
  obtain ⟨c,hc,hbound⟩ := NativeBandBounds.localization_global_energy_bound
    B q Rq Lift C g hC hΓ hCov m μ i K hK hKU rank coords β hβ hcoord hsupp
  let RF := RawStageDistribution.orderedForm Lift C g hC hΓ hCov μ Rq r m
  refine ⟨Real.sqrt c,Real.sqrt_nonneg _,?_⟩
  intro a
  have he : RF.inner (loc a).val (loc a).val ≤ c*RF.inner a a := by
    have hh := mul_le_mul_of_nonneg_left (hbound a) (show 0 ≤ r.toReal from ENNReal.toReal_nonneg)
    exact hh.trans_eq (by change r.toReal * (c * _) = c * (r.toReal * _); simp only [LinearMap.id_coe,id_eq]; ring)
  exact norm_from_square _ _ c (norm_nonneg _) (norm_nonneg _) hc.le
    ((coreInsertion_norm_sq RF (loc a).val).le.trans
      (he.trans_eq (congrArg (fun t : ℝ => c*t) (coreInsertion_norm_sq RF a).symm)))
end Ordered

section Target
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V)
local instance sdBase : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
local instance tBase : AddCommGroup (ActualNativeCores.Target A V B Ra H R0) := inferInstance
local notation "F" => globalExteriorFiniteJetPreInner AL C g hC hΓ hCov m μ R0 Ra R2 H
local notation "loc" => NativeTargetLocalizedStage.localize R0 Ra R2 H i K β hβ hcoord hsupp
include Lift hK hKU in
theorem target_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ a : ActualNativeCores.Target A V B Ra H R0,
    ‖coreInsertion F (loc a).val‖ ≤ c * ‖coreInsertion F a‖ := by
  obtain ⟨c,hc,hbound⟩ := NativeTargetLocalizedStage.global_energy_bound
    R0 Ra R2 H i K β hβ hcoord hsupp Lift C g hC hΓ hCov μ 1 hK hKU m
  refine ⟨Real.sqrt c,Real.sqrt_nonneg _,?_⟩
  intro a
  have hl := RawOriginalFormReadback.target_one_inner Lift AL C g hC hΓ hCov μ
    R0 Ra R2 H m (loc a).val (loc a).val
  have hr := RawOriginalFormReadback.target_one_inner Lift AL C g hC hΓ hCov μ R0 Ra R2 H m a a
  have he := hl.symm.le.trans ((hbound a).trans_eq (congrArg (fun t : ℝ => c*t) hr))
  exact norm_from_square _ _ c (norm_nonneg _) (norm_nonneg _) hc.le
    ((coreInsertion_norm_sq F (loc a).val).le.trans
      (he.trans_eq (congrArg (fun t : ℝ => c*t) (coreInsertion_norm_sq F a).symm)))

include hK hKU in
theorem raw_target_bound (r : ℝ≥0∞) : ∃ c : ℝ, 0 ≤ c ∧ ∀ a : ActualNativeCores.Target A V B Ra H R0,
    ‖coreInsertion (RawStageDistribution.targetForm Lift C g hC hΓ hCov μ R0 Ra R2 H r m) (loc a).val‖ ≤
      c * ‖coreInsertion (RawStageDistribution.targetForm Lift C g hC hΓ hCov μ R0 Ra R2 H r m) a‖ := by
  obtain ⟨c,hc,hbound⟩ := NativeTargetLocalizedStage.global_energy_bound
    R0 Ra R2 H i K β hβ hcoord hsupp Lift C g hC hΓ hCov μ r hK hKU m
  let RF := RawStageDistribution.targetForm Lift C g hC hΓ hCov μ R0 Ra R2 H r m
  refine ⟨Real.sqrt c,Real.sqrt_nonneg _,?_⟩
  intro a
  exact norm_from_square _ _ c (norm_nonneg _) (norm_nonneg _) hc.le
    ((coreInsertion_norm_sq RF (loc a).val).le.trans
      ((hbound a).trans_eq (congrArg (fun t : ℝ => c*t) (coreInsertion_norm_sq RF a).symm)))
end Target

section Composition
variable {D St X Y H : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
  [SeminormedAddCommGroup H]

theorem composition (L : D → St) (C : St → X) (J : St → Y) (U : St → H) (I : D → H)
    (o : ℝ) (ho : 0 ≤ o)
    (hL : ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ‖U (L a)‖ ≤ c * ‖I a‖)
    (hC : ∃ Fwd Rev : ℝ, 0 ≤ Fwd ∧ 0 ≤ Rev ∧ ∀ s,
      ‖C s‖ ≤ Fwd*‖J s‖ ∧ ‖J s‖ ≤ Rev*‖C s‖)
    (hJ : ∀ s, ‖J s‖ ≤ o*‖U s‖) :
    ∃ b : ℝ, ∀ a, ‖C (L a)‖ ≤ b*‖I a‖ := by
  obtain ⟨c,hc,hL⟩ := hL
  obtain ⟨Fwd,Rev,hFwd,hRev,hC⟩ := hC
  refine ⟨(Fwd*o)*c,?_⟩
  intro a
  exact ((hC (L a)).1.trans (mul_le_mul_of_nonneg_left (hJ (L a)) hFwd)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL a) ho) hFwd).trans_eq (by ring))

theorem transfer (f : D → X) (g : D → Y) (r : D → ℝ) (o : ℝ) (ho : 0 ≤ o)
    (hfg : ∀ a, ‖f a‖ ≤ o*‖g a‖)
    (hg : ∃ b : ℝ, 0 ≤ b ∧ ∀ a, ‖g a‖ ≤ b*r a) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ a, ‖f a‖ ≤ b*r a := by
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨o*b,mul_nonneg ho hb,?_⟩
  intro a
  exact (hfg a).trans ((mul_le_mul_of_nonneg_left (hg a) ho).trans_eq (mul_assoc _ _ _).symm)
end Composition

#print axioms ordered_bound
#print axioms target_bound
#print axioms raw_ordered_bound
#print axioms raw_target_bound
#print axioms composition
#print axioms transfer
end P053.OriginalNativeLocalizationBound
