import P053E28GenuineTarget
import P053NativeLocalizedStage
import P053NativeBandBounds
import P053NativeBandStages
import P053RawStageDistribution

/-! Actual raw scalar plus genuine self-dual localization on one original
compact chart stage, with a same-order bound derived from all native jets. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ContDiff ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion
namespace P053.NativeTargetLocalizedStage
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V}
  (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
  (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
local notation "Core" => ActualNativeCores.Target A V B Ra H R0
local instance : AddCommGroup Core := inferInstance
local instance (i : A.Chart) (K : Set A.Model) :
    AddCommGroup (P038.TargetChartCore.Stage R0 Ra R2 H i K) :=
  P038.StageInstances.targetAddGroup R0 Ra R2 H i K
local instance (i : A.Chart) (K : Set A.Model) :
    Module ℝ (P038.TargetChartCore.Stage R0 Ra R2 H i K) :=
  P038.StageInstances.targetModule R0 Ra R2 H i K
variable (i : A.Chart) (K : Set A.Model) (rho : M → ℝ)
  (hrho : ∀ j, ContDiffOn ℝ ∞ (fun z => rho (A.projection j z)) (A.domain j))
  (hcoord : ∀ z ∈ A.domain i, z ∉ K → rho (A.projection i z) = 0)
  (hsupp : tsupport rho ⊆ A.projection i '' K)

def localize : Core →ₗ[ℝ] P038.TargetChartCore.Stage R0 Ra R2 H i K :=
  (P053E28.nativeTargetScalar A V B Ra H R0 rho hrho).codRestrict
    (P038.TargetChartCore.Stage R0 Ra R2 H i K) (fun a =>
      ⟨(NativeLocalizedStage.localize R0 i K rho hrho hcoord hsupp a.1).property,
       (NativeLocalizedStage.localize R2 i K rho hrho hcoord hsupp
         (P038.TargetChartCore.orderedPart Ra R2 H a.2)).property⟩)

 theorem localize_scalar (a : Core) :
    P038.TargetChartCore.scalarStage R0 Ra R2 H i K
      (localize R0 Ra R2 H i K rho hrho hcoord hsupp a) =
      NativeLocalizedStage.localize R0 i K rho hrho hcoord hsupp a.1 := rfl
 theorem localize_tensor (a : Core) :
    P038.TargetChartCore.tensorStage R0 Ra R2 H i K
      (localize R0 Ra R2 H i K rho hrho hcoord hsupp a) =
      NativeLocalizedStage.localize R2 i K rho hrho hcoord hsupp
        (P038.TargetChartCore.orderedPart Ra R2 H a.2) := rfl

variable [MeasurableSpace M] [BorelSpace M]
  (Lift : RawAtlasScalarDescent.LiftComplete A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ j, ContDiffOn ℝ ∞ (C.coefficient j) (A.domain j))
  (hΓ : ∀ j, ContDiffOn ℝ ∞ (C.christoffel j) (A.domain j))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (scale : ℝ≥0∞)
local notation "Raw0" m => RawAtlasScalarDescent.globalFiniteJetPreInner
  (R := R0) Lift C g hC hΓ hCov m μ
local notation "Raw2" m => RawAtlasScalarDescent.globalFiniteJetPreInner
  (R := R2) Lift C g hC hΓ hCov m μ
local notation "F0" m => RawStageDistribution.orderedForm Lift C g hC hΓ hCov μ R0 scale m
local notation "F2" m => RawStageDistribution.orderedForm Lift C g hC hΓ hCov μ R2 scale m
local notation "FT" m => RawStageDistribution.targetForm Lift C g hC hΓ hCov μ R0 Ra R2 H scale m
local notation "loc" => localize R0 Ra R2 H i K rho hrho hcoord hsupp

 theorem global_energy_bound (hK : IsCompact K) (hKU : K ⊆ A.domain i) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : Core, (FT m).inner (loc a).val (loc a).val ≤ c*(FT m).inner a a := by
  obtain ⟨c0,hc0,hb0⟩ := NativeBandBounds.localization_global_energy_bound B 0 R0 Lift C g hC hΓ hCov m μ
    i K hK hKU (NativeBandStages.rank (V := V) A 0 i) (NativeBandStages.coordinates A B 0 i)
    rho hrho hcoord hsupp
  obtain ⟨c2,hc2,hb2⟩ := NativeBandBounds.localization_global_energy_bound B 2 R2 Lift C g hC hΓ hCov m μ
    i K hK hKU (NativeBandStages.rank (V := V) A 2 i) (NativeBandStages.coordinates A B 2 i)
    rho hrho hcoord hsupp
  let c := max c0 c2
  refine ⟨c,hc0.trans_le (le_max_left _ _),?_⟩
  intro a
  let b := P038.TargetChartCore.orderedPart Ra R2 H a.2
  have hb0' := mul_le_mul_of_nonneg_left (hb0 a.1) (ENNReal.toReal_nonneg (a := scale))
  have hb2' := mul_le_mul_of_nonneg_left (hb2 b) (ENNReal.toReal_nonneg (a := scale))
  have h0 : 0 ≤ (F0 m).inner a.1 a.1 := by
    exact (F0 m).re_inner_nonneg _
  have h2 : 0 ≤ (F2 m).inner b b := by
    exact (F2 m).re_inner_nonneg _
  change (F0 m).inner (loc a).val.1 (loc a).val.1 +
    (1/2 : ℝ)*(F2 m).inner
      (P038.TargetChartCore.orderedPart Ra R2 H (loc a).val.2)
      (P038.TargetChartCore.orderedPart Ra R2 H (loc a).val.2) ≤
    c*((F0 m).inner a.1 a.1+(1/2 : ℝ)*(F2 m).inner b b)
  have hs0 : (F0 m).inner (loc a).val.1 (loc a).val.1 ≤ c0*(F0 m).inner a.1 a.1 := by
    change scale.toReal * (Raw0 m).inner
      (NativeLocalizedStage.localize R0 i K rho hrho hcoord hsupp a.1).val
      (NativeLocalizedStage.localize R0 i K rho hrho hcoord hsupp a.1).val ≤
        c0 * (scale.toReal * (Raw0 m).inner a.1 a.1)
    exact hb0'.trans_eq (mul_left_comm _ _ _)
  have hs2 : (F2 m).inner
      (P038.TargetChartCore.orderedPart Ra R2 H (loc a).val.2)
      (P038.TargetChartCore.orderedPart Ra R2 H (loc a).val.2) ≤ c2*(F2 m).inner b b := by
    change scale.toReal * (Raw2 m).inner
      (NativeLocalizedStage.localize R2 i K rho hrho hcoord hsupp b).val
      (NativeLocalizedStage.localize R2 i K rho hrho hcoord hsupp b).val ≤
        c2 * (scale.toReal * (Raw2 m).inner b b)
    exact hb2'.trans_eq (mul_left_comm _ _ _)
  have hmax0 := mul_le_mul_of_nonneg_right (le_max_left c0 c2) h0
  have hmax2 := mul_le_mul_of_nonneg_right (le_max_right c0 c2) h2
  calc
    _ ≤ c0 * (F0 m).inner a.1 a.1 + (1/2 : ℝ) * (c2 * (F2 m).inner b b) :=
      add_le_add hs0 (mul_le_mul_of_nonneg_left hs2 (by norm_num))
    _ ≤ (max c0 c2) * (F0 m).inner a.1 a.1 +
        (1/2 : ℝ) * ((max c0 c2) * (F2 m).inner b b) :=
      add_le_add hmax0 (mul_le_mul_of_nonneg_left hmax2 (by norm_num))
    _ = _ := by dsimp [c]; ring

#print axioms localize
#print axioms global_energy_bound
end P053.NativeTargetLocalizedStage
