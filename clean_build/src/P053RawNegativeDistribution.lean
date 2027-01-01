import P053RawStageAllOrders

/-! Every negative Sobolev functional acts continuously on the original
native compact-test stages. The proof uses only the actual finite-order
coefficient seminorm bound and the operator norm of the strong dual. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets NativePhysicalWeakAction NativeCompactTestStages NativePositiveWeights
namespace P053.RawNegativeDistribution
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V}
  (L : P053.RawAtlasScalarDescent.LiftComplete A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (mu : Measure M) [IsFiniteMeasureOnCompacts mu] (r : ℝ≥0∞)

section Source
variable (R1 : NativeOrderedTensorData A V B 1)
local notation "FS" => RawStageDistribution.orderedForm L C g hC hΓ hCov mu R1 r
local instance sBase : AddCommGroup (ActualNativeCores.Source A V B R1) := inferInstance
local instance stBase (i : A.Chart) (K : Set A.Model) :
    AddCommGroup (nativeChartStage R1.toNativeLinearTransport i K) := inferInstance

private theorem source_coefficient_probes (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hU : K ⊆ A.domain i) (m : ℕ)
    (s : nativeChartStage R1.toNativeLinearTransport i K) :
    RawStageAllOrders.coefficientSize R1 i K hK hU 1 m s =
      ∑ a : Fin 1 → Fin A.dimension, actualSourceSeminormFamily R1 i K hK hU (m,a 0) s := by
  apply Finset.sum_congr rfl
  intro a _
  have hv : (fun j : Fin 1 => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) =
      (fun _ : Fin 1 => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a 0)) :=
    funext (fun j => congrArg (fun k => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a k))
      (Subsingleton.elim j 0))
  exact congrArg (fun v : Fin 1 → A.Model => compactJetSeminorm (r := 3) hK m
    (nativeCoefficientStageLinearMap R1 i v 1 K hK hU s)) hv

theorem source_continuous (m : ℕ) (T : StrongDual ℝ (completedCore (FS m)))
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    letI := actualSourceStageTopology R1 i K hK hU
    Continuous ((T.toLinearMap.comp (coreInsertion (FS m))).comp
      (nativeChartStage R1.toNativeLinearTransport i K).subtype) := by
  letI := actualSourceStageTopology R1 i K hK hU
  obtain ⟨D,hD,hb⟩ := RawStageAllOrders.ordered_stage_norm_bound R1 i K hK hU 1 m C g hC hΓ L hCov mu r
  apply finiteProbe_continuous (actualSourceSeminormFamily R1 i K hK hU)
    (actualSourceStage_withSeminorms R1 i K hK hU)
    ((T.toLinearMap.comp (coreInsertion (FS m))).comp
      (nativeChartStage R1.toNativeLinearTransport i K).subtype)
    (fun a : Fin 1 → Fin A.dimension => (m,a 0))
    (‖T‖*D) (mul_nonneg (norm_nonneg T) hD)
  intro s
  have h := hb s
  rw [one_smul,source_coefficient_probes R1 i K hK hU m s] at h
  exact (T.le_opNorm (coreInsertion (FS m) s.val)).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg T)).trans_eq (mul_assoc _ _ _).symm)

def source (m : ℕ) (T : StrongDual ℝ (completedCore (FS m))) : SourceNativeDistributions R1 :=
  ⟨T.toLinearMap.comp (coreInsertion (FS m)), source_continuous L C g hC hΓ hCov mu r R1 m T⟩

theorem source_read (m : ℕ) (T : StrongDual ℝ (completedCore (FS m)))
    (a : ActualNativeCores.Source A V B R1) :
    (source L C g hC hΓ hCov mu r R1 m T).val a = T (coreInsertion (FS m) a) := rfl
end Source

section Target
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V)
local instance sdBase : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
local instance tBase : AddCommGroup (ActualNativeCores.Target A V B Ra H R0) := inferInstance
local instance ttBase (i : A.Chart) (K : Set A.Model) :
    AddCommGroup (actualTargetTestStage R0 Ra H i K) := inferInstance
local notation "F0" => RawStageDistribution.orderedForm L C g hC hΓ hCov mu R0 r
local notation "F2" => RawStageDistribution.orderedForm L C g hC hΓ hCov mu R2 r
local notation "FT" => RawStageDistribution.targetForm L C g hC hΓ hCov mu R0 Ra R2 H r

theorem target_norm_split (m : ℕ) (i : A.Chart) (K : Set A.Model)
    (s : actualTargetTestStage R0 Ra H i K) :
    ‖coreInsertion (FT m) (targetStageInsertion R0 Ra H i K s)‖ ≤
      ‖coreInsertion (F0 m) s.1.val‖ +
      ‖coreInsertion (F2 m) ((Real.sqrt 2)⁻¹ • (selfDualStageToOrdered Ra R2 H i K s.2).val)‖ := by
  let z := (selfDualStageToOrdered Ra R2 H i K s.2).val
  have hx := coreInsertion_norm_sq (F0 m) s.1.val
  have hy := coreInsertion_norm_sq (F2 m) ((Real.sqrt 2)⁻¹ • z)
  change ‖coreInsertion (F2 m) ((Real.sqrt 2)⁻¹ • z)‖^2 =
    (F2 m).inner ((Real.sqrt 2)⁻¹ • z) ((Real.sqrt 2)⁻¹ • z) at hy
  rw [preInner_smul_self (F2 m) (Real.sqrt 2)⁻¹ z,inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hy
  have hz := coreInsertion_norm_sq (FT m) (targetStageInsertion R0 Ra H i K s)
  change ‖coreInsertion (FT m) (targetStageInsertion R0 Ra H i K s)‖^2 =
    (F0 m).inner s.1.val s.1.val + (1/2:ℝ)*(F2 m).inner z z at hz
  have hn1 := norm_nonneg (coreInsertion (F0 m) s.1.val)
  have hn2 := norm_nonneg (coreInsertion (F2 m) ((Real.sqrt 2)⁻¹ • z))
  have hn := norm_nonneg (coreInsertion (FT m) (targetStageInsertion R0 Ra H i K s))
  change _ ≤ ‖coreInsertion (F0 m) s.1.val‖ + ‖coreInsertion (F2 m) ((Real.sqrt 2)⁻¹ • z)‖
  nlinarith [mul_nonneg hn1 hn2]

private theorem scalar_coefficient_probes (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hU : K ⊆ A.domain i) (m : ℕ)
    (s : actualTargetTestStage R0 Ra H i K) :
    RawStageAllOrders.coefficientSize R0 i K hK hU 1 m s.1 =
      actualTargetSeminormFamily R0 Ra R2 H i K hK hU (m,Sum.inl ()) s := by
  simp only [RawStageAllOrders.coefficientSize,Fintype.sum_unique]
  exact congrArg (fun v : Fin 0 → A.Model => compactJetSeminorm (r := 3) hK m
    (nativeCoefficientStageLinearMap R0 i v 1 K hK hU s.1))
    (show (fun j : Fin 0 => EuclideanSpace.basisFun (Fin A.dimension) ℝ
      ((default : Fin 0 → Fin A.dimension) j)) = Fin.elim0 from funext (fun j => Fin.elim0 j))

private theorem sd_coefficient_probes (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hU : K ⊆ A.domain i) (m : ℕ)
    (s : actualTargetTestStage R0 Ra H i K) :
    RawStageAllOrders.coefficientSize R2 i K hK hU (Real.sqrt 2)⁻¹ m
      (selfDualStageToOrdered Ra R2 H i K s.2) =
      ∑ a : Fin 2 → Fin A.dimension,
        actualTargetSeminormFamily R0 Ra R2 H i K hK hU (m,Sum.inr a) s := rfl

theorem target_continuous (m : ℕ) (T : StrongDual ℝ (completedCore (FT m)))
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
    Continuous ((T.toLinearMap.comp (coreInsertion (FT m))).comp (targetStageInsertion R0 Ra H i K)) := by
  letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
  obtain ⟨D,hD,hb⟩ := RawStageAllOrders.ordered_stage_norm_bound R0 i K hK hU 1 m C g hC hΓ L hCov mu r
  obtain ⟨E,hE,he⟩ := RawStageAllOrders.ordered_stage_norm_bound R2 i K hK hU (Real.sqrt 2)⁻¹ m C g hC hΓ L hCov mu r
  apply finiteProbe_continuous (actualTargetSeminormFamily R0 Ra R2 H i K hK hU)
    (actualTargetStage_withSeminorms R0 Ra R2 H i K hK hU)
    ((T.toLinearMap.comp (coreInsertion (FT m))).comp (targetStageInsertion R0 Ra H i K))
    (fun a => (m,a)) (‖T‖*max D E)
    (mul_nonneg (norm_nonneg T) (hD.trans (le_max_left D E)))
  intro s
  have hs := hb s.1
  rw [one_smul] at hs
  have ht := he (selfDualStageToOrdered Ra R2 H i K s.2)
  have h1 := hs.trans (mul_le_mul_of_nonneg_right (le_max_left D E)
    (RawStageAllOrders.coefficientSize_nonneg R0 i K hK hU 1 m s.1))
  have h2 := ht.trans (mul_le_mul_of_nonneg_right (le_max_right D E)
    (RawStageAllOrders.coefficientSize_nonneg R2 i K hK hU (Real.sqrt 2)⁻¹ m
      (selfDualStageToOrdered Ra R2 H i K s.2)))
  have hz := (target_norm_split L C g hC hΓ hCov mu r R0 Ra R2 H m i K s).trans (add_le_add h1 h2)
  rw [← mul_add,scalar_coefficient_probes R0 Ra R2 H i K hK hU m s,
    sd_coefficient_probes R0 Ra R2 H i K hK hU m s] at hz
  rw [Fintype.sum_sum_type,Fintype.sum_unique,mul_assoc]
  exact (T.le_opNorm (coreInsertion (FT m) (targetStageInsertion R0 Ra H i K s))).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg T))

def target (m : ℕ) (T : StrongDual ℝ (completedCore (FT m))) : TargetNativeDistributions R0 Ra R2 H :=
  ⟨T.toLinearMap.comp (coreInsertion (FT m)), target_continuous L C g hC hΓ hCov mu r R0 Ra R2 H m T⟩

theorem target_read (m : ℕ) (T : StrongDual ℝ (completedCore (FT m)))
    (a : ActualNativeCores.Target A V B Ra H R0) :
    (target L C g hC hΓ hCov mu r R0 Ra R2 H m T).val a = T (coreInsertion (FT m) a) := rfl
end Target
#print axioms source_continuous
#print axioms source_read
#print axioms target_continuous
#print axioms target_read
end P053.RawNegativeDistribution
