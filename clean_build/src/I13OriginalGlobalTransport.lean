import I13OriginalGlobalPairing
import I13OriginalWeightedTransport

/-! Actual global section-distribution realization of the completion of the
same physical finite-jet forms. Continuity is proved on the original native
compact test stages, using only their own finite physical mass. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open Set MeasureTheory
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace I13OriginalGlobalTransport
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets NativePositiveWeights NativePhysicalWeakAction NativeSobolevInclusions
open NativeCompactTestStages I13OriginalGlobalPairing
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} (L : NativeAtlasLaws A)
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ]

section Source
variable (R1 : NativeOrderedTensorData A V B 1)
local notation "Form" => globalFiniteJetPreInner (R := R1) L C g hA hΓ hCov

theorem sourceCompleted_continuous (u : completedCore (Form 0 μ))
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    letI := actualSourceStageTopology R1 i K hK hU
    Continuous ((weakCoreAction (Form 0 μ) u).comp
      (nativeChartStage R1.toNativeLinearTransport i K).subtype) := by
  letI := actualSourceStageTopology R1 i K hK hU
  obtain ⟨D,hD,hb⟩ := global_stage_norm_bound L C g hA hΓ hCov μ R1 i K hK hU 1
  apply finiteProbe_continuous (actualSourceSeminormFamily R1 i K hK hU)
    (actualSourceStage_withSeminorms R1 i K hK hU)
    ((weakCoreAction (Form 0 μ) u).comp (nativeChartStage R1.toNativeLinearTransport i K).subtype)
    (fun a : Fin 1 → Fin A.dimension => (0, a 0))
    (‖u‖ * D) (mul_nonneg (norm_nonneg u) hD)
  intro s
  have h := hb s
  rw [one_smul, sourceStageSize_probes i K hK hU R1 s] at h
  exact (weakCoreAction_cauchySchwarz (Form 0 μ) u s.val).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg u)).trans_eq (mul_assoc _ _ _).symm)

def sourceDistributionEmbedding : completedCore (Form 0 μ) ↪ SourceNativeDistributions R1 where
  toFun u := ⟨weakCoreAction (Form 0 μ) u,
    fun i K hK hU => sourceCompleted_continuous L C g hA hΓ hCov μ R1 u i K hK hU⟩
  inj' _ _ h := weakCoreAction_injective _ (congrArg Subtype.val h)

def sourceRealization (m : ℕ) (u : completedCore (Form m μ)) : SourceNativeDistributions R1 :=
  sourceDistributionEmbedding L C g hA hΓ hCov μ R1
    (globalOrderMap L C g hA hΓ hCov μ R1 0 m (Nat.zero_le m) u)

theorem sourceRealization_core (m : ℕ) (s t : ActualNativeCores.Source A V B R1) :
    (sourceRealization L C g hA hΓ hCov μ R1 m (coreInsertion (Form m μ) s)).val t =
      ∫ p, globalJetPairingField L C g hA hΓ hCov 0 μ s t p ∂μ := by
  change weakCoreAction (Form 0 μ)
    (globalOrderMap L C g hA hΓ hCov μ R1 0 m (Nat.zero_le m) (coreInsertion (Form m μ) s)) t = _
  rw [globalOrderMap_core, weakCoreAction_core_integral]
  rfl

def sourceWeightedRealization (w : BaseWeight A) (m : ℕ)
    (u : completedCore (Form m μ)) : SourceNativeDistributions R1 :=
  sourceDistEquiv R1 w (sourceRealization L C g hA hΓ hCov μ R1 m u)

local notation "F" => sourceWeightedRealization L C g hA hΓ hCov μ R1

abbrev SourceWeightedSpace (w : BaseWeight A) (m : ℕ) := PairedGraph (F w m)

def sourceTransport (w : BaseWeight A) (m : ℕ) : completedCore (Form m μ) ≃ₗᵢ[ℝ]
    SourceWeightedSpace L C g hA hΓ hCov μ R1 w m :=
  I13OriginalWeightedTransport.graphTransport (F w m)

local notation "U" => sourceTransport L C g hA hΓ hCov μ R1
local notation "down" => globalOrderMap L C g hA hΓ hCov μ R1 0

theorem source_components (w : BaseWeight A) (m : ℕ) (u : completedCore (Form m μ)) :
    (U w m u).val.1 = u ∧ (U w m u).val.2 = F w m u := ⟨rfl,rfl⟩

theorem source_norm (w : BaseWeight A) (m : ℕ) (u : completedCore (Form m μ)) :
    ‖U w m u‖ = ‖u‖ := rfl

theorem source_reciprocal (w : BaseWeight A) (m : ℕ) (u : completedCore (Form m μ)) :
    (sourceDistEquiv R1 w).symm (U w m u).val.2 =
      sourceRealization L C g hA hΓ hCov μ R1 m u :=
  (sourceDistEquiv R1 w).symm_apply_apply _

theorem source_inverse (w : BaseWeight A) (m : ℕ)
    (p : SourceWeightedSpace L C g hA hΓ hCov μ R1 w m) :
    (U w m).symm p = p.val.1 := rfl

theorem source_left_inverse (w : BaseWeight A) (m : ℕ) (u : completedCore (Form m μ)) :
    (U w m).symm (U w m u) = u := (U w m).symm_apply_apply u

theorem source_right_inverse (w : BaseWeight A) (m : ℕ)
    (p : SourceWeightedSpace L C g hA hΓ hCov μ R1 w m) :
    U w m ((U w m).symm p) = p := (U w m).apply_symm_apply p

theorem source_stage_continuous (w : BaseWeight A) (m : ℕ) (u : completedCore (Form m μ))
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    letI := actualSourceStageTopology R1 i K hK hU
    Continuous ((U w m u).val.2.val.comp (nativeChartStage R1.toNativeLinearTransport i K).subtype) :=
  ((U w m u).val.2).property i K hK hU

theorem source_second_add_test (w : BaseWeight A) (m : ℕ) (u v : completedCore (Form m μ))
    (t : ActualNativeCores.Source A V B R1) :
    (U w m (u+v)).val.2.val t = (U w m u).val.2.val t + (U w m v).val.2.val t := by
  change inner ℝ (down m (Nat.zero_le m) (u+v)) _ =
    inner ℝ (down m (Nat.zero_le m) u) _ + inner ℝ (down m (Nat.zero_le m) v) _
  rw [map_add, inner_add_left]

theorem source_second_smul_test (w : BaseWeight A) (m : ℕ) (c : ℝ)
    (u : completedCore (Form m μ)) (t : ActualNativeCores.Source A V B R1) :
    (U w m (c • u)).val.2.val t = c * (U w m u).val.2.val t := by
  change inner ℝ (down m (Nat.zero_le m) (c • u)) _ = c * inner ℝ (down m (Nat.zero_le m) u) _
  simp only [map_smul, RingHom.id_apply]
  exact real_inner_smul_left _ _ _

theorem source_core_weight (w : BaseWeight A) (m : ℕ) (s : ActualNativeCores.Source A V B R1) :
    (U w m (coreInsertion (Form m μ) s)).val.2 =
      sourceRealization L C g hA hΓ hCov μ R1 m
        (coreInsertion (Form m μ) (coreEquiv R1.toNativeLinearTransport w s)) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro t
  change (sourceRealization L C g hA hΓ hCov μ R1 m (coreInsertion (Form m μ) s)).val
      (coreEquiv R1.toNativeLinearTransport w t) =
    (sourceRealization L C g hA hΓ hCov μ R1 m
      (coreInsertion (Form m μ) (coreEquiv R1.toNativeLinearTransport w s))).val t
  rw [sourceRealization_core, sourceRealization_core]
  exact congrArg (fun f : M → ℝ => ∫ p, f p ∂μ)
    (global_zero_field_weight_transfer L C g hA hΓ hCov μ R1 w s t).symm

end Source

section Target
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V)
local notation "T" => ActualNativeCores.Target A V B Ra H R0
local notation "GForm" => globalExteriorFiniteJetPreInner L C g hA hΓ hCov
local notation "SForm" => globalFiniteJetPreInner (R := R0) L C g hA hΓ hCov 0 μ
local notation "DForm" => globalFiniteJetPreInner (R := R2) L C g hA hΓ hCov 0 μ

local instance selfDualBaseAddComm : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) :=
  inferInstance

local instance targetTestAddComm (i : A.Chart) (K : Set A.Model) :
    AddCommGroup (actualTargetTestStage R0 Ra H i K) := inferInstance

theorem targetStage_norm_split (i : A.Chart) (K : Set A.Model)
    (s : actualTargetTestStage R0 Ra H i K) :
    ‖coreInsertion (GForm 0 μ R0 Ra R2 H) (targetStageInsertion R0 Ra H i K s)‖ ≤
      ‖coreInsertion SForm s.1.val‖ +
      ‖coreInsertion DForm ((Real.sqrt 2)⁻¹ • (selfDualStageToOrdered Ra R2 H i K s.2).val)‖ := by
  let z := (selfDualStageToOrdered Ra R2 H i K s.2).val
  have hx := coreInsertion_norm_sq SForm s.1.val
  have hy := coreInsertion_norm_sq DForm ((Real.sqrt 2)⁻¹ • z)
  change ‖coreInsertion DForm ((Real.sqrt 2)⁻¹ • z)‖^2 =
    (DForm).inner ((Real.sqrt 2)⁻¹ • z) ((Real.sqrt 2)⁻¹ • z) at hy
  rw [preInner_smul_self (DForm) (Real.sqrt 2)⁻¹ z,
    inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hy
  have hz := coreInsertion_norm_sq (GForm 0 μ R0 Ra R2 H) (targetStageInsertion R0 Ra H i K s)
  change ‖coreInsertion (GForm 0 μ R0 Ra R2 H) (targetStageInsertion R0 Ra H i K s)‖^2 =
    (SForm).inner s.1.val s.1.val + (1/2 : ℝ) * (DForm).inner z z at hz
  have hn1 := norm_nonneg (coreInsertion SForm s.1.val)
  have hn2 := norm_nonneg (coreInsertion DForm ((Real.sqrt 2)⁻¹ • z))
  have hn := norm_nonneg (coreInsertion (GForm 0 μ R0 Ra R2 H) (targetStageInsertion R0 Ra H i K s))
  change _ ≤ ‖coreInsertion SForm s.1.val‖ + ‖coreInsertion DForm ((Real.sqrt 2)⁻¹ • z)‖
  nlinarith [mul_nonneg hn1 hn2]

theorem targetCompleted_continuous (u : completedCore (GForm 0 μ R0 Ra R2 H))
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
    Continuous ((weakCoreAction (GForm 0 μ R0 Ra R2 H) u).comp
      (targetStageInsertion R0 Ra H i K)) := by
  letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
  obtain ⟨D,hD,hb⟩ := global_stage_norm_bound L C g hA hΓ hCov μ R0 i K hK hU 1
  obtain ⟨E,hE,he⟩ := global_stage_norm_bound L C g hA hΓ hCov μ R2 i K hK hU (Real.sqrt 2)⁻¹
  apply finiteProbe_continuous (actualTargetSeminormFamily R0 Ra R2 H i K hK hU)
    (actualTargetStage_withSeminorms R0 Ra R2 H i K hK hU)
    ((weakCoreAction (GForm 0 μ R0 Ra R2 H) u).comp (targetStageInsertion R0 Ra H i K))
    (fun a => (0, a)) (‖u‖ * max D E)
    (mul_nonneg (norm_nonneg u) (hD.trans (le_max_left D E)))
  intro s
  have hs := hb s.1
  rw [one_smul] at hs
  have ht := he (selfDualStageToOrdered Ra R2 H i K s.2)
  have h1 := hs.trans (mul_le_mul_of_nonneg_right (le_max_left D E) (stageSize_nonneg R0 i K hK hU 1 s.1))
  have h2 := ht.trans (mul_le_mul_of_nonneg_right (le_max_right D E)
    (stageSize_nonneg R2 i K hK hU (Real.sqrt 2)⁻¹ (selfDualStageToOrdered Ra R2 H i K s.2)))
  have hz := (targetStage_norm_split L C g hA hΓ hCov μ R0 Ra R2 H i K s).trans (add_le_add h1 h2)
  rw [← mul_add, scalarStageSize_probes i K hK hU R0 Ra R2 H s,
    sdStageSize_probes i K hK hU R0 Ra R2 H s] at hz
  rw [Fintype.sum_sum_type, Fintype.sum_unique, mul_assoc]
  exact (weakCoreAction_cauchySchwarz (GForm 0 μ R0 Ra R2 H) u
    (targetStageInsertion R0 Ra H i K s)).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg u))

def targetDistributionEmbedding : completedCore (GForm 0 μ R0 Ra R2 H) ↪
    TargetNativeDistributions R0 Ra R2 H where
  toFun u := ⟨weakCoreAction (GForm 0 μ R0 Ra R2 H) u,
    fun i K hK hU => targetCompleted_continuous L C g hA hΓ hCov μ R0 Ra R2 H u i K hK hU⟩
  inj' _ _ h := weakCoreAction_injective _ (congrArg Subtype.val h)

def targetRealization (m : ℕ) (u : completedCore (GForm m μ R0 Ra R2 H)) :
    TargetNativeDistributions R0 Ra R2 H :=
  targetDistributionEmbedding L C g hA hΓ hCov μ R0 Ra R2 H
    (globalTargetOrderMap L C g hA hΓ hCov μ R0 Ra R2 H 0 m (Nat.zero_le m) u)

theorem targetRealization_core (m : ℕ) (s t : T) :
    (targetRealization L C g hA hΓ hCov μ R0 Ra R2 H m
      (coreInsertion (GForm m μ R0 Ra R2 H) s)).val t =
    (GForm 0 μ R0 Ra R2 H).inner s t := by
  change weakCoreAction (GForm 0 μ R0 Ra R2 H)
    (globalTargetOrderMap L C g hA hΓ hCov μ R0 Ra R2 H 0 m (Nat.zero_le m)
      (coreInsertion (GForm m μ R0 Ra R2 H) s)) t = _
  rw [globalTargetOrderMap_core, weakCoreAction_core_integral]

def targetWeightedRealization (w : BaseWeight A) (m : ℕ)
    (u : completedCore (GForm m μ R0 Ra R2 H)) : TargetNativeDistributions R0 Ra R2 H :=
  targetDistEquiv R0 Ra R2 H w (targetRealization L C g hA hΓ hCov μ R0 Ra R2 H m u)

local notation "F" => targetWeightedRealization L C g hA hΓ hCov μ R0 Ra R2 H

abbrev TargetWeightedSpace (w : BaseWeight A) (m : ℕ) := PairedGraph (F w m)

def targetTransport (w : BaseWeight A) (m : ℕ) : completedCore (GForm m μ R0 Ra R2 H) ≃ₗᵢ[ℝ]
    TargetWeightedSpace L C g hA hΓ hCov μ R0 Ra R2 H w m :=
  I13OriginalWeightedTransport.graphTransport (F w m)

local notation "U" => targetTransport L C g hA hΓ hCov μ R0 Ra R2 H
local notation "down" => globalTargetOrderMap L C g hA hΓ hCov μ R0 Ra R2 H 0

theorem target_components (w : BaseWeight A) (m : ℕ)
    (u : completedCore (GForm m μ R0 Ra R2 H)) :
    (U w m u).val.1 = u ∧ (U w m u).val.2 = F w m u := ⟨rfl,rfl⟩

theorem target_norm (w : BaseWeight A) (m : ℕ)
    (u : completedCore (GForm m μ R0 Ra R2 H)) : ‖U w m u‖ = ‖u‖ := rfl

theorem target_reciprocal (w : BaseWeight A) (m : ℕ)
    (u : completedCore (GForm m μ R0 Ra R2 H)) :
    (targetDistEquiv R0 Ra R2 H w).symm (U w m u).val.2 =
      targetRealization L C g hA hΓ hCov μ R0 Ra R2 H m u :=
  (targetDistEquiv R0 Ra R2 H w).symm_apply_apply _

theorem target_inverse (w : BaseWeight A) (m : ℕ)
    (p : TargetWeightedSpace L C g hA hΓ hCov μ R0 Ra R2 H w m) :
    (U w m).symm p = p.val.1 := rfl

theorem target_left_inverse (w : BaseWeight A) (m : ℕ)
    (u : completedCore (GForm m μ R0 Ra R2 H)) :
    (U w m).symm (U w m u) = u := (U w m).symm_apply_apply u

theorem target_right_inverse (w : BaseWeight A) (m : ℕ)
    (p : TargetWeightedSpace L C g hA hΓ hCov μ R0 Ra R2 H w m) :
    U w m ((U w m).symm p) = p := (U w m).apply_symm_apply p

theorem target_stage_continuous (w : BaseWeight A) (m : ℕ)
    (u : completedCore (GForm m μ R0 Ra R2 H))
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
    Continuous ((U w m u).val.2.val.comp (targetStageInsertion R0 Ra H i K)) :=
  ((U w m u).val.2).property i K hK hU

theorem target_second_add_test (w : BaseWeight A) (m : ℕ)
    (u v : completedCore (GForm m μ R0 Ra R2 H)) (t : T) :
    (U w m (u+v)).val.2.val t = (U w m u).val.2.val t + (U w m v).val.2.val t := by
  change inner ℝ (down m (Nat.zero_le m) (u+v)) _ =
    inner ℝ (down m (Nat.zero_le m) u) _ + inner ℝ (down m (Nat.zero_le m) v) _
  rw [map_add, inner_add_left]

theorem target_second_smul_test (w : BaseWeight A) (m : ℕ) (c : ℝ)
    (u : completedCore (GForm m μ R0 Ra R2 H)) (t : T) :
    (U w m (c • u)).val.2.val t = c * (U w m u).val.2.val t := by
  change inner ℝ (down m (Nat.zero_le m) (c • u)) _ = c * inner ℝ (down m (Nat.zero_le m) u) _
  simp only [map_smul, RingHom.id_apply]
  exact real_inner_smul_left _ _ _

theorem global_genuine_pairing_weight_transfer (w : BaseWeight A) (s t : T) :
    (GForm 0 μ R0 Ra R2 H).inner (targetEquiv R0 Ra H w s) t =
      (GForm 0 μ R0 Ra R2 H).inner s (targetEquiv R0 Ra H w t) := by
  change (SForm).inner (coreEquiv R0.toNativeLinearTransport w s.1) t.1 + (1/2 : ℝ) *
    (DForm).inner (alternatingCoreToOrdered Ra R2 ((sdEquiv Ra H w s.2).val))
      (alternatingCoreToOrdered Ra R2 t.2.val) =
    (SForm).inner s.1 (coreEquiv R0.toNativeLinearTransport w t.1) + (1/2 : ℝ) *
    (DForm).inner (alternatingCoreToOrdered Ra R2 s.2.val)
      (alternatingCoreToOrdered Ra R2 ((sdEquiv Ra H w t.2).val))
  rw [I13OriginalPhysicalPairing.alternating_ordered_weight,
    I13OriginalPhysicalPairing.alternating_ordered_weight,
    global_zero_pairing_weight_transfer L C g hA hΓ hCov μ R0 w,
    global_zero_pairing_weight_transfer L C g hA hΓ hCov μ R2 w]

theorem target_core_weight (w : BaseWeight A) (m : ℕ) (s : T) :
    (U w m (coreInsertion (GForm m μ R0 Ra R2 H) s)).val.2 =
      targetRealization L C g hA hΓ hCov μ R0 Ra R2 H m
        (coreInsertion (GForm m μ R0 Ra R2 H) (targetEquiv R0 Ra H w s)) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro t
  change (targetRealization L C g hA hΓ hCov μ R0 Ra R2 H m
      (coreInsertion (GForm m μ R0 Ra R2 H) s)).val (targetEquiv R0 Ra H w t) =
    (targetRealization L C g hA hΓ hCov μ R0 Ra R2 H m
      (coreInsertion (GForm m μ R0 Ra R2 H) (targetEquiv R0 Ra H w s))).val t
  rw [targetRealization_core, targetRealization_core]
  exact (global_genuine_pairing_weight_transfer L C g hA hΓ hCov μ R0 Ra R2 H w s t).symm

end Target

end I13OriginalGlobalTransport
end KnotHolonomy.ContractRevision20261117.SourceForward0306
