import I13OriginalPhysicalPairing
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02GlobalExteriorCompletionConsumer

/-! Same-measure global Sobolev preparation. Every integral below is over
the supplied original physical measure on the same carrier. Compactness is
used only for the support of one actual native test stage. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace I13OriginalGlobalPairing
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets NativePositiveWeights NativePhysicalWeakAction NativeSobolevInclusions
open NativeCompactTestStages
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

section Ordered
variable {q : ℕ} (R : NativeOrderedTensorData A V B q)
local notation "Core" => NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport
local notation "F" => globalJetPairingField (R := R) L C g hA hΓ hCov 0 μ
local notation "Form" => globalFiniteJetPreInner (R := R) L C g hA hΓ hCov

theorem global_zero_field_weight_transfer (w : BaseWeight A) (s t : Core) :
    F (coreEquiv R.toNativeLinearTransport w s) t =
      F s (coreEquiv R.toNativeLinearTransport w t) := by
  funext p
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  rw [globalJetPairingField_read, globalJetPairingField_read]
  · exact I13OriginalPhysicalPairing.zero_jet_weight_transfer R C g w s t i x
  all_goals exact hx

theorem global_zero_pairing_weight_transfer (w : BaseWeight A) (s t : Core) :
    (Form 0 μ).inner (coreEquiv R.toNativeLinearTransport w s) t =
      (Form 0 μ).inner s (coreEquiv R.toNativeLinearTransport w t) := by
  change (∫ p, F (coreEquiv R.toNativeLinearTransport w s) t p ∂μ) =
    ∫ p, F s (coreEquiv R.toNativeLinearTransport w t) p ∂μ
  rw [global_zero_field_weight_transfer L C g hA hΓ hCov μ R w s t]

theorem global_pairing_order_mono (m n : ℕ) (hmn : m ≤ n) (s : Core) :
    (Form m μ).inner s s ≤ (Form n μ).inner s s := by
  apply integral_mono
    (globalJetPairingField_spec L C g hA hΓ hCov m μ s s).2.2.1
    (globalJetPairingField_spec L C g hA hΓ hCov n μ s s).2.2.1
  intro p
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  rw [globalJetPairingField_read L C g hA hΓ hCov m μ s s i x hx,
    globalJetPairingField_read L C g hA hΓ hCov n μ s s i x hx,
    nativeJetPairing_self_eq_energy C g s m i x hx,
    nativeJetPairing_self_eq_energy C g s n i x hx]
  exact nativeJetEnergy_order_mono C g s m n hmn i x

/-- Existing quotient/completion descent is reused on the literal global
forms, with its monotonicity proved by integration above. -/
def globalOrderMap (m n : ℕ) (hmn : m ≤ n) :
    completedCore (Form n μ) →L[ℝ] completedCore (Form m μ) :=
  completionOrderMap (Form m μ) (Form n μ)
    (global_pairing_order_mono L C g hA hΓ hCov μ R m n hmn)

theorem globalOrderMap_core (m n : ℕ) (hmn : m ≤ n) (s : Core) :
    globalOrderMap L C g hA hΓ hCov μ R m n hmn (coreInsertion (Form n μ) s) =
      coreInsertion (Form m μ) s := completionOrderMap_core _ _ _ s

theorem globalOrderMap_contraction (m n : ℕ) (hmn : m ≤ n)
    (u : completedCore (Form n μ)) :
    ‖globalOrderMap L C g hA hΓ hCov μ R m n hmn u‖ ≤ ‖u‖ :=
  completionOrderMap_contraction _ _ _ u

theorem global_zero_stage_support (i : A.Chart) (K : Set A.Model) (c : ℝ)
    (s : nativeChartStage R.toNativeLinearTransport i K) (p : M)
    (hp : p ∉ A.projection i '' K) : F (c • s.val) (c • s.val) p = 0 := by
  obtain ⟨j,y,hy,rfl⟩ := A.covers p
  rw [globalJetPairingField_read L C g hA hΓ hCov 0 μ _ _ j y hy]
  simp only [nativeJetPairing, Nat.zero_add, Finset.sum_range_one,
    orderedCovariantTensorJet_zero]
  change nativeOrderedPairing g j y (c • s.val.val j y) (c • s.val.val j y) = 0
  rw [s.property.2 j y hy hp, smul_zero]
  simp [nativeOrderedPairing]

/-- The global test norm is controlled by the original finite family of
native coefficient seminorms. Only μ of the actual compact stage support
is used, never finiteness of the whole carrier or a global weight bound. -/
theorem global_stage_norm_bound (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hU : K ⊆ A.domain i) (c : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : nativeChartStage R.toNativeLinearTransport i K,
      ‖coreInsertion (Form 0 μ) (c • s.val)‖ ≤ D * stageSize R i K hK hU c s := by
  obtain ⟨D,hD,hbound⟩ := uniform_stage_energy_all_charts R g L i K hK hU c
  let S := A.projection i '' K
  have hS : IsCompact S := hK.image_of_continuousOn ((A.projection_continuous i).mono hU)
  let mass : ℝ := (μ S).toReal
  have hm : 0 ≤ mass := ENNReal.toReal_nonneg
  let D0 := mass * D
  have hD0 : 0 ≤ D0 := mul_nonneg hm hD
  refine ⟨Real.sqrt D0, Real.sqrt_nonneg _, ?_⟩
  intro s
  let f := F (c • s.val) (c • s.val)
  let H := D * (stageSize R i K hK hU c s)^2
  have hf : Integrable f μ :=
    (globalJetPairingField_spec L C g hA hΓ hCov 0 μ _ _).2.2.1
  have he : S.indicator f = f := by
    funext p
    by_cases hp : p ∈ S
    · exact Set.indicator_of_mem hp _
    · rw [Set.indicator_of_notMem hp]
      exact (global_zero_stage_support L C g hA hΓ hCov μ R i K c s p hp).symm
  have hpoint (p : M) : f p ≤ H := by
    obtain ⟨j,y,hy,rfl⟩ := A.covers p
    rw [show f (A.projection j y) = nativeJetPairing C g (c • s.val) (c • s.val) 0 j y from
      globalJetPairingField_read L C g hA hΓ hCov 0 μ _ _ j y hy]
    simpa only [nativeJetPairing, Nat.zero_add, Finset.sum_range_one,
      orderedCovariantTensorJet_zero] using hbound s j y hy
  have hint : (∫ p, f p ∂μ) = ∫ p, f p ∂(μ.restrict S) := by
    rw [← integral_indicator hS.isClosed.measurableSet, he]
  have hle := integral_mono hf.restrict
    (integrableOn_const (μ := μ) (C := H) hS.measure_lt_top.ne) hpoint
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at hle
  change (∫ p, f p ∂(μ.restrict S)) ≤ mass * H at hle
  have hn : ‖coreInsertion (Form 0 μ) (c • s.val)‖^2 ≤
      (Real.sqrt D0 * stageSize R i K hK hU c s)^2 := by
    rw [coreInsertion_norm_sq]
    change (∫ p, f p ∂μ) ≤ _
    rw [hint, mul_pow, Real.sq_sqrt hD0]
    exact hle.trans_eq (by dsimp [D0,H]; ring)
  exact le_of_sq_le_sq hn (mul_nonneg (Real.sqrt_nonneg _) (stageSize_nonneg R i K hK hU c s))

end Ordered

section GenuineTarget
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V)
local notation "T" => ActualNativeCores.Target A V B Ra H R0
local notation "Form" => globalExteriorFiniteJetPreInner L C g hA hΓ hCov

theorem global_genuine_pairing_order_mono (m n : ℕ) (hmn : m ≤ n) (s : T) :
    (Form m μ R0 Ra R2 H).inner s s ≤ (Form n μ R0 Ra R2 H).inner s s := by
  apply genuineProductPreInner_order_mono
  · exact global_pairing_order_mono L C g hA hΓ hCov μ R0 m n hmn
  · intro t
    exact global_pairing_order_mono L C g hA hΓ hCov μ R2 m n hmn _

def globalTargetOrderMap (m n : ℕ) (hmn : m ≤ n) :
    completedCore (Form n μ R0 Ra R2 H) →L[ℝ] completedCore (Form m μ R0 Ra R2 H) :=
  completionOrderMap _ _ (global_genuine_pairing_order_mono L C g hA hΓ hCov μ R0 Ra R2 H m n hmn)

theorem globalTargetOrderMap_core (m n : ℕ) (hmn : m ≤ n) (s : T) :
    globalTargetOrderMap L C g hA hΓ hCov μ R0 Ra R2 H m n hmn
      (coreInsertion (Form n μ R0 Ra R2 H) s) = coreInsertion (Form m μ R0 Ra R2 H) s :=
  completionOrderMap_core _ _ _ s

end GenuineTarget

end I13OriginalGlobalPairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
