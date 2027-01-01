import P053RawStageDistribution
import P053NativeChartMeasure

/-! Every finite-order physical native norm is continuous on the original
compact coefficient test stage. Its explicit finite family consists of the
original order-m coefficient seminorms; no new chart-measure or Sobolev-bound
assumption is used. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion NativeCompactTestStages NativeEuclideanL2

namespace P053.RawStageAllOrders
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ} (R : NativeOrderedTensorData A V B q)
  (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i)
  (c : ℝ) (m : ℕ)

 def coefficientSize (s : nativeChartStage R.toNativeLinearTransport i K) : ℝ :=
  ∑ a : Fin q → Fin A.dimension, compactJetSeminorm hK m
    (nativeCoefficientStageLinearMap R i
      (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) c K hK hU s)

 theorem coefficientSize_nonneg (s : nativeChartStage R.toNativeLinearTransport i K) :
    0 ≤ coefficientSize R i K hK hU c m s := Finset.sum_nonneg (fun a _ => jetMax_nonneg hK m _)

variable (C : LocalConnectionCoefficients A V)

 theorem coefficient_readback (s : nativeChartStage R.toNativeLinearTransport i K)
    (a : Fin q → Fin A.dimension) :
    P038.CovariantExpansion.nativeBasis B C i q R (c • s.val) 0 a =
      (nativeCoefficientStageLinearMap R i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) c K hK hU s).val := by
  funext z
  change Geometry.GG37.nativeColour A V B i (c • s.val.val i z (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j))) =
    c • Geometry.GG37.nativeColour A V B i (s.val.val i z (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)))
  exact map_smul _ _ _

 theorem ordinaryEnergy_bound (s : nativeChartStage R.toNativeLinearTransport i K) (z : A.Model) (hz : z ∈ K) :
    P038.CovariantEnergy.ordinaryEnergy B C i q m R (c • s.val) z ≤
      (Fintype.card (P038.CovariantEnergy.OrdinaryIndex A.dimension q m) : ℝ) *
        (coefficientSize R i K hK hU c m s)^2 := by
  unfold P038.CovariantEnergy.ordinaryEnergy
  calc
    _ ≤ ∑ _ : P038.CovariantEnergy.OrdinaryIndex A.dimension q m, (coefficientSize R i K hK hU c m s)^2 := by
      apply Finset.sum_le_sum
      intro p _
      rw [coefficient_readback R i K hK hU c C s p.2.1]
      let f := nativeCoefficientStageLinearMap R i
        (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (p.2.1 j)) c K hK hU s
      have he : ‖iteratedFDeriv ℝ p.1.val f.val z (reverseBasisTuple A.dimension p.1.val p.2.2)‖ ≤
          ‖iteratedFDeriv ℝ p.1.val f.val z‖ := by
        simpa only [reverseBasisTuple,OrthonormalBasis.norm_eq_one,Finset.prod_const_one,mul_one] using
          (iteratedFDeriv ℝ p.1.val f.val z).le_opNorm (reverseBasisTuple A.dimension p.1.val p.2.2)
      have hf : ‖iteratedFDeriv ℝ p.1.val f.val z‖ ≤ compactJetSeminorm hK m f :=
        norm_iteratedFDeriv_le_jetMax hK m f p.1.val (Nat.le_of_lt_succ p.1.isLt) z hz
      have hs : compactJetSeminorm hK m f ≤ coefficientSize R i K hK hU c m s := by
        unfold coefficientSize
        exact Finset.single_le_sum
          (fun a _ => show 0 ≤ compactJetSeminorm hK m
            (nativeCoefficientStageLinearMap R i
              (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) c K hK hU s) from
                jetMax_nonneg hK m _) (Finset.mem_univ p.2.1)
      exact pow_le_pow_left₀ (norm_nonneg _) (he.trans (hf.trans hs)) 2
    _ = _ := by simp

variable (g : NativeMetricData A)
  (hA : ∀ j, ContDiffOn ℝ ∞ (C.coefficient j) (A.domain j))
  (hΓ : ∀ j, ContDiffOn ℝ ∞ (C.christoffel j) (A.domain j))

include hA hΓ in
 theorem native_energy_bound : ∃ D : ℝ, 0 ≤ D ∧
    ∀ s : nativeChartStage R.toNativeLinearTransport i K, ∀ z ∈ K,
      nativeJetPairing C g (c • s.val) (c • s.val) m i z ≤ D * (coefficientSize R i K hK hU c m s)^2 := by
  obtain ⟨F,G,hF,hG,hb⟩ := P038.CovariantEnergy.compact_two_sided B C hA hΓ g i q m R K hK hU
  let N : ℝ := Fintype.card (P038.CovariantEnergy.OrdinaryIndex A.dimension q m)
  refine ⟨G*N,mul_nonneg hG.le (Nat.cast_nonneg _),?_⟩
  intro s z hz
  exact ((hb (c • s.val) z hz).2.trans
    (mul_le_mul_of_nonneg_left (ordinaryEnergy_bound R i K hK hU c m C s z hz) hG.le)).trans_eq
      (mul_assoc _ _ _).symm

variable [MeasurableSpace M] [BorelSpace M]
  (L : P053.RawAtlasScalarDescent.LiftComplete A)
  (hCov : ActualFirstCovariantArrowLaw B C)
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
local notation "F" => P053.RawAtlasScalarDescent.globalJetPairingField (R := R) L C g hA hΓ hCov m μ
local notation "Form" => P053.RawAtlasScalarDescent.globalFiniteJetPreInner (R := R) L C g hA hΓ hCov m μ

 theorem global_stage_norm_bound : ∃ D : ℝ, 0 ≤ D ∧
    ∀ s : nativeChartStage R.toNativeLinearTransport i K,
      ‖coreInsertion Form (c • s.val)‖ ≤ D * coefficientSize R i K hK hU c m s := by
  obtain ⟨D,hD,hbound⟩ := native_energy_bound R i K hK hU c m C g hA hΓ
  let S := A.projection i '' K
  have hS : IsCompact S := hK.image_of_continuousOn ((A.projection_continuous i).mono hU)
  let mass : ℝ := (μ S).toReal
  have hm : 0 ≤ mass := ENNReal.toReal_nonneg
  let D0 := mass*D
  have hD0 : 0 ≤ D0 := mul_nonneg hm hD
  refine ⟨Real.sqrt D0,Real.sqrt_nonneg _,?_⟩
  intro s
  let f := F (c • s.val) (c • s.val)
  let H := D * (coefficientSize R i K hK hU c m s)^2
  have hf : Integrable f μ := (P053.RawAtlasScalarDescent.globalJetPairingField_spec L C g hA hΓ hCov m μ _ _).2.2.1
  have hsupp : tsupport f ⊆ S :=
    P053.NativeChartMeasure.stage_global_energy_support R L C g hA hΓ hCov m μ i K hK hU (c • s)
  have hz (p : M) (hp : p ∉ S) : f p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hsupp h))
  have he : S.indicator f = f := by
    funext p
    by_cases hp : p ∈ S
    · exact Set.indicator_of_mem hp _
    · rw [Set.indicator_of_notMem hp,hz p hp]
  have hpoint (p : M) : f p ≤ H := by
    by_cases hp : p ∈ S
    · obtain ⟨z,hz,rfl⟩ := hp
      rw [show f (A.projection i z) = nativeJetPairing C g (c • s.val) (c • s.val) m i z from
        P053.RawAtlasScalarDescent.globalJetPairingField_read L C g hA hΓ hCov m μ _ _ i z (hU hz)]
      exact hbound s z hz
    · rw [hz p hp]
      exact mul_nonneg hD (sq_nonneg _)
  have hint : (∫ p, f p ∂μ) = ∫ p, f p ∂(μ.restrict S) := by
    rw [← integral_indicator hS.isClosed.measurableSet,he]
  have hle := integral_mono hf.restrict
    (integrableOn_const (μ := μ) (C := H) hS.measure_lt_top.ne) hpoint
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hle
  change (∫ p, f p ∂(μ.restrict S)) ≤ mass*H at hle
  have hn : ‖coreInsertion Form (c • s.val)‖^2 ≤ (Real.sqrt D0 * coefficientSize R i K hK hU c m s)^2 := by
    rw [coreInsertion_norm_sq]
    change (∫ p, f p ∂μ) ≤ _
    rw [hint,mul_pow,Real.sq_sqrt hD0]
    exact hle.trans_eq (by dsimp [D0,H]; ring)
  exact le_of_sq_le_sq hn (mul_nonneg (Real.sqrt_nonneg _) (coefficientSize_nonneg R i K hK hU c m s))

 theorem ordered_stage_norm_bound (r : ℝ≥0∞) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ s : nativeChartStage R.toNativeLinearTransport i K,
      ‖coreInsertion (P053.RawStageDistribution.orderedForm L C g hA hΓ hCov μ R r m) (c • s.val)‖ ≤
        D * coefficientSize R i K hK hU c m s := by
  obtain ⟨D,hD,hb⟩ := global_stage_norm_bound R i K hK hU c m C g hA hΓ L hCov μ
  refine ⟨Real.sqrt r.toReal * D,mul_nonneg (Real.sqrt_nonneg _) hD,?_⟩
  intro s
  rw [P053.RawStageDistribution.orderedForm,P053.RawStageDistribution.scaled_core_norm]
  exact (mul_le_mul_of_nonneg_left (hb s) (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _).symm

#print axioms ordinaryEnergy_bound
#print axioms native_energy_bound
#print axioms global_stage_norm_bound
#print axioms ordered_stage_norm_bound
end P053.RawStageAllOrders
end
