import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03WeightedCoefficientL2
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff ENNReal
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeChartWeakJets
open NativeFiniteJets NativeCompactTestStages NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers NativeMollifiers

def firstJetIndex (d : ℕ) (j : Fin d) : JetIndex d 1 :=
  ⟨⟨1,by decide⟩,Fin.snoc (fun k : Fin 0 => Fin.elim0 k) j⟩

/-- Actual test continuity and the weak equation force a derivative limit
of a zero-convergent sequence to vanish. Closability is proved, not a field. -/
theorem weakFirstSlot_closable (d r : ℕ) (j : Fin d) (J : ℕ → WeakJetData d r 1)
    (a : ChartL2 d r)
    (h0 : Tendsto (fun k => (J k).slot (zeroJetIndex d 1)) atTop (𝓝 0))
    (h1 : Tendsto (fun k => (J k).slot (firstJetIndex d j)) atTop (𝓝 a)) : a = 0 := by
  apply weakTestPair_separates_L2 d r
  intro φ
  let ψ := directionalCompactTest d r (EuclideanSpace.basisFun (Fin d) ℝ j) φ
  have hi := weakTestPair_tendsto_of_L2 d r _ a h1 φ
  have hlo := (weakTestPair_tendsto_of_L2 d r _ 0 h0 ψ).neg
  have he : (fun k => weakTestPair d r ((J k).slot (firstJetIndex d j)) φ) =
      (fun k => -weakTestPair d r ((J k).slot (zeroJetIndex d 1)) ψ) := by
    funext k
    exact (J k).weak_step ⟨0,by decide⟩ Fin.elim0 j φ
  rw [he] at hi
  have hh := tendsto_nhds_unique hi hlo
  simpa only [weakTestPair_eq_inner, inner_zero_left, neg_zero] using hh

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ}
variable (R : NativeOrderedTensorData A V B q) (g : NativeMetricData A)
  (i : A.Chart) (w : Fin q → A.Model)
  (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)

theorem coefficientWeakJet_zero_ordinaryL2 (m : ℕ)
    (s : nativeChartStage R.toNativeLinearTransport i K) :
    (coefficientWeakJet R i w 1 K hK hKU m s).slot (zeroJetIndex A.dimension m) =
      ordinaryCoefficientL2 R i w K hK hKU s := by
  apply weakTestPair_separates_L2 A.dimension 3
  intro φ
  rw [coefficientWeakJet_zero_physical]
  unfold ordinaryCoefficientL2
  rw [weakTestPair_toLp_readback]
  simp only [coefficientField_value,one_smul]

/-- The compact bound constructed from g is used here to transfer actual
weighted coefficient convergence; no convergence implication is assumed. -/
theorem ordinaryCoefficientL2_tendsto_zero_of_weighted
    (s : ℕ → nativeChartStage R.toNativeLinearTransport i K)
    (h : Tendsto (fun k => weightedCoefficientL2 R g i w K hK hKU (s k)) atTop (𝓝 0)) :
    Tendsto (fun k => ordinaryCoefficientL2 R i w K hK hKU (s k)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := weightedCoefficientL2_norm_comparison R g i w K hK hKU
  have hw : Tendsto (fun k => ‖weightedCoefficientL2 R g i w K hK hKU (s k)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using h.norm
  have hn := squeeze_zero (fun k => norm_nonneg (ordinaryCoefficientL2 R i w K hK hKU (s k)))
    (fun k => (hb (s k)).2) (by simpa only [mul_zero] using tendsto_const_nhds.mul hw)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_zero] using hn

/-- Production native coefficient sequence: weighted zeroth convergence and
ordinary first-slot convergence imply zero derivative limit on this chart.
This is local closability, not global native Hm injectivity or physical-mu matching. -/
theorem nativeCoefficient_weighted_firstSlot_closable
    (s : ℕ → nativeChartStage R.toNativeLinearTransport i K) (j : Fin A.dimension)
    (a : ChartL2 A.dimension 3)
    (h0 : Tendsto (fun k => weightedCoefficientL2 R g i w K hK hKU (s k)) atTop (𝓝 0))
    (h1 : Tendsto (fun k => (coefficientWeakJet R i w 1 K hK hKU 1 (s k)).slot
      (firstJetIndex A.dimension j)) atTop (𝓝 a)) : a = 0 := by
  apply weakFirstSlot_closable A.dimension 3 j (fun k => coefficientWeakJet R i w 1 K hK hKU 1 (s k)) a _ h1
  simp_rw [coefficientWeakJet_zero_ordinaryL2]
  exact ordinaryCoefficientL2_tendsto_zero_of_weighted R g i w K hK hKU s h0

end NativeChartWeakJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.weakFirstSlot_closable
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.ordinaryCoefficientL2_tendsto_zero_of_weighted
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.nativeCoefficient_weighted_firstSlot_closable
