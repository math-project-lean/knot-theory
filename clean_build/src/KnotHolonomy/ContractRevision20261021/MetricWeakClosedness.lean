import KnotHolonomy.ContractRevision20261021.TensorReconstruction
import KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
import KnotHolonomy.ContractRevision20261020.NativeFixedChartReconstruction
import KnotHolonomy.ContractRevision20261020.NativeChartMeasureTransfer
import KnotHolonomy.ContractRevision20261020.PositiveWeightCompactChartLp
import KnotHolonomy.ContractRevision20261020.NativeWeakDerivativeLimits
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences

/-!
Closedness of the E21 maximal weak covariant jet graph on the SAME actual
adjoint bundle and metric volume. The original physical local derivative tests
are reused exactly. The limit is reconstructed in the new Borel metric frames.

The old selected coefficient vector is NEVER assumed measurable or in MemLp.
Convergence of the NEW eLpNorm gives a single almost-everywhere convergent
subsequence. Scalar difference norms then transport only convergence at each
fixed point, allowing the original pointwise fixed-chart reconstruction lemma.
No old vector eLpNorm comparison is used: its definition has a measurability
guard. Compact chart estimates are reproved with the NEW measurable vector as
their global right-hand side.

This gives smooth-core closure contained in the maximal weak graph. It does
not prove the converse orbifold density, Fredholmness, or the full contract.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.MetricWeakClosedness
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume

section JetReconstruction
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  [MeasurableSpace M] (μ : Measure M) (p k : ℕ)

/-- One explicit family of actual tensors reconstructed from the E21
chosen representatives of the E21 L² jet classes. -/
def nativeJetClassTensorFamily (u : JetL2 (n := n) (r := r) μ p k) :
    WeakJetFamily (n := n) (V := V) p k :=
  fun j x => tensorFromMetricCoefficients F (V := V) g b x
    (tensorRank p j.val) (u j x)

/-- The literal weighted array is the E21 Lp representative at each
point, before passing to an almost-everywhere quotient. -/
theorem nativeJetClassTensorFamily_weighted
    (u : JetL2 (n := n) (r := r) μ p k) (j : Fin (k + 1)) :
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor F g b (fun _ => 1)
      (nativeJetClassTensorFamily F (V := V) g b μ p k u j) = u j := by
  funext x
  ext ⟨index, out⟩
  change 1 * metricFiberCoefficient (n := n) F b x
    (tensorFromMetricCoefficients F (V := V) g b x
      (tensorRank p j.val) (u j x)
      (fun s => metricFrame F g (V := V) x (index s))) out = u j x (index, out)
  rw [one_mul, tensorFromMetricCoefficients_coefficients]

/-- Global finite energy of every reconstructed order is inherited from
its E21 Lp class, without any measurable moving-frame assumption. -/
theorem nativeJetClassTensorFamily_memLp
    (u : JetL2 (n := n) (r := r) μ p k) (j : Fin (k + 1)) :
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor F g b (fun _ => 1)
      (nativeJetClassTensorFamily F (V := V) g b μ p k u j)) 2 μ := by
  rw [nativeJetClassTensorFamily_weighted]
  exact Lp.memLp (u j)

/-- After the E21 weak derivative relation has been proved for that
same reconstructed family, its literal weakJetLpMap is the E21 class. -/
theorem nativeJetClassTensorFamily_weakJetLpMap
    (A : CovariantDerivative (𝓡 n) F V)
    (u : JetL2 (n := n) (r := r) μ p k)
    (hJ : IsWeakJet F g A b μ (fun _ => 1) p k
      (nativeJetClassTensorFamily F (V := V) g b μ p k u)) :
    weakJetLpMap F g A b μ (fun _ => 1) p k
      ⟨nativeJetClassTensorFamily F (V := V) g b μ p k u, hJ⟩ = u := by
  apply PiLp.ext
  intro j
  change (hJ.2.2 j).toLp
    (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor F g b (fun _ => 1)
      (nativeJetClassTensorFamily F (V := V) g b μ p k u j)) = u j
  apply Lp.ext
  filter_upwards [(hJ.2.2 j).coeFn_toLp] with x hx
  exact hx.trans (congrFun (nativeJetClassTensorFamily_weighted F (V := V) g b μ p k u j) x)

end JetReconstruction

section JetLimits
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  [MeasurableSpace M] (μ : Measure M) (weight : M → ℝ) (p k : ℕ)

/-- Every actual order of a new weak-jet witness is locally L² in every
original fixed chart. The successor fact is the unchanged local derivative
output of that same family, including when the initial order is zero. -/
theorem nativeWeakJet_locallyL2
    (J : WeakJetFamily (n := n) (V := V) p k)
    (hJ : IsWeakJet F g A b μ weight p k J) :
    ∀ (j : Fin (k + 1)) (q : M) (index : Fin (tensorRank p j.val) → Fin n)
      (out : Fin r), LocallyL2 (chartDomain (n := n) F (V := V) q)
        (tensorCoefficient F b (J j) q index out) := by
  intro j
  induction j using Fin.induction with
  | zero => exact hJ.1
  | succ j ih => exact (hJ.2.1 j).2.1

/-- Every original local weak derivative identity passes to the same finite
limit family. The hypotheses concern the literal fixed-chart coefficients;
the separate new global membership is supplied by the new Lp limit classes
in the closed-graph theorem. -/
theorem nativeWeakJet_of_localL2_limits
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (sequence : ℕ → WeakJetFamily (n := n) (V := V) p k)
    (J : WeakJetFamily (n := n) (V := V) p k)
    (hsequence : ∀ N, IsWeakJet F g A b μ weight p k (sequence N))
    (hconv : ∀ (j : Fin (k + 1)) (q : M)
      (index : Fin (tensorRank p j.val) → Fin n) (out : Fin r)
      (C : Set (Model n)), IsCompact C → C ⊆ chartDomain (n := n) F (V := V) q →
        Tendsto (fun N => eLpNorm
          (tensorCoefficient F b (sequence N j) q index out -
            tensorCoefficient F b (J j) q index out) 2 (volume.restrict C)) atTop (𝓝 0))
    (hmem : ∀ j : Fin (k + 1), MemLp (weightedTensor F g b weight (J j)) 2 μ) :
    IsWeakJet F g A b μ weight p k J := by
  refine ⟨?_, ?_, hmem⟩
  · intro q index out
    exact nativeLocallyL2_of_eLpNorm_sub_tendsto
      (chartDomain (n := n) F (V := V) q)
      (fun N => tensorCoefficient F b (sequence N 0) q index out)
      (tensorCoefficient F b (J 0) q index out)
      (fun N => (hsequence N).1 q index out) (hconv 0 q index out)
  · intro j
    exact nativeWeakCovariantDerivative_of_localL2_limits F b g A hA
      (fun N => sequence N j.castSucc) (fun N => sequence N j.succ)
      (J j.castSucc) (J j.succ) (fun N => (hsequence N).2.1 j)
      (hconv j.castSucc) (hconv j.succ)

end JetLimits

section ActualAdjoint
universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

section LimitMeasurability
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : ASDGeometry.Complement G → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- The new global L² convergence supplies one AE-convergent subsequence.
Only its pointwise convergence is transferred to the original finite arrays;
no original array measurability or original vector eLpNorm is asserted. -/
theorem nativeWeightedTensor_exists_chartCoefficient_subsequence {p : ℕ}
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (sequence : ℕ → Tensor (n := 4) (V := V) p) (a : Tensor (n := 4) (V := V) p)
    (hconv : Tendsto (fun N => eLpNorm
      (weightedTensor F g b (fun _ => 1) (sequence N) -
        weightedTensor F g b (fun _ => 1) a) 2 μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ (q : ASDGeometry.Complement G) (index : Fin p → Fin 4) (out : Fin r),
        ∀ᵐ z ∂volume, z ∈ chartDomain (n := 4) F (V := V) q →
          Tendsto (fun N => tensorCoefficient F b (sequence (ns N)) q index out z) atTop
            (𝓝 (tensorCoefficient F b a q index out z)) := by
  obtain ⟨ns, hns, hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hconv).exists_seq_tendsto_ae
  have hchart := (actual_ae_iff_nativeWeakChart_ae G g μ F (V := V) hμ
    (fun x => Tendsto
      (fun N => weightedTensor F g b (fun _ => 1) (sequence (ns N)) x)
      atTop (𝓝 (weightedTensor F g b (fun _ => 1) a x)))).mp hpoint
  refine ⟨ns, hns, ?_⟩
  intro q index out
  filter_upwards [hchart q] with z hz hzU
  have hpointOld : Tendsto
      (fun N => KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
        F g b (fun _ => 1) (sequence (ns N)) ((extChartAt (𝓡 4) q).symm z)) atTop
      (𝓝 (KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
        F g b (fun _ => 1) a ((extChartAt (𝓡 4) q).symm z))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hn := tendsto_iff_norm_sub_tendsto_zero.mp (hz hzU)
    exact hn.congr' (Eventually.of_forall (fun N =>
      weightedTensor_sub_norm_eq_original F g b (fun _ => 1)
        (sequence (ns N)) a ((extChartAt (𝓡 4) q).symm z)))
  exact nativeFixedChartCoefficient_tendsto_of_weightedTensor F g b
    (fun N => sequence (ns N)) a q z hzU index out hpointOld

/-- Fixed-chart limit measurability is derived from the new-array
subsequence and the actual locally L² coefficients of the preceding tensors. -/
theorem nativeChartCoefficient_aestronglyMeasurable_of_weightedTensor_limit {p : ℕ}
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (sequence : ℕ → Tensor (n := 4) (V := V) p) (a : Tensor (n := 4) (V := V) p)
    (hsequence : ∀ (N : ℕ) (q : ASDGeometry.Complement G)
      (index : Fin p → Fin 4) (out : Fin r),
      LocallyL2 (chartDomain (n := 4) F (V := V) q)
        (tensorCoefficient F b (sequence N) q index out))
    (hconv : Tendsto (fun N => eLpNorm
      (weightedTensor F g b (fun _ => 1) (sequence N) -
        weightedTensor F g b (fun _ => 1) a) 2 μ) atTop (𝓝 0))
    (q : ASDGeometry.Complement G) (index : Fin p → Fin 4) (out : Fin r)
    (C : Set (Model 4)) (hC : IsCompact C)
    (hCU : C ⊆ chartDomain (n := 4) F (V := V) q) :
    AEStronglyMeasurable (tensorCoefficient F b a q index out) (volume.restrict C) := by
  obtain ⟨ns, hns, hchart⟩ :=
    nativeWeightedTensor_exists_chartCoefficient_subsequence G g μ F b hμ sequence a hconv
  have hpoint : ∀ᵐ z ∂volume.restrict C,
      Tendsto (fun N => tensorCoefficient F b (sequence (ns N)) q index out z) atTop
        (𝓝 (tensorCoefficient F b a q index out z)) := by
    filter_upwards [ae_restrict_of_ae (hchart q index out),
      ae_restrict_mem hC.measurableSet] with z hz hzC
    exact hz (hCU hzC)
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun N => (hsequence (ns N) q index out C hC hCU).aestronglyMeasurable) hpoint

end LimitMeasurability

/-- Reprove the quantitative fixed-chart estimate with the NEW global vector.
Its pointwise norm is the intrinsic original one; its measurability is supplied
only for the new vector. No original selected vector measurability is used. -/
theorem actualAdjointTensorCoefficient_eLpNorm_compact_bound
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C : Set (Model 4)),
      IsCompact C → C ⊆ KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (a : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
        (index : Fin p → Fin 4) (out : Fin r),
        AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) μ →
        AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b a q index out)
          (volume.restrict C) →
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b a q index out) 2
          (volume.restrict C) ≤
          L * eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 μ := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q p C hC hsub
  obtain ⟨B, hB, hbound⟩ :=
    KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates.actualAdjointTensorCoefficient_compact_bound E J g b q p C hC hsub
  obtain ⟨L, hL, hpull⟩ := actualCompactChart_eLpNorm_pullback_le G g μ hμ q C hC
    (fun z hz => (hsub hz).1) (B := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r))
  refine ⟨ENNReal.ofReal B * L, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL, ?_⟩
  intro a index out ha hcoef
  have hpoint : ∀ᵐ z ∂volume.restrict C,
      ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b a q index out z‖ ≤
        B * ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a
          ((extChartAt (𝓡 4) q).symm z)‖ := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    have hb := hbound z hz a index out
    rw [← weightedTensor_norm_eq_original ASDAdjoint.AdjointModel g b (fun _ => 1)
      a ((extChartAt (𝓡 4) q).symm z)] at hb
    simpa only [Real.norm_eq_abs] using hb
  calc
    _ ≤ ENNReal.ofReal B *
        eLpNorm (fun z => KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a
          ((extChartAt (𝓡 4) q).symm z)) 2 (volume.restrict C) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hcoef hpoint 2
    _ ≤ ENNReal.ofReal B * (L *
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 μ) :=
      mul_le_mul_right (hpull _ ha) _
    _ = _ := (mul_assoc _ _ _).symm

theorem nativeAdjointChartCoefficient_tendsto_of_weightedTensor
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ {p : ℕ} (sequence : ℕ → Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (a : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      (∀ (N : ℕ) (q : ASDGeometry.Complement G) (index : Fin p → Fin 4) (out : Fin r),
        LocallyL2 (chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
          (tensorCoefficient ASDAdjoint.AdjointModel b (sequence N) q index out)) →
      (∀ N, MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b
        (fun _ => 1) (sequence N)) 2 μ) →
      MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b
        (fun _ => 1) a) 2 μ →
      Tendsto (fun N => eLpNorm
        (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (sequence N) -
          KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a)
        2 μ) atTop (𝓝 0) →
      ∀ (q : ASDGeometry.Complement G) (index : Fin p → Fin 4) (out : Fin r)
        (C : Set (Model 4)), IsCompact C →
        C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
        Tendsto (fun N => eLpNorm
          (tensorCoefficient ASDAdjoint.AdjointModel b (sequence N) q index out -
            tensorCoefficient ASDAdjoint.AdjointModel b a q index out)
          2 (volume.restrict C)) atTop (𝓝 0) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p sequence a hsequenceLocal hsequenceLp haLp hconv q index out C hC hCU
  have haMeas := nativeChartCoefficient_aestronglyMeasurable_of_weightedTensor_limit
    G g μ ASDAdjoint.AdjointModel b hμ sequence a hsequenceLocal hconv q index out C hC hCU
  obtain ⟨L, hL, hbound⟩ := actualAdjointTensorCoefficient_eLpNorm_compact_bound
    G g μ E J hμ b q p C hC hCU
  have hcoefficient (N : ℕ) :
      tensorCoefficient ASDAdjoint.AdjointModel b (sequence N - a) q index out =ᵐ[volume.restrict C]
        tensorCoefficient ASDAdjoint.AdjointModel b (sequence N) q index out -
          tensorCoefficient ASDAdjoint.AdjointModel b a q index out := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates.actualTensorCoefficient_sub ASDAdjoint.AdjointModel b q z (hCU hz)
      (sequence N) a index out
  have hcomparison (N : ℕ) :
      eLpNorm (tensorCoefficient ASDAdjoint.AdjointModel b (sequence N) q index out -
        tensorCoefficient ASDAdjoint.AdjointModel b a q index out) 2 (volume.restrict C) ≤
      L * eLpNorm
        (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (sequence N) -
          KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 μ := by
    have hwMeas : AEStronglyMeasurable
        (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
          (sequence N - a)) μ := by
      rw [weightedTensor_sub]
      exact (hsequenceLp N).aestronglyMeasurable.sub haLp.aestronglyMeasurable
    have hcMeas : AEStronglyMeasurable
        (tensorCoefficient ASDAdjoint.AdjointModel b (sequence N - a) q index out)
        (volume.restrict C) :=
      ((hsequenceLocal N q index out C hC hCU).aestronglyMeasurable.sub haMeas).congr
        (hcoefficient N).symm
    have h := hbound (sequence N - a) index out hwMeas hcMeas
    rw [eLpNorm_congr_ae (hcoefficient N), weightedTensor_sub] at h
    exact h
  have hupper : Tendsto (fun N => L * eLpNorm
      (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (sequence N) -
        KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a)
      2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv (Or.inr hL)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le) hcomparison

theorem nativeAdjointMaximalWeak_closedGraphGoal
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (p k : ℕ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ClosedGraphGoal ASDAdjoint.AdjointModel g A b μ (fun _ => 1) p k := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA
  change IsClosed (Set.range (weakJetLpMap ASDAdjoint.AdjointModel g A b μ (fun _ => 1) p k))
  apply IsSeqClosed.isClosed
  intro sequence limit hsequence hconv
  choose sequenceWitness hsequenceWitness using hsequence
  let L : WeakJetFamily (n := 4) (V := ASDAdjoint.Fiber E) p k :=
    nativeJetClassTensorFamily ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) g b μ p k limit
  have hLweighted (j : Fin (k + 1)) :
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (L j) = limit j :=
    nativeJetClassTensorFamily_weighted ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
      g b μ p k limit j
  have hLmem (j : Fin (k + 1)) :
      MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (L j)) 2 μ :=
    nativeJetClassTensorFamily_memLp ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
      g b μ p k limit j
  have hsequenceRep (N : ℕ) (j : Fin (k + 1)) :
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
        ((sequenceWitness N).val j) =ᵐ[μ] sequence N j := by
    have he : ((sequenceWitness N).property.2.2 j).toLp
        (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
          ((sequenceWitness N).val j)) = sequence N j :=
      congrArg (fun v : JetL2 (n := 4) (r := r) μ p k => v j) (hsequenceWitness N)
    rw [← he]
    exact ((sequenceWitness N).property.2.2 j).coeFn_toLp.symm
  have hweightedConv (j : Fin (k + 1)) :
      Tendsto (fun N => eLpNorm
        (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
          ((sequenceWitness N).val j) -
          KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (L j))
        2 μ) atTop (𝓝 0) := by
    have hcoordinate : Tendsto (fun N => sequence N j) atTop (𝓝 (limit j)) :=
      ((PiLp.continuous_apply 2
        (fun s : Fin (k + 1) => Lp (JetValue (n := 4) (r := r) p s.val) 2 μ) j).tendsto limit).comp hconv
    have hnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun N => sequence N j) (limit j)).mp hcoordinate
    have hlimitRep :
        KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (L j) =ᵐ[μ]
          limit j := Eventually.of_forall (congrFun (hLweighted j))
    exact hnorm.congr' (Eventually.of_forall (fun N =>
      (eLpNorm_congr_ae ((hsequenceRep N j).sub hlimitRep)).symm))
  have hlocal (j : Fin (k + 1)) (q : ASDGeometry.Complement G)
      (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin r)
      (C : Set (Model 4)) (hC : IsCompact C)
      (hCU : C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q) :
      Tendsto (fun N => eLpNorm
        (tensorCoefficient ASDAdjoint.AdjointModel b ((sequenceWitness N).val j) q index out -
          tensorCoefficient ASDAdjoint.AdjointModel b (L j) q index out)
        2 (volume.restrict C)) atTop (𝓝 0) :=
    nativeAdjointChartCoefficient_tendsto_of_weightedTensor G g μ E J hμ b
      (fun N => (sequenceWitness N).val j) (L j)
      (fun N => nativeWeakJet_locallyL2 ASDAdjoint.AdjointModel b g A μ (fun _ => 1) p k
        (sequenceWitness N).val (sequenceWitness N).property j)
      (fun N => (sequenceWitness N).property.2.2 j) (hLmem j) (hweightedConv j)
      q index out C hC hCU
  have hL : IsWeakJet ASDAdjoint.AdjointModel g A b μ (fun _ => 1) p k L :=
    nativeWeakJet_of_localL2_limits ASDAdjoint.AdjointModel b g A μ (fun _ => 1) p k hA
      (fun N => (sequenceWitness N).val) L (fun N => (sequenceWitness N).property) hlocal hLmem
  exact ⟨⟨L, hL⟩, nativeJetClassTensorFamily_weakJetLpMap ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber E) g b μ p k A limit hL⟩

/-- The actual new maximal weak carrier is complete in its literal L² jet
metric, as a closed subset of the complete ambient finite L² product. -/
theorem nativeAdjointMaximalWeak_completeSpace
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (p k : ℕ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      CompleteSpace (MaximalWeakSobolev ASDAdjoint.AdjointModel g A b μ (fun _ => 1) p k) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA
  have hclosed : IsClosed
      (MaximalWeakJetSet ASDAdjoint.AdjointModel g A b μ (fun _ => 1) p k) :=
    nativeAdjointMaximalWeak_closedGraphGoal G g μ E J hμ b p k A hA
  exact hclosed.completeSpace_coe

/-- The actual smooth native core is contained in the closed maximal weak
jet graph, hence so is its closure. This is the required safe direction of
weak admission, not a claim of the reverse density theorem. -/
theorem nativeAdjoint_smoothCore_closure_subset
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (p k : ℕ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      closure (Set.range (jetLpMap ASDAdjoint.AdjointModel g A b μ (fun _ => 1) p k)) ⊆
        MaximalWeakJetSet ASDAdjoint.AdjointModel g A b μ (fun _ => 1) p k := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA
  apply closure_minimal
    (KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothCore_range_subset_maximalWeak
      ASDAdjoint.AdjointModel b g A hA μ (fun _ => 1) p k)
  exact nativeAdjointMaximalWeak_closedGraphGoal G g μ E J hμ b p k A hA

end ActualAdjoint

#print axioms nativeJetClassTensorFamily_weighted
#print axioms nativeJetClassTensorFamily_memLp
#print axioms nativeJetClassTensorFamily_weakJetLpMap
#print axioms nativeWeakJet_locallyL2
#print axioms nativeWeakJet_of_localL2_limits
#print axioms nativeWeightedTensor_exists_chartCoefficient_subsequence
#print axioms nativeChartCoefficient_aestronglyMeasurable_of_weightedTensor_limit
#print axioms actualAdjointTensorCoefficient_eLpNorm_compact_bound
#print axioms nativeAdjointChartCoefficient_tendsto_of_weightedTensor
#print axioms nativeAdjointMaximalWeak_closedGraphGoal
#print axioms nativeAdjointMaximalWeak_completeSpace
#print axioms nativeAdjoint_smoothCore_closure_subset

end KnotHolonomy.ContractRevision20261021.MetricWeakClosedness
