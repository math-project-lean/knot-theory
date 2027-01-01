import KnotHolonomy.ContractRevision20261020.NativeFixedChartReconstruction
import KnotHolonomy.ContractRevision20261020.NativeChartMeasureTransfer
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Measurability of actual fixed-chart tensor coefficients at an original
weighted L² limit. One weighted-array subsequence works in every fixed chart.
The argument never assumes measurability of the preferred moving-frame choice. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : ASDGeometry.Complement G → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- A single subsequence of the ORIGINAL weighted arrays gives convergence
of every original fixed-chart coefficient, on the actual chart domain. -/
theorem nativeWeightedTensor_exists_chartCoefficient_subsequence {p : ℕ}
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (sequence : ℕ → Tensor (n := 4) (V := V) p) (a : Tensor (n := 4) (V := V) p)
    (hconv : Tendsto (fun N => eLpNorm
      (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (sequence N) -
        CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a) 2 μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ (q : ASDGeometry.Complement G) (index : Fin p → Fin 4) (out : Fin r),
        ∀ᵐ z ∂volume, z ∈ chartDomain (n := 4) F (V := V) q →
          Tendsto (fun N => tensorCoefficient F b (sequence (ns N)) q index out z) atTop
            (𝓝 (tensorCoefficient F b a q index out z)) := by
  obtain ⟨ns, hns, hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hconv).exists_seq_tendsto_ae
  have hchart := (actual_ae_iff_nativeWeakChart_ae G g μ F (V := V) hμ
    (fun x => Tendsto
      (fun N => CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (sequence (ns N)) x)
      atTop (𝓝 (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a x)))).mp hpoint
  refine ⟨ns, hns, ?_⟩
  intro q index out
  filter_upwards [hchart q] with z hz hzU
  exact nativeFixedChartCoefficient_tendsto_of_weightedTensor F g b
    (fun N => sequence (ns N)) a q z hzU index out (hz hzU)

/-- The actual coefficient of the actual limit tensor is measurable on
every compact fixed-chart subset, by convergence of measurable coefficients. -/
theorem nativeChartCoefficient_aestronglyMeasurable_of_weightedTensor_limit {p : ℕ}
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (sequence : ℕ → Tensor (n := 4) (V := V) p) (a : Tensor (n := 4) (V := V) p)
    (hsequence : ∀ (N : ℕ) (q : ASDGeometry.Complement G)
      (index : Fin p → Fin 4) (out : Fin r),
      LocallyL2 (chartDomain (n := 4) F (V := V) q)
        (tensorCoefficient F b (sequence N) q index out))
    (hconv : Tendsto (fun N => eLpNorm
      (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (sequence N) -
        CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a) 2 μ) atTop (𝓝 0))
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

/-- The preceding bridge applies directly to convergence of the original
L² quotient classes with actual tensor representatives, preserving every
representative and its original a.e. relation. -/
theorem nativeChartCoefficient_aestronglyMeasurable_of_Lp_limit {p : ℕ}
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (sequence : ℕ → Tensor (n := 4) (V := V) p) (a : Tensor (n := 4) (V := V) p)
    (hsequence : ∀ (N : ℕ) (q : ASDGeometry.Complement G)
      (index : Fin p → Fin 4) (out : Fin r),
      LocallyL2 (chartDomain (n := 4) F (V := V) q)
        (tensorCoefficient F b (sequence N) q index out))
    (u : ℕ → Lp (EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r)) 2 μ)
    (limit : Lp (EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r)) 2 μ)
    (hu : ∀ N, CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (sequence N) =ᵐ[μ] u N)
    (hlimit : CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a =ᵐ[μ] limit)
    (hconv : Tendsto u atTop (𝓝 limit))
    (q : ASDGeometry.Complement G) (index : Fin p → Fin 4) (out : Fin r)
    (C : Set (Model 4)) (hC : IsCompact C)
    (hCU : C ⊆ chartDomain (n := 4) F (V := V) q) :
    AEStronglyMeasurable (tensorCoefficient F b a q index out) (volume.restrict C) := by
  have hnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u limit).mp hconv
  have hweighted : Tendsto (fun N => eLpNorm
      (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (sequence N) -
        CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a) 2 μ) atTop (𝓝 0) :=
    hnorm.congr' (Eventually.of_forall (fun N =>
      (eLpNorm_congr_ae ((hu N).sub hlimit)).symm))
  exact nativeChartCoefficient_aestronglyMeasurable_of_weightedTensor_limit
    G g μ F b hμ sequence a hsequence hweighted q index out C hC hCU

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
