import KnotHolonomy.ContractRevision20261020.NativeWeakChartCongruence
import KnotHolonomy.ContractRevision20261020.NativeChartMeasureTransfer

/-! Invariance of the original weak derivative and the original entire
weak-jet family under actual Riemannian-volume null-set modifications.
The proven original measure/chart equivalence transfers every test and
local-L² obligation, retaining all ranks in one family. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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
local instance nativeMetricWeakCongruenceMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeMetricWeakCongruenceBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : ASDGeometry.Complement G → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (A : CovariantDerivative (𝓡 4) F V)

theorem nativeMetricWeakDerivative_congr_ae {p : ℕ}
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (a c : Tensor (n := 4) (V := V) p)
    (da dc : Tensor (n := 4) (V := V) (p + 1))
    (hac : ∀ᵐ x ∂μ, a x = c x) (hdadc : ∀ᵐ x ∂μ, da x = dc x) :
    WeakCovariantDerivative (n := 4) F (V := V) g A b a da ↔
      WeakCovariantDerivative (n := 4) F (V := V) g A b c dc :=
  nativeWeakDerivative_congr_chart_ae F b g A a c da dc
    ((actual_ae_iff_nativeWeakChart_ae G g μ F (V := V) hμ (fun x => a x = c x)).mp hac)
    ((actual_ae_iff_nativeWeakChart_ae G g μ F (V := V) hμ (fun x => da x = dc x)).mp hdadc)

variable (weight : ASDGeometry.Complement G → ℝ) (p k : ℕ)

/-- One whole actual weak family is transferred at once. No derivative
order is replaced by an unrelated witness. -/
theorem nativeMetricWeakJet_of_ae
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (J L : WeakJetFamily (n := 4) (V := V) p k)
    (hJL : ∀ j : Fin (k + 1), ∀ᵐ x ∂μ, J j x = L j x)
    (hJ : IsWeakJet F g A b μ weight p k J) :
    IsWeakJet F g A b μ weight p k L := by
  refine ⟨?_, ?_, ?_⟩
  · intro q index out
    exact nativeTensorCoefficient_locallyL2_of_chart_ae F b (J 0) (L 0) q
      ((actual_ae_iff_nativeWeakChart_ae G g μ F (V := V) hμ
        (fun x => J 0 x = L 0 x)).mp (hJL 0) q) index out (hJ.1 q index out)
  · intro j
    exact (nativeMetricWeakDerivative_congr_ae G g μ F b A hμ
      (J j.castSucc) (L j.castSucc) (J j.succ) (L j.succ)
      (hJL j.castSucc) (hJL j.succ)).mp (hJ.2.1 j)
  · intro j
    have hcoef : weightedTensor F g b weight (J j) =ᵐ[μ]
        weightedTensor F g b weight (L j) := by
      filter_upwards [hJL j] with x hx
      simp only [weightedTensor, hx]
    change eLpNorm (weightedTensor F g b weight (L j)) 2 μ < ⊤
    rw [← eLpNorm_congr_ae hcoef]
    exact hJ.2.2 j

theorem nativeMetricWeakJet_congr_ae
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (J L : WeakJetFamily (n := 4) (V := V) p k)
    (hJL : ∀ j : Fin (k + 1), ∀ᵐ x ∂μ, J j x = L j x) :
    IsWeakJet F g A b μ weight p k J ↔ IsWeakJet F g A b μ weight p k L := by
  constructor
  · exact nativeMetricWeakJet_of_ae G g μ F b A weight p k hμ J L hJL
  · intro hL
    refine nativeMetricWeakJet_of_ae G g μ F b A weight p k hμ L J ?_ hL
    intro j
    filter_upwards [hJL j] with x hx
    exact hx.symm

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
