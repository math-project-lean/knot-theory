import KnotHolonomy.ContractRevision20261020.NativeContinuousTensorGluing

/-! Pointwise uniqueness for continuous actual tensors in one original
metric-volume a.e. class. The conclusion compares the same dependent
tensors, using original tangent/fiber charts and actual open support. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeContinuousTensorGluing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeFixedChartTensorAssembly NativeMetricVolume

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : ASDGeometry.Complement G → Type*}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)] {p : ℕ}
local instance nativeContinuousTensorUniqueMeasurableSpace : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeContinuousTensorUniqueBorelSpace : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem nativeContinuousTensor_eq_of_ae_eq
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (T U : Tensor (n := 4) (V := V) p)
    (hT : ∀ a, ContinuousOn (nativeFixedChartModelTensor F a T)
      (nativeTensorChartBase (n := 4) F (V := V) a))
    (hU : ∀ a, ContinuousOn (nativeFixedChartModelTensor F a U)
      (nativeTensorChartBase (n := 4) F (V := V) a))
    (hAE : ∀ᵐ x ∂μ, T x = U x) : T = U := by
  letI := actualMetricVolume_isOpenPosMeasure G g μ hμ
  funext q
  have hmodel : nativeFixedChartModelTensor F q T
      =ᵐ[μ.restrict (nativeTensorChartBase (n := 4) F (V := V) q)]
        nativeFixedChartModelTensor F q U := by
    filter_upwards [ae_restrict_of_ae hAE] with x hx
    exact nativeFixedChartModelTensor_eq_of_pointwise_eq G F q x T U hx
  apply nativeFixedChartModelTensor_injective F q q (nativeTensorChartBase_self (n := 4) F q)
  exact Measure.eqOn_open_of_ae_eq hmodel (nativeTensorChartBase_isOpen (n := 4) F q)
    (hT q) (hU q) (nativeTensorChartBase_self (n := 4) F q)

#print axioms nativeContinuousTensor_eq_of_ae_eq

end KnotHolonomy.ContractRevision20261020.NativeContinuousTensorGluing
