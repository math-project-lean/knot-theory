import KnotHolonomy.ContractRevision20261020.NativeAdjointScalarEnergy
import KnotHolonomy.ContractRevision20261020.NativeChartLocalLpTransport
import KnotHolonomy.ContractRevision20261020.NativeCompactChartIntegrability
import Mathlib.MeasureTheory.Function.L2Space

/-! The SAME actual tensor has locally integrable intrinsic scalar energy
as soon as its genuine fixed-chart coefficients are locally L2. Both local
measurability and transport to the original metric measure are proved. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal
namespace KnotHolonomy.ContractRevision20261020.NativeAdjointScalarEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeMetricCoordinates NativeMetricVolume NativeCovariantCalculus

section ScalarInner
variable {α W : Type*} [MeasurableSpace α] {ν : Measure α}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem nativeTwoMemLp_inner_integrable (f h : α → W)
    (hf : MemLp f 2 ν) (hh : MemLp h 2 ν) :
    Integrable (fun x => ⟪f x,h x⟫_ℝ) ν := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hh.toLp h)).congr
  filter_upwards [hf.coeFn_toLp,hh.coeFn_toLp] with x hfx hhx
  rw [hfx,hhx]
end ScalarInner

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

theorem actualAdjointChartTwoTensor_memLp :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2)
      (a : ASDGeometry.Complement G) (i j : Fin 4) (C : Set (Model 4)),
      (∀ out : Fin r, MemLp (tensorCoefficient ASDAdjoint.AdjointModel basis T a ![i,j] out)
        2 (volume.restrict C)) →
      MemLp (actualAdjointChartTwoTensor E J T a i j) 2 (volume.restrict C) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T a i j C hcoeff
  let c (out : Fin r) := tensorCoefficient ASDAdjoint.AdjointModel basis T a ![i,j] out
  let L (out : Fin r) : ℝ →L[ℝ] ASDAdjoint.AdjointModel :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (basis out)
  have hLp (out : Fin r) : MemLp (fun z => c out z • basis out) 2 (volume.restrict C) := by
    simpa only [L, Function.comp_def, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply] using (L out).comp_memLp' (hcoeff out)
  have hsum : MemLp (fun z => ∑ out : Fin r, c out z • basis out) 2 (volume.restrict C) :=
    memLp_finsetSum Finset.univ (fun out _ => hLp out)
  apply (memLp_congr_ae (Filter.Eventually.of_forall (fun z =>
    show (∑ out : Fin r, c out z • basis out) = actualAdjointChartTwoTensor E J T a i j z from
      basis.sum_repr (actualAdjointChartTwoTensor E J T a i j z)))).mp hsum

variable (g : ASDGeometry.Metric G)

/-- Actual scalar energy is integrable on every compact original common
chart, even if the preferred tensor coefficient array has no measurable
frame selector. Only the fixed-chart coefficients enter this proof. -/
theorem actualAdjointEnergy_integrable_chart :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2)
      (a : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a →
      (∀ (index : Fin 2 → Fin 4) (out : Fin r),
        MemLp (tensorCoefficient ASDAdjoint.AdjointModel basis T a index out) 2 (volume.restrict C)) →
      Integrable (fun z => ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T
        ((extChartAt (𝓡 4) a).symm z)‖^2) (volume.restrict C) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T a C hC hCU hcoeff
  have hLp (i j : Fin 4) := actualAdjointChartTwoTensor_memLp E J basis T a i j C (hcoeff ![i,j])
  have hG (i j : Fin 4) : ContinuousOn (fun z => (chartMetric g a z)⁻¹ i j) C :=
    (nativeInverseChartMetricCoefficient_contDiffOn g a i j).continuousOn.mono
      (fun z hz => (hCU hz).1)
  have hterm (j l i k : Fin 4) : Integrable (fun z =>
      (chartMetric g a z)⁻¹ j l * ((chartMetric g a z)⁻¹ i k *
        ⟪actualAdjointChartTwoTensor E J T a i j z,
          actualAdjointChartTwoTensor E J T a k l z⟫_ℝ)) (volume.restrict C) := by
    have hi : IntegrableOn (fun z =>
        ⟪actualAdjointChartTwoTensor E J T a i j z,
          actualAdjointChartTwoTensor E J T a k l z⟫_ℝ) C volume :=
      nativeTwoMemLp_inner_integrable _ _ (hLp i j) (hLp k l)
    apply (hi.mul_continuousOn ((hG j l).mul (hG i k)) hC).congr
    filter_upwards [] with z
    simp only [Pi.mul_apply]
    ring
  have hsum : Integrable (fun z => ∑ j : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
      (chartMetric g a z)⁻¹ j l * ((chartMetric g a z)⁻¹ i k *
        ⟪actualAdjointChartTwoTensor E J T a i j z,
          actualAdjointChartTwoTensor E J T a k l z⟫_ℝ)) (volume.restrict C) := by
    apply integrable_finsetSum Finset.univ
    intro j _
    apply integrable_finsetSum Finset.univ
    intro l _
    apply integrable_finsetSum Finset.univ
    intro i _
    exact integrable_finsetSum Finset.univ (fun k _ => hterm j l i k)
  apply hsum.congr
  filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
  exact (actualAdjointEnergy_fixedChart E J g basis T a z (hCU hz)).symm

variable (μ : ASDGeometry.VolumeMeasure G)
local instance nativeAdjointLocalEnergyMeasurable :
    MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeAdjointLocalEnergyBorel :
    BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- The intrinsic energy is locally integrable for the ORIGINAL metric
measure and hence on every genuine compact subset of the actual complement. -/
theorem actualAdjointEnergy_locallyIntegrable
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2),
      (∀ (a : ASDGeometry.Complement G) (index : Fin 2 → Fin 4) (out : Fin r),
        LocallyL2 (chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
          (tensorCoefficient ASDAdjoint.AdjointModel basis T a index out)) →
      LocallyIntegrable (fun q => ‖weightedTensor ASDAdjoint.AdjointModel g basis
        (fun _ => 1) T q‖^2) μ := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT
  apply actual_locallyIntegrable_of_compact_nativeChart_restrict G μ ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber E)
  intro a C hC hCU
  apply actualCompactChart_local_native_integrable G g μ hμ a C hC
    (fun z hz => (hCU hz).1)
  exact actualAdjointEnergy_integrable_chart E J basis g T a C hC hCU
    (fun index out => hT a index out C hC hCU)

end KnotHolonomy.ContractRevision20261020.NativeAdjointScalarEnergy
