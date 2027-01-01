import KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorNorm
import KnotHolonomy.ContractRevision20261020.NativeWeakDerivativeUniqueness

/-! Scalar energy regularity of the SAME original adjoint two-tensor.
The literal preferred coefficient vector need not be asserted measurable:
its squared norm is an intrinsic scalar and is continuous for a SmoothTensor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace
namespace KnotHolonomy.ContractRevision20261020.NativeAdjointScalarEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeMetricCoordinates NativeAdjointChartIsometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

def actualAdjointChartTwoTensor :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2 → ASDGeometry.Complement G →
      Fin 4 → Fin 4 → Model 4 → ASDAdjoint.AdjointModel := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact fun T a i j z =>
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
      ⟨(extChartAt (𝓡 4) a).symm z,
        T ((extChartAt (𝓡 4) a).symm z)
          (fun s : Fin 2 => chartFrame a z (![i,j] s))⟩).2

theorem actualAdjointChartTwoTensor_eq :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2)
      (a : ASDGeometry.Complement G) (i j : Fin 4) (z : Model 4)
      (hz : z ∈ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a),
    actualAdjointChartTwoTensor E J T a i j z =
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearEquivAt
        ℝ ((extChartAt (𝓡 4) a).symm z) hz.2
        (T ((extChartAt (𝓡 4) a).symm z) ![chartFrame a z i,chartFrame a z j]) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T a i j z hz
  have hvec : (fun s : Fin 2 => chartFrame a z (![i,j] s)) =
      ![chartFrame a z i,chartFrame a z j] := by
    funext s
    fin_cases s <;> rfl
  change (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    ⟨(extChartAt (𝓡 4) a).symm z,
      T ((extChartAt (𝓡 4) a).symm z) (fun s : Fin 2 => chartFrame a z (![i,j] s))⟩).2 = _
  rw [hvec]
  rfl

theorem actualAdjointChartTwoTensor_contDiffOn :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2),
      SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (a : ASDGeometry.Complement G) (i j : Fin 4),
      ContDiffOn ℝ ∞ (actualAdjointChartTwoTensor E J T a i j)
        (chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT a i j
  exact hT a ![i,j]

variable (g : ASDGeometry.Metric G) {r : ℕ}
  (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

theorem actualAdjointEnergy_fixedChart :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2)
      (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a →
      ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T
          ((extChartAt (𝓡 4) a).symm z)‖ ^ 2 =
        ∑ j : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
          (chartMetric g a z)⁻¹ j l * ((chartMetric g a z)⁻¹ i k *
            ⟪actualAdjointChartTwoTensor E J T a i j z,
              actualAdjointChartTwoTensor E J T a k l z⟫_ℝ) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T a z hz
  rw [actualWeightedTwoTensor_norm_sq_fixedChart ASDAdjoint.AdjointModel g basis T a z hz.1]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [actualAdjointChartTwoTensor_eq E J T a i j z hz,
    actualAdjointChartTwoTensor_eq E J T a k l z hz,
    continuousLinearEquivAt_inner E J a ((extChartAt (𝓡 4) a).symm z) hz.2]

/-- The exact original rank-two energy density is a continuous scalar for
every genuine original smooth adjoint tensor. No preferred-frame regularity
is added to Geometry or to the tensor's assumptions. -/
theorem actualAdjointEnergy_continuous :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2),
      SmoothTensor ASDAdjoint.AdjointModel T →
      Continuous (fun q => ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T q‖ ^ 2) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT
  let f : ASDGeometry.Complement G → ℝ := fun q =>
    ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T q‖ ^ 2
  apply continuous_iff_continuousAt.mpr
  intro a
  let e := extChartAt (𝓡 4) a
  let U := chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a
  let S : Model 4 → ℝ := fun z =>
    ∑ j : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
      (chartMetric g a z)⁻¹ j l * ((chartMetric g a z)⁻¹ i k *
        ⟪actualAdjointChartTwoTensor E J T a i j z,
          actualAdjointChartTwoTensor E J T a k l z⟫_ℝ)
  have hS : ContinuousOn S U := by
    apply continuousOn_finsetSum
    intro j _
    apply continuousOn_finsetSum
    intro l _
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro k _
    have hG (s t : Fin 4) : ContinuousOn (fun z => (chartMetric g a z)⁻¹ s t) U :=
      (nativeInverseChartMetricCoefficient_contDiffOn g a s t).continuousOn.mono
        (fun _ hz => hz.1)
    exact (hG j l).mul ((hG i k).mul
      ((actualAdjointChartTwoTensor_contDiffOn E J T hT a i j).continuousOn.inner
        (actualAdjointChartTwoTensor_contDiffOn E J T hT a k l).continuousOn))
  have heq : Set.EqOn (fun z => f (e.symm z)) S U := by
    intro z hz
    exact actualAdjointEnergy_fixedChart E J g basis T a z hz
  have hloc : ContinuousOn (fun z => f (e.symm z)) U :=
    (continuousOn_congr heq).mpr hS
  have hu : e a ∈ U := by
    refine ⟨mem_extChartAt_target a, ?_⟩
    change e.symm (e a) ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet
    rw [extChartAt_to_inv]
    exact mem_baseSet_trivializationAt _ _ a
  have hUa : U ∈ 𝓝 (e a) :=
    (nativeWeakChartDomain_isOpen (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a).mem_nhds hu
  have hc : ContinuousAt (fun x => f (e.symm (e x))) a :=
    (hloc.continuousAt hUa).comp (continuousAt_extChartAt (I := 𝓡 4) a)
  apply hc.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 4) a] with x hx
  exact congrArg f (e.left_inv hx).symm

end KnotHolonomy.ContractRevision20261020.NativeAdjointScalarEnergy
