import KnotHolonomy.ContractRevision20261020.NativeAllTensorIntrinsicNorm
import KnotHolonomy.ContractRevision20261020.NativeWeakDerivativeUniqueness
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
The scalar energy of every genuine original adjoint tensor is smooth even
when no regularity of the preferred frame selector is assumed. The proof
uses one fixed original isometric fiber chart and the literal inverse metric.
The regularized norm is bounded by the same original unweighted tensor norm.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeMetricCoordinates NativeAdjointChartIsometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- The actual tensor in a single fixed original adjoint chart, in any rank. -/
def nativeAdjointChartTensor {p : ℕ} :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    Tensor (n := 4) (V := ASDAdjoint.Fiber E) p → ASDGeometry.Complement G →
      (Fin p → Fin 4) → Model 4 → ASDAdjoint.AdjointModel := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact fun T a index z =>
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
      ⟨(extChartAt (𝓡 4) a).symm z,
        T ((extChartAt (𝓡 4) a).symm z) (fun j => chartFrame a z (index j))⟩).2

theorem nativeAdjointChartTensor_contDiffOn {p : ℕ} :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (a : ASDGeometry.Complement G) (index : Fin p → Fin 4),
      ContDiffOn ℝ ∞ (nativeAdjointChartTensor E J T a index)
        (chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT a index
  exact hT a index

variable (g : ASDGeometry.Metric G) {r : ℕ}
  (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

theorem nativeAdjointTensorEnergy_fixedChart {p : ℕ} :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a →
      ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T
          ((extChartAt (𝓡 4) a).symm z)‖^2 =
        ∑ i : Fin p → Fin 4, ∑ k : Fin p → Fin 4,
          (∏ j : Fin p, (chartMetric g a z)⁻¹ (i j) (k j)) *
            ⟪nativeAdjointChartTensor E J T a i z,nativeAdjointChartTensor E J T a k z⟫_ℝ := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T a z hz
  rw [actualWeightedTensor_norm_sq_fixedChart ASDAdjoint.AdjointModel g basis T a z hz.1]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  exact (continuousLinearEquivAt_inner E J a ((extChartAt (𝓡 4) a).symm z) hz.2 _ _).symm

/-- Genuine C-infinity regularity of the SAME original scalar tensor energy.
Only the given SmoothTensor premise occurs, with no array-selector premise. -/
theorem nativeAdjointTensorEnergy_contMDiff {p : ℕ} :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      SmoothTensor ASDAdjoint.AdjointModel T →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞
        (fun q => ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T q‖^2) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT a
  let f : ASDGeometry.Complement G → ℝ := fun q =>
    ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T q‖^2
  let e := extChartAt (𝓡 4) a
  let U := chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a
  let S : Model 4 → ℝ := fun z =>
    ∑ i : Fin p → Fin 4, ∑ k : Fin p → Fin 4,
      (∏ j : Fin p, (chartMetric g a z)⁻¹ (i j) (k j)) *
        ⟪nativeAdjointChartTensor E J T a i z,nativeAdjointChartTensor E J T a k z⟫_ℝ
  have hS : ContDiffOn ℝ ∞ S U := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro k _
    have hG : ContDiffOn ℝ ∞
        (fun z => ∏ j : Fin p, (chartMetric g a z)⁻¹ (i j) (k j)) U := by
      apply contDiffOn_prod
      intro j _
      exact (nativeInverseChartMetricCoefficient_contDiffOn g a (i j) (k j)).mono
        (fun _ hz => hz.1)
    exact hG.mul ((nativeAdjointChartTensor_contDiffOn E J T hT a i).inner ℝ
      (nativeAdjointChartTensor_contDiffOn E J T hT a k))
  have heq : Set.EqOn (fun z => f (e.symm z)) S U := by
    intro z hz
    exact nativeAdjointTensorEnergy_fixedChart E J g basis T a z hz
  have hloc : ContDiffOn ℝ ∞ (fun z => f (e.symm z)) U :=
    (contDiffOn_congr heq).mpr hS
  have hu : e a ∈ U := by
    refine ⟨mem_extChartAt_target a, ?_⟩
    change e.symm (e a) ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet
    rw [extChartAt_to_inv]
    exact mem_baseSet_trivializationAt _ _ a
  have hUa : U ∈ 𝓝 (e a) :=
    (nativeWeakChartDomain_isOpen (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a).mem_nhds hu
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun x => f (e.symm (e x))) a :=
    (hloc.contDiffAt hUa).contMDiffAt.comp a contMDiffAt_extChartAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 4) a] with x hx
  exact congrArg f (e.left_inv hx).symm

/-- Actual regularized norm with no constant tail on the infinite-volume ends. -/
def nativeTensorRegularizedNorm {p : ℕ} (epsilon : ℝ) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    Tensor (n := 4) (V := ASDAdjoint.Fiber E) p → ASDGeometry.Complement G → ℝ := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact fun T q => Real.sqrt
    (epsilon^2 + ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T q‖^2) - epsilon

theorem nativeTensorRegularizedNorm_bounds {p : ℕ} (epsilon : ℝ) (hepsilon : 0 ≤ epsilon) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (q : ASDGeometry.Complement G),
      0 ≤ nativeTensorRegularizedNorm E J g basis epsilon T q ∧
      nativeTensorRegularizedNorm E J g basis epsilon T q ≤
        ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T q‖ := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T q
  let N := ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T q‖
  have hN : 0 ≤ N := norm_nonneg _
  have hlo : epsilon ≤ Real.sqrt (epsilon^2+N^2) :=
    (Real.le_sqrt hepsilon (by positivity)).mpr (by nlinarith [sq_nonneg N])
  have hhi : Real.sqrt (epsilon^2+N^2) ≤ epsilon+N :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  change 0 ≤ Real.sqrt (epsilon^2+N^2)-epsilon ∧
    Real.sqrt (epsilon^2+N^2)-epsilon ≤ N
  exact ⟨sub_nonneg.mpr hlo,by linarith⟩

theorem nativeTensorRegularizedNorm_contMDiff {p : ℕ} (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      SmoothTensor ASDAdjoint.AdjointModel T →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (nativeTensorRegularizedNorm E J g basis epsilon T) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT q
  have hn := (nativeAdjointTensorEnergy_contMDiff E J g basis T hT) q
  have hp : 0 < epsilon^2 +
      ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T q‖^2 := by positivity
  have hsqrt := (Real.contDiffAt_sqrt (n := ∞) hp.ne').contMDiffAt
  have hs : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞
      (fun x => Real.sqrt (epsilon^2+
        ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T x‖^2)) q :=
    hsqrt.comp q (contMDiffAt_const.add hn)
  exact hs.sub contMDiffAt_const

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
