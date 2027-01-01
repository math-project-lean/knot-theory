import KnotHolonomy.ContractRevision20261020.NativeCurvatureCoefficientPolynomial
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeConjugation
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeMetricNorm
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorReconstruction
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The actual original self-dual equation survives the same-curvature limit.
A common almost-everywhere subsequence is used, so the pointwise original
Hodge operator need not be assigned an additional moving-frame measurability
hypothesis. The original metric, measure, curvature and target remain fixed. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeASDCurvatureLimit
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeWeakCurvatureConstruction NativeMetricCoordinates NativeCovariantCalculus
open NativeCurvatureLpConvergence NativeCurvatureCoefficientPolynomial
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)

theorem originalSelfDualPart_sub (F H : ASDClosedGraph.TwoForm E) :
    ASDClosedGraph.selfDualPart E g (F-H) =
      ASDClosedGraph.selfDualPart E g F - ASDClosedGraph.selfDualPart E g H := by
  letI := G.ambientCharts; letI := G.ambientManifold
  funext q
  have hneg (B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] Fiber E q) :
      (-1 : ℝ) • B = -B := by
    apply ContinuousAlternatingMap.ext
    intro v
    change (-1 : ℝ) • B v = -(B v)
    exact neg_one_smul ℝ _
  have hn : ASDGeometry.hodgeAt G g q (-H q) = -ASDGeometry.hodgeAt G g q (H q) := by
    exact (congrArg (ASDGeometry.hodgeAt G g q) (hneg (H q)).symm).trans
      ((nativeHodgeAt_smul G g q (-1 : ℝ) (H q)).trans
        (hneg (ASDGeometry.hodgeAt G g q (H q))))
  have hs : ASDGeometry.hodgeAt G g q (F q-H q) =
      ASDGeometry.hodgeAt G g q (F q)-ASDGeometry.hodgeAt G g q (H q) := by
    rw [sub_eq_add_neg, nativeHodgeAt_add, hn, ← sub_eq_add_neg]
  change (1 / 2 : ℝ) • (F q-H q + ASDGeometry.hodgeAt G g q (F q-H q)) =
    (1 / 2 : ℝ) • (F q + ASDGeometry.hodgeAt G g q (F q)) -
      (1 / 2 : ℝ) • (H q + ASDGeometry.hodgeAt G g q (H q))
  rw [hs]
  module

/-- Exact contraction for differences of the original self-dual coefficients. -/
theorem originalSelfDualPart_coefficient_difference_bound
    (F H : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    ‖(curvatureCoefficients E J g (ASDClosedGraph.selfDualPart E g F) -
      curvatureCoefficients E J g (ASDClosedGraph.selfDualPart E g H)) q‖ ≤
      ‖(curvatureCoefficients E J g F - curvatureCoefficients E J g H) q‖ := by
  have h := nativeSelfDualPart_nativeCoefficient_sq_le E J g (F-H) q
  change ‖curvatureCoefficients E J g (ASDClosedGraph.selfDualPart E g (F-H)) q‖^2 ≤
    ‖curvatureCoefficients E J g (F-H) q‖^2 at h
  rw [originalSelfDualPart_sub, curvatureCoefficients_sub, curvatureCoefficients_sub] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem originalSelfDualPart_coefficient_tendsto {ι : Type*} {l : Filter ι}
    (sequence : ι → ASDClosedGraph.TwoForm E) (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G)
    (hconv : Tendsto (fun N => curvatureCoefficients E J g (sequence N) q) l
      (𝓝 (curvatureCoefficients E J g F q))) :
    Tendsto (fun N => curvatureCoefficients E J g (ASDClosedGraph.selfDualPart E g (sequence N)) q)
      l (𝓝 (curvatureCoefficients E J g (ASDClosedGraph.selfDualPart E g F) q)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun N => originalSelfDualPart_coefficient_difference_bound E J g (sequence N) F q)
  exact tendsto_iff_norm_sub_tendsto_zero.mp hconv

/-- Vanishing of the literal metric array forces vanishing of the SAME
original alternating form, through the verified pointwise reconstruction. -/
theorem curvature_eq_zero_of_coefficient_eq_zero
    (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G)
    (h : curvatureCoefficients E J g F q = 0) : F q = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hzero : CovariantWeakSobolev.weightedTensor AdjointModel g
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1)
      (fun x => (F x).toContinuousMultilinearMap) q =
    CovariantWeakSobolev.weightedTensor AdjointModel g
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1)
      (0 : ASDAdjoint.CovariantTensor E 2) q := by
    rw [actualWeightedTensor_zero]
    exact h
  have ht := actualWeightedTensor_pointwise_injective AdjointModel g
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis
    (fun _ => 1) q (by norm_num)
    (fun x => (F x).toContinuousMultilinearMap) (0 : ASDAdjoint.CovariantTensor E 2) hzero
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun T => T v) ht

local instance nativeASDCurvatureLimitMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
variable (μ : ASDGeometry.VolumeMeasure G)

/-- Actual L2 curvature convergence and vanishing of the actual original
core targets force the actual limiting curvature to be anti-self-dual a.e.
The same statement applies to each original restricted metric measure. -/
theorem originalASD_of_curvature_and_target_limits
    (sequence : ℕ → ASDClosedGraph.TwoForm E) (F : ASDClosedGraph.TwoForm E)
    (hcurvature : Tendsto (fun N => eLpNorm
      (curvatureCoefficients E J g (sequence N) - curvatureCoefficients E J g F) 2 μ)
      atTop (𝓝 0))
    (htarget : Tendsto (fun N => eLpNorm
      (curvatureCoefficients E J g (ASDClosedGraph.selfDualPart E g (sequence N))) 2 μ)
      atTop (𝓝 0)) :
    ∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0 := by
  obtain ⟨ns,hns,hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      hcurvature).exists_seq_tendsto_ae
  have htarget' : Tendsto (fun N => eLpNorm
      (curvatureCoefficients E J g (ASDClosedGraph.selfDualPart E g (sequence N)) - 0) 2 μ)
      atTop (𝓝 0) := by
    simpa only [sub_zero] using htarget
  have htargetMeasure := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) htarget'
  obtain ⟨ms,hms,hzero⟩ := (htargetMeasure.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hpoint,hzero] with q hq hz
  have hactual := originalSelfDualPart_coefficient_tendsto E J g
    (fun N => sequence (ns (ms N))) F q (hq.comp hms.tendsto_atTop)
  have heq : curvatureCoefficients E J g (ASDClosedGraph.selfDualPart E g F) q = 0 :=
    tendsto_nhds_unique hactual hz
  exact curvature_eq_zero_of_coefficient_eq_zero E J g (ASDClosedGraph.selfDualPart E g F) q heq

/-- Direct same-F consumer for a genuine original core-graph sequence after
the original one-form/first-jet L4/L2 estimates have been established. -/
theorem originalASD_of_L4_L2_and_target_limits
    (a : ℕ → ASDAdjoint.CovariantTensor E 1) (b : ASDAdjoint.CovariantTensor E 1)
    (da : ℕ → ASDAdjoint.CovariantTensor E 2) (db : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E)
    (ha : ∀ N, MemLp (ASDDomains.nativeTensorCoefficient E J g (a N)) 4 μ)
    (hb : MemLp (ASDDomains.nativeTensorCoefficient E J g b) 4 μ)
    (hda : ∀ N, MemLp (ASDDomains.nativeTensorCoefficient E J g (da N)) 2 μ)
    (hdb : MemLp (ASDDomains.nativeTensorCoefficient E J g db) 2 μ)
    (hconvA : Tendsto (fun N => eLpNorm
      (ASDDomains.nativeTensorCoefficient E J g (a N) -
        ASDDomains.nativeTensorCoefficient E J g b) 4 μ) atTop (𝓝 0))
    (hconvD : Tendsto (fun N => eLpNorm
      (ASDDomains.nativeTensorCoefficient E J g (da N) -
        ASDDomains.nativeTensorCoefficient E J g db) 2 μ) atTop (𝓝 0))
    (htarget : Tendsto (fun N => eLpNorm (curvatureCoefficients E J g
      (ASDClosedGraph.selfDualPart E g (actualWeakCurvature E (a N) (da N) Fref))) 2 μ)
      atTop (𝓝 0)) :
    ∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g (actualWeakCurvature E b db Fref) q = 0 := by
  exact originalASD_of_curvature_and_target_limits E J g μ
    (fun N => actualWeakCurvature E (a N) (da N) Fref) (actualWeakCurvature E b db Fref)
    (actualWeakCurvature_L4_L2_tendsto E J g μ a b da db Fref ha hb hda hdb hconvA hconvD) htarget

#print axioms originalASD_of_curvature_and_target_limits
#print axioms originalASD_of_L4_L2_and_target_limits

end KnotHolonomy.ContractRevision20261020.NativeASDCurvatureLimit
