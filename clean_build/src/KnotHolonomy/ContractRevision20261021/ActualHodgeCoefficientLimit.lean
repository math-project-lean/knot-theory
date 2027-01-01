import KnotHolonomy.ContractRevision20261021.CoreGraphSequence
import KnotHolonomy.ContractRevision20261021.TensorReconstruction
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeMetricNorm
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeConjugation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
SOURCE ONLY. A common subsequence is extracted using the two NEW L2
limits. The original Hodge isometry is used solely as a pointwise scalar
norm identity for the SAME actual alternating form. The literal Hodge
image is then identified with the output limit almost everywhere.

No old vector measurability or old eLpNorm is transported. In particular,
measurability of the literal Hodge image is not assumed in order to prove
this almost-everywhere identity. This file does not construct a Sobolev
completion, nor claim reverse density or a Hodge map on arbitrary tensors.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeCoefficientLimit
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

section Limits
variable {X U V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup U] [NormedAddCommGroup V]

/-- Two actual L2 limits and a pointwise difference-norm identity determine
the same output almost everywhere. Both subsequences come from the given
L2 limits; the function `output` has no measurability premise. -/
theorem ae_eq_of_L2_limits_of_difference_norm
    (mu : Measure X) (a : ℕ → X → U) (b : ℕ → X → V)
    (aLim : X → U) (bLim output : X → V)
    (ha : Tendsto (fun n => eLpNorm (a n - aLim) 2 mu) atTop (𝓝 0))
    (hb : Tendsto (fun n => eLpNorm (b n - bLim) 2 mu) atTop (𝓝 0))
    (hdiff : ∀ n q, ‖b n q - output q‖ = ‖a n q - aLim q‖) :
    bLim =ᵐ[mu] output := by
  have haM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ha
  have hbM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hb
  obtain ⟨na, hna, hap⟩ := haM.exists_seq_tendsto_ae
  obtain ⟨nb, hnb, hbp⟩ := (hbM.comp hna.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hap, hbp] with q haq hbq
  have haPoint : Tendsto (fun n => a (na (nb n)) q) atTop (𝓝 (aLim q)) := by
    simpa only [Function.comp_def] using haq.comp hnb.tendsto_atTop
  have hbPoint : Tendsto (fun n => b (na (nb n)) q) atTop (𝓝 (bLim q)) := by
    simpa only [Function.comp_def] using hbq
  have houtput : Tendsto (fun n => b (na (nb n)) q) atTop (𝓝 (output q)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [hdiff] using tendsto_iff_norm_sub_tendsto_zero.mp haPoint
  exact tendsto_nhds_unique hbPoint houtput
end Limits

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)

local instance hodgeLimitMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

/-- Pointwise norm equality for a genuine alternating physical form,
including rough forms. No smoothness or vector measurability is used. -/
theorem actualHodge_coefficient_norm
    (F : KnotHolonomy.FullContracts20261013.ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) :
    ‖nativeTensorCoefficient E J g
      (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap) q‖ =
      ‖nativeTensorCoefficient E J g (fun x => (F x).toContinuousMultilinearMap) q‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hsq :
      ‖nativeTensorCoefficient E J g
        (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap) q‖ ^ 2 =
      ‖nativeTensorCoefficient E J g
        (fun x => (F x).toContinuousMultilinearMap) q‖ ^ 2 := by
    change ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ASDAdjoint.AdjointModel g KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1)
        (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap) q‖ ^ 2 =
      ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ASDAdjoint.AdjointModel g KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (fun x => (F x).toContinuousMultilinearMap) q‖ ^ 2
    rw [weightedTensor_norm_eq_original, weightedTensor_norm_eq_original]
    exact nativeHodge_nativeCoefficient_norm_sq E J g F q
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The literal physical difference is used before the same pointwise
Hodge isometry. The two NEW coefficient functions remain unchanged. -/
theorem actualHodge_coefficient_difference_norm
    (F H : KnotHolonomy.FullContracts20261013.ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) :
    ‖nativeTensorCoefficient E J g
        (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap) q -
      nativeTensorCoefficient E J g
        (fun x => (ASDGeometry.hodgeAt G g x (H x)).toContinuousMultilinearMap) q‖ =
      ‖nativeTensorCoefficient E J g (fun x => (F x).toContinuousMultilinearMap) q -
        nativeTensorCoefficient E J g (fun x => (H x).toContinuousMultilinearMap) q‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hinput : (fun x => (F x - H x).toContinuousMultilinearMap) =
      (fun x => (F x).toContinuousMultilinearMap) -
        (fun x => (H x).toContinuousMultilinearMap) := by
    funext x
    apply ContinuousMultilinearMap.ext
    intro v
    rfl
  have houtput :
      (fun x => (ASDGeometry.hodgeAt G g x (F x - H x)).toContinuousMultilinearMap) =
      (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap) -
        (fun x => (ASDGeometry.hodgeAt G g x (H x)).toContinuousMultilinearMap) := by
    funext x
    have hstar : ASDGeometry.hodgeAt G g x (F x - H x) =
        ASDGeometry.hodgeAt G g x (F x) - ASDGeometry.hodgeAt G g x (H x) := by
      calc
        ASDGeometry.hodgeAt G g x (F x - H x) =
            ASDGeometry.hodgeAt G g x (F x + (-1 : ℝ) • H x) := by
          apply congrArg (ASDGeometry.hodgeAt G g x)
          module
        _ = ASDGeometry.hodgeAt G g x (F x) +
            (-1 : ℝ) • ASDGeometry.hodgeAt G g x (H x) := by
          rw [nativeHodgeAt_add, nativeHodgeAt_smul]
        _ = _ := by module
    rw [hstar]
    apply ContinuousMultilinearMap.ext
    intro v
    rfl
  have hn := actualHodge_coefficient_norm E J g (fun x => F x - H x) q
  rw [hinput, houtput] at hn
  simpa only [nativeTensorCoefficient, weightedTensor_sub, Pi.sub_apply] using hn

/-- The Hodge image of this SAME rough physical form is the output NEW
L2 limit. This conclusion supplies the almost-everywhere identification;
it does not require Hodge-image measurability as an input. -/
theorem actualHodge_coefficients_ae_of_L2_limits
    (mu : ASDGeometry.VolumeMeasure G)
    (a : ℕ → KnotHolonomy.FullContracts20261013.ASDClosedGraph.TwoForm E)
    (F : KnotHolonomy.FullContracts20261013.ASDClosedGraph.TwoForm E)
    (v : ASDGeometry.Complement G → EuclideanSpace ℝ
      ((Fin 2 → Fin 4) × Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension))
    (ha : Tendsto (fun n => eLpNorm
      (nativeTensorCoefficient E J g (fun x => (a n x).toContinuousMultilinearMap) -
        nativeTensorCoefficient E J g (fun x => (F x).toContinuousMultilinearMap))
      2 mu) atTop (𝓝 0))
    (hb : Tendsto (fun n => eLpNorm
      (nativeTensorCoefficient E J g
        (fun x => (ASDGeometry.hodgeAt G g x (a n x)).toContinuousMultilinearMap) - v)
      2 mu) atTop (𝓝 0)) :
    nativeTensorCoefficient E J g
      (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap) =ᵐ[mu] v := by
  exact (ae_eq_of_L2_limits_of_difference_norm mu
    (fun n => nativeTensorCoefficient E J g (fun x => (a n x).toContinuousMultilinearMap))
    (fun n => nativeTensorCoefficient E J g
      (fun x => (ASDGeometry.hodgeAt G g x (a n x)).toContinuousMultilinearMap))
    (nativeTensorCoefficient E J g (fun x => (F x).toContinuousMultilinearMap)) v
    (nativeTensorCoefficient E J g
      (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap)) ha hb
    (fun n q => actualHodge_coefficient_difference_norm E J g (a n) F q)).symm

#print axioms ae_eq_of_L2_limits_of_difference_norm
#print axioms actualHodge_coefficient_norm
#print axioms actualHodge_coefficient_difference_norm
#print axioms actualHodge_coefficients_ae_of_L2_limits
end KnotHolonomy.ContractRevision20261021.ActualHodgeCoefficientLimit
