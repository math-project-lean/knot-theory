import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03NativeCovariantCorrection
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff ENNReal
open Filter MeasureTheory
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeChartWeakJets
open NativeInvariantSmoothing NativeFiniteJets NativeCompactTestStages NativeEuclideanL2
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ}
variable (R : NativeOrderedTensorData A V B q) (i : A.Chart) (w : Fin q → A.Model)
  (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
def actualTensorSlotDecoder (a : Fin q → Fin A.dimension) :
    NativeE 3 →L[ℝ] NativeOrdered A.dimension q (V i) := by
  letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
  exact (LinearMap.toContinuousLinearMap (orderedCoefficientReconstructionLinear A.dimension q (V i))).comp
    ((ContinuousLinearMap.single ℝ (fun _ : Fin q → Fin A.dimension => V i) a).comp
      (Geometry.GG37.nativeColour A V B i).symm.toContinuousLinearEquiv.toContinuousLinearMap)

def actualTensorL2 (s : nativeChartStage R.toNativeLinearTransport i K) :
    Lp (NativeOrdered A.dimension q (V i)) 2 (volume : Measure A.Model) :=
  ∑ a, (actualTensorSlotDecoder (B := B) i a).compLpL 2 volume
    (ordinaryCoefficientL2 R i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) K hK hKU s)

theorem actualTensorSlotDecoder_reconstruct (T : NativeOrdered A.dimension q (V i)) :
    (∑ a, actualTensorSlotDecoder (B := B) i a (nativeColourReadout B i
      (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) T)) = T := by
  classical
  letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
  let L := LinearMap.toContinuousLinearMap (orderedCoefficientReconstructionLinear A.dimension q (V i))
  let c := fun a : Fin q → Fin A.dimension => T (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j))
  change (∑ a, L ((ContinuousLinearMap.single ℝ (fun _ : Fin q → Fin A.dimension => V i) a)
    ((Geometry.GG37.nativeColour A V B i).symm ((Geometry.GG37.nativeColour A V B i) (c a))))) = T
  simp only [LinearIsometryEquiv.symm_apply_apply]
  rw [← map_sum]
  have hh : (∑ a, (ContinuousLinearMap.single ℝ (fun _ : Fin q → Fin A.dimension => V i) a) (c a)) = c := by
    funext b
    simp
  rw [hh]
  exact actualModelTensorFromCoefficients_reconstruct T

theorem actualTensorL2_ae (s : nativeChartStage R.toNativeLinearTransport i K) :
    (actualTensorL2 R i K hK hKU s : A.Model → NativeOrdered A.dimension q (V i)) =ᵐ[volume] s.val.val i := by
  let w := fun (a : Fin q → Fin A.dimension) (j : Fin q) => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)
  let u := fun a => ordinaryCoefficientL2 R i (w a) K hK hKU s
  let L := actualTensorSlotDecoder (B := B) i (q := q)
  have hk (a : Fin q → Fin A.dimension) : ((L a).compLpL 2 volume (u a) : A.Model → NativeOrdered A.dimension q (V i)) =ᵐ[volume]
      fun x => L a (nativeColourReadout B i (w a) (s.val.val i x)) := by
    filter_upwards [(L a).coeFn_compLpL (u a),ordinaryCoefficientL2_ae R i (w a) K hK hKU s] with x hx hy
    change (u a) x = _ at hy
    rw [hx,hy,coefficientField_value,one_smul]
  have hh := finiteLpSum_readback Finset.univ _ _ hk
  filter_upwards [hh] with x hx
  exact hx.trans (actualTensorSlotDecoder_reconstruct i (B := B) (s.val.val i x))

theorem actualTensorL2_tendsto_zero_of_weighted (g : NativeMetricData A)
    (s : ℕ → nativeChartStage R.toNativeLinearTransport i K)
    (hc : ∀a : Fin q → Fin A.dimension, Tendsto (fun n => weightedCoefficientL2 R g i
      (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) K hK hKU (s n)) atTop (𝓝 0)) :
    Tendsto (fun n => actualTensorL2 R i K hK hKU (s n)) atTop (𝓝 0) := by
  let w := fun (a : Fin q → Fin A.dimension) (j : Fin q) => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)
  let L := actualTensorSlotDecoder (B := B) i (q := q)
  have ha (a : Fin q → Fin A.dimension) := ((L a).compLpL 2 volume).continuous.tendsto 0 |>.comp
    (ordinaryCoefficientL2_tendsto_zero_of_weighted R g i (w a) K hK hKU s (hc a))
  simpa only [actualTensorL2,Function.comp_apply,map_zero,Finset.sum_const_zero] using
    tendsto_finset_sum Finset.univ (fun a _ => ha a)
end NativeChartWeakJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.actualTensorL2_ae
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.actualTensorL2_tendsto_zero_of_weighted
