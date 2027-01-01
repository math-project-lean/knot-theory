import KnotHolonomy.ContractRevision20261029.ActualEndTensorCoreLimit
import KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureFirstJet

set_option maxRecDepth 8192

/-! Quantitative convergence of the SAME original core tensors and
their original covariant derivatives in actual product-end coordinates.
This supplies the limits needed for genuine weak end differentiation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualEndTensorCoreConvergence
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.CoreApproximation
open KnotHolonomy.ContractRevision20261021.CoreDerivative
open KnotHolonomy.ContractRevision20261021.DerivativeSequenceLimit
open KnotHolonomy.ContractRevision20261021.CompletedDerivative
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open ActualEndTensorReadout ActualEndTensorCoreLimit ActualWeakCurvatureFirstJet
open ActualWeakEndProductEnergy ActualWeakEndBandTime

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
theorem actualEndTensorComponent_tendsto_eLpNorm
    {r : ℕ} (sequence : ℕ → CovariantTensor S.bundle r) (T : CovariantTensor S.bundle r)
    (z0 : Circle) (side : Bool) (index : Fin r → Fin 4)
    (hs : ∀ N, Continuous (actualEndTensorComponent S (sequence N) z0 side index))
    (hsLp : ∀ N, MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (sequence N)) 2 S.measure)
    (hTLp : MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure)
    (hconv : Tendsto (fun N => eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (sequence N) -
        nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure)
      atTop (𝓝 0)) :
    Tendsto (fun N => eLpNorm
      (actualEndTensorComponent S (sequence N) z0 side index -
        actualEndTensorComponent S T z0 side index) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0) := by
  have hm := actualEndTensorComponent_aestronglyMeasurable_of_limit S hS
    sequence T z0 side index hs hconv
  have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z0 side
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  have hbound (N : ℕ) : eLpNorm
      (actualEndTensorComponent S (sequence N) z0 side index -
        actualEndTensorComponent S T z0 side index) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) ≤
        ((4^r : ℕ) : ℝ≥0∞) * eLpNorm
          (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (sequence N) -
            nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure := by
    let f := nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (sequence N) -
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T
    have hcoef : AEStronglyMeasurable f S.measure := (hsLp N).aestronglyMeasurable.sub hTLp.aestronglyMeasurable
    have hineq : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
        ‖(actualEndTensorComponent S (sequence N) z0 side index -
          actualEndTensorComponent S T z0 side index) p‖₊ ≤
        ((4^r : ℕ) : NNReal) * ‖(f ∘ nativeProductEndPoint S.completion side) p‖₊ := by
      filter_upwards [ht] with p hp
      exact_mod_cast actualEndTensorComponent_sub_norm_le S hS (sequence N) T z0 side index p hp
    have hb := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      ((hs N).aestronglyMeasurable.sub hm) hineq 2
    have hb' : eLpNorm
        (actualEndTensorComponent S (sequence N) z0 side index -
          actualEndTensorComponent S T z0 side index) 2
        (nativeProductEndTailMeasure K (nu : ℝ) side) ≤
        ((4^r : ℕ) : ℝ≥0∞) * eLpNorm
          (f ∘ nativeProductEndPoint S.completion side) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side) := by
      simpa only [ENNReal.smul_def,ENNReal.coe_natCast,smul_eq_mul] using hb
    apply hb'.trans
    rw [eLpNorm_comp_measurePreserving hcoef.restrict hmp]
    exact mul_le_mul le_rfl (eLpNorm_mono_measure f Measure.restrict_le_self) bot_le bot_le
  have hu : Tendsto (fun N => ((4^r : ℕ) : ℝ≥0∞) * eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (sequence N) -
        nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv
      (Or.inr (by simp : ((4^r : ℕ) : ℝ≥0∞) ≠ ⊤))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => bot_le) hbound

include hS in
theorem originalPhysical_end_core_tendsto (r k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k)
    (T : CovariantTensor S.bundle r)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k (fun _ => 1) v T)
    (b : ℕ → OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k)
    (hb : Tendsto (fun N => jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k (b N)) atTop (𝓝 v.val))
    (z0 : Circle) (side : Bool) (index : Fin r → Fin 4) :
    Tendsto (fun N => eLpNorm
      (actualEndTensorComponent S (b N).val.val z0 side index -
        actualEndTensorComponent S T z0 side index) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0) := by
  apply actualEndTensorComponent_tendsto_eLpNorm S hS (fun N => (b N).val.val) T z0 side index
    (fun N => actualEndTensorComponent_continuous S hS (b N).val.val
      (b N).val.property.1 z0 side index) _
    (originalPhysical_coefficient_memLp_two S r k v T hT)
    (originalPhysical_core_zero_tendsto S r k v T hT b hb)
  intro N
  have hj := (b N).val.property.2 (0 : Fin (k+1))
  simpa only [Fin.val_zero,nativeWeightedJet_order_zero S.bundle S.adjoint
    S.metricData.metric S.reference S.nativeAdjoint (b N).val.val] using hj

/-- One genuine original H2 curvature sequence supplies both actual F
and its SAME first weak derivative in actual end L2. The derivative
approximants are the literal covariant derivatives of these same cores. -/
theorem actualWeakCurvature_exists_same_end_core_pair
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∃ b : ℕ → OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 2,
      ∀ (z0 : Circle) (side : Bool),
      (∀ index : Fin 2 → Fin 4,
        Tendsto (fun N => eLpNorm
          (actualEndTensorComponent S (b N).val.val z0 side index -
            actualEndTensorComponent S
              (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)
              z0 side index) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0)) ∧
      (∀ index : Fin 3 → Fin 4,
        Tendsto (fun N => eLpNorm
          (actualEndTensorComponent S (originalCoreCovariantDerivative S hS 2 1 (b N)).val.val
              z0 side index -
            actualEndTensorComponent S (actualWeakCurvatureDerivative S hS hAbelian u)
              z0 side index) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0)) := by
  let v := actualCurvatureSobolevTwo S hS hAbelian u
  obtain ⟨b,hb⟩ := sobolev_core_sequence S 2 2 v
  obtain ⟨w,hw,_⟩ := originalCoreCovariantDerivative_sequence_limit_bound S hS 2 1 v b hb
  have hzero := originalDerivative_sequence_zero_class S hS 2 1 v w b hb hw
  have hD := originalDerivative_physical_canonicalFirst_of_zero_class S hS 2 1 v w hzero
  refine ⟨b,?_⟩
  intro z0 side
  constructor
  · intro index
    exact originalPhysical_end_core_tendsto S hS 2 2 v _
      (actualCurvatureSobolevTwo_realizes_regular S hS hAbelian u) b hb z0 side index
  · intro index
    exact originalPhysical_end_core_tendsto S hS 3 1 w _ hD
      (fun N => originalCoreCovariantDerivative S hS 2 1 (b N)) hw z0 side index

#print axioms originalPhysical_end_core_tendsto
#print axioms actualWeakCurvature_exists_same_end_core_pair
end KnotHolonomy.ContractRevision20261029.ActualEndTensorCoreConvergence
end
