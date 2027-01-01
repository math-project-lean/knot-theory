import KnotHolonomy.ContractRevision20261029.ActualEndTensorTests
import KnotHolonomy.ContractRevision20261029.PositiveTimeWeakIntegration
import KnotHolonomy.ContractRevision20261029.ActualWeakEndFirstJetL2

/-! The SAME weak curvature has its genuine distributional time
derivative on the ORIGINAL product end. One original H2 curvature core
and its literal covariant derivatives give both limits. No time
differentiability or smoothness of the weak curvature is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureTimeDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeProductEndFields NativeProductEndInverse NativeProductEndSmoothOneForm
open NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CorePhysicalEmbedding
open KnotHolonomy.ContractRevision20261021.CoreDerivative
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open ActualEndTensorReadout ActualEndTensorCoreLimit ActualEndTensorCoreConvergence
open ActualEndTensorRealTime ActualEndTensorTests PositiveTimeWeakIntegration L2WeakPairingLimit
open ActualWeakCurvatureFirstJet ActualWeakEndFirstJetL2
open ActualWeakEndProductEnergy ActualWeakEndBandTime

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
set_option maxHeartbeats 200000 in
theorem originalCore_endTensorComponent_memLp_two (r k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k)
    (z0 : Circle) (side : Bool) (index : Fin r → Fin 4) :
    MemLp (actualEndTensorComponent S b.val.val z0 side index) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hcoef : MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val)
      2 S.measure := by
    have hj := b.val.property.2 (0 : Fin (k+1))
    simpa only [Fin.val_zero,nativeWeightedJet_order_zero S.bundle S.adjoint
      S.metricData.metric S.reference S.nativeAdjoint b.val.val] using hj
  have hf := actualWeakEnd_memLp S hS z0 side _ _ hcoef.norm
  apply (hf.const_mul (((4^r : ℕ) : ℝ))).of_le
    (actualEndTensorComponent_continuous S hS b.val.val b.val.property.1 z0 side index).aestronglyMeasurable
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  filter_upwards [ht] with p hp
  exact (actualEndTensorComponent_norm_le S hS b.val.val z0 side index p hp).trans (le_abs_self _)

include hS in
set_option maxHeartbeats 200000 in
theorem originalCore_end_time_integration_by_parts (r k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r (k+1))
    (z0 : Circle) (side : Bool) (index : Fin r → Fin 4)
    (g : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) × ℝ →
      SU2HilbertTrace.HilbertSU2)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ g)
    (hc : HasCompactSupport g) (hTail : tsupport g ⊆ {p | 1 < p.2}) :
    (∫ p : NativeEndProduct K side, inner ℝ
      (actualEndTensorComponent (r := r+1) S (originalCoreCovariantDerivative S hS r k b).val.val
        z0 side (Fin.cases 0 index) p)
      (g (p.1,p.2.val)) ∂nativeProductEndTailMeasure K (nu : ℝ) side) =
      -(∫ p : NativeEndProduct K side, inner ℝ (actualEndTensorComponent (r := r) S b.val.val z0 side index p)
        (actualTensorTestTimeDerivative (ASDGeometry.endKnot (K := K) side) g (p.1,p.2.val))
        ∂nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hnu : (0 : ℝ) < nu := by exact_mod_cast hS.metric.1
  have hf := originalCore_endTensorComponent_memLp_two S hS r (k+1) b z0 side index
  have hd := originalCore_endTensorComponent_memLp_two S hS (r+1) k
    (originalCoreCovariantDerivative S hS r k b) z0 side (Fin.cases 0 index)
  have htest := actualTensorTest_tail_memLp (ASDGeometry.endKnot (K := K) side) hnu g hg hc
  have htestTime := actualTensorTest_time_tail_memLp (ASDGeometry.endKnot (K := K) side) hnu g hg hc
  have htime : ∀ (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
      (t : Completion.PositiveTime), 1 < t.val →
      HasDerivAt (positiveTimeExtension (fun s => actualEndTensorComponent S b.val.val z0 side index (x,s)))
        (actualEndTensorComponent S (originalCoreCovariantDerivative S hS r k b).val.val
          z0 side (Fin.cases 0 index) (x,t)) t.val := by
    intro x t ht
    let anchor : physicalEndOpen S.completion side :=
      ⟨nativeProductEndPoint S.completion side (x,t),⟨(x.val,t),rfl⟩⟩
    exact actualEndTensorRealComponent_hasDerivAt S hS b.val.val b.val.property.1
      z0 side anchor index (x,t) ht
  -- Fix the SAME readouts before the generic product-measure argument.
  generalize hbase : actualEndTensorComponent S b.val.val z0 side index = f at hf htime ⊢
  generalize hjet : actualEndTensorComponent S (originalCoreCovariantDerivative S hS r k b).val.val
    z0 side (Fin.cases 0 index) = df at hd htime ⊢
  have h := @positiveTime_product_weak_derivative
    (KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    SU2HilbertTrace.HilbertSU2 inferInstance inferInstance inferInstance
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    inferInstance
    f df
    hf hd htime g
    (actualTensorTestTimeDerivative (ASDGeometry.endKnot (K := K) side) g)
    htest htestTime
    (actualTensorTestTimeDerivative_hasDerivAt (ASDGeometry.endKnot (K := K) side) g hg)
    (actualTensorTest_time_support (ASDGeometry.endKnot (K := K) side) g hTail)
  exact h

set_option maxHeartbeats 200000 in
/-- Genuine weak time differentiation of SAME actualRegularCurvature
against every compact smooth original end test supported in t>1. -/
theorem actualWeakCurvature_time_test_identity
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (index : Fin 2 → Fin 4)
    (g : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) × ℝ →
      SU2HilbertTrace.HilbertSU2)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ g)
    (hc : HasCompactSupport g) (hTail : tsupport g ⊆ {p | 1 < p.2}) :
    (∫ p : NativeEndProduct K side, inner ℝ
      (actualEndTensorComponent (r := 3) S (actualWeakCurvatureDerivative S hS hAbelian u)
        z0 side (Fin.cases 0 index) p)
      (g (p.1,p.2.val)) ∂nativeProductEndTailMeasure K (nu : ℝ) side) =
      -(∫ p : NativeEndProduct K side, inner ℝ
        (actualEndTensorComponent (r := 2) S
          (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)
          z0 side index p)
        (actualTensorTestTimeDerivative (ASDGeometry.endKnot (K := K) side) g (p.1,p.2.val))
        ∂nativeProductEndTailMeasure K (nu : ℝ) side) := by
  obtain ⟨b,hb⟩ := actualWeakCurvature_exists_same_end_core_pair S hS hAbelian u
  have hnu : (0 : ℝ) < nu := by exact_mod_cast hS.metric.1
  -- Fix the literal time-slot index; its defining equality is retained below.
  generalize htimeIndex : (Fin.cases (0 : Fin 4) index : Fin 3 → Fin 4) = timeIndex at ⊢
  let fc := fun N => actualEndTensorComponent S (b N).val.val z0 side index
  let dc := fun N => actualEndTensorComponent S (originalCoreCovariantDerivative S hS 2 1 (b N)).val.val
    z0 side timeIndex
  let F := actualEndTensorComponent S
    (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap) z0 side index
  let D := actualEndTensorComponent S (actualWeakCurvatureDerivative S hS hAbelian u)
    z0 side timeIndex
  let mu := nativeProductEndTailMeasure K (nu : ℝ) side
  let test := fun p : NativeEndProduct K side => g (p.1,p.2.val)
  let testD := fun p : NativeEndProduct K side =>
    actualTensorTestTimeDerivative (ASDGeometry.endKnot (K := K) side) g (p.1,p.2.val)
  have hf : ∀ N, MemLp (fc N) 2 mu := fun N =>
    originalCore_endTensorComponent_memLp_two S hS 2 2 (b N) z0 side index
  have hd : ∀ N, MemLp (dc N) 2 mu := fun N =>
    originalCore_endTensorComponent_memLp_two S hS 3 1
      (originalCoreCovariantDerivative S hS 2 1 (b N)) z0 side timeIndex
  have hF : MemLp F 2 mu := actualWeakEndCurvatureComponent_memLp_two S hS hAbelian u z0 side index
  have hD : MemLp D 2 mu := actualWeakEndCurvatureDerivativeComponent_memLp_two S hS hAbelian u
    z0 side timeIndex
  have htest : MemLp test 2 mu := actualTensorTest_tail_memLp (ASDGeometry.endKnot (K := K) side) hnu g hg hc
  have htestD : MemLp testD 2 mu := actualTensorTest_time_tail_memLp (ASDGeometry.endKnot (K := K) side) hnu g hg hc
  have hfc : Tendsto (fun N => eLpNorm (fc N-F) 2 mu) atTop (𝓝 0) := (hb z0 side).1 index
  have hdc : Tendsto (fun N => eLpNorm (dc N-D) 2 mu) atTop (𝓝 0) := (hb z0 side).2 timeIndex
  have hweak : ∀ N, (∫ p, inner ℝ (dc N p) (test p) ∂mu) =
      -(∫ p, inner ℝ (fc N p) (testD p) ∂mu) := by
    intro N
    have h := originalCore_end_time_integration_by_parts S hS 2 1 (b N) z0 side index g hg hc hTail
    rw [htimeIndex] at h
    exact h
  change (∫ p, inner ℝ (D p) (test p) ∂mu) = -(∫ p, inner ℝ (F p) (testD p) ∂mu)
  -- Freeze the four SAME fields, retaining all original L2 witnesses and limits.
  generalize hfcFixed : fc = f at hf hfc hweak
  generalize hdcFixed : dc = df at hd hdc hweak
  generalize hFfixed : F = fLimit at hF hfc ⊢
  generalize hDfixed : D = dLimit at hD hdc ⊢
  exact @weak_pairing_eq_of_L2_limits (NativeEndProduct K side) SU2HilbertTrace.HilbertSU2
    inferInstance inferInstance inferInstance mu f df fLimit dLimit test testD
    hf hd hF hD htest htestD hfc hdc hweak

#print axioms originalCore_end_time_integration_by_parts
#print axioms actualWeakCurvature_time_test_identity
end KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureTimeDerivative
end
