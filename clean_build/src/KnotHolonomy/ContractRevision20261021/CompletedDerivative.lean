import KnotHolonomy.ContractRevision20261021.CoreApproximation
import KnotHolonomy.ContractRevision20261021.DerivativeSequenceLimit
import KnotHolonomy.ContractRevision20261021.CoreGraphSequence
import KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily

/-! The first derivative on the unchanged original completion. The zero
Lp coordinate of the SAME output is exactly the first input coordinate.
Thus its physical tensor is the SAME canonical first weak derivative of
every actual physical representative of that input. -/
/-!
E21 UNVERIFIED SOURCE. The source and target are the new actual whole-jet
closures. The SAME core sequence supplies one output, its whole-jet bound,
and its actual physical trace, reindexing, or weak covariant derivative.
The fixed coefficient operations are rederived in the new actual metric
frames; no old non-Borel vector Lp identification is used. Native physical
operators themselves are unchanged. Exact-source native checking and a
fresh owned-declaration audit are required before adoption.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.CompletedDerivative
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus KnotHolonomy.ContractRevision20261021.CoreDerivative
open KnotHolonomy.ContractRevision20261021.DerivativeSequenceLimit KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.CoreApproximation KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalCompletedDerivativeMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

/-- Equality of the actual Lp classes, including the prescribed moving
frame coefficients. No measurability is inferred from smoothness here. -/
theorem originalCoreCovariantDerivative_zero_jetMap (p k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1)) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+1) k
        (originalCoreCovariantDerivative S hS p k b) 0 =
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p (k+1) b ⟨1,by omega⟩ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let db := originalCoreCovariantDerivative S hS p k b
  have hcoeff : KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) db.val.val 0 =
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b.val.val 1 := by
    rw [nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint]
    rfl
  apply Lp.ext
  filter_upwards [(db.val.property.2 0).coeFn_toLp,
    (b.val.property.2 ⟨1,by omega⟩).coeFn_toLp] with q hD hB
  exact hD.trans ((congrFun hcoeff q).trans hB.symm)

theorem originalDerivative_sequence_zero_class (p k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1))
    (w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+1) k)
    (b : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1))
    (hb : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1) (b n)) atTop (𝓝 u.val))
    (hw : Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+1) k
        (originalCoreCovariantDerivative S hS p k (b n))) atTop (𝓝 w.val)) :
    w.val 0 = u.val ⟨1,by omega⟩ := by
  have hb1 := ((PiLp.continuous_apply 2 _ (⟨1,by omega⟩ : Fin (k+1+1))).tendsto u.val).comp hb
  have hw0 := ((PiLp.continuous_apply 2 _ (0 : Fin (k+1))).tendsto w.val).comp hw
  have hseq :
      (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+1) k
          (originalCoreCovariantDerivative S hS p k (b n)) 0) =
      fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p (k+1) (b n) ⟨1,by omega⟩ :=
    funext (fun n => originalCoreCovariantDerivative_zero_jetMap S hS p k (b n))
  simp only [Function.comp_def] at hb1 hw0
  rw [hseq] at hw0
  exact tendsto_nhds_unique hw0 hb1

include hS in
/-- One actual output in the original lower-order closure has the exact
first input class as its zero class and a bound for its entire jet. -/
theorem originalSobolevDerivative_exists_zero_bound (p k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1)) :
    ∃ w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+1) k,
      w.val 0 = u.val ⟨1,by omega⟩ ∧
      ‖w.val‖ₑ ≤ (k+1 : ℝ≥0∞) * ‖u.val‖ₑ := by
  obtain ⟨b,hb⟩ := sobolev_core_sequence S p (k+1) u
  obtain ⟨w,hw,hnorm⟩ := originalCoreCovariantDerivative_sequence_limit_bound S hS p k u b hb
  exact ⟨w,originalDerivative_sequence_zero_class S hS p k u w b hb hw,hnorm⟩

theorem originalDerivative_physical_canonicalFirst_of_zero_class (p k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1))
    (w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+1) k)
    (hzero : w.val 0 = u.val ⟨1,by omega⟩) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+1) k (fun _ => 1) w
      ((originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint hS.volume p (k+1) u).val ⟨1,by omega⟩) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hfirst := originalSobolev_canonicalWeakWitness_weighted S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume p (k+1)
    u ⟨1,by omega⟩
  apply Eventually.of_forall
  intro q
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun _ => 1) ((originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume p (k+1) u).val
        ⟨1,by omega⟩) q = (1 : ℝ) • w.val 0 q
  rw [one_smul]
  have hzeroq := congrArg
    (fun f : Lp (JetValue (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) (p+1) 0)
      2 S.measure => f q) hzero
  exact (congrFun hfirst q).trans hzeroq.symm

include hS in
/-- Every actual unscaled input representative has the SAME canonical
first weak derivative, physically represented by the SAME bounded
output in the unchanged original completion. -/
theorem originalSobolevDerivative_exists_physical_weak_bound (p k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1))
    (a : ASDAdjoint.CovariantTensor S.bundle p)
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1) (fun _ => 1) u a) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let B := (originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume p (k+1) u).val ⟨1,by omega⟩
    ∃ w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+1) k,
      KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+1) k (fun _ => 1) w B ∧
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.WeakCovariantDerivative ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a B ∧
      ‖w.val‖ₑ ≤ (k+1 : ℝ≥0∞) * ‖u.val‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨w,hzero,hnorm⟩ := originalSobolevDerivative_exists_zero_bound S hS p k u
  refine ⟨w,originalDerivative_physical_canonicalFirst_of_zero_class S hS p k u w hzero,?_,hnorm⟩
  exact originalPhysical_weakDerivative_canonicalFirst S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume p (k+1)
    (by omega) u a ha

#print axioms originalCoreCovariantDerivative_zero_jetMap
#print axioms originalSobolevDerivative_exists_zero_bound
#print axioms originalSobolevDerivative_exists_physical_weak_bound

end KnotHolonomy.ContractRevision20261021.CompletedDerivative
