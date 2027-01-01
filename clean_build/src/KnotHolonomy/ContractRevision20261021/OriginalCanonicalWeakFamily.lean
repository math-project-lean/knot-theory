import KnotHolonomy.ContractRevision20261021.MetricCanonicalWeakFamily
import KnotHolonomy.ContractRevision20261021.OriginalCoreWeakAdmission
import KnotHolonomy.ContractRevision20261021.PhysicalRepresentatives

/-! A canonical genuine weak representative of every ORIGINAL orbifold
completion element. The entire tensor family is the literal metric
reconstruction of its E21 Lp jet representatives; in particular the
first tensor has coefficient array exactly u.val 1. The same family and
same first tensor also serve any given unscaled physical representative. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.MetricWeakClosedness
open KnotHolonomy.ContractRevision20261021.MetricCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)

local instance nativeOriginalCanonicalWeakMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

include hμ in
/-- Original weak admission for the explicitly fixed whole family
reconstructed from the SAME original completion element. -/
theorem originalSobolev_canonical_isWeakJet
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    IsWeakJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis μ (fun _ => 1) degree k
      (KnotHolonomy.ContractRevision20261021.MetricWeakClosedness.nativeJetClassTensorFamily ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
        g KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis μ degree k u.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact KnotHolonomy.ContractRevision20261021.MetricCanonicalWeakFamily.nativeCanonicalWeakJet_of_mem_maximalWeak G g μ ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis Dref.val degree k hμ u.val
    (KnotHolonomy.ContractRevision20261021.OriginalCoreWeakAdmission.originalSobolevJetSet_subset_maximalWeak
      E J atlas g μ Aref Dref hμ degree k u.property)

/-- The SAME canonical family packaged with its proved original weak
identities. Its coefficients remain the original chosen Lp representatives. -/
def originalSobolev_canonicalWeakWitness
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    WeakJetWitness ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis μ
      (fun _ => 1) degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact ⟨KnotHolonomy.ContractRevision20261021.MetricWeakClosedness.nativeJetClassTensorFamily ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
      g KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis μ degree k u.val,
    originalSobolev_canonical_isWeakJet E J atlas g μ Aref Dref hμ degree k u⟩

theorem originalSobolev_canonicalWeakWitness_map
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    weakJetLpMap ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis μ
      (fun _ => 1) degree k
      (originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u) = u.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact KnotHolonomy.ContractRevision20261021.MetricWeakClosedness.nativeJetClassTensorFamily_weakJetLpMap ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
    g KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis μ degree k Dref.val u.val
    (originalSobolev_canonical_isWeakJet E J atlas g μ Aref Dref hμ degree k u)

/-- Pointwise exact equality for EVERY component, including the literal
first Lp jet representative. This is stronger than an a.e. identification. -/
theorem originalSobolev_canonicalWeakWitness_weighted
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k) (j : Fin (k + 1)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    weightedTensor ASDAdjoint.AdjointModel g KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      ((originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u).val j) = u.val j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact KnotHolonomy.ContractRevision20261021.MetricWeakClosedness.nativeJetClassTensorFamily_weighted ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
    g KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis μ degree k u.val j

/-- The SAME canonical zero tensor physically realizes the SAME original
completion element with the literal unweighted convention. -/
theorem originalSobolev_canonicalWeakWitness_physical
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g μ Aref Dref degree k (fun _ => 1) u
      ((originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u).val 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  have h := originalSobolev_canonicalWeakWitness_weighted E J atlas g μ Aref Dref hμ degree k u 0
  apply Eventually.of_forall
  intro x
  simpa only [KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet, one_smul] using congrFun h x

/-- Every specified original unscaled physical representative agrees a.e.
with the zero tensor of that SAME canonical weak family. -/
theorem originalPhysical_tensor_ae_canonicalZero
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (a : ASDAdjoint.CovariantTensor E degree)
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g μ Aref Dref degree k (fun _ => 1) u a) :
    ∀ᵐ x ∂μ, a x =
      (originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u).val 0 x :=
  KnotHolonomy.ContractRevision20261021.PhysicalRepresentatives.physicalRealization_ae_unique E J atlas g μ Aref Dref degree k
    (fun _ => 1) u a
    ((originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u).val 0) ha
    (originalSobolev_canonicalWeakWitness_physical E J atlas g μ Aref Dref hμ degree k u)

/-- The literal first component is the original weak covariant derivative
of ANY specified unscaled physical representative of the same completion
element. The first tensor is not reselected for that representative. -/
theorem originalPhysical_weakDerivative_canonicalFirst (hk : 0 < k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (a : ASDAdjoint.CovariantTensor E degree)
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g μ Aref Dref degree k (fun _ => 1) u a) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    WeakCovariantDerivative ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a
      ((originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u).val
        ⟨1, Nat.succ_lt_succ hk⟩) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  have hweak : WeakCovariantDerivative ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (W.val 0) (W.val ⟨1, Nat.succ_lt_succ hk⟩) := W.property.2.1 ⟨0, hk⟩
  have hae := originalPhysical_tensor_ae_canonicalZero E J atlas g μ Aref Dref hμ degree k u a ha
  have hae' : ∀ᵐ x ∂μ, W.val 0 x = a x := by
    filter_upwards [hae] with x hx
    exact hx.symm
  exact (KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus.nativeMetricWeakDerivative_congr_ae G g μ ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    Dref.val hμ (W.val 0) a (W.val ⟨1, Nat.succ_lt_succ hk⟩) (W.val ⟨1, Nat.succ_lt_succ hk⟩)
    hae' (Eventually.of_forall (fun _ => rfl))).mp hweak

#print axioms originalSobolev_canonical_isWeakJet
#print axioms originalSobolev_canonicalWeakWitness_map
#print axioms originalSobolev_canonicalWeakWitness_weighted
#print axioms originalSobolev_canonicalWeakWitness_physical
#print axioms originalPhysical_tensor_ae_canonicalZero
#print axioms originalPhysical_weakDerivative_canonicalFirst

end KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
