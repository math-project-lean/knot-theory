import KnotHolonomy.ContractRevision20261020.NativeWeakJetFourierSobolev
import KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalWeakFamily

/-! The entire original orbifold completion's canonical covariant jet
family has its actual remaining local Fourier Sobolev orders. Every tensor
is still the literal metric reconstruction of that same u.val component.
The original source, geometry, volume and native connection are retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open CovariantSobolev CovariantWeakSobolev NativeCovariantCalculus
open NativeOriginalCanonicalWeakFamily

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)

/-- Genuine all-order local Fourier admission for the SAME canonical
family, with each next component supplied by the original completed jet. -/
theorem originalSobolev_canonical_coefficient_localFourierSobolev
    (u : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (q : ASDGeometry.Complement G) (ell : ℕ) (j : Fin (k+1))
    (horder : j.val+ell ≤ k) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    ∀ (index : Fin (tensorRank degree j.val) → Fin 4)
      (out : Fin ASDDomains.coefficientDimension),
      nativeLocalFourierSobolev
        (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
        (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
          (W.val j) q index out) (ell : ℝ) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  exact nativeWeakJet_coefficient_localFourierSobolev ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis g Dref.val μ (fun _ => 1) degree k Dref.property.1
    W.val W.property q ell j horder

/-- The same canonical zeroth tensor has all k local Sobolev orders. -/
theorem originalSobolev_canonical_zero_localFourierSobolev
    (u : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    ∀ (index : Fin degree → Fin 4) (out : Fin ASDDomains.coefficientDimension),
      nativeLocalFourierSobolev
        (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
        (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
          (W.val 0) q index out) (k : ℝ) := by
  exact originalSobolev_canonical_coefficient_localFourierSobolev
    E J atlas g μ Aref Dref hμ degree k u q k 0 (by simp)

end KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
