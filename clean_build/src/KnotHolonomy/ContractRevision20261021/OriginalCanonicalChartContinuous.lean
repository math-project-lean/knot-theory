import KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartFourier
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierGluing

/-! Continuous chart representatives and actual a.e. compact bounds for
the SAME original completed covariant jet family. The strict dimension
threshold is retained, so the critical four-dimensional H² case is never
silently promoted to continuity. -/
/-! E21 SOURCE CANDIDATE. This proves continuous scalar representatives only
for the SAME canonical completed jets when their remaining Fourier order
strictly exceeds the dimension threshold. It does not identify arbitrary
null-set values with the continuous representative, nor assert continuity
of the full curvature before its separate elliptic gain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartSobolev
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)

/-- One continuous representative on the full actual common chart domain
for each coefficient of this very original completed jet. -/
theorem originalSobolev_canonical_coefficient_continuous_representative
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (q : ASDGeometry.Complement G) (ell : ℕ) (j : Fin (k+1))
    (horder : j.val+ell ≤ k) (hs : (4 : ℝ) < 2*(ell : ℝ)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    let U := chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
    ∀ (index : Fin (tensorRank degree j.val) → Fin 4)
      (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension),
      ∃ f : Model 4 → ℝ, ContinuousOn f U ∧
        tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (W.val j) q index out =ᵐ[volume.restrict U] f := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  dsimp only
  intro index out
  exact nativeLocalFourierSobolev_continuous_representative _
    (nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
    _ (ell : ℝ) hs
    (originalSobolev_canonical_coefficient_localFourierSobolev
      E J atlas g μ Aref Dref hμ degree k u q ell j horder index out)

/-- The bound is an actual a.e. bound on the original coefficient itself;
it does not require assigning continuous values to its arbitrary null set. -/
theorem originalSobolev_canonical_coefficient_compact_ae_bound
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (q : ASDGeometry.Complement G) (ell : ℕ) (j : Fin (k+1))
    (horder : j.val+ell ≤ k) (hs : (4 : ℝ) < 2*(ell : ℝ))
    (C : Set (Model 4)) (hC : IsCompact C) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    C ⊆ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∀ (index : Fin (tensorRank degree j.val) → Fin 4)
        (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension),
        ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ z ∂volume.restrict C,
          |tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
            (W.val j) q index out z| ≤ B := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  dsimp only
  intro hCU index out
  obtain ⟨f,hf,hae,B,hB⟩ := nativeLocalFourierSobolev_compact_continuous_representative _
    (nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
    _ (ell : ℝ) hs
    (originalSobolev_canonical_coefficient_localFourierSobolev
      E J atlas g μ Aref Dref hμ degree k u q ell j horder index out) C hC hCU
  refine ⟨max B 0,le_max_right B 0,?_⟩
  filter_upwards [hae] with z hz
  rw [hz]
  exact (hB z).trans (le_max_left B 0)

#print axioms originalSobolev_canonical_coefficient_continuous_representative
#print axioms originalSobolev_canonical_coefficient_compact_ae_bound
end KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartSobolev
