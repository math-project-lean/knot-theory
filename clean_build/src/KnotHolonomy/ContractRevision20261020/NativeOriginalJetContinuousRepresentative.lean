import KnotHolonomy.ContractRevision20261020.NativeOriginalJetFourierSobolev
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierGluing

/-! Continuous chart representatives and actual a.e. compact bounds for
the SAME original completed covariant jet family. The strict dimension
threshold is retained, so the critical four-dimensional H² case is never
silently promoted to continuity. -/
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

/-- One continuous representative on the full actual common chart domain
for each coefficient of this very original completed jet. -/
theorem originalSobolev_canonical_coefficient_continuous_representative
    (u : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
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
      (out : Fin ASDDomains.coefficientDimension),
      ∃ f : Model 4 → ℝ, ContinuousOn f U ∧
        tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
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
    (u : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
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
        (out : Fin ASDDomains.coefficientDimension),
        ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ z ∂volume.restrict C,
          |tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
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

end KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
