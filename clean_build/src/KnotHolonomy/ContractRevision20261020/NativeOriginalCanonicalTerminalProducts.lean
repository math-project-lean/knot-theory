import KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartEstimates

/-! The opposite ordering of the same terminal/zero product, using the
actual original zero tensor's compact L∞ bound. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeOriginalCanonicalWeakFamily

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)

/-- The other ordering of the identical highest product uses L² × L∞.
The terminal and zero tensors are the same members of the same family. -/
theorem originalSobolev_canonical_bracket_zero_locallyL2 (hk : 3 ≤ k)
    (u : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k) (j : Fin (k+1)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    ∀ q index out, LocallyL2 (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        (nativeTensorCommutator E (W.val j) (W.val 0)) q index out) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  dsimp only
  intro q index out C hC hCU
  exact nativeTensorCommutator_fixedChart_memLp E J ASDDomains.coefficientBasis
    (s := 2) (t := ∞) (W.val j) (W.val 0) q C hC hCU
    (fun idx out => nativeWeakJet_coefficient_locallyL2 ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis g Dref.val μ (fun _ => 1) degree k W.val W.property
      q j idx out C hC hCU)
    (originalSobolev_canonical_coefficient_Linfty_compact E J atlas g μ Aref Dref hμ degree k
      u 0 (by simpa using hk) q C hC hCU) index out


end KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
