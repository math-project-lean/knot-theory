import KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartLimits
import KnotHolonomy.ContractRevision20261021.WeakJetFourierSobolev
import KnotHolonomy.ContractRevision20261020.NativeCompactTestConvergence

/-! SOURCE CANDIDATE. ONE specified E21 original core sequence supplies
all ordinary-chart linear and quadratic compact-test limits to its SAME
canonical actual weak family. Each scalar factor has genuine local L2
membership. Products are passed in compact tests, without asserting their
L2 convergence or adding a global L4 premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)

theorem originalCore_canonical_scalar_testConvergence
    (sequence : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      E J atlas g μ Aref Dref degree k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (hconv : Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      E J atlas g μ Aref Dref degree k (sequence N)) atTop (𝓝 u.val)) (j : Fin (k+1)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    ∀ q index out, nativeCompactTestConvergence
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (fun N => tensorCoefficient ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeSmoothTensorJet ASDAdjoint.AdjointModel
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          g Dref.val Dref.property.1 (sequence N).val.val (sequence N).val.property.1 j.val).val
        q index out)
      (tensorCoefficient ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (W.val j) q index out) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  let T N := nativeSmoothTensorJet ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis g Dref.val
    Dref.property.1 (sequence N).val.val (sequence N).val.property.1 j.val
  dsimp only
  intro q index out
  have hlocal :=
    KnotHolonomy.ContractRevision20261021.WeakJetFourierSobolev.nativeWeakJet_coefficient_locallyL2
      ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      g Dref.val μ (fun _ => 1) degree k W.val W.property q j
  exact nativeCompactTestConvergence_of_L2 _ _ _
    (fun N => nativeSmoothTensorCoefficient_locallyL2 ASDAdjoint.AdjointModel
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (T N).val (T N).property q index out)
    (hlocal index out)
    (originalCore_canonical_coefficient_L2_tendsto E J atlas g μ Aref Dref hμ degree k
      sequence u hconv j q index out)

theorem originalCore_canonical_scalar_product_testConvergence
    (sequence : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      E J atlas g μ Aref Dref degree k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (hconv : Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      E J atlas g μ Aref Dref degree k (sequence N)) atTop (𝓝 u.val)) (j l : Fin (k+1)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    ∀ q index out index' out', nativeCompactTestConvergence
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (fun N z => tensorCoefficient ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeSmoothTensorJet ASDAdjoint.AdjointModel
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          g Dref.val Dref.property.1 (sequence N).val.val (sequence N).val.property.1 j.val).val q index out z *
        tensorCoefficient ASDAdjoint.AdjointModel
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (nativeSmoothTensorJet ASDAdjoint.AdjointModel
            KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
            g Dref.val Dref.property.1 (sequence N).val.val (sequence N).val.property.1 l.val).val q index' out' z)
      (fun z => tensorCoefficient ASDAdjoint.AdjointModel
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (W.val j) q index out z *
        tensorCoefficient ASDAdjoint.AdjointModel
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (W.val l) q index' out' z) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  let T (N : ℕ) (i : Fin (k+1)) := nativeSmoothTensorJet ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis g Dref.val
    Dref.property.1 (sequence N).val.val (sequence N).val.property.1 i.val
  dsimp only
  intro q index out index' out'
  have hlocal (i : Fin (k+1)) :=
    KnotHolonomy.ContractRevision20261021.WeakJetFourierSobolev.nativeWeakJet_coefficient_locallyL2
      ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      g Dref.val μ (fun _ => 1) degree k W.val W.property q i
  exact nativeCompactTestConvergence_product_of_L2 _ _ _ _ _
    (fun N => nativeSmoothTensorCoefficient_locallyL2 ASDAdjoint.AdjointModel
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (T N j).val (T N j).property q index out)
    (fun N => nativeSmoothTensorCoefficient_locallyL2 ASDAdjoint.AdjointModel
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (T N l).val (T N l).property q index' out')
    (hlocal j index out) (hlocal l index' out')
    (originalCore_canonical_coefficient_L2_tendsto E J atlas g μ Aref Dref hμ degree k
      sequence u hconv j q index out)
    (originalCore_canonical_coefficient_L2_tendsto E J atlas g μ Aref Dref hμ degree k
      sequence u hconv l q index' out')

#print axioms originalCore_canonical_scalar_testConvergence
#print axioms originalCore_canonical_scalar_product_testConvergence
end KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartSobolev
