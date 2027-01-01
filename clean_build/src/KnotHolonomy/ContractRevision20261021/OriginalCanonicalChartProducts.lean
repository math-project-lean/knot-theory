import KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartContinuous
import KnotHolonomy.ContractRevision20261020.NativeLocalWeakFourMembership
import KnotHolonomy.ContractRevision20261020.NativeChartTensorCommutator

/-! E21 SOURCE CANDIDATE. Local compact L4 membership is proved from the
actual scalar weak tests of adjacent tensors in ONE canonical family.
The top product uses that SAME zeroth tensor's genuine remaining H3
budget for a compact AE L-infinity bound and the terminal tensor's local
L2 membership. No old preferred vector Lp estimate is transported, no
global L4 theorem is assumed, and no L-infinity convergence of a core
sequence is needed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal NNReal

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
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)

/-- Every canonical jet with one remaining actual derivative belongs to
L⁴ in each fixed original compact chart. -/
theorem originalSobolev_canonical_coefficient_L4_compact
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (j : Fin (k+1)) (hj : j.val < k) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    C ⊆ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∀ index out, MemLp (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (W.val j) q index out) 4 (volume.restrict C) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  dsimp only
  intro hCU index out
  let i : Fin k := ⟨j.val, hj⟩
  have hij : i.castSucc = j := by apply Fin.ext; rfl
  have hweak := W.property.2.1 i
  have hfour := nativeLocalWeakScalar_compact_memLp_four
    (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
    (nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
    (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (W.val i.castSucc) q index out)
    (fun t => weakPartialCoefficient ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (W.val i.castSucc) (W.val i.succ) q t index out)
    (hweak.1 q index out)
    (fun t => nativeWeakPartial_locallyL2 ASDAdjoint.AdjointModel
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis g Dref.val Dref.property.1
      (W.val i.castSucc) (W.val i.succ) hweak q t index out (Fin.cases t index) rfl)
    (fun t => hweak.2.2 q t index out) C hC hCU
  change MemLp (tensorCoefficient ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (W.val i.castSucc) q index out) 4 (volume.restrict C)
  exact hfour

/-- A genuine remaining H³ budget gives an actual compact a.e. L∞
bound on the original coefficient, without changing its null-set values. -/
theorem originalSobolev_canonical_coefficient_Linfty_compact
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (j : Fin (k+1)) (hj : j.val+3 ≤ k) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    C ⊆ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∀ index out, MemLp (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (W.val j) q index out) ∞ (volume.restrict C) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  dsimp only
  intro hCU index out
  obtain ⟨B,hB,hbound⟩ := originalSobolev_canonical_coefficient_compact_ae_bound
    E J atlas g μ Aref Dref hμ degree k u q 3 j hj (by norm_num) C hC hCU index out
  have hmeas := (KnotHolonomy.ContractRevision20261021.WeakJetFourierSobolev.nativeWeakJet_coefficient_locallyL2 ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis g Dref.val μ (fun _ => 1) degree k W.val W.property
    q j index out C hC hCU).aestronglyMeasurable
  apply memLp_top_of_bound hmeas B
  simpa only [Real.norm_eq_abs] using hbound

/-- All quadratic pairs of nonterminal jets of the SAME original family
have actual locally L² bracket coefficients. -/
theorem originalSobolev_canonical_bracket_locallyL2
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (i j : Fin (k+1)) (hi : i.val < k) (hj : j.val < k) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    ∀ q index out, LocallyL2 (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeTensorCommutator E (W.val i) (W.val j)) q index out) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  dsimp only
  intro q index out C hC hCU
  letI : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add,ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),ENNReal.coe_ofNat] using h⟩
  exact nativeTensorCommutator_fixedChart_memLp E J KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (s := 4) (t := 4) (W.val i) (W.val j) q C hC hCU
    (originalSobolev_canonical_coefficient_L4_compact E J atlas g μ Aref Dref hμ degree k
      u i hi q C hC hCU)
    (originalSobolev_canonical_coefficient_L4_compact E J atlas g μ Aref Dref hμ degree k
      u j hj q C hC hCU) index out

/-- The highest product is handled by the actual zeroth H³ tensor and
the actual terminal L² tensor, without an approximating L∞ sequence. -/
theorem originalSobolev_canonical_zero_bracket_locallyL2 (hk : 3 ≤ k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k) (j : Fin (k+1)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    ∀ q index out, LocallyL2 (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeTensorCommutator E (W.val 0) (W.val j)) q index out) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  dsimp only
  intro q index out C hC hCU
  exact nativeTensorCommutator_fixedChart_memLp E J KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (s := ∞) (t := 2) (W.val 0) (W.val j) q C hC hCU
    (originalSobolev_canonical_coefficient_Linfty_compact E J atlas g μ Aref Dref hμ degree k
      u 0 (by simpa using hk) q C hC hCU)
    (fun idx out => KnotHolonomy.ContractRevision20261021.WeakJetFourierSobolev.nativeWeakJet_coefficient_locallyL2 ASDAdjoint.AdjointModel
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis g Dref.val μ (fun _ => 1) degree k W.val W.property
      q j idx out C hC hCU) index out

#print axioms originalSobolev_canonical_coefficient_L4_compact
#print axioms originalSobolev_canonical_coefficient_Linfty_compact
#print axioms originalSobolev_canonical_bracket_locallyL2
#print axioms originalSobolev_canonical_zero_bracket_locallyL2
end KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartSobolev
