import KnotHolonomy.ContractRevision20261020.NativeOriginalJetContinuousRepresentative
import KnotHolonomy.ContractRevision20261020.NativeCoreHigherLocalL4
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreJetConvergence
import KnotHolonomy.ContractRevision20261020.NativeChartTensorCommutator
import Mathlib.Topology.Sequences

/-! Exact compact-chart L² limits, L⁴ bounds and actual L∞ bounds for
ONE canonical original jet family. The highest quadratic products are
controlled by that family's zero coefficient in L∞ and terminal coefficient
in L². No L∞ convergence of the smooth core sequence is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeOriginalCanonicalWeakFamily NativeOriginalCoreJetConvergence
open NativeMetricVolume NativeMetricCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)

/-- A sequence in the literal original orbifold core for every element
of its literal original completion, at arbitrary degree and order. -/
theorem originalSobolev_core_sequence
    (u : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k) :
    ∃ a : ℕ → ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k,
      Tendsto (fun N => ASDDomains.jetMap E J atlas g μ Aref Dref degree k (a N))
        atTop (𝓝 u.val) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hu : u.val ∈ closure (range (ASDDomains.jetMap E J atlas g μ Aref Dref degree k)) :=
    u.property
  obtain ⟨s,hs,hconv⟩ := mem_closure_iff_seq_limit.mp hu
  choose a ha using hs
  exact ⟨a,hconv.congr (fun N => (ha N).symm)⟩

/-- Every actual smooth jet of the SAME original core sequence converges
to the SAME canonical jet's scalar coefficient in every compact chart. -/
theorem originalCore_canonical_coefficient_L2_tendsto
    (sequence : ℕ → ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k)
    (u : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (hconv : Tendsto (fun N => ASDDomains.jetMap E J atlas g μ Aref Dref degree k (sequence N))
      atTop (𝓝 u.val)) (j : Fin (k+1)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    ∀ q index out (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      Tendsto (fun N => eLpNorm
        (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
          (nativeSmoothTensorJet ASDAdjoint.AdjointModel ASDDomains.coefficientBasis g Dref.val
            Dref.property.1 (sequence N).val.val (sequence N).val.property.1 j.val).val q index out -
          tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis (W.val j) q index out)
        2 (volume.restrict C)) atTop (𝓝 0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  let T (N : ℕ) := nativeSmoothTensorJet ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
    g Dref.val Dref.property.1 (sequence N).val.val (sequence N).val.property.1 j.val
  have hseq N : MemLp (weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
      (fun _ => 1) (T N).val) 2 μ := by
    rw [nativeSmoothTensorJet_weighted_eq]
    exact (sequence N).val.property.2 j
  have hlimit : MemLp (weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
      (fun _ => 1) (W.val j)) 2 μ := W.property.2.2 j
  exact nativeAdjointChartCoefficient_tendsto_of_weightedTensor G g μ E J hμ
    ASDDomains.coefficientBasis (fun N => (T N).val) (W.val j)
    (fun N q index out => nativeSmoothTensorCoefficient_locallyL2
      ASDAdjoint.AdjointModel ASDDomains.coefficientBasis (T N).val (T N).property q index out)
    hseq hlimit (originalCore_nativeTensor_tendsto E J atlas g μ Aref Dref degree k
      sequence u.val hconv j)

/-- Every canonical jet with one remaining actual derivative belongs to
L⁴ in each fixed original compact chart. -/
theorem originalSobolev_canonical_coefficient_L4_compact
    (u : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (j : Fin (k+1)) (hj : j.val < k) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    C ⊆ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∀ index out, MemLp (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        (W.val j) q index out) 4 (volume.restrict C) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  dsimp only
  intro hCU index out
  obtain ⟨sequence,hconv⟩ := originalSobolev_core_sequence E J atlas g μ Aref Dref degree k u
  have harray := (nativeCoreJet_L4_compact_tendsto G g μ E J ASDDomains.coefficientBasis hμ
    Dref.val Dref.property.1 degree k (fun N => (sequence N).val) u.val hconv
    j.val hj q C hC hCU).2
  change MemLp (fun z => weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
    (fun _ => 1) (W.val j) ((extChartAt (𝓡 4) q).symm z)) 4 (volume.restrict C) at harray
  have hmeas : AEStronglyMeasurable
      (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis (W.val j) q index out)
      (volume.restrict C) :=
    (nativeWeakJet_coefficient_locallyL2 ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
      g Dref.val μ (fun _ => 1) degree k W.val W.property q j index out C hC hCU).aestronglyMeasurable
  obtain ⟨B,hB,hbound⟩ := actualAdjointTensorCoefficient_compact_bound E J g
    ASDDomains.coefficientBasis q (tensorRank degree j.val) C hC hCU
  apply harray.of_le_mul (c := B) hmeas
  filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
  simpa only [Real.norm_eq_abs] using hbound z hz (W.val j) index out

/-- A genuine remaining H³ budget gives an actual compact a.e. L∞
bound on the original coefficient, without changing its null-set values. -/
theorem originalSobolev_canonical_coefficient_Linfty_compact
    (u : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (j : Fin (k+1)) (hj : j.val+3 ≤ k) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    C ⊆ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∀ index out, MemLp (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        (W.val j) q index out) ∞ (volume.restrict C) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  dsimp only
  intro hCU index out
  obtain ⟨B,hB,hbound⟩ := originalSobolev_canonical_coefficient_compact_ae_bound
    E J atlas g μ Aref Dref hμ degree k u q 3 j hj (by norm_num) C hC hCU index out
  have hmeas := (nativeWeakJet_coefficient_locallyL2 ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis g Dref.val μ (fun _ => 1) degree k W.val W.property
    q j index out C hC hCU).aestronglyMeasurable
  apply memLp_top_of_bound hmeas B
  simpa only [Real.norm_eq_abs] using hbound

/-- All quadratic pairs of nonterminal jets of the SAME original family
have actual locally L² bracket coefficients. -/
theorem originalSobolev_canonical_bracket_locallyL2
    (u : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
    (i j : Fin (k+1)) (hi : i.val < k) (hj : j.val < k) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    ∀ q index out, LocallyL2 (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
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
  exact nativeTensorCommutator_fixedChart_memLp E J ASDDomains.coefficientBasis
    (s := 4) (t := 4) (W.val i) (W.val j) q C hC hCU
    (originalSobolev_canonical_coefficient_L4_compact E J atlas g μ Aref Dref hμ degree k
      u i hi q C hC hCU)
    (originalSobolev_canonical_coefficient_L4_compact E J atlas g μ Aref Dref hμ degree k
      u j hj q C hC hCU) index out

/-- The highest product is handled by the actual zeroth H³ tensor and
the actual terminal L² tensor, without an approximating L∞ sequence. -/
theorem originalSobolev_canonical_zero_bracket_locallyL2 (hk : 3 ≤ k)
    (u : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k) (j : Fin (k+1)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    ∀ q index out, LocallyL2 (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        (nativeTensorCommutator E (W.val 0) (W.val j)) q index out) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  dsimp only
  intro q index out C hC hCU
  exact nativeTensorCommutator_fixedChart_memLp E J ASDDomains.coefficientBasis
    (s := ∞) (t := 2) (W.val 0) (W.val j) q C hC hCU
    (originalSobolev_canonical_coefficient_Linfty_compact E J atlas g μ Aref Dref hμ degree k
      u 0 (by simpa using hk) q C hC hCU)
    (fun idx out => nativeWeakJet_coefficient_locallyL2 ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis g Dref.val μ (fun _ => 1) degree k W.val W.property
      q j idx out C hC hCU) index out

end KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
