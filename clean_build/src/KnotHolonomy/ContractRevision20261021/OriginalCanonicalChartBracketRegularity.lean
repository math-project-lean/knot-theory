import KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartProducts
import KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartLimits
import KnotHolonomy.ContractRevision20261020.NativeWeakTensorCommutator
import KnotHolonomy.ContractRevision20261020.NativeTensorFourierAlgebra

/-! E21 SOURCE CANDIDATE. The actual bracket of SAME canonical jets has
its actual weak covariant derivative and two local Fourier orders. ONE
original E21 core sequence provides every value/derivative compact L2
limit; local L4 and the terminal-zero compact AE L-infinity estimates
are supplied from that SAME family's genuine local weak tests. No old
preferred-vector Lp estimate or global Sobolev estimate is used. -/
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
section Terminal
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)

/-- The other ordering of the identical highest product uses L² × L∞.
The terminal and zero tensors are the same members of the same family. -/
theorem originalSobolev_canonical_bracket_zero_locallyL2 (hk : 3 ≤ k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref Dref degree k) (j : Fin (k+1)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
    ∀ q index out, LocallyL2 (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeTensorCommutator E (W.val j) (W.val 0)) q index out) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref Dref hμ degree k u
  dsimp only
  intro q index out C hC hCU
  exact nativeTensorCommutator_fixedChart_memLp E J KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (s := 2) (t := ∞) (W.val j) (W.val 0) q C hC hCU
    (fun idx out => KnotHolonomy.ContractRevision20261021.WeakJetFourierSobolev.nativeWeakJet_coefficient_locallyL2 ASDAdjoint.AdjointModel
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis g Dref.val μ (fun _ => 1) degree k W.val W.property
      q j idx out C hC hCU)
    (originalSobolev_canonical_coefficient_Linfty_compact E J atlas g μ Aref Dref hμ degree k
      u 0 (by simpa using hk) q C hC hCU) index out


end Terminal

section Bracket
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)

/-- An unconditional original weak derivative for the actual bracket of
the same two canonical jets. The budget is exactly the original one. -/
theorem originalSobolev_canonical_bracket_weakDerivative (hk : 3 ≤ k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref.val.val Dref degree k)
    (i j : Fin k) (hbudget : i.val+j.val+1 ≤ k) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref.val.val Dref hμ degree k u
    WeakCovariantDerivative ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (nativeTensorCommutator E (W.val i.castSucc) (W.val j.castSucc))
      (nativeWeakTensorCommutatorDerivative E (W.val i.castSucc) (W.val j.castSucc)
        (W.val i.succ) (W.val j.succ)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref.val.val Dref hμ degree k u
  obtain ⟨sequence,hconv⟩ := originalSobolev_core_sequence E J atlas g μ
    Aref.val.val Dref degree k u
  let T (N : ℕ) (ell : ℕ) := nativeSmoothTensorJet ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis g Dref.val Dref.property.1
    (sequence N).val.val (sequence N).val.property.1 ell
  let aN : ℕ → ASDAdjoint.CovariantTensor E (tensorRank degree i.val) := fun N => (T N i.val).val
  let bN : ℕ → ASDAdjoint.CovariantTensor E (tensorRank degree j.val) := fun N => (T N j.val).val
  have haN N : SmoothTensor ASDAdjoint.AdjointModel (aN N) := (T N i.val).property
  have hbN N : SmoothTensor ASDAdjoint.AdjointModel (bN N) := (T N j.val).property
  have hA := originalCore_canonical_coefficient_L2_tendsto E J atlas g μ Aref.val.val Dref
    hμ degree k sequence u hconv i.castSucc
  have hB := originalCore_canonical_coefficient_L2_tendsto E J atlas g μ Aref.val.val Dref
    hμ degree k sequence u hconv j.castSucc
  have hDA := originalCore_canonical_coefficient_L2_tendsto E J atlas g μ Aref.val.val Dref
    hμ degree k sequence u hconv i.succ
  have hDB := originalCore_canonical_coefficient_L2_tendsto E J atlas g μ Aref.val.val Dref
    hμ degree k sequence u hconv j.succ
  have hproduct := originalSobolev_canonical_bracket_locallyL2 E J atlas g μ Aref.val.val Dref
    hμ degree k u i.castSucc j.castSucc i.isLt j.isLt
  have hleft : ∀ q index out, LocallyL2
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeTensorCommutator E (W.val i.succ) (W.val j.castSucc)) q index out) := by
    by_cases hi : i.val+1 < k
    · exact originalSobolev_canonical_bracket_locallyL2 E J atlas g μ Aref.val.val Dref
        hμ degree k u i.succ j.castSucc hi j.isLt
    · have hj0 : j.castSucc = (0 : Fin (k+1)) := by
        apply Fin.ext
        change j.val = 0
        omega
      rw [hj0]
      exact originalSobolev_canonical_bracket_zero_locallyL2 E J atlas g μ Aref.val.val Dref
        hμ degree k hk u i.succ
  have hright : ∀ q index out, LocallyL2
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeTensorCommutator E (W.val i.castSucc) (W.val j.succ)) q index out) := by
    by_cases hj : j.val+1 < k
    · exact originalSobolev_canonical_bracket_locallyL2 E J atlas g μ Aref.val.val Dref
        hμ degree k u i.castSucc j.succ i.isLt hj
    · have hi0 : i.castSucc = (0 : Fin (k+1)) := by
        apply Fin.ext
        change i.val = 0
        omega
      rw [hi0]
      exact originalSobolev_canonical_zero_bracket_locallyL2 E J atlas g μ Aref.val.val Dref
        hμ degree k hk u j.succ
  exact nativeWeakTensorCommutatorDerivative_of_smooth_limits E J KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    g Aref Dref aN bN (W.val i.castSucc) (W.val j.castSucc) (W.val i.succ) (W.val j.succ)
    haN hbN hA hB hDA hDB hproduct hleft hright

/-- One genuine Fourier order of the actual bracket, obtained from its
proved original weak derivative and the same polynomial's L² bounds. -/
theorem originalSobolev_canonical_bracket_localFourier_one (hk : 3 ≤ k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref.val.val Dref degree k)
    (i j : Fin k) (hbudget : i.val+j.val+1 ≤ k) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref.val.val Dref hμ degree k u
    ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeTensorCommutator E (W.val i.castSucc) (W.val j.castSucc)) q index out) 1 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref.val.val Dref hμ degree k u
  have hweak := originalSobolev_canonical_bracket_weakDerivative E J atlas g μ Aref Dref
    hμ degree k hk u i j hbudget
  have hgain := nativeWeakTensor_localFourier_gain ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis g Dref.val Dref.property.1
    (nativeTensorCommutator E (W.val i.castSucc) (W.val j.castSucc))
    (nativeWeakTensorCommutatorDerivative E (W.val i.castSucc) (W.val j.castSucc)
      (W.val i.succ) (W.val j.succ)) hweak q 0
    (fun index out => nativeLocalFourierSobolev_order_zero _ _ (hweak.1 q index out))
    (fun index out => nativeLocalFourierSobolev_order_zero _ _ (hweak.2.1 q index out))
  simpa only [zero_add] using hgain

/-- Two genuine Fourier orders of the same original bracket. At k=3,
this applies both to [a,a] and [a,Da]; the latter retains the terminal
[a,D³a] term justified by the actual a.e. L∞ bound above. -/
theorem originalSobolev_canonical_bracket_localFourier_two (hk : 3 ≤ k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g μ Aref.val.val Dref degree k)
    (i j : Fin k) (hbudget : i.val+j.val+2 ≤ k) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref.val.val Dref hμ degree k u
    ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeTensorCommutator E (W.val i.castSucc) (W.val j.castSucc)) q index out) 2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let W := originalSobolev_canonicalWeakWitness E J atlas g μ Aref.val.val Dref hμ degree k u
  let ii : Fin k := ⟨i.val+1,by omega⟩
  let jj : Fin k := ⟨j.val+1,by omega⟩
  have hweak := originalSobolev_canonical_bracket_weakDerivative E J atlas g μ Aref Dref
    hμ degree k hk u i j (by omega)
  have hbase := originalSobolev_canonical_bracket_localFourier_one E J atlas g μ Aref Dref
    hμ degree k hk u i j (by omega) q
  have hleft : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeTensorCommutator E (W.val i.succ) (W.val j.castSucc)) q index out) 1 :=
    originalSobolev_canonical_bracket_localFourier_one E J atlas g μ Aref Dref
      hμ degree k hk u ii j (by dsimp [ii]; omega) q
  have hright : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeTensorCommutator E (W.val i.castSucc) (W.val j.succ)) q index out) 1 :=
    originalSobolev_canonical_bracket_localFourier_one E J atlas g μ Aref Dref
      hμ degree k hk u i jj (by dsimp [jj]; omega) q
  have hderiv : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (tensorCoefficient ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeWeakTensorCommutatorDerivative E (W.val i.castSucc) (W.val j.castSucc)
          (W.val i.succ) (W.val j.succ)) q index out) 1 :=
    nativeTensorCoefficient_add_localFourierSobolev ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      _ _ q 1
      (nativeTensorCoefficient_reindex_localFourierSobolev ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (nativeCommLeftDerivativeReindex
          (tensorRank degree i.val) (tensorRank degree j.val)) _ q 1 hleft)
      (nativeTensorCoefficient_reindex_localFourierSobolev ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (nativeCommRightDerivativeReindex
          (tensorRank degree i.val) (tensorRank degree j.val)) _ q 1 hright)
  have hgain := nativeWeakTensor_localFourier_gain ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis g Dref.val Dref.property.1
    (nativeTensorCommutator E (W.val i.castSucc) (W.val j.castSucc))
    (nativeWeakTensorCommutatorDerivative E (W.val i.castSucc) (W.val j.castSucc)
      (W.val i.succ) (W.val j.succ)) hweak q 1 hbase hderiv
  have hnum : (1 : ℝ) + 1 = 2 := by norm_num
  simpa only [hnum, W] using hgain

end Bracket

#print axioms originalSobolev_canonical_bracket_zero_locallyL2
#print axioms originalSobolev_canonical_bracket_weakDerivative
#print axioms originalSobolev_canonical_bracket_localFourier_one
#print axioms originalSobolev_canonical_bracket_localFourier_two
end KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartSobolev
