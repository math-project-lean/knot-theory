import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombInverseAlongItsActualCoefficientFamily
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombOneFormForcingAndItsSameCorrection
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain
import KnotHolonomy.ProofExecution20261113.GaugeZeroWeakStep
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeOrderedExponential
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeSmoothApproximation

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module

open Filter Set MeasureTheory Manifold Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped Topology ContDiff Nat Manifold MeasureTheory

noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice

open private actualGaugeMap actualIntertwining actualPositiveJets actualWeakJets actualWeakJetRealization
  originalNativeEndCovariantDerivative_adjointValue originalCutoffCartan_has_compact_positiveJets
  originalPhysicalCompactCoreSequence originalOperatorExponential_conj
  originalComplexExponential_restrictScalars originalNativeHomExponential_smooth
  originalEnd_sectionSmooth_of_itsActualRealHom originalSmoothEnd_product
  originalEndMultiplication originalNativeEndTensorProduct_allOrderedJets from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

open private affineGenerator affineGenerator_apply affineExponential
  originalIntertwinesOfPhysicalFirstJet originalAffineExponential_hasItsLiteralAlmostEverywhereValue originalPhysicalOneForm_operatorRead
  originalNativeAdjoint_difference_on_smoothSection from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private originalWeakFirstJet_transportsSameConnectionDifference from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeOrderedExponential
open private originalScalarWeakRead_uniqueOnItsChart originalEndExpRealD originalOperatorExp_fderiv_conjugates
  originalFixedFibreAffineOperator_intertwines from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
open private originalAdjointSmoothFirst_hasItsLiteralWeakEquation originalActualTangentChartBasis originalActualTangentChartBasis_value
  originalCompactUniformScalar_givesItsStrongL2 from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private originalAdmittedGaugeFirst_hasItsLiteralWeakExponentialChain from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeSmoothApproximation



section RankZeroChartPairings

private theorem originalScalarRankZeroWeak_correctedPairing {r : ℕ}
    (C : Set (Model 4)) (hC : IsCompact C)
    (f k : Fin r → Model 4 → ℝ) (v test : Model 4 → ℝ)
    (hf : ∀ j, MemLp (f j) 2 (volume.restrict C))
    (hv : MemLp v 2 (volume.restrict C))
    (ht : ContinuousOn test C) (hts : Function.support test ⊆ C)
    (hk : ∀ j, ContinuousOn (k j) C) :
    (∫ z, (v z - ∑ j, k j z * f j z) * test z) =
      (∫ z, v z * test z) - ∑ j, ∫ z, f j z * (k j z * test z) := by
  let W (j : Fin r) (z : Model 4) : ℝ := k j z * test z
  have hV := PositiveWeakJetLimits.global_product_integrable_of_compact C v test hv
    (PositiveWeakJetLimits.continuousOn_compact_memLp C hC test ht) hts
  have hW (j : Fin r) : Function.support (W j) ⊆ C := by
    intro z hz
    apply hts
    intro h
    exact hz (by simp [W,h])
  have hReorder (j : Fin r) : (fun z => (k j z * f j z) * test z) =
      fun z => f j z * W j z := by
    funext z
    dsimp only [W]
    rw [mul_comm (k j z) (f j z),mul_assoc]
  have hI (j : Fin r) : Integrable (fun z => (k j z * f j z) * test z) := by
    rw [hReorder j]
    exact PositiveWeakJetLimits.global_product_integrable_of_compact C (f j) (W j) (hf j)
      (PositiveWeakJetLimits.continuousOn_compact_memLp C hC (W j) ((hk j).mul ht)) (hW j)
  have h := PositiveWeakJetLimits.integral_corrected_finite_decompose (J := Fin 0) (R := Fin 4)
    (volume : Measure (Model 4)) v test (fun j z => k j z * f j z) (fun _ _ _ => 0)
    hV hI (fun j => Fin.elim0 j)
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
  simp_rw [hReorder] at h
  exact h

private theorem originalScalarWeakRankZero_passesToL2Limits {r : ℕ}
    (C : Set (Model 4)) (hC : IsCompact C)
    (f : ℕ → Fin r → Model 4 → ℝ) (f0 k : Fin r → Model 4 → ℝ)
    (df : ℕ → Model 4 → ℝ) (df0 test dt : Model 4 → ℝ) (l : Fin r)
    (hf : ∀ n j, MemLp (f n j) 2 (volume.restrict C))
    (hf0 : ∀ j, MemLp (f0 j) 2 (volume.restrict C))
    (hdf : ∀ n, MemLp (df n) 2 (volume.restrict C))
    (hdf0 : MemLp df0 2 (volume.restrict C))
    (h0 : ∀ j, Tendsto (fun n => eLpNorm (fun z => f n j z - f0 j z)
      2 (volume.restrict C)) atTop (𝓝 0))
    (h1 : Tendsto (fun n => eLpNorm (fun z => df n z - df0 z)
      2 (volume.restrict C)) atTop (𝓝 0))
    (hTest : ContinuousOn test C) (hTestS : Function.support test ⊆ C)
    (hDt : ContinuousOn dt C) (hDtS : Function.support dt ⊆ C)
    (hK : ∀ j, ContinuousOn (k j) C)
    (hEq : ∀ n, (∫ z, (df n z - ∑ j, k j z * f n j z) * test z) =
      -(∫ z, f n l z * dt z)) :
    (∫ z, (df0 z - ∑ j, k j z * f0 j z) * test z) = -(∫ z, f0 l z * dt z) := by
  let W (j : Fin r) (z : Model 4) : ℝ := k j z * test z
  have hWs (j : Fin r) : Function.support (W j) ⊆ C := by
    intro z hz
    apply hTestS
    intro h
    exact hz (by simp [W,h])
  have pairing {s : ℕ → Model 4 → ℝ} {t : Model 4 → ℝ}
      (hs : ∀ n, MemLp (s n) 2 (volume.restrict C)) (ht : MemLp t 2 (volume.restrict C))
      (hl : Tendsto (fun n => eLpNorm (fun z => s n z - t z) 2 (volume.restrict C)) atTop (𝓝 0))
      (w : Model 4 → ℝ) (hw : ContinuousOn w C) (hws : Function.support w ⊆ C) :
      Tendsto (fun n => ∫ z, s n z * w z) atTop (𝓝 (∫ z, t z * w z)) := by
    have h := PositiveWeakJetLimits.l2_scalar_pairing_limit (volume.restrict C) s t w hs ht
      (PositiveWeakJetLimits.continuousOn_compact_memLp C hC w hw) hl
    simp_rw [← PositiveWeakJetLimits.integral_mul_eq_restrict_of_support C hC _ w hws] at h
    exact h
  have hFirst := pairing hdf hdf0 h1 test hTest hTestS
  have hCorrection := tendsto_finsetSum Finset.univ (fun j _ =>
    pairing (fun n => hf n j) (hf0 j) (h0 j) (W j) ((hK j).mul hTest) (hWs j))
  have hL := hFirst.sub hCorrection
  have hR := (pairing (fun n => hf n l) (hf0 l) (h0 l) dt hDt hDtS).neg
  have hEq' (n : ℕ) : (∫ z, df n z * test z) - ∑ j, ∫ z, f n j z * W j z =
      -(∫ z, f n l z * dt z) :=
    (originalScalarRankZeroWeak_correctedPairing C hC (f n) k (df n) test
      (hf n) (hdf n) hTest hTestS hK).symm.trans (hEq n)
  rw [funext hEq'] at hL
  exact (originalScalarRankZeroWeak_correctedPairing C hC f0 k df0 test
    hf0 hdf0 hTest hTestS hK).trans (tendsto_nhds_unique hL hR)

end RankZeroChartPairings

section LiteralWeakFirstJetConvergence

variable {M F : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := 4) M) (A : CovariantDerivative (𝓡 4) F V)

private theorem originalRankZeroWeakCoefficient_eq
    (a : CovariantSobolev.Tensor (n := 4) (V := V) 0)
    (da : CovariantSobolev.Tensor (n := 4) (V := V) 1)
    (q : M) (i : Fin 4) (d : Fin 0 → Fin 4) (l : Fin r) (z : Model 4) :
    CovariantWeakSobolev.weakPartialCoefficient F g A b a da q i d l z =
      CovariantWeakSobolev.tensorCoefficient F b da q (Fin.cases i d) l z -
        ∑ j, CovariantWeakSobolev.connectionCoefficient F A b q i l j z *
          CovariantWeakSobolev.tensorCoefficient F b a q d j z := by
  unfold CovariantWeakSobolev.weakPartialCoefficient
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]

end LiteralWeakFirstJetConvergence


section ActualAdjointZeroWeakCharts

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- Uniform convergence of the original physical zero section passes to the
same original chart coefficients on every compact weak test domain. -/
private theorem originalAdjointPhysicalZero_hasItsStrongLocalChartReads :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  let T := ASDAdjoint.CovariantTensor E 0;
  ∀ (Xn : ℕ → T) (X : T),
    (∀ n, Continuous (fun q : P => (⟨q,Xn n q 0⟩ : TotalSpace F W))) →
    Continuous (fun q : P => (⟨q,X q 0⟩ : TotalSpace F W)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q, ‖Xn n q 0-X q 0‖ < ε) →
    ∀ (a : P) (d : Fin 0 → Fin 4) (l : Fin r) (C : Set (Model 4)),
      IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a →
      let c := CovariantWeakSobolev.tensorCoefficient F b X a d l;
      MemLp c 2 (volume.restrict C) ∧
      Tendsto (fun n =>
        eLpNorm (fun z => CovariantWeakSobolev.tensorCoefficient F b (Xn n) a d l z - c z)
          2 (volume.restrict C)) atTop (𝓝 0) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let b := ASDDomains.coefficientBasis
  let T := ASDAdjoint.CovariantTensor E 0
  intro Xn X hXn hX hu a d l C hC hBase
  let e := extChartAt (𝓡 4) a
  let t := trivializationAt F W a
  let L := (b.coord l).toContinuousLinearMap
  let coeff (Y : T) := CovariantWeakSobolev.tensorCoefficient F b Y a d l
  have hEq (Y : T) (z : Model 4) : coeff Y z =
      L (t (⟨e.symm z,Y (e.symm z) 0⟩ : TotalSpace F W)).2 := by
    unfold coeff CovariantWeakSobolev.tensorCoefficient
    exact congrArg (fun d0 => L (t (⟨e.symm z,Y (e.symm z) d0⟩ : TotalSpace F W)).2)
      (Subsingleton.elim _ _)
  have hCont (Y : T) (hY : Continuous (fun q : P => (⟨q,Y q 0⟩ : TotalSpace F W))) :
      ContinuousOn (coeff Y) C := by
    have he : ContinuousOn e.symm C := (continuousOn_extChartAt_symm (I := 𝓡 4) a).mono
      (fun z hz => (hBase hz).1)
    have hy : ContinuousOn (fun z => (⟨e.symm z,Y (e.symm z) 0⟩ : TotalSpace F W)) C :=
      hY.comp_continuousOn he
    have hMaps : MapsTo (fun z => (⟨e.symm z,Y (e.symm z) 0⟩ : TotalSpace F W)) C t.source :=
      fun z hz => t.mem_source.mpr (hBase hz).2
    apply (L.continuous.comp_continuousOn ((t.continuousOn.comp hy hMaps).snd)).congr
    intro z _
    exact hEq Y z
  apply originalCompactUniformScalar_givesItsStrongL2 C hC (fun n => coeff (Xn n)) (coeff X)
    (fun n => hCont (Xn n) (hXn n)) (hCont X hX)
  intro ε hε
  let M := max 1 ‖L‖
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [hu (ε/M) (div_pos hε hM)] with n hn
  intro z hz
  let q := e.symm z
  have hq : q ∈ t.baseSet := (hBase hz).2
  have hs (Y : T) : coeff Y z = L (t.continuousLinearMapAt ℝ q (Y q 0)) := by
    rw [hEq,t.continuousLinearMapAt_apply_of_mem ℝ hq]
  rw [hs (Xn n),hs X,← map_sub,← map_sub]
  have hNorm : ‖t.continuousLinearMapAt ℝ q (Xn n q 0-X q 0)‖ = ‖Xn n q 0-X q 0‖ := by
    rw [← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _ hq]
    exact AdjointUnitaryFrame.trivialization_norm E J a q hq _
  calc
    _ ≤ ‖L‖ * ‖t.continuousLinearMapAt ℝ q (Xn n q 0-X q 0)‖ := L.le_opNorm _
    _ ≤ M * ‖Xn n q 0-X q 0‖ := by
      rw [hNorm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    _ < M * (ε/M) := mul_lt_mul_of_pos_left (hn q) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

end ActualAdjointZeroWeakCharts


section LiteralWeakFirstJetConvergence

variable {M F : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := 4) M) (A : CovariantDerivative (𝓡 4) F V)

private def originalChartStrongReadLimit {p : ℕ}
    (a : ℕ → CovariantSobolev.Tensor (n := 4) (V := V) p)
    (a0 : CovariantSobolev.Tensor (n := 4) (V := V) p) : Prop :=
  ∀ (q : M) (d : Fin p → Fin 4) (l : Fin r) (C : Set (Model 4)), IsCompact C →
    C ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q →
      let x := CovariantWeakSobolev.tensorCoefficient F b a0 q d l;
      MemLp x 2 (volume.restrict C) ∧
        Tendsto (fun n => eLpNorm (fun z => CovariantWeakSobolev.tensorCoefficient F b (a n) q d l z - x z)
          2 (volume.restrict C)) atTop (𝓝 0)

private def originalNativeTensorLocallyL2 {p : ℕ}
    (f : CovariantSobolev.Tensor (n := 4) (V := V) p) : Prop :=
  ∀ (q : M) (d : Fin p → Fin 4) (l : Fin r),
    CovariantWeakSobolev.LocallyL2
      (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q)
      (CovariantWeakSobolev.tensorCoefficient F b f q d l)

private def originalNativeRankZeroChartTest
    (f : CovariantSobolev.Tensor (n := 4) (V := V) 0)
    (df : CovariantSobolev.Tensor (n := 4) (V := V) 1) : Prop :=
  ∀ (q : M) (i : Fin 4) (d : Fin 0 → Fin 4) (l : Fin r) (test : Model 4 → ℝ),
    ContDiff ℝ ∞ test → HasCompactSupport test →
    tsupport test ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q →
    let h (j : Fin r) := CovariantWeakSobolev.tensorCoefficient F b f q d j;
    let k (j : Fin r) := CovariantWeakSobolev.connectionCoefficient F A b q i l j;
    let v := CovariantWeakSobolev.tensorCoefficient F b df q (Fin.cases i d) l;
    (∫ z, (v z - ∑ j, k j z * h j z) * test z) =
      -(∫ z, h l z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i))

private theorem originalNativeRankZeroWeak_iff
    (f : CovariantSobolev.Tensor (n := 4) (V := V) 0)
    (df : CovariantSobolev.Tensor (n := 4) (V := V) 1) :
    CovariantWeakSobolev.WeakCovariantDerivative (p := 0) F g A b f df ↔
      originalNativeTensorLocallyL2 b f ∧ originalNativeTensorLocallyL2 b df ∧
        originalNativeRankZeroChartTest b A f df := by
  unfold CovariantWeakSobolev.WeakCovariantDerivative originalNativeTensorLocallyL2
    originalNativeRankZeroChartTest
  simp only [originalRankZeroWeakCoefficient_eq b g A]

end LiteralWeakFirstJetConvergence


section ActualAffineModelAtWeakGauge
universe up ua ur

variable {P : Type up} {A : Type ua} {R : Type ur} [MeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Read the action and the actual base derivative through the same L²
direction coefficient. After identifying the weak first derivative of the
gauge, the affine action satisfies the original pointwise intertwining. -/
private theorem originalWeakGaugeModel_intertwinesFromItsSameRead
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] A →L[ℝ] A) (dA : X →L[ℝ] A) (ξ : X) (a : A)
    (read : A →L[ℝ] Lp R 2 μ) (ξv dref av O dO : P → R)
    (hBracket : ∀ x : A, ∀ᵐ q ∂μ,
      read (B ξ x) q = ξv q * read x q - read x q * ξv q)
    (hDA : ∀ᵐ q ∂μ, read (dA ξ) q = dref q + (av q*ξv q - ξv q*av q))
    (hG : ∀ᵐ q ∂μ, O q = NormedSpace.exp (ξv q))
    (hDG : ∀ᵐ q ∂μ, dO q = fderiv ℝ (NormedSpace.exp : R → R) (ξv q) (dref q)) :
    ∀ᵐ q ∂μ, dO q + (av q + read (affineExponential B dA (a,ξ)) q) * O q =
      O q * (av q + read a q) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ _
  let b := ((ContinuousLinearMap.mul ℝ R) - (ContinuousLinearMap.mul ℝ R).flip).comp
    (ContinuousLinearMap.fst ℝ R R)
  let d := ContinuousLinearMap.snd ℝ R R
  let ξA (q : P) := (ξv q,dref q + (av q*ξv q-ξv q*av q))
  let L := affineGenerator B dA ξ
  let L₀ (q : P) := affineGenerator b d (ξA q)
  have hD (y : A × ℝ) :
      (fun q => (read (L y).1 q,(L y).2)) =ᵐ[μ] fun q => L₀ q (read y.1 q,y.2) := by
    have hLinear : (L y).1 = B ξ y.1 - y.2 • dA ξ := by rw [show L = affineGenerator B dA ξ from rfl,affineGenerator_apply]
    have hL0 : (L y).2 = 0 := by rw [show L = affineGenerator B dA ξ from rfl,affineGenerator_apply]
    rw [hLinear,hL0,map_sub,map_smul]
    filter_upwards [hBracket y.1,hDA,Lp.coeFn_sub (read (B ξ y.1)) (y.2 • read (dA ξ)),
      Lp.coeFn_smul y.2 (read (dA ξ))] with q hB hA hSub hScale
    rw [show L₀ q = affineGenerator b d (ξA q) from rfl,affineGenerator_apply]
    simp only [hSub,Pi.sub_apply,hScale,Pi.smul_apply,hB,hA,ξA,
      b,d,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.coe_fst,ContinuousLinearMap.coe_snd,ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply']
    rfl
  have hA := originalAffineExponential_hasItsLiteralAlmostEverywhereValue read L L₀ hD (a,1)
  have hA' : ∀ᵐ q ∂μ, read (affineExponential B dA (a,ξ)) q =
      affineExponential b d (read a q,ξA q) := hA
  filter_upwards [hA', hG, hDG] with q hq hg hDg
  rw [hq,hg,hDg]
  exact originalFixedFibreAffineOperator_intertwines (ξv q) (dref q) (av q) (read a q)

end ActualAffineModelAtWeakGauge


section AdjointsInOriginalSameChart


universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The original connection difference holds on each same smooth germ used
by the weak coordinate definition. A compact plateau extends that one germ. -/
private theorem originalNativeAdjoint_difference_on_smoothGerm :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let Aref := S.reference.val.val;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  ∀ (a : ASDAdjoint.CovariantTensor E 1)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
    (ξ : ASDAdjoint.Section E) (U : Set P), IsOpen U →
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun x => (⟨x, ξ x⟩ : TotalSpace F W)) U →
    ∀ (q : P) (hq : q ∈ U) (v : TangentSpace (𝓡 4) q),
      let B := ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v));
      let T := ASDAdjoint.AdjointFiber.toEnd _ (ξ q);
      ASDAdjoint.AdjointFiber.toEnd _ (DA.val ξ q v) -
        ASDAdjoint.AdjointFiber.toEnd _ (S.nativeAdjoint.val ξ q v) = B.comp T - T.comp B := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  intro a DA ξ U hU hξ q hq v
  obtain ⟨η,hη,hGerm⟩ := original_local_smooth_section_has_global_germ (F := F) (V := W) U hU q hq ξ hξ
  have hηQ := (hη q).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hξQ := (hξ.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hDA := DA.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hηQ hξQ
    (Filter.univ_mem : Set.univ ∈ 𝓝 q) hGerm
  have hDref := S.nativeAdjoint.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hηQ hξQ
    (Filter.univ_mem : Set.univ ∈ 𝓝 q) hGerm
  have hSmooth := originalNativeAdjoint_difference_on_smoothSection S a DA η hη q v
  change ASDAdjoint.AdjointFiber.toEnd _ (DA.val η q v) -
      ASDAdjoint.AdjointFiber.toEnd _ (S.nativeAdjoint.val η q v) = _ at hSmooth
  rw [hDA,hDref] at hSmooth
  simpa only [hGerm.self_of_nhds] using hSmooth

/-- Smoothness of the actual weak chart coefficients in the fixed original
basis, for both of the reference and induced adjoint connections. -/
private theorem originalActualAdjointChartConnectionCoefficient_smooth :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let Aref := S.reference.val.val;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
    (q : P) (i : Fin 4) (out input : Fin ASDDomains.coefficientDimension),
    ContDiffOn ℝ ∞ (CovariantWeakSobolev.connectionCoefficient F D.val
      ASDDomains.coefficientBasis q i out input)
      (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) q) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  intro A D a i o l
  let b := ASDDomains.coefficientBasis
  let c := extChartAt (𝓡 4) a
  let e := trivializationAt F W a
  let U := c.source ∩ e.baseSet
  let U0 := CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a
  let X := nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i)
  let σ := CovariantWeakSobolev.frameSection F (V := W) b a l
  have hU : IsOpen U := (isOpen_extChartAt_source (I := 𝓡 4) a).inter e.open_baseSet
  have hX : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 4) P)) U := by
    intro q hq
    exact (LeviCivitaSmooth.coordinateField_smoothAt a _ hq.1).contMDiffWithinAt
  have hSection : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun q => (⟨q,σ q⟩ : TotalSpace F W)) U := by
    apply ((e.contMDiffOn_localFrame_baseSet ∞ b l).mono inter_subset_right).congr
    intro q hq
    congr 1
    simp only [σ,CovariantWeakSobolev.frameSection,
      Trivialization.localFrame_apply_of_mem_baseSet _ _ hq.2,
      Trivialization.basisAt,Module.Basis.map_apply,Trivialization.linearEquivAt_symm_apply]
    rfl
  have hD := AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J A D U hU
  let τ : ASDAdjoint.Section E := fun q => D.val σ q (X q)
  have hτ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun q => (⟨q,τ q⟩ : TotalSpace F W)) U :=
    (hD.contMDiff (σ := σ) (by simpa using hSection)).clm_bundle_apply hX
  have hcoeff := contMDiffOn_localFrameCoeff b hU inter_subset_right hτ o
  have hinv : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c.symm U0 :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a).mono (fun _ hz => hz.1)
  have hcomp := (hcoeff.comp hinv (fun z hz => ⟨c.map_target hz.1,hz.2⟩)).contDiffOn
  apply hcomp.congr
  intro z hz
  have hfield : X (c.symm z) = chartFrame a z i :=
    nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1
  have hC := e.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b) (s := τ) hz.2 (i := o)
  change b.repr (e ⟨c.symm z,D.val σ (c.symm z) (chartFrame a z i)⟩).2 o =
    e.localFrameCoeff (𝓡 4) b o (c.symm z) (D.val σ (c.symm z) (X (c.symm z)))
  rw [← hfield]
  exact hC.symm

/-- The exact difference of the two original weak connection coefficient
matrices is the actual adjoint commutator on each native frame vector. -/
private theorem originalActualAdjointChartConnectionCoefficient_difference :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let Aref := S.reference.val.val;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  ∀ (aRef : ASDAdjoint.CovariantTensor E 1)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref aRef))
    (a : P) (z : Model 4),
    z ∈ CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a →
    ∀ (i : Fin 4) (o l : Fin ASDDomains.coefficientDimension),
      let b := ASDDomains.coefficientBasis;
      let q := (extChartAt (𝓡 4) a).symm z;
      let v := chartFrame a z i;
      let σ := CovariantWeakSobolev.frameSection F (V := W) b a l;
      let e := trivializationAt F W a;
      CovariantWeakSobolev.connectionCoefficient F DA.val b a i o l z -
        CovariantWeakSobolev.connectionCoefficient F S.nativeAdjoint.val b a i o l z =
      b.repr (e.continuousLinearMapAt ℝ q
        (originalAdjointCommutator (V q) (aRef q (fun _ => v)) (σ q))) o := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  intro aRef DA a z hz i o l
  let b := ASDDomains.coefficientBasis
  let q := (extChartAt (𝓡 4) a).symm z
  let v := chartFrame a z i
  let σ := CovariantWeakSobolev.frameSection F (V := W) b a l
  let e := trivializationAt F W a
  have hq : q ∈ e.baseSet := hz.2
  have hS : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun x => (⟨x,σ x⟩ : TotalSpace F W)) e.baseSet := by
    apply (e.contMDiffOn_localFrame_baseSet ∞ b l).congr
    intro x hx
    congr 1
    simp only [σ,CovariantWeakSobolev.frameSection,
      Trivialization.localFrame_apply_of_mem_baseSet _ _ hx,
      Trivialization.basisAt,Module.Basis.map_apply,Trivialization.linearEquivAt_symm_apply]
    rfl
  have hd := originalNativeAdjoint_difference_on_smoothGerm S aRef DA σ e.baseSet e.open_baseSet hS q hq v
  let bracket := originalAdjointCommutator (V q) (aRef q (fun _ => v)) (σ q)
  have he : DA.val σ q v - S.nativeAdjoint.val σ q v = bracket := by
    apply Subtype.ext
    exact hd
  change b.repr (e ⟨q,DA.val σ q v⟩).2 o - b.repr (e ⟨q,S.nativeAdjoint.val σ q v⟩).2 o =
    b.repr (e.continuousLinearMapAt ℝ q bracket) o
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hq,← e.continuousLinearMapAt_apply_of_mem ℝ hq]
  rw [← Finsupp.sub_apply,← map_sub,← map_sub,he]


end AdjointsInOriginalSameChart


section LiteralWeakFirstJetConvergence

variable {M F : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := 4) M) (A : CovariantDerivative (𝓡 4) F V)

set_option maxHeartbeats 360000 in
private theorem originalNativeRankZeroTest_isClosed
    (u : ℕ → CovariantSobolev.Tensor (n := 4) (V := V) 0)
    (v : ℕ → CovariantSobolev.Tensor (n := 4) (V := V) 1)
    (a : CovariantSobolev.Tensor (n := 4) (V := V) 0)
    (da : CovariantSobolev.Tensor (n := 4) (V := V) 1)
    (hu : ∀ n, originalNativeTensorLocallyL2 b (u n))
    (hv : ∀ n, originalNativeTensorLocallyL2 b (v n))
    (hTest : ∀ n, originalNativeRankZeroChartTest b A (u n) (v n))
    (hConn : ∀ (q : M) (i : Fin 4) (l j : Fin r),
      ContinuousOn (CovariantWeakSobolev.connectionCoefficient F A b q i l j)
        (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q))
    (h0 : originalChartStrongReadLimit b u a)
    (h1 : originalChartStrongReadLimit b v da) :
    originalNativeRankZeroChartTest b A a da := by
  unfold originalNativeRankZeroChartTest
  intro q i d l test htest hCompact hs
  dsimp only
  generalize hβ : (Fin.cases i d : Fin 1 → Fin 4) = β
  let C := tsupport test
  let f (n : ℕ) (j : Fin r) := CovariantWeakSobolev.tensorCoefficient F b (u n) q d j
  let f0 (j : Fin r) := CovariantWeakSobolev.tensorCoefficient F b a q d j
  let df (n : ℕ) := CovariantWeakSobolev.tensorCoefficient F b (v n) q β l
  let df0 := CovariantWeakSobolev.tensorCoefficient F b da q β l
  let k (j : Fin r) := CovariantWeakSobolev.connectionCoefficient F A b q i l j
  let dt (z : Model 4) := fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hT : ContinuousOn test C := htest.continuous.continuousOn
  have hD : ContinuousOn dt C :=
    ((htest.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const).continuousOn
  have hDt : Function.support dt ⊆ C := (subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ _)
  have hf : ∀ n j, MemLp (f n j) 2 (volume.restrict C) := fun n j => hu n q d j C hCompact hs
  have hf0 : ∀ j, MemLp (f0 j) 2 (volume.restrict C) := fun j => (h0 q d j C hCompact hs).1
  have hdf : ∀ n, MemLp (df n) 2 (volume.restrict C) := fun n =>
    hv n q β l C hCompact hs
  have hdf0 : MemLp df0 2 (volume.restrict C) := (h1 q β l C hCompact hs).1
  have hInput (n : ℕ) : (∫ z, (df n z - ∑ j, k j z * f n j z) * test z) =
      -(∫ z, f n l z * dt z) := by
    have hn := hTest n q i d l test htest hCompact hs
    change (∫ z, (CovariantWeakSobolev.tensorCoefficient F b (v n) q (Fin.cases i d) l z -
      ∑ j, k j z * f n j z) * test z) = -(∫ z, f n l z * dt z) at hn
    simpa only [hβ] using hn
  exact originalScalarWeakRankZero_passesToL2Limits C hCompact f f0 k df df0 test dt l
    hf hf0 hdf hdf0 (fun j => (h0 q d j C hCompact hs).2) (h1 q β l C hCompact hs).2
    hT subset_closure hD hDt (fun j => (hConn q i l j).mono hs) hInput


set_option maxHeartbeats 250000 in
/-- The same rank-zero and first native chart reads preserve the original
weak derivative equation under their local strong L² limits. -/
private theorem originalWeakFirstJet_isClosedOnItsActualChartReads
    (u : ℕ → CovariantSobolev.Tensor (n := 4) (V := V) 0)
    (v : ℕ → CovariantSobolev.Tensor (n := 4) (V := V) 1)
    (a : CovariantSobolev.Tensor (n := 4) (V := V) 0)
    (da : CovariantSobolev.Tensor (n := 4) (V := V) 1)
    (hWeak : ∀ n, CovariantWeakSobolev.WeakCovariantDerivative (p := 0) F g A b (u n) (v n))
    (hConn : ∀ (q : M) (i : Fin 4) (l j : Fin r),
      ContinuousOn (CovariantWeakSobolev.connectionCoefficient F A b q i l j)
        (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q))
    (h0 : originalChartStrongReadLimit b u a)
    (h1 : originalChartStrongReadLimit b v da) :
    CovariantWeakSobolev.WeakCovariantDerivative (p := 0) F g A b a da := by
  classical
  have hu (n : ℕ) : originalNativeTensorLocallyL2 b (u n) ∧ originalNativeTensorLocallyL2 b (v n) ∧
      originalNativeRankZeroChartTest b A (u n) (v n) :=
    (originalNativeRankZeroWeak_iff b g A (u n) (v n)).mp (hWeak n)
  have ha : originalNativeTensorLocallyL2 b a := fun q d l C hC hs => (h0 q d l C hC hs).1
  have hda : originalNativeTensorLocallyL2 b da := fun q d l C hC hs => (h1 q d l C hC hs).1
  refine (originalNativeRankZeroWeak_iff b g A a da).mpr ⟨ha,hda,?_⟩
  exact originalNativeRankZeroTest_isClosed b A u v a da
    (fun n => (hu n).1) (fun n => (hu n).2.1) (fun n => (hu n).2.2) hConn h0 h1

end LiteralWeakFirstJetConvergence


section ActualWeakAdjointReferenceLink
universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The given induced weak adjoint derivative, expressed in the same native
reference chart, differs exactly by the original connection commutator. -/
private theorem originalWeakAdjointDerivative_goesToReference :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let F := ASDAdjoint.AdjointModel;
  let b := ASDDomains.coefficientBasis;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  ∀ (aRef : ASDAdjoint.CovariantTensor E 1)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref aRef))
    (ξ : ASDAdjoint.CovariantTensor E 0) (dAξ : ASDAdjoint.CovariantTensor E 1),
    CovariantWeakSobolev.WeakCovariantDerivative F g DA.val b ξ dAξ →
    let correction : ASDAdjoint.CovariantTensor E 1 := fun q =>
      ((originalAdjointCommutatorFamily (V q)).flip (ξ q 0)).compContinuousMultilinearMap (aRef q);
    CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeAdjoint.val b ξ (dAξ-correction) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let b := ASDDomains.coefficientBasis
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  intro aRef DA ξ dAξ hWeak
  let correction : ASDAdjoint.CovariantTensor E 1 := fun q =>
    ((originalAdjointCommutatorFamily (V q)).flip (ξ q 0)).compContinuousMultilinearMap (aRef q)
  change CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeAdjoint.val b ξ (dAξ-correction)
  apply originalWeakFirstJet_transportsSameConnectionDifference b g DA.val S.nativeAdjoint.val
    ξ dAξ (dAξ-correction) hWeak
  · intro q i o l
    exact ((originalActualAdjointChartConnectionCoefficient_smooth S Aref S.nativeAdjoint q i o l).continuousOn).sub
      ((originalActualAdjointChartConnectionCoefficient_smooth S _ DA q i o l).continuousOn)
  · intro a i d o z hz
    let q := (extChartAt (𝓡 4) a).symm z
    let v := chartFrame a z i
    let e := trivializationAt F W a
    have hq : q ∈ e.baseSet := hz.2
    let T := e.continuousLinearEquivAt ℝ q hq
    let v0 : Fin 0 → TangentSpace (𝓡 4) q := 0
    let A0 := aRef q ![v]
    let h := T (ξ q v0)
    let L := (Finsupp.lapply o).comp (b.repr.toLinearMap.comp
      (T.toLinearEquiv.toLinearMap.comp
        ((originalAdjointCommutatorFamily (V q) A0).toLinearMap.comp T.symm.toLinearEquiv.toLinearMap)))
    have hzCoeff (j : Fin ASDDomains.coefficientDimension) :
        CovariantWeakSobolev.tensorCoefficient F b ξ a d j z = b.repr h j := by
      change b.repr (e ⟨q,ξ q (fun s => chartFrame a z (d s))⟩).2 j = _
      rw [show (fun s : Fin 0 => chartFrame a z (d s)) = v0 from Subsingleton.elim _ _]
      exact congrArg (fun t => b.repr t j)
        ((e.continuousLinearMapAt_apply_of_mem ℝ hq (ξ q v0)).symm.trans
          ((congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hq) (ξ q v0)).symm))
    have hCoeff (j : Fin ASDDomains.coefficientDimension) :
        CovariantWeakSobolev.connectionCoefficient F S.nativeAdjoint.val b a i o j z -
          CovariantWeakSobolev.connectionCoefficient F DA.val b a i o j z = -L (b j) := by
      rw [← neg_sub]
      congr 1
      rw [originalActualAdjointChartConnectionCoefficient_difference S aRef DA a z hz i o j]
      have hσ : CovariantWeakSobolev.frameSection F (V := W) b a j q = T.symm (b j) := by
        change e.symm q (b j) = T.symm (b j)
        exact (e.symmL_apply (R := ℝ) hq (b j)).symm.trans
          (congrFun (Bundle.Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) e hq) (b j)).symm
      dsimp only [CovariantWeakSobolev.frameSection] at hσ
      change b.repr (e.continuousLinearMapAt ℝ q
        (originalAdjointCommutator (V q) (aRef q (fun _ => v)) (e.symm q (b j)))) o = _
      rw [hσ,show (fun _ : Fin 1 => v) = ![v] from funext (fun j => by fin_cases j; rfl)]
      exact congrArg (fun t => b.repr t o) ((congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hq) _).symm)
    have hSum : (∑ j, (CovariantWeakSobolev.connectionCoefficient F S.nativeAdjoint.val b a i o j z -
        CovariantWeakSobolev.connectionCoefficient F DA.val b a i o j z) *
          CovariantWeakSobolev.tensorCoefficient F b ξ a d j z) = -L h := by
      calc
        _ = ∑ j, -(L ((b.repr h j) • b j)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hCoeff,hzCoeff,L.map_smul]
          simp only [smul_eq_mul]
          ring
        _ = -(∑ j, L ((b.repr h j) • b j)) := by simp only [Finset.sum_neg_distrib]
        _ = -L h := congrArg Neg.neg ((map_sum L _ _).symm.trans (congrArg L (b.sum_repr h)))
    have hDirection : (fun s : Fin 1 => chartFrame a z ((Fin.cons (α := fun _ => Fin 4) i d) s)) = ![v] :=
      funext fun s => by fin_cases s; rfl
    have hEval : L h = b.repr (T (correction q ![v])) o := by
      change b.repr (T (originalAdjointCommutatorFamily (V q) A0 (T.symm h))) o = _
      rw [show T.symm h = ξ q 0 from (T.symm_apply_apply (ξ q v0))]
      rfl
    change CovariantWeakSobolev.tensorCoefficient F b (dAξ-correction) a (Fin.cons i d) o z =
      CovariantWeakSobolev.tensorCoefficient F b dAξ a (Fin.cons i d) o z +
        ∑ j, (CovariantWeakSobolev.connectionCoefficient F S.nativeAdjoint.val b a i o j z -
          CovariantWeakSobolev.connectionCoefficient F DA.val b a i o j z) *
            CovariantWeakSobolev.tensorCoefficient F b ξ a d j z
    calc
      _ = CovariantWeakSobolev.tensorCoefficient F b dAξ a (Fin.cons i d) o z - L h := ?_
      _ = _ := by rw [sub_eq_add_neg]; exact congrArg (fun y : ℝ => _ + y) hSum.symm
    rw [hEval]
    unfold CovariantWeakSobolev.tensorCoefficient
    rw [hDirection]
    change b.repr (e ⟨q,(dAξ-correction) q ![v]⟩).2 o =
      b.repr (e ⟨q,dAξ q ![v]⟩).2 o - b.repr (T (correction q ![v])) o
    have hRead (y : W q) : (e (⟨q,y⟩ : TotalSpace F W)).2 = T y :=
      (e.continuousLinearMapAt_apply_of_mem ℝ hq y).symm.trans
        (congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hq) y).symm
    rw [hRead,hRead]
    simp only [Pi.sub_apply,ContinuousMultilinearMap.sub_apply,T.map_sub,map_sub,Finsupp.sub_apply] <;> rfl

end ActualWeakAdjointReferenceLink


section ActualMetricIntertwining

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- Equality in every original measured metric direction determines the
literal native intertwining on every vector. The direction dependence is
that of the actual original first tensors. -/
private theorem originalGaugeIntertwining_extendsItsActualMetricDirections :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  ∀ (AA BB : ASDAdjoint.CovariantTensor E 1)
    (D : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) 1)
    (U : ASDWeightedGauge.ContinuousGauge E),
    let R := fun (q : P) (v : TangentSpace (𝓡 4) q) =>
      ASDAdjoint.FrobeniusEnd.toEnd (V q) (D q (fun _ => v)) +
        ASDAdjoint.AdjointFiber.toEnd (V q) (BB q (fun _ => v)) * (U.map q).toContinuousLinearMap;
    let L := fun (q : P) (v : TangentSpace (𝓡 4) q) =>
      (U.map q).toContinuousLinearMap * ASDAdjoint.AdjointFiber.toEnd (V q) (AA q (fun _ => v));
    (∀ j : Fin 4, ∀ᵐ q ∂S.measure, R q (CovariantSobolev.metricFrame g q j) =
      L q (CovariantSobolev.metricFrame g q j)) →
    ∀ᵐ q ∂S.measure, ∀ (v : TangentSpace (𝓡 4) q) (s : V q),
      ASDAdjoint.FrobeniusEnd.toEnd _ (D q (fun _ => v)) s +
        ASDAdjoint.AdjointFiber.toEnd _ (BB q (fun _ => v)) (U.map q s) =
      U.map q (ASDAdjoint.AdjointFiber.toEnd _ (AA q (fun _ => v)) s) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : MeasurableSpace P := borel P
  let g := S.metricData.metric
  intro AA BB D U hDir
  filter_upwards [ae_all_iff.mpr hDir] with q Hq
  letI : NormedSpace ℝ (V q) := NormedSpace.complexToReal
  let A := V q →L[ℂ] V q
  let Rq : A := (U.map q).toContinuousLinearMap
  let L := ContinuousLinearMap.compL ℂ (V q) (V q) (V q)
  let ML := (L Rq).restrictScalars ℝ
  let MR := (L.flip Rq).restrictScalars ℝ
  let Eop := (ASDAdjoint.FrobeniusEnd.operatorEquiv (V q)).toContinuousLinearMap.restrictScalars ℝ
  let Jop := ASDAdjoint.AdjointFiber.endInclusion (V q)
  let left := (Eop.compContinuousMultilinearMap (D q)) +
    (MR.comp Jop).compContinuousMultilinearMap (BB q)
  let right := (ML.comp Jop).compContinuousMultilinearMap (AA q)
  let e := PhysicalTangentMetric.PhysicalTangent.toNative g q
  let basis := (CFCMetricReadout.originalMetricONB g q).toBasis.map e
  have hb (j : Fin 4) : basis j = CovariantSobolev.metricFrame g q j := by
    change e ((CFCMetricReadout.originalMetricONB g q) j) = _
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) j,e.apply_symm_apply]
  have hTensor : left = right := by
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin 1 => basis)
    intro d
    have hd : (fun i => basis (d i)) = fun _ : Fin 1 => CovariantSobolev.metricFrame g q (d 0) := by
      funext i
      rw [Subsingleton.elim i 0,hb]
    change left (fun i => basis (d i)) = right (fun i => basis (d i))
    rw [hd]
    exact Hq (d 0)
  intro v s
  exact congrArg (fun C => C (fun _ : Fin 1 => v) s) hTensor

end ActualMetricIntertwining


section LiteralWeakChartUniqueness

variable {M F : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := 4) M) (A : CovariantDerivative (𝓡 4) F V)

set_option maxHeartbeats 480000 in
/-- The two literal weak first jets of the same zero tensor have equal
coefficients almost everywhere in every actual weak chart. -/
private theorem originalWeakFirstJet_uniqueInItsActualChart
    (a : CovariantSobolev.Tensor (n := 4) (V := V) 0)
    (U V' : CovariantSobolev.Tensor (n := 4) (V := V) 1)
    (hU : CovariantWeakSobolev.WeakCovariantDerivative F g A b a U)
    (hV : CovariantWeakSobolev.WeakCovariantDerivative F g A b a V')
    (q : M) (i : Fin 4) (d : Fin 0 → Fin 4) (l : Fin r)
    (hOpen : IsOpen (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q))
    (hConn : ∀ j : Fin r, ContinuousOn (CovariantWeakSobolev.connectionCoefficient F A b q i l j)
      (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q)) :
    ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q →
      CovariantWeakSobolev.tensorCoefficient (p := 1) F (V := V) b U q (Fin.cases i d) l z =
        CovariantWeakSobolev.tensorCoefficient (p := 1) F (V := V) b V' q (Fin.cases i d) l z := by
  classical
  generalize hβ : (Fin.cases i d : Fin 1 → Fin 4) = β
  let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q
  let F0 (T : CovariantSobolev.Tensor (n := 4) (V := V) 1) :=
    CovariantWeakSobolev.tensorCoefficient F b T q β l
  let base (j : Fin r) := CovariantWeakSobolev.tensorCoefficient F b a q d j
  let coeff (j : Fin r) := CovariantWeakSobolev.connectionCoefficient F A b q i l j
  change ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O → F0 U z = F0 V' z
  have hUl : CovariantWeakSobolev.LocallyL2 O (F0 U) := hU.2.1 q β l
  have hVl : CovariantWeakSobolev.LocallyL2 O (F0 V') := hV.2.1 q β l
  refine originalScalarWeakRead_uniqueOnItsChart O hOpen (F0 U) (F0 V') hUl hVl ?_
  intro test hφ hφC hφO
  let C := tsupport test
  let dt (z : Model 4) := fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hKt (j : Fin r) : ContinuousOn (coeff j) C := (hConn j).mono hφO
  have hBase (j : Fin r) : MemLp (base j) 2 (volume.restrict C) := hU.1 q d j C hφC hφO
  have hPair (T : CovariantSobolev.Tensor (n := 4) (V := V) 1)
      (ht : CovariantWeakSobolev.WeakCovariantDerivative F g A b a T) :
      (∫ x, F0 T x * test x) - ∑ j, ∫ x, base j x * (coeff j x * test x) =
        -(∫ x, base l x * dt x) := by
    have hRaw := ((originalNativeRankZeroWeak_iff b g A a T).mp ht).2.2 q i d l
      test hφ hφC hφO
    change (∫ x, (CovariantWeakSobolev.tensorCoefficient F b T q (Fin.cases i d) l x -
      ∑ j, coeff j x * base j x) * test x) = -(∫ x, base l x * dt x) at hRaw
    rw [hβ] at hRaw
    exact (originalScalarRankZeroWeak_correctedPairing C hφC base coeff (F0 T) test hBase
      (ht.2.1 q β l C hφC hφO) hφ.continuous.continuousOn subset_closure hKt).symm.trans hRaw
  exact sub_left_inj.mp ((hPair U hU).trans (hPair V' hV).symm)

end LiteralWeakChartUniqueness


section ActualMetricWeakAELift

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- A chart-Lebesgue null set stays null in the exact metric volume on the
same source. Use a measurable null superset for arbitrary representatives. -/
private theorem originalChartLebesgueAE_returnsToMetricVolume :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions → ∀ (a : P) (ok : Model 4 → Prop),
    (∀ᵐ z ∂(volume : Measure (Model 4)), ok z) →
    ∀ᵐ q ∂S.measure, q ∈ (extChartAt (𝓡 4) a).source → ok ((extChartAt (𝓡 4) a) q) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro hGeom a ok hAE
  let e := extChartAt (𝓡 4) a
  have hBad : (volume : Measure (Model 4)) {z | ¬ok z} = 0 := MeasureTheory.ae_iff.mp hAE
  obtain ⟨N,hSub,hMeas,hNull⟩ := exists_measurable_superset_of_null hBad
  have hGood : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∉ N := by
    apply MeasureTheory.ae_iff.mpr
    simpa only [not_not,Set.setOf_mem_eq] using hNull
  have hMap : ∀ᵐ z ∂(Measure.map e (S.measure.restrict e.source)), z ∉ N := by
    rw [hGeom.volume a]
    apply (ae_restrict_le (s := e.target))
    exact (withDensity_absolutelyContinuous _ _).ae_le hGood
  have heM := MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure
  have hOn : ∀ᵐ q ∂(S.measure.restrict e.source), e q ∉ N :=
    (ae_map_iff heM hMeas.compl).mp hMap
  apply (ae_restrict_iff' (isOpen_extChartAt_source a).measurableSet).mp
  filter_upwards [hOn] with q hq
  by_contra h
  exact hq (hSub h)

end ActualMetricWeakAELift

section ActualWeakOneFormAEUniqueness

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The literal chart degree-one reads uniquely determine the full one-form
almost everywhere for the same metric volume and actual bundle. -/
private theorem originalWeakOneForm_ae_fromItsChartCoefficients :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : P → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
    (U W : CovariantSobolev.Tensor (n := 4) (V := V) 1),
    let O := fun a => CovariantWeakSobolev.chartDomain (n := 4) F (V := V) a;
    (∀ (a : P) (i : Fin 4) (l : Fin r), ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O a →
      CovariantWeakSobolev.tensorCoefficient F b U a (fun _ => i) l z =
        CovariantWeakSobolev.tensorCoefficient F b W a (fun _ => i) l z) →
    ∀ᵐ q ∂S.measure, U q = W q := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro hGeom F _ _ V _ _ _ _ _ r b U W hLocal
  let N := CountableChartCover.patches (H := Model 4) (F := F) (V := V)
  have hPatch (n : ℕ) : ∀ᵐ q ∂S.measure, q ∈ N n → U q = W q := by
    cases hn : CountableChartCover.centers (H := Model 4) (F := F) (V := V) n with
    | none => exact Eventually.of_forall (fun q hq => by simpa [N,CountableChartCover.patches,hn] using hq)
    | some a =>
      let e := extChartAt (𝓡 4) a
      let f := trivializationAt F V a
      have hNative : ∀ᵐ q ∂S.measure, ∀ (i : Fin 4) (l : Fin r), q ∈ e.source →
        e q ∈ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) a →
        CovariantWeakSobolev.tensorCoefficient F b U a (fun _ => i) l (e q) =
          CovariantWeakSobolev.tensorCoefficient F b W a (fun _ => i) l (e q) := by
        exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun l =>
          originalChartLebesgueAE_returnsToMetricVolume S hGeom a _ (hLocal a i l)
      filter_upwards [hNative] with q hq hqN
      have hh : q ∈ (chartAt (Model 4) a).source ∩ f.baseSet := by
        simpa only [N,CountableChartCover.patches,hn,CountableChartCover.neighborhood] using hqN
      have hS : q ∈ e.source := by simpa only [e,extChartAt_source] using hh.1
      let z := e q
      let x := e.symm z
      have hEq : x = q := e.left_inv hS
      have hZ : z ∈ e.target := e.map_source hS
      have hx : x ∈ f.baseSet := hEq ▸ hh.2
      have hD : z ∈ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) a := ⟨hZ,hx⟩
      have hVal (i : Fin 4) : U x ![chartFrame a z i] = W x ![chartFrame a z i] := by
        let L := f.continuousLinearEquivAt ℝ x hx
        apply L.injective
        apply b.repr.injective
        ext l
        have heq := hq i l hS hD
        change b.repr (f ⟨x,U x (fun _ => chartFrame a z i)⟩).2 l =
          b.repr (f ⟨x,W x (fun _ => chartFrame a z i)⟩).2 l at heq
        have hV : (fun _ : Fin 1 => chartFrame a z i) = ![chartFrame a z i] := funext fun j => by fin_cases j; rfl
        rw [hV,← f.continuousLinearMapAt_apply_of_mem ℝ hx,← f.continuousLinearMapAt_apply_of_mem ℝ hx] at heq
        have hL : (L : V x →L[ℝ] F) = f.continuousLinearMapAt ℝ x :=
          f.coe_continuousLinearEquivAt_eq' (R := ℝ) hx
        change b.repr (L (U x ![chartFrame a z i])) l = b.repr (L (W x ![chartFrame a z i])) l
        have hR (k : V x) : L k = f.continuousLinearMapAt ℝ x k :=
          congrArg (fun A : V x →L[ℝ] F => A k) hL
        rw [hR,hR]
        exact heq
      have hEnd : U x = W x := by
        letI : NormedAddCommGroup (TangentSpace (𝓡 4) x) := inferInstanceAs (NormedAddCommGroup (Model 4))
        letI : NormedSpace ℝ (TangentSpace (𝓡 4) x) := inferInstanceAs (NormedSpace ℝ (Model 4))
        let C := continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 4) x) (V x)
        apply C.injective
        let hBasis := originalActualTangentChartBasis a z hZ
        apply ContinuousLinearMap.ext
        intro v
        have hFin (i : Fin 4) : C (U x) (hBasis i) = C (W x) (hBasis i) := by
          rw [continuousMultilinearCurryFin1_apply,continuousMultilinearCurryFin1_apply]
          have hAi : hBasis i = chartFrame a z i := by
            change originalActualTangentChartBasis a z hZ i = chartFrame a z i
            exact originalActualTangentChartBasis_value a z hZ i
          rw [hAi,show (Fin.snoc (0 : Fin 0 → TangentSpace (𝓡 4) x) (chartFrame a z i)) =
            ![chartFrame a z i] from funext (fun j => by fin_cases j; rfl)]
          exact hVal i
        calc
          C (U x) v = C (U x) (∑ i, hBasis.repr v i • hBasis i) := congrArg (C (U x)) (hBasis.sum_repr v).symm
          _ = C (W x) (∑ i, hBasis.repr v i • hBasis i) := by
            simp only [map_sum,map_smul,hFin]
          _ = C (W x) v := congrArg (C (W x)) (hBasis.sum_repr v)
      change U q = W q
      rwa [hEq] at hEnd
  filter_upwards [ae_all_iff.mpr hPatch] with q hq
  obtain ⟨n,hn⟩ := CountableChartCover.patches_cover (H := Model 4) (F := F) (V := V) q
  exact hq n hn

end ActualWeakOneFormAEUniqueness


section ActualEqualityOfTheTwoOriginalWeakFirstJets
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The two actual native weak first derivatives have the same coefficient
after the induced connection's genuine commutator correction. -/
theorem originalInducedWeakDerivative_hasItsActualReferenceOperator :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let b := ASDDomains.coefficientBasis;
  S.GeometryConditions →
  ∀ (aRef : ASDAdjoint.CovariantTensor E 1)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref aRef))
    (X : ASDAdjoint.CovariantTensor E 0) (dref dA : ASDAdjoint.CovariantTensor E 1),
    CovariantWeakSobolev.WeakCovariantDerivative (p := 0) F g D.val b X dref →
    CovariantWeakSobolev.WeakCovariantDerivative (p := 0) F g DA.val b X dA →
    ∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
      let t := ASDAdjoint.AdjointFiber.toEnd _ (aRef q (fun _ => w));
      let x := ASDAdjoint.AdjointFiber.toEnd _ (X q 0);
      ASDAdjoint.AdjointFiber.toEnd _ (dA q (fun _ => w)) =
        ASDAdjoint.AdjointFiber.toEnd _ (dref q (fun _ => w)) + (t*x-x*t) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  let b := ASDDomains.coefficientBasis
  intro hGeom aRef DA X dref dA hWref hWeakDA
  have hConn a i l j :=
    (originalActualAdjointChartConnectionCoefficient_smooth S Aref D a i l j).continuousOn
  let correction : ASDAdjoint.CovariantTensor E 1 := fun q =>
    ((originalAdjointCommutatorFamily (V q)).flip (X q 0)).compContinuousMultilinearMap (aRef q)
  let Y := dA - correction
  have hWY : CovariantWeakSobolev.WeakCovariantDerivative F g D.val b X Y :=
    originalWeakAdjointDerivative_goesToReference S aRef DA X (dA) hWeakDA
  have hAE : ∀ᵐ q ∂μ, dref q = Y q := by
    apply originalWeakOneForm_ae_fromItsChartCoefficients S hGeom b dref Y
    intro a i l
    let τ := trivializationAt F W a
    have hOpen : IsOpen (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a) :=
      (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
        (isOpen_extChartAt_target a) τ.open_baseSet
    have he := originalWeakFirstJet_uniqueInItsActualChart b g D.val X dref Y hWref hWY a i
      (0 : Fin 0 → Fin 4) l hOpen (fun j => hConn a i l j)
    have hd : (Fin.cases i (0 : Fin 0 → Fin 4)) = fun _ : Fin 1 => i := by
      funext j
      change Fin 1 at j
      rw [Subsingleton.elim j 0]
      rfl
    rw [hd] at he
    exact he
  filter_upwards [hAE] with q hq
  intro w
  letI : NormedSpace ℝ (V q) := NormedSpace.complexToReal
  let L := ASDAdjoint.AdjointFiber.endInclusion (V q)
  have h := congrArg (fun t => L (t (fun _ : Fin 1 => w))) hq
  have he : L (dref q (fun _ => w)) =
      L (dA q (fun _ => w)) - L (correction q (fun _ => w)) := by
    change L (dref q (fun _ => w)) =
      L (dA q (fun _ => w) - correction q (fun _ => w)) at h
    exact h.trans (L.map_sub _ _)
  exact sub_eq_iff_eq_add.mp he.symm

end ActualEqualityOfTheTwoOriginalWeakFirstJets


section ExactGaugeActionInOneOriginalDirection
universe u v
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

set_option maxHeartbeats 460000 in
/-- In one original metric direction, the weak first exponential jet and
the same affine action give the literal native gauge operator equation. -/
private theorem originalActualAffineGaugeIdentity_inOneMetricDirection :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let D := S.nativeAdjoint;
  let T := ASDAdjoint.CovariantTensor E;
  S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (aRef : T 1) (Ah Xh : Type v) [NormedAddCommGroup Ah] [NormedSpace ℝ Ah] [CompleteSpace Ah]
    [NormedAddCommGroup Xh] [NormedSpace ℝ Xh],
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E J S.atlas g μ Aref D 1 S.order)
      (readAh : Ah → T 1) (incl : Ah → S.Configuration)
      (bracket : Xh →L[ℝ] Ah →L[ℝ] Ah) (dA : Xh →L[ℝ] Ah)
      (ξ : Xh) (X : T 0) (dref : T 1) (UA : ASDWeightedGauge.ContinuousGauge E)
      (first : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) 1),
    (∀ a, ASDDomains.PhysicalRealization E J S.atlas g μ Aref D 1 S.order S.weight (encAh a) (readAh a)) →
    (∀ a b, ∀ c : ℝ, readAh (a+c•b) = readAh a+c•readAh b) →
    (∀ a, ASDDomains.PhysicalRealization E J S.atlas g μ Aref D 1 (S.order-1) (fun _ => 1)
      (incl a) (aRef+readAh a)) →
    (∀ a, ∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
      readAh (bracket ξ a) q (fun _ => w) =
        originalAdjointCommutator (V q) (X q 0) (readAh a q (fun _ => w))) →
    (∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
      let a0 := ASDAdjoint.AdjointFiber.toEnd _ (aRef q (fun _ => w));
      let x := ASDAdjoint.AdjointFiber.toEnd _ (X q 0);
      ASDAdjoint.AdjointFiber.toEnd _ (readAh (dA ξ) q (fun _ => w)) =
        ASDAdjoint.AdjointFiber.toEnd _ (dref q (fun _ => w)) + (a0*x-x*a0)) →
    (∀ q, (UA.map q).toContinuousLinearMap =
      NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (X q 0))) →
    (∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
      ASDAdjoint.FrobeniusEnd.toEnd _ (first q (fun _ => w)) =
        originalEndExpRealD (ASDAdjoint.AdjointFiber.toEnd _ (X q 0))
          (ASDAdjoint.AdjointFiber.toEnd _ (dref q (fun _ => w)))) →
    ∀ (a : Ah) (i : Fin 4),
      let v (q : P) := CovariantSobolev.metricFrame g q i;
      ∀ᵐ q ∂μ,
        ASDAdjoint.FrobeniusEnd.toEnd (V q) (first q (fun _ => v q)) +
          ASDAdjoint.AdjointFiber.toEnd (V q)
            ((aRef + readAh (affineExponential bracket dA (a,ξ))) q (fun _ => v q)) *
              (UA.map q).toContinuousLinearMap =
        (UA.map q).toContinuousLinearMap *
          ASDAdjoint.AdjointFiber.toEnd (V q) ((aRef + readAh a) q (fun _ => v q)) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let D := S.nativeAdjoint
  let T := ASDAdjoint.CovariantTensor E
  intro hWeight aRef Ah Xh _ _ _ _ _ encAh readAh incl bracket dA ξ X dref UA first
    hPhys hLin hIncl hBracket hdref hExp hChain a i
  letI : ∀ q : P, NormedAlgebra ℚ (V q →L[ℂ] V q) := fun _ =>
    NormedAlgebra.restrictScalars ℚ ℂ _
  let b := affineExponential bracket dA (a,ξ)
  let R := SU2Model →L[ℂ] SU2Model
  letI : NormedAlgebra ℝ R := NormedAlgebra.restrictScalars ℝ ℂ R
  let F := ASDAdjoint.AdjointModel
  let frame (q : P) := J.unitaryFrame q q (mem_baseSet_trivializationAt F (ASDAdjoint.Fiber E) q)
  let C (q : P) := (frame q).conjStarAlgEquiv
  let v (q : P) := CovariantSobolev.metricFrame g q i
  let op (q : P) := ASDAdjoint.AdjointFiber.toEnd (V q)
  let gg (q : P) := (UA.map q).toContinuousLinearMap
  let Fg (q : P) := ASDAdjoint.FrobeniusEnd.toEnd (V q) (first q (fun _ => v q))
  let xx (q : P) : R := C q (op q (X q 0))
  let k (q : P) : R := C q (op q (dref q (fun _ => v q)))
  let z (q : P) : R := C q (op q (aRef q (fun _ => v q)))
  let o (q : P) : R := C q (gg q)
  let o' (q : P) : R := C q (Fg q)
  obtain ⟨read,hRead⟩ := originalPhysicalOneForm_operatorRead S hWeight Ah encAh readAh hPhys hLin
    (fun _ : Fin 1 => i)
  have hR (a : Ah) : ∀ᵐ q ∂μ, read a q = C q (op q (readAh a q (fun _ => v q))) := hRead a
  have hB (a : Ah) : ∀ᵐ q ∂μ, read (bracket ξ a) q = xx q * read a q - read a q * xx q := by
    filter_upwards [hR (bracket ξ a),hR a,hBracket a] with q hb hx hbr
    rw [hb,hx,hbr (v q)]
    change C q (op q (X q 0) * op q (readAh a q (fun _ => v q)) -
      op q (readAh a q (fun _ => v q)) * op q (X q 0)) = _
    simp only [map_sub,map_mul,xx]
  have hD : ∀ᵐ q ∂μ, read (dA ξ) q = k q + (z q*xx q-xx q*z q) := by
    filter_upwards [hR (dA ξ),hdref] with q hq hd
    rw [hq]
    change C q (ASDAdjoint.AdjointFiber.toEnd (V q) (readAh (dA ξ) q (fun _ => v q))) = _
    rw [hd (v q)]
    simp only [map_add,map_sub,map_mul,k,z,xx,op] <;> rfl
  have hG : ∀ᵐ q ∂μ, o q = NormedSpace.exp (xx q) := Eventually.of_forall fun q => by
    change C q (gg q) = _
    rw [show gg q = NormedSpace.exp (op q (X q 0)) from hExp q]
    exact originalOperatorExponential_conj (frame q).toContinuousLinearEquiv _
  have hG' : ∀ᵐ q ∂μ, o' q =
      fderiv ℝ (NormedSpace.exp : R → R) (xx q) (k q) := by
    filter_upwards [hChain] with q hd
    change C q (Fg q) = _
    rw [show Fg q = originalEndExpRealD (op q (X q 0)) (op q (dref q (fun _ => v q))) from hd (v q)]
    exact originalOperatorExp_fderiv_conjugates (frame q).toContinuousLinearEquiv _ _
  have he : ∀ᵐ q ∂μ, o' q + (z q + read (affineExponential bracket dA (a,ξ)) q) * o q =
      o q * (z q + read a q) := by
    refine originalWeakGaugeModel_intertwinesFromItsSameRead (P := P) (A := Ah) (R := R) (μ := μ) (X := Xh)
      bracket dA ξ a read xx k z o o' ?_ ?_ ?_ ?_
    · exact hB
    · exact hD
    · exact hG
    · exact hG'
  filter_upwards [he,hR a,hR b] with q hEq hA hB
  apply (C q).injective
  change C q (Fg q + op q ((aRef+readAh b) q (fun _ => v q)) * gg q) =
    C q (gg q * op q ((aRef+readAh a) q (fun _ => v q)))
  have hAdd (y : Ah) : op q ((aRef+readAh y) q (fun _ => v q)) =
      op q (aRef q (fun _ => v q)) + op q (readAh y q (fun _ => v q)) := by
    letI : NormedSpace ℝ (V q) := NormedSpace.complexToReal
    exact (ASDAdjoint.AdjointFiber.endInclusion (V q)).map_add _ _
  simp only [hAdd,map_add,map_mul]
  change o' q + (z q + read b q) * o q = o q * (z q + read a q) at hEq
  rw [hA,hB] at hEq
  exact hEq

end ExactGaugeActionInOneOriginalDirection

section ExactOriginalGaugeActionFromItsFirstDerivative
universe u v
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The same first weak End jet and measured native derivative imply the
original gauge relation for the very same affine exponential action. -/
private theorem originalActualGaugeIntertwinesItsPhysicalAffineExponential :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let D := S.nativeAdjoint;
  let T := ASDAdjoint.CovariantTensor E;
  S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (aRef : T 1) (Ah Xh : Type v) [NormedAddCommGroup Ah] [NormedSpace ℝ Ah] [CompleteSpace Ah]
    [NormedAddCommGroup Xh] [NormedSpace ℝ Xh],
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E J S.atlas g μ Aref D 1 S.order)
      (readAh : Ah → T 1) (incl : Ah → S.Configuration)
      (bracket : Xh →L[ℝ] Ah →L[ℝ] Ah) (dA : Xh →L[ℝ] Ah)
      (ξ : Xh) (X : T 0) (dref : T 1) (u : S.Gauge) (jets : actualWeakJets S)
      (hm : 0 < S.order),
    (∀ a, ASDDomains.PhysicalRealization E J S.atlas g μ Aref D 1 S.order S.weight (encAh a) (readAh a)) →
    (∀ a b, ∀ c : ℝ, readAh (a+c•b) = readAh a+c•readAh b) →
    (∀ a, ASDDomains.PhysicalRealization E J S.atlas g μ Aref D 1 (S.order-1) (fun _ => 1)
      (incl a) (aRef+readAh a)) →
    (∀ a, ∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
      readAh (bracket ξ a) q (fun _ => w) =
        originalAdjointCommutator (V q) (X q 0) (readAh a q (fun _ => w))) →
    (∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
      let a0 := ASDAdjoint.AdjointFiber.toEnd _ (aRef q (fun _ => w));
      let x := ASDAdjoint.AdjointFiber.toEnd _ (X q 0);
      ASDAdjoint.AdjointFiber.toEnd _ (readAh (dA ξ) q (fun _ => w)) =
        ASDAdjoint.AdjointFiber.toEnd _ (dref q (fun _ => w)) + (a0*x-x*a0)) →
    actualWeakJetRealization S (actualGaugeMap S u) u.val.2 jets →
    (∀ q, ((actualGaugeMap S u).map q).toContinuousLinearMap =
      NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (X q 0))) →
    (∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
      ASDAdjoint.FrobeniusEnd.toEnd _ (jets ⟨1,by omega⟩ q (fun _ => w)) =
        originalEndExpRealD (ASDAdjoint.AdjointFiber.toEnd _ (X q 0))
          (ASDAdjoint.AdjointFiber.toEnd _ (dref q (fun _ => w)))) →
    ∀ a : Ah, actualIntertwining S u (incl a) (incl (affineExponential bracket dA (a,ξ))) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let D := S.nativeAdjoint
  let T := ASDAdjoint.CovariantTensor E
  intro hWeight Ah₀ Ah Xh _ _ _ _ _ encAh readAh incl bracket dA ξ X dref u jets hm
    hPhys hLin hIncl hBracket hdref hWeak hExp hChain a
  let aRef := Ah₀
  let UA := actualGaugeMap S u
  let b := affineExponential bracket dA (a,ξ)
  let j : Fin (S.order+1) := ⟨1,by omega⟩
  apply originalIntertwinesOfPhysicalFirstJet S u (incl a) (incl b) (aRef+readAh a)
    (aRef+readAh b) jets (hIncl a) (hIncl b) hWeak hm
  apply originalGaugeIntertwining_extendsItsActualMetricDirections S (aRef+readAh a)
    (aRef+readAh b) (jets j) UA
  exact originalActualAffineGaugeIdentity_inOneMetricDirection S hWeight aRef Ah Xh encAh readAh incl bracket dA ξ X dref
    UA (jets j) hPhys hLin hIncl hBracket hdref hExp hChain a

end ExactOriginalGaugeActionFromItsFirstDerivative


section ActualSameReferenceAndGaugeFirstPair
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

set_option maxHeartbeats 580000 in
/-- The same measured smooth first arrays recover the actual reference
weak first derivative and the actual admitted End exponential jet. -/
private theorem originalSamePhysicalApproximation_hasItsTwoNativeWeakFirstJets :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let b := ASDDomains.coefficientBasis;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let m := S.order;
  let Dend := S.nativeEnd;
  let r := ASDDomains.coefficientDimension;
  let CFC := CovariantSobolev.JetValue (n := 4) (r := r) 0 1;
  let chartRead := fun q : P => CFCMetricReadout.originalTensorReadout (V := W) (p := 1) F g q b;
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ Aref Dend m;
  S.GeometryConditions →
  ∀ (Xn : ℕ → ASDAdjoint.CovariantTensor E 0) (X : ASDAdjoint.CovariantTensor E 0)
    (hSmooth : ∀ n, CovariantSobolev.SmoothTensor F (Xn n))
    (u : S.Gauge) (c : ℕ → Core) (f : ℕ → Lp CFC 2 μ) (f0 : Lp CFC 2 μ),
    Continuous (fun q : P => (⟨q,X q 0⟩ : TotalSpace F W)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q, ‖Xn n q 0-X q 0‖ < ε) →
    Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H S.atlas g μ Aref Dend m (c n))
      atTop (𝓝 u.val) →
    (∀ n q, ((c n).val.map q).toContinuousLinearMap =
      NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (Xn n q 0))) →
    Tendsto f atTop (𝓝 f0) →
    (∀ n, ∀ᵐ q ∂μ, f n q = chartRead q
      (AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (Xn n) (hSmooth n) 1 q)) →
    ∃ (dref : ASDAdjoint.CovariantTensor E 1) (jets : actualWeakJets S),
      CovariantWeakSobolev.WeakCovariantDerivative F g D.val b X dref ∧
      actualWeakJetRealization S (actualGaugeMap S u) u.val.2 jets ∧
      ∀ hm : 0 < S.order, ∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
        ASDAdjoint.FrobeniusEnd.toEnd _ (jets ⟨1,by omega⟩ q (fun _ => w)) =
          originalEndExpRealD (ASDAdjoint.AdjointFiber.toEnd _ (X q 0))
            (ASDAdjoint.AdjointFiber.toEnd _ (dref q (fun _ => w))) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  let b := ASDDomains.coefficientBasis
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let m := S.order
  let Dend := S.nativeEnd
  let r := ASDDomains.coefficientDimension
  let CFC := CovariantSobolev.JetValue (n := 4) (r := r) 0 1
  let chartRead := fun q : P => CFCMetricReadout.originalTensorReadout (V := W) (p := 1) F g q b
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ Aref Dend m
  intro hGeom Xn X hSmooth u c f f0 hCont hUniform hGaugeCore hExpCore hF hFRead
  have hm : 0 < S.order := by have hh := hGeom.order_admissible; omega
  let Vn (n : ℕ) := AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (Xn n) (hSmooth n) 1
  have hWeakN (n : ℕ) : CovariantWeakSobolev.WeakCovariantDerivative F g D.val b (Xn n) (Vn n) :=
    originalAdjointSmoothFirst_hasItsLiteralWeakEquation S (Xn n) (hSmooth n)
  have hContN (n : ℕ) : Continuous (fun q : P => (⟨q,Xn n q 0⟩ : TotalSpace F W)) :=
    (OriginalASDDataToCoulombQuotient.original_smooth_scalar_tensor_section E J (Xn n) (hSmooth n)).continuous
  have hPoint (q : P) : Tendsto (fun n => Xn n q 0) atTop (𝓝 (X q 0)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hUniform ε hε).mono (fun n hn => by simpa only [dist_eq_norm] using hn q)
  obtain ⟨dref,hDref,hFirst⟩ :=
    originalStrongFirstCFC_recoversActualChartLimits S hGeom.volume Vn f f0 hF hFRead
      (fun n => (hWeakN n).2.1)
  have hConn a i l j :=
    (originalActualAdjointChartConnectionCoefficient_smooth S Aref D a i l j).continuousOn
  have h0L := originalAdjointPhysicalZero_hasItsStrongLocalChartReads S Xn X hContN hCont hUniform
  have hWref : CovariantWeakSobolev.WeakCovariantDerivative F g D.val b X dref :=
    originalWeakFirstJet_isClosedOnItsActualChartReads b g D.val Xn Vn X dref hWeakN hConn h0L hFirst
  obtain ⟨Q,hWg,hChain⟩ :=
    originalAdmittedGaugeFirst_hasItsLiteralWeakExponentialChain S hGeom.volume S.order hm u c Xn X
      hSmooth dref f f0 hGaugeCore hExpCore hPoint hF hFRead hDref
  let jets := EndPositiveJetLimitRecovery.recoveredJetFamily E H g μ
    EndPositiveJetLimitRecovery.standardEndBasis u.val.1 Q
  refine ⟨dref,jets,hWref,hWg,?_⟩
  intro hm'
  exact hChain

end ActualSameReferenceAndGaugeFirstPair

run_cmd Lean.logInfo "B1527:STRICT_SPLIT_11435_EOF:NOT_PASS"
end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice
