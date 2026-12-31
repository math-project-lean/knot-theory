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
  affineExponential_zero affineExponential_smooth normalizedResidual_strict_derivative
  normalizedResidual_absorption affineExponential_localCoulombRetraction boundedLinearODE_eq_exponential
  originalEndArray_boundedByCommonUnitaryOperatorSlots originalPhysicalScalarSlot_fromNormalizedLp originalNormalizedScalar_hasItsHigherProductReads
  originalCoreAdmitsExponentialOfConvergentCore originalOperatorExponential_deriv_commutator from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private originalCovariantPowerWords originalEndCauchy_transfersFromCommonFrame physicalProductExponent
  physicalProductExponent_zero physicalProductExponent_one physicalProductExponent_two from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeOrderedExponential


section OriginalFiniteSlotBound

variable {P D R : Type*} [MeasurableSpace P] {μ : Measure P}
  [Fintype D] [NormedAddCommGroup R]

/-- The originally allowed direction words through a fixed order form a
finite family, so their actual strong reads have one common norm bound. -/
private theorem originalFiniteSlotReads_haveOneCommonBound (m : ℕ) (read : List D → ℕ → P → R)
    (hRead : ∀ (s : List D) (e : ℕ), e ≤ 2 → (e = 0 → s.length+4 ≤ m+1) →
      (0 < e → 0 < s.length ∧ s.length+1 ≤ m+1) →
      ∃ x : ℕ → Lp R (physicalProductExponent e) μ, CauchySeq x ∧
        ∀ n, (fun q => x n q) =ᵐ[μ] read s n) :
    ∃ M ≥ (0 : ℝ), ∀ (s : List D) (e : ℕ), e ≤ 2 → (e = 0 → s.length+4 ≤ m+1) →
      (0 < e → 0 < s.length ∧ s.length+1 ≤ m+1) →
      ∃ x : ℕ → Lp R (physicalProductExponent e) μ, CauchySeq x ∧
        (∀ n, ‖x n‖ ≤ M) ∧ ∀ n, (fun q => x n q) =ᵐ[μ] read s n := by
  classical
  let I := {se : List D × ℕ // se.1.length ≤ m ∧ se.2 ≤ 2 ∧
    (se.2 = 0 → se.1.length+4 ≤ m+1) ∧ (0 < se.2 → 0 < se.1.length ∧ se.1.length+1 ≤ m+1)}
  let encode (i : I) : (Σ k : Fin (m+1), Fin k.val → D) × Fin 3 :=
    (⟨⟨i.val.1.length,by omega⟩,i.val.1.get⟩,⟨i.val.2,by omega⟩)
  have hInj : Function.Injective encode := by
    intro i o h
    apply Subtype.ext
    apply Prod.ext
    · let decode (v : (Σ k : Fin (m+1), Fin k.val → D) × Fin 3) := List.ofFn v.1.2
      simpa only [encode,decode,List.ofFn_get] using congrArg decode h
    · exact congrArg (fun v : (Σ k : Fin (m+1), Fin k.val → D) × Fin 3 => v.2.val) h
  letI : Finite I := Finite.of_injective encode hInj
  letI : Fintype I := Fintype.ofFinite I
  have hex (i : I) := hRead i.val.1 i.val.2 i.property.2.1 i.property.2.2.1 i.property.2.2.2
  choose f hC hEq using hex
  have hB (i : I) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖f i n‖ ≤ C := by
    obtain ⟨D,hD,hDist⟩ := cauchySeq_bdd (hC i)
    refine ⟨D+‖f i 0‖,by positivity,?_⟩
    intro n
    calc
      ‖f i n‖ ≤ ‖f i n - f i 0‖ + ‖f i 0‖ := by
        simpa only [add_comm] using norm_le_norm_sub_add (f i n) (f i 0)
      _ ≤ D + ‖f i 0‖ := by
        have hDist' : ‖f i n - f i 0‖ ≤ D := by simpa only [dist_eq_norm] using (hDist n 0).le
        exact add_le_add hDist' le_rfl
  choose bounds hbN hb using hB
  let M : ℝ := ∑ i, bounds i
  refine ⟨M,Finset.sum_nonneg (fun i _ => hbN i),?_⟩
  intro s e he h0 hp
  have hLen : s.length ≤ m := by
    by_cases hz : e=0
    · have := h0 hz
      omega
    · have := (hp (by omega)).2
      omega
  let i : I := ⟨(s,e),hLen,he,h0,hp⟩
  exact ⟨f i,hC i,fun n => (hb i n).trans (Finset.single_le_sum (fun j _ => hbN j) (Finset.mem_univ i)),hEq i⟩

end OriginalFiniteSlotBound

/-- Compact smooth tests determine a literal locally L² scalar read in the
same degree-one original chart. -/
private theorem originalScalarWeakRead_uniqueOnItsChart
    (U : Set (Model 4)) (hU : IsOpen U) (f k : Model 4 → ℝ)
    (hf : CovariantWeakSobolev.LocallyL2 U f) (hk : CovariantWeakSobolev.LocallyL2 U k)
    (hTest : ∀ (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ x, f x * test x) = ∫ x, k x * test x) :
    ∀ᵐ x ∂(volume : Measure (Model 4)), x ∈ U → f x = k x := by
  have hloc : LocallyIntegrableOn (f-k) U (volume : Measure (Model 4)) := by
    apply (locallyIntegrableOn_iff hU.isLocallyClosed).mpr
    intro C hCU hC
    letI : IsFiniteMeasure ((volume : Measure (Model 4)).restrict C) :=
      isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
    exact ((hf C hC hCU).sub (hk C hC hCU)).integrable (by norm_num)
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    (fun test hφ hφC hφU => by
      let C := tsupport test
      have hφ2 := PositiveWeakJetLimits.continuousOn_compact_memLp C hφC test hφ.continuous.continuousOn
      have hF := PositiveWeakJetLimits.global_product_integrable_of_compact C f test
        (hf C hφC hφU) hφ2 subset_closure
      have hK := PositiveWeakJetLimits.global_product_integrable_of_compact C k test
        (hk C hφC hφU) hφ2 subset_closure
      have hId : (fun x => test x • (f-k) x) = (fun x => f x * test x) - (fun x => k x * test x) := by
        funext x
        simp only [Pi.sub_apply,smul_eq_mul]
        ring
      rw [hId]
      change (∫ x, f x * test x - k x * test x) = 0
      rw [integral_sub hF hK,hTest test hφ hφC hφU,sub_self])
  filter_upwards [hz] with x hx hxu
  exact sub_eq_zero.mp (hx hxu)

section ActualPhiCartanOperatorSlot

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private jetAt_add jetAt_smul smooth_smul from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private scalarWord directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction

/-- Add the actual R Cartan cutoff to the physical weight of the same core.
Each measured coefficient remains the same operator in the original unitary
adjoint frame, with its prescribed mixed exponent and a strong limit. -/
private theorem originalPhiCartan_sameOperatorSlotIsStrong :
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
  let W := ASDAdjoint.Fiber E;
  let F := ASDAdjoint.AdjointModel;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let R := SU2Model →L[ℂ] SU2Model;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  let T := ASDAdjoint.CovariantTensor E 0;
  let CF := fun q : P => CFCMetricReadout.originalFiberIsometry (V := W) F q b;
  ∀ (k j : ℕ) (d : Fin j → Fin 4) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A D 0 k;
    let Source := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ A D 0 k;
    ∀ (v : ℕ → Core) (x : ℕ → Source) (x0 : Source) (cR : T) (c : ℝ),
      Tendsto x atTop (𝓝 x0) →
      let phys (n : ℕ) : T := fun q => S.weight q • (v n).val.val q;
      let u := fun n : ℕ => phys n + c • cR;
      (∀ n, CovariantSobolev.SmoothTensor F (phys n)) → CovariantSobolev.SmoothTensor F cR →
      let args := fun q : P => directionMap (CovariantSobolev.metricFrame g q) (scalarWord d);
      ∀ L : Source →L[ℝ] Lp (EuclideanSpace ℝ (Fin r)) p μ,
        (∀ n, (fun q => L (x n) q) =ᵐ[μ] fun q => CF q
          (CovariantSobolev.jetAt F g D.val (phys n) j q (args q))) →
        MemLp (CovariantSobolev.weightedJet F g D.val b (fun _ => 1) cR j) p μ →
        ∃ f : ℕ → Lp R p μ, CauchySeq f ∧ ∀ n, (fun q => f n q) =ᵐ[μ] fun q =>
          ASDAdjoint.conjugateInFrame E q
            (J.unitaryFrame q q (mem_baseSet_trivializationAt F W q))
            (CovariantSobolev.jetAt F g D.val (u n) j q (args q)) := by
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
  let W := ASDAdjoint.Fiber E
  let F := ASDAdjoint.AdjointModel
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  let R := SU2Model →L[ℂ] SU2Model
  let b := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let Z := EuclideanSpace ℝ (Fin r)
  let T := ASDAdjoint.CovariantTensor E 0
  let CF := fun q : P => CFCMetricReadout.originalFiberIsometry (V := W) F q b
  intro k j d p _ v x x0 cR c hx hs hR L hL hCartan
  let args (q : P) := directionMap (CovariantSobolev.metricFrame g q) (scalarWord d)
  let phys (n : ℕ) : T := fun q => S.weight q • (v n).val.val q
  let actual (n : ℕ) := phys n + c • cR
  let B := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  let recovery := (originalModelCFCCoefficientEquiv r b).symm
  let Q : Z →L[ℝ] R := B.comp recovery.toContinuousLinearMap
  have hRead (q : P) (a : W q) : Q (CF q a) = ASDAdjoint.conjugateInFrame E q
      (J.unitaryFrame q q (mem_baseSet_trivializationAt F W q)) a := by
    let native := CovariantSobolev.fiberCoordinates F (V := W) q
    have hc := original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q a
    change B (recovery (CF q a)) = _
    rw [hc]
    change B (recovery ((originalModelCFCCoefficientEquiv r b) (native a))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact J.frame_conjugation q q (mem_baseSet_trivializationAt F W q) a
  let cJ := CovariantSobolev.weightedJet F g D.val b (fun _ => 1) cR j
  let slot := originalCFCCoefficientSlot r (CovariantSobolev.tensorRank 0 j) (scalarWord d)
  let partR := (slot.compLpL p μ) (hCartan.toLp cJ)
  have hpart : (fun q => partR q) =ᵐ[μ] fun q => CF q (CovariantSobolev.jetAt F g D.val cR j q (args q)) := by
    have he (q : P) : slot (cJ q) = CF q (CovariantSobolev.jetAt F g D.val cR j q (args q)) := by
      apply PiLp.ext
      intro i
      simp only [slot,originalCFCCoefficientSlot,cJ,CovariantSobolev.weightedJet,one_mul]
      rfl
    refine (slot.coeFn_compLpL (hCartan.toLp cJ)).trans ?_
    filter_upwards [hCartan.coeFn_toLp] with q hq
    rw [hq,he]
  let Zs (z : _) := L z + c • partR
  let f (n : ℕ) := Q.compLpL p μ (Zs (x n))
  have hf : Tendsto f atTop (𝓝 (Q.compLpL p μ (Zs x0))) := by
    exact ((Q.compLpL p μ).continuous.tendsto _).comp (((L.continuous.tendsto x0).comp hx).add tendsto_const_nhds)
  refine ⟨f,hf.cauchySeq,?_⟩
  intro n
  have hsum (q : P) : CovariantSobolev.jetAt F g D.val (actual n) j q (args q) =
      CovariantSobolev.jetAt F g D.val (phys n) j q (args q) +
        c • CovariantSobolev.jetAt F g D.val cR j q (args q) := by
    rw [jetAt_add E J g A D (phys n) (c • cR) (hs n) (smooth_smul E J cR hR c),
      jetAt_smul E J g A D cR hR c]
  have hslot : (fun q => Zs (x n) q) =ᵐ[μ] fun q => CF q (CovariantSobolev.jetAt F g D.val (actual n) j q (args q)) := by
    filter_upwards [Lp.coeFn_add (L (x n)) (c • partR),Lp.coeFn_smul c partR,hL n,hpart] with q hA hS hLq hRq
    change (L (x n) + c • partR) q = _
    rw [hA,Pi.add_apply,hS,Pi.smul_apply,hLq,hRq,hsum,map_add,map_smul]
  refine (Q.coeFn_compLpL (Zs (x n))).trans ?_
  filter_upwards [hslot] with q hq
  exact (congrArg Q hq).trans (hRead q _)

end ActualPhiCartanOperatorSlot

section ActualPositivePiLpAdmission

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- Strong convergence of the same original positive operator slots closes
exactly the original SU(2) gauge graph, with both compact-open directions. -/
theorem originalGauge_admittedByItsActualPositiveSlots :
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
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let F := ASDWeightedGauge.EndModel;
  let W := ASDWeightedGauge.EndFiber E;
  let g := S.metricData.metric;
  let D := S.nativeEnd;
  let R := SU2Model →L[ℂ] SU2Model;
  let frame := fun q : P => CovariantSobolev.metricFrame g q;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
    (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F W a).symmL ℝ q))) →
  ∀ (u : ℕ → ASDConfiguration.SmoothGauge E) (v : ASDWeightedGauge.ContinuousGauge E)
    (B : ∀ q : P, V q ≃ₗᵢ[ℂ] SU2Model),
    let T := fun n => ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (u n));
    (∀ n, ASDWeightedGauge.OrbifoldSmoothGauge E S.atlas (u n)) →
    (∀ n, CovariantSobolev.SmoothTensor F (T n)) →
    Tendsto (fun n => ASDWeightedGauge.ContinuousGauge.ofSmooth E (u n)) atTop (𝓝 v) →
    (∀ (j : Fin S.order) (d : Fin (CovariantSobolev.tensorRank 0 (j.val+1)) → Fin 4),
      ∃ slot : ℕ → Lp R 2 S.measure, CauchySeq slot ∧
        ∀ n, (fun q => slot n q) =ᵐ[S.measure] fun q =>
          (B q).conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd (V q)
            (CovariantSobolev.jetAt F g D.val (T n) (j.val+1) q (fun i => frame q (d i))))) →
    ∃ (g0 : S.Gauge)
        (core : ℕ → ASDWeightedGauge.SmoothCore E H S.atlas g S.measure S.reference.val.val D S.order),
      g0.val.1 = v ∧ (∀ n, (core n).val = u n) ∧
      Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H S.atlas g S.measure
        S.reference.val.val D S.order (core n)) atTop (𝓝 g0.val) := by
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
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  let F := ASDWeightedGauge.EndModel
  let W := ASDWeightedGauge.EndFiber E
  let b := ASDWeightedGauge.endCoefficientBasis
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeEnd
  let R := SU2Model →L[ℂ] SU2Model
  let μ := S.measure
  let C := ‖(ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm.toContinuousLinearMap‖
  intro hTan hEnd u v B horb hSmooth hMaps hSlot
  let T (n : ℕ) := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (u n))
  let k (j : Fin S.order) := j.val+1
  let p (j : Fin S.order) := CovariantSobolev.tensorRank 0 (k j)
  let U (n : ℕ) (j : Fin S.order) := EndHigherCovariantJets.smoothEndJetTensor E H g A D (T n) (hSmooth n) (k j)
  let dense (n : ℕ) (j : Fin S.order) := CovariantSobolev.weightedJet F g D.val b (fun _ => 1) (T n) (k j)
  let read (j : Fin S.order) (d : Fin (p j) → Fin 4) (n : ℕ) (q : P) : R :=
    (B q).conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd (V q)
      (U n j q (fun i => CovariantSobolev.metricFrame g q (d i))))
  have hArray (n : ℕ) (j : Fin S.order) (q : P) :
      dense n j q = CFCMetricReadout.originalTensorReadout (V := W) F g q b (U n j q) := by
    apply PiLp.ext
    intro i
    simp only [dense,CovariantSobolev.weightedJet,CFCMetricReadout.originalTensorReadout_full_value,
      CFCMetricReadout.originalFiberIsometry_full_value,one_mul]
    rw [EndHigherCovariantJets.smoothEndJetTensor_full_value]
  have hF (j : Fin S.order) : ∃ f : ℕ → Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDWeightedGauge.endCoefficientDimension) 0 (k j)) 2 μ,
      (∀ n, (fun q => f n q) =ᵐ[μ] dense n j) ∧ CauchySeq f := by
    choose x hx hLiteral using hSlot j
    have hxA (d : Fin (p j) → Fin 4) (n : ℕ) : (fun q => x d n q) =ᵐ[μ] read j d n := by
      simpa only [read,U,EndHigherCovariantJets.smoothEndJetTensor_full_value] using hLiteral d n
    have hC : 0 ≤ C := norm_nonneg
      (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm.toContinuousLinearMap
    refine originalEndCauchy_transfersFromCommonFrame (dense · j) x C hC ?_ ?_ ?_ hx
    · intro n
      exact (KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots S hTan hEnd (T n)
        (hSmooth n) (k j)).aestronglyMeasurable
    · intro n
      filter_upwards [ae_all_iff.mpr (fun d => hxA d n)] with q hq
      rw [hArray]
      simpa only [hq,read] using originalEndArray_boundedByCommonUnitaryOperatorSlots S (p j) q (B q) (U n j q)
    · intro n m
      filter_upwards [ae_all_iff.mpr (fun d => hxA d n),ae_all_iff.mpr (fun d => hxA d m)] with q hn hm
      let Cq := CFCMetricReadout.originalTensorReadout (V := W) (p := p j) F g q b
      have hA : dense n j q - dense m j q = Cq (U n j q - U m j q) := by
        rw [hArray,hArray,map_sub]
      rw [hA]
      simpa only [hn,hm,read,ContinuousMultilinearMap.sub_apply,map_sub] using
        originalEndArray_boundedByCommonUnitaryOperatorSlots S (p j) q (B q) (U n j q - U m j q)
  choose f hLiteral hCauchy using hF
  have hm (n : ℕ) (j : Fin S.order) : MemLp (dense n j) 2 μ :=
    (memLp_congr_ae (hLiteral j n)).mp (Lp.memLp (f j n))
  let core (n : ℕ) : ASDWeightedGauge.SmoothCore E H S.atlas g μ A D S.order :=
    ⟨u n,horb n,hSmooth n,hm n⟩
  choose lim hLim using fun j => cauchySeq_tendsto_of_complete (hCauchy j)
  let Pj : ASDWeightedGauge.PositiveJetSpace μ S.order := WithLp.toLp 2 lim
  have hLpn (n : ℕ) : ASDWeightedGauge.positiveJetMap E H S.atlas g μ A D S.order (core n) =
      WithLp.toLp 2 (fun j => f j n) := by
    apply PiLp.ext
    intro j
    apply Lp.ext
    exact ((hm n j).coeFn_toLp).trans (hLiteral j n).symm
  have hLP : Tendsto (fun n => ASDWeightedGauge.positiveJetMap E H S.atlas g μ A D S.order (core n))
      atTop (𝓝 Pj) := by
    simp_rw [hLpn]
    exact ((PiLp.continuous_toLp 2 _).tendsto lim).comp (tendsto_pi_nhds.mpr hLim)
  obtain ⟨g0,hg0⟩ := originalCoreAdmitsExponentialOfConvergentCore S v Pj core hMaps hLP
  refine ⟨g0,core,congrArg Prod.fst hg0,fun _ => rfl,?_⟩
  rw [hg0]
  exact hMaps.prodMk_nhds hLP

end ActualPositivePiLpAdmission

section ActualGaugeCoreWeakRecovery

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- Apply the published zero and positive weak steps to the same smooth
sequence defining the physical exponential to the original gauge graph. -/
private theorem originalGaugeCore_recoversItsSameWeakJets :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeEnd;
  let μ := S.measure;
  let bF := EndPositiveJetLimitRecovery.standardEndBasis;
  let r := ASDWeightedGauge.endCoefficientDimension;
  ASDGeometry.MetricVolumeCondition G g μ →
  ∀ (m : ℕ) (u : ASDWeightedGauge.Gauge E H S.atlas g μ A D m)
    (core : ℕ → ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m),
    Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H S.atlas g μ A D m (core n))
      atTop (𝓝 u.val) →
    ∃ L : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 (j.val+1)) 2 μ,
      (∀ j, Tendsto (fun n => EndPositiveJetLimitRecovery.coreNativeLp E H S.atlas g μ A D m r bF
        (core n) j) atTop (𝓝 (L j))) ∧
      ASDWeightedGauge.WeakJetRealization E H g μ A D m u.val.1 u.val.2
        (EndPositiveJetLimitRecovery.recoveredJetFamily E H g μ bF u.val.1 L) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeEnd
  let μ := S.measure
  let bF := EndPositiveJetLimitRecovery.standardEndBasis
  let r := ASDWeightedGauge.endCoefficientDimension
  intro hμ m u core hCore
  let native (j : Fin m) (n : ℕ) := EndPositiveJetLimitRecovery.coreNativeLp E H S.atlas g μ A D m r bF
    (core n) j
  let old (j : Fin m) (n : ℕ) := ASDWeightedGauge.positiveJetMap E H S.atlas g μ A D m (core n) j
  have hOld (j : Fin m) : Tendsto (old j) atTop (𝓝 (u.val.2 j)) :=
    ((PiLp.continuous_apply 2 _ j).tendsto u.val.2).comp ((continuous_snd.tendsto u.val).comp hCore)
  have hNativeEx (j : Fin m) : ∃ a, Tendsto (native j) atTop (𝓝 a) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hOld j).cauchySeq ε hε
    refine ⟨N,fun n hn k hk => ?_⟩
    change dist (EndPositiveJetLimitRecovery.coreNativeLp E H S.atlas g μ A D m r bF (core n) j)
      (EndPositiveJetLimitRecovery.coreNativeLp E H S.atlas g μ A D m r bF (core k) j) < ε
    rw [EndPositiveJetLimitRecovery.coreNativeLp_dist]
    exact hN n hn k hk
  choose L hNative using hNativeEx
  let T := EndPositiveJetLimitRecovery.recoveredJetFamily E H g μ bF u.val.1 L
  have hEqual (j : Fin m) : CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (T j.succ) =ᵐ[μ] u.val.2 j := by
    have he := EndPositiveJetLimitRecovery.actual_inverse_recovers_stored_ae E H g μ bF
      (native j) (old j) (L j) (u.val.2 j) (hNative j) (hOld j)
      (fun n => EndPositiveJetLimitRecovery.coreNativeLp_relation E H S.atlas g μ A D m r bF (core n) j)
    simpa only [T,EndPositiveJetLimitRecovery.recoveredJetFamily_full_value,Fin.cases_succ,
      EndPositiveJetLimitRecovery.recoveredPositiveTensor_full_value] using he
  have hZero := GaugeZeroWeakStep.gauge_zero_weakStep E H S.atlas g μ A D m hμ u core L hCore hNative
  have hSucc := PositiveWeakJetLimits.recoveredPositiveTensor_weakStep E H S.atlas g μ A D m hμ core L hNative
  refine ⟨L,hNative,rfl,?_,hEqual⟩
  intro j
  obtain ⟨k,hk⟩ := j
  cases k with
  | zero => exact hZero hk
  | succ k => exact hSucc ⟨k, Nat.lt_of_succ_lt hk⟩ hk

end ActualGaugeCoreWeakRecovery

section ActualCommonSubsequenceChain

variable {P A B : Type*} [MeasurableSpace P] [NormedAddCommGroup A] [NormedAddCommGroup B]
  {Z : P → Type*} [∀ q, TopologicalSpace (Z q)] (μ : Measure P)

/-- Compare two strong L² derivatives of the same approximants using the
literal continuously varying smooth exponential derivative on each fibre. -/
private theorem originalPointwiseFirstChain_survivesTheSameStrongLimits
    (x : ℕ → ∀ q, Z q) (x0 : ∀ q, Z q)
    (f : ℕ → Lp A 2 μ) (f0 : Lp A 2 μ) (hF : Tendsto f atTop (𝓝 f0))
    (g : ℕ → Lp B 2 μ) (g0 : Lp B 2 μ) (hG : Tendsto g atTop (𝓝 g0))
    (D : ∀ q, Z q × A → B) (hD : ∀ q, Continuous (D q))
    (hx : ∀ q, Tendsto (fun n => x n q) atTop (𝓝 (x0 q)))
    (hEq : ∀ n, ∀ᵐ q ∂μ, D q (x n q,f n q) = g n q) :
    ∀ᵐ q ∂μ, D q (x0 q,f0 q) = g0 q := by
  obtain ⟨s,hs,hsae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hGs : Tendsto (fun n => g (s n)) atTop (𝓝 g0) := hG.comp hs.tendsto_atTop
  obtain ⟨t,ht,htae⟩ := (tendstoInMeasure_of_tendsto_Lp hGs).exists_seq_tendsto_ae
  filter_upwards [hsae,htae,ae_all_iff.mpr hEq] with q hf hg he
  have hX : Tendsto (fun n => x (s (t n)) q) atTop (𝓝 (x0 q)) :=
    (hx q).comp (hs.tendsto_atTop.comp ht.tendsto_atTop)
  have hFq : Tendsto (fun n => f (s (t n)) q) atTop (𝓝 (f0 q)) :=
    hf.comp ht.tendsto_atTop
  have hLimit := ((hD q).tendsto (x0 q,f0 q)).comp (hX.prodMk_nhds hFq)
  have h' : Tendsto (fun n => D q (x (s (t n)) q,f (s (t n)) q)) atTop (𝓝 (g0 q)) := by
    simpa only [he] using hg
  exact tendsto_nhds_unique hLimit h'

end ActualCommonSubsequenceChain

section ActualAffineEndDirectionalExponential

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The derivative of the very same noncommutative exponential satisfies
its inhomogeneous left multiplication equation. -/
private theorem originalDirectionalExponential_hasItsAffineODE (ξ c : R) :
    let G := fun t : ℝ => NormedSpace.exp (t • ξ);
    let Q := fun t : ℝ => fderiv ℝ (NormedSpace.exp : R → R) (t • ξ) (t • c);
    Q 0 = 0 ∧ ∀ t, HasDerivAt Q (c * G t + ξ * Q t) t := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ _
  let E := (NormedSpace.exp : R → R)
  let G := fun t : ℝ => E (t • ξ)
  let Q := fun t : ℝ => fderiv ℝ E (t • ξ) (t • c)
  change Q 0 = 0 ∧ ∀ t, HasDerivAt Q (c * G t + ξ * Q t) t
  have hE : ContDiff ℝ ∞ E :=
    (show AnalyticOnNhd ℝ E Set.univ from fun x _ => NormedSpace.exp_analytic x).contDiff
  have hQ (t : ℝ) : HasDerivAt (fun s : ℝ => E (t • (ξ+s • c))) (Q t) 0 := by
    have ha : HasDerivAt (fun s : ℝ => t • (ξ+s • c)) (t • c) 0 := by
      let L : R →L[ℝ] R := t • 1
      have hS : HasDerivAt (fun s : ℝ => ξ+s • c) c 0 := by
        simpa only [one_smul,id_eq,Pi.smul_apply] using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add ξ
      have h := L.hasFDerivAt.comp_hasDerivAt 0 hS
      change HasDerivAt (fun s : ℝ => L (ξ+s • c)) (L c) 0 at h
      have hL (z : R) : L z = t • z := by simp [L]
      simpa only [hL] using h
    have h := ((hE.differentiable (by simp)) (t • (ξ+(0 : ℝ) • c))).hasFDerivAt.comp_hasDerivAt 0 ha
    simpa only [Q,zero_smul,add_zero,Function.comp_apply,Function.comp_def] using h
  have hCocycle (h t : ℝ) : Q (h+t) = Q h * G t + G h * Q t := by
    have he (s : ℝ) : E ((h+t) • (ξ+s • c)) = E (h • (ξ+s • c)) * E (t • (ξ+s • c)) := by
      change NormedSpace.exp _ = NormedSpace.exp _ * NormedSpace.exp _
      rw [add_smul]
      exact NormedSpace.exp_add_of_commute (((Commute.refl (ξ+s • c)).smul_left h).smul_right t)
    have hd := ((hQ h).mul (hQ t)).congr_of_eventuallyEq (Eventually.of_forall he)
    simpa only [G,zero_smul,add_zero,add_comm] using (hQ (h+t)).unique hd
  have h0 : Q 0 = 0 := by simp [Q]
  have hD0 : HasDerivAt Q c 0 := by
    let L := fun t : ℝ => fderiv ℝ E (t • ξ) c
    have hL : ContDiff ℝ 1 L :=
      ((hE.fderiv_right (m := 1) (by simp)).comp (contDiff_id.smul_const ξ)).clm_apply contDiff_const
    have hDerivative := ((hasDerivAt_id (0 : ℝ)).smul
      (hL.differentiable (by simp) (0 : ℝ)).hasDerivAt)
    have hQEq : Q = fun t : ℝ => t • L t := by
      funext t
      exact (fderiv ℝ E (t • ξ)).map_smul t c
    rw [hQEq]
    have hEq : L 0 = c := by
      change fderiv ℝ E ((0 : ℝ) • ξ) c = c
      rw [zero_smul,hasFDerivAt_exp_zero.fderiv]
      rfl
    change HasDerivAt (fun t : ℝ => t • L t)
      ((0 : ℝ) • deriv L 0 + (1 : ℝ) • L 0) 0 at hDerivative
    simpa only [hEq,one_smul,zero_smul,zero_add] using hDerivative
  refine ⟨h0,?_⟩
  intro t
  have hG0 : HasDerivAt G ξ 0 := by
    simpa only [G,E,zero_smul,NormedSpace.exp_zero,mul_one] using hasDerivAt_exp_smul_const' ξ (0 : ℝ)
  have hShift : HasDerivAt (fun s : ℝ => Q (s+t)) (c * G t + ξ * Q t) 0 :=
    ((hD0.mul_const (G t)).add (hG0.mul_const (Q t))).congr_of_eventuallyEq
      (Eventually.of_forall fun h => hCocycle h t)
  have hShift' : HasDerivAt (fun s : ℝ => Q (s+t)) (c * G t + ξ * Q t) (t-t) := by
    simpa using hShift
  have hTrans : HasDerivAt (fun x : ℝ => x-t) 1 t := (hasDerivAt_id t).sub_const t
  have hChange := hShift.scomp_of_eq t (h := fun x : ℝ => x-t) hTrans (by simp)
  simpa only [Function.comp_def,sub_add_cancel,one_smul] using hChange

/-- Resolving the fixed-point derivative of the original affine exp on a
particular operator fibre gives its exact noncommutative gauge formula. -/
private theorem originalAffineEndExp_eqItsDirectionalGaugeFormula (ξ c a : R) :
    let br := ((ContinuousLinearMap.mul ℝ R) - (ContinuousLinearMap.mul ℝ R).flip).comp
      (ContinuousLinearMap.fst ℝ R R);
    let d := ContinuousLinearMap.snd ℝ R R;
    affineExponential br d (a,(ξ,c)) =
      (NormedSpace.exp ξ * a - fderiv ℝ (NormedSpace.exp : R → R) ξ c) * NormedSpace.exp (-ξ) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ _
  let br := ((ContinuousLinearMap.mul ℝ R) - (ContinuousLinearMap.mul ℝ R).flip).comp
    (ContinuousLinearMap.fst ℝ R R)
  let d := ContinuousLinearMap.snd ℝ R R
  let G := fun t : ℝ => NormedSpace.exp (t • ξ)
  let J := fun t : ℝ => NormedSpace.exp (t • (-ξ))
  let Q := fun t : ℝ => fderiv ℝ (NormedSpace.exp : R → R) (t • ξ) (t • c)
  let f := fun t : ℝ => (G t * a-Q t)*J t
  let D := affineGenerator br d (ξ,c)
  obtain ⟨hQ0,dQ⟩ := originalDirectionalExponential_hasItsAffineODE ξ c
  have hF0 : f 0 = a := by simp [f,G,J,NormedSpace.exp_zero,show Q 0 = 0 from hQ0]
  have hODE (t : ℝ) : HasDerivAt f (ξ * f t - f t * ξ - c) t := by
    have hG : HasDerivAt G (ξ * G t) t := hasDerivAt_exp_smul_const' ξ t
    have hJ : HasDerivAt J (J t * (-ξ)) t := hasDerivAt_exp_smul_const (-ξ) t
    have hInv : G t * J t = 1 := by
      dsimp only [G,J]
      rw [smul_neg,← NormedSpace.exp_add_of_commute (Commute.refl (t • ξ)).neg_right,
        add_neg_cancel, NormedSpace.exp_zero]
    refine (((hG.mul_const a).sub (dQ t)).mul hJ).congr_deriv ?_
    have hCancel : c * G t * J t = c := by rw [mul_assoc,hInv,mul_one]
    change (ξ * G t * a - (c * G t + ξ * Q t)) * J t +
      (G t * a - Q t) * (J t * (-ξ)) = ξ * f t - f t * ξ - c
    calc
      _ = (ξ * f t - f t * ξ - c) + (c - c * G t * J t) := by dsimp only [f]; noncomm_ring
      _ = _ := by rw [hCancel,sub_self,add_zero]
  have hFlow (t : ℝ) : HasDerivAt (fun s : ℝ => (f s,(1 : ℝ))) (D (f t,1)) t := by
    refine ((hODE t).prodMk (hasDerivAt_const t (1 : ℝ))).congr_deriv ?_
    rw [show D = affineGenerator br d (ξ,c) from rfl,affineGenerator_apply]
    simp [br,d,ContinuousLinearMap.mul_apply']
  have hFin := boundedLinearODE_eq_exponential D (fun s => (f s,(1 : ℝ))) hFlow (1 : ℝ)
  rw [one_smul,hF0] at hFin
  have hVal := congrArg Prod.fst hFin
  simpa only [affineExponential, D,f,G,J,Q,one_smul] using hVal.symm

end ActualAffineEndDirectionalExponential

section ActualOrderedWordsNaturality

open private parts from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

/-- Replacing direction indices by their actual metric vectors preserves
the same ordered binary splits, including repeated directions. -/
private theorem originalOrderedSplits_mapDirections {I D : Type*} (f : I → D) (l : List I) :
    parts (l.map f) = ((parts l).map fun ab => (ab.1.map f,ab.2.map f)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change ((parts (l.map f)).flatMap (fun ab => [(f x :: ab.1,ab.2),(ab.1,f x :: ab.2)])) =
      ((parts l).flatMap (fun ab => [(x :: ab.1,ab.2),(ab.1,x :: ab.2)])).map _
    rw [ih,List.flatMap_map,List.map_flatMap]
    rfl

private theorem originalOrderedPowerWords_mapDirections {I D : Type*} (f : I → D) :
    ∀ n (l : List I), originalCovariantPowerWords n (l.map f) =
      (originalCovariantPowerWords n l).map fun w => w.map (List.map f) := by
  intro n
  induction n with
  | zero =>
    intro l
    cases l <;> rfl
  | succ n ih =>
    intro l
    change (parts (l.map f)).flatMap _ = ((parts l).flatMap _).map _
    rw [originalOrderedSplits_mapDirections f,List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro pair _
    change ((originalCovariantPowerWords n (pair.1.map f)).map
        (fun w => w ++ [pair.2.map f])) =
      ((originalCovariantPowerWords n pair.1).map (fun w => w ++ [pair.2])).map (List.map (List.map f))
    rw [ih,List.map_map,List.map_map]
    apply List.map_congr_left
    intro w _
    simp [Function.comp_apply,List.map_append]

end ActualOrderedWordsNaturality

section ActualAdjointEndHigherJets

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The literal adjoint inclusion into the original Frobenius End fibres
preserves every ordered covariant jet for the same reference connection. -/
theorem originalAdjointEnd_inclusion_commutesWithNativeJets :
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
  let F := ASDAdjoint.AdjointModel;
  let B := ASDWeightedGauge.EndModel;
  let g := S.metricData.metric;
  let I := fun (q : P) => (ASDAdjoint.adjointSubmodule (V q)).subtypeL;
  let incl := fun {p : ℕ} (T : ASDAdjoint.CovariantTensor E p) q => (I q).compContinuousMultilinearMap (T q);
  ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor E p),
    CovariantSobolev.SmoothTensor F T → CovariantSobolev.SmoothTensor B (incl T) ∧
    ∀ (k : ℕ) (q : P) (d : Fin (CovariantSobolev.tensorRank p k) → TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt B g S.nativeEnd.val (incl T) k q d =
        I q (CovariantSobolev.jetAt F g S.nativeAdjoint.val T k q d) := by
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
  let F := ASDAdjoint.AdjointModel
  let B := ASDWeightedGauge.EndModel
  let g := S.metricData.metric
  let Ar := S.reference.val.val
  let A := S.nativeAdjoint
  let D := S.nativeEnd
  let W := ASDWeightedGauge.EndFiber E
  let R := SU2Model →L[ℝ] SU2Model
  let Hom := fun q => V q →L[ℝ] V q
  let I (q : P) : ASDAdjoint.Fiber E q →L[ℝ] W q := (ASDAdjoint.adjointSubmodule (V q)).subtypeL
  let Adj (p : ℕ) := ASDAdjoint.CovariantTensor E p
  let En (p : ℕ) := CovariantSobolev.Tensor (n := 4) (V := W) p
  let incl {p : ℕ} (T : Adj p) : En p := fun q => (I q).compContinuousMultilinearMap (T q)
  let Q := CovariantSobolev.VectorField (n := 4) (M := P)
  have hSec (σ : ASDAdjoint.Section E) (hσ : ASDAdjoint.SmoothSection E J σ) :
      ASDWeightedGauge.SmoothEndSection E H (fun q => I q (σ q)) := by
    apply originalEnd_sectionSmooth_of_itsActualRealHom S
    exact J.inclusion_smooth.comp hσ
  have hIncl {p : ℕ} (T : Adj p) (hT : CovariantSobolev.SmoothTensor F T) :
      CovariantSobolev.SmoothTensor B (incl T) := by
    apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H (incl T)).mpr
    intro U hU X hX q hq
    let σ : ASDAdjoint.Section E := fun x => T x (fun l => X l x)
    have hσ := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT U hU X hX
    obtain ⟨s,hs,hEq⟩ := original_local_smooth_section_has_global_germ
      (F := F) (V := ASDAdjoint.Fiber E) U hU q hq σ hσ
    apply ContMDiffAt.contMDiffWithinAt
    apply (hSec s hs q).congr_of_eventuallyEq
    filter_upwards [hEq] with x hx
    exact congrArg (fun w => (⟨x,I x w⟩ : TotalSpace B W)) (show (T x) (fun j => X j x) = s x from hx.symm)
  have hStep {p : ℕ} (T : Adj p) (hT : CovariantSobolev.SmoothTensor F T) :
      (fun q => EndHigherCovariantJets.endFirstTensor E H g D.val (incl T) (hIncl T hT) q) =
      incl (fun q => AdjointFirstCovariantTensor.firstTensor E J g A.val T hT q) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    have hExists (i : Fin (p+1)) := original_global_smooth_vector_field_with_value q (v i)
    choose X hs hv using hExists
    have hX (i : Fin (p+1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x,X i x⟩ : TangentBundle (𝓡 4) P)) q := (hs i q).mdifferentiableAt (by simp)
    have he := EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H g D.val (incl T) (hIncl T hT) q X hX
    have ha := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g A.val T hT q X hX
    rw [funext hv] at he ha
    change EndHigherCovariantJets.endFirstTensor E H g D.val (incl T) (hIncl T hT) q v =
      I q (AdjointFirstCovariantTensor.firstTensor E J g A.val T hT q v)
    rw [← he,← ha]
    let Y : Fin p → Q := fun i => X i.succ
    let σ : ASDAdjoint.Section E := fun x => T x (fun l => Y l x)
    have hσ : ASDAdjoint.SmoothSection E J σ := by
      apply contMDiffOn_univ.mp
      exact AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT Set.univ isOpen_univ Y
        (fun i => (hs i.succ).contMDiffOn)
    have hD : D.val (fun x => I x (σ x)) q (X 0 q) = I q (A.val σ q (X 0 q)) := by
      apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (V q)).injective
      exact originalNativeEndCovariantDerivative_adjointValue S σ hσ (hSec σ hσ) q (X 0 q)
    simp only [CovariantSobolev.covariantStep,incl,ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_apply,
      map_sub, map_sum]
    exact congrArg (fun a => a - _) hD
  intro p T hT
  let adj (k : ℕ) : Adj (CovariantSobolev.tensorRank p k) := AdjointHigherCovariantJets.smoothJetTensor E J g Ar A T hT k
  let endJet (k : ℕ) : En (CovariantSobolev.tensorRank p k) :=
    EndHigherCovariantJets.smoothEndJetTensor E H g Ar D (incl T) (hIncl T hT) k
  have heq (k : ℕ) : endJet k = incl (adj k) := by
    induction k with
    | zero =>
      simp only [endJet,adj,EndHigherCovariantJets.smoothEndJetTensor_zero,AdjointHigherCovariantJets.smoothJetTensor_zero]
    | succ k ih =>
      have hA := AdjointHigherCovariantJets.smoothJetTensor_succ E J g Ar A T hT k
      have hE := EndHigherCovariantJets.smoothEndJetTensor_succ E H g Ar D (incl T) (hIncl T hT) k
      have hs := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Ar A T hT k
      change endJet (k+1) = _ at hE
      change adj (k+1) = _ at hA
      rw [hE,hA]
      have hx := hStep (adj k) hs
      simpa only [endJet,adj,ih] using hx
  refine ⟨hIncl T hT,?_⟩
  intro k q d
  have hE := congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g Ar D (incl T) (hIncl T hT) k q) d
  have hA := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Ar A T hT k q) d
  change endJet k q d = _ at hE
  change adj k q d = _ at hA
  rw [← hE,← hA,heq]
  rfl

end ActualAdjointEndHigherJets

section ActualEndNativeJetConstantScale

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- Each native End/Levi-Civita jet acts linearly on the constant factorial
coefficient of the same smooth native power. -/
private theorem originalNativeEndJet_commutesWithConstantScale :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let T := CovariantSobolev.Tensor (n := 4) (V := V);
  let g := S.metricData.metric;
  let D := S.nativeEnd;
  ∀ (p : ℕ) (a : T p) (c : ℝ),
    CovariantSobolev.SmoothTensor F a → CovariantSobolev.SmoothTensor F (c • a) →
    ∀ j q (d : Fin (CovariantSobolev.tensorRank p j) → TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt F g D.val (c • a) j q d = c • CovariantSobolev.jetAt F g D.val a j q d := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let T := CovariantSobolev.Tensor (n := 4) (V := V)
  let g := S.metricData.metric
  let D := S.nativeEnd
  let A := S.reference.val.val
  have hFirst' {p : ℕ} (a : T p) (c : ℝ) (ha : CovariantSobolev.SmoothTensor F a)
      (hb : CovariantSobolev.SmoothTensor F (c • a)) :
      (fun q => EndHigherCovariantJets.endFirstTensor E H g D.val (c • a) hb q) =
        c • (fun q => EndHigherCovariantJets.endFirstTensor E H g D.val a ha q) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [Pi.smul_apply,ContinuousMultilinearMap.smul_apply]
    rw [congrFun (EndHigherCovariantJets.endFirstTensor_full_value E H g D.val (c • a) hb q) v,
      congrFun (EndHigherCovariantJets.endFirstTensor_full_value E H g D.val a ha q) v]
    let Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := P) :=
      fun i => FiberBundle.extend (Model 4) (v i.succ)
    have hY : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x,Y i x⟩ : TangentBundle (𝓡 4) P)) q :=
      fun i => FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i.succ)
    have hT := EndHigherCovariantJets.tensorEvaluation_mdiffAt E H a ha q Y hY
    have hc := D.val.isCovariantDerivativeOnUniv.smul_const c hT
    simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
      CovariantSobolev.covariantStep,Pi.smul_apply,ContinuousMultilinearMap.smul_apply]
    change D.val (c • (fun x => a x (fun i => Y i x))) q _ - _ = _
    rw [hc]
    simp only [ContinuousLinearMap.smul_apply,Finset.smul_sum,smul_sub]
    rfl
  have hFirst {p : ℕ} (a b : T p) (c : ℝ) (ha : CovariantSobolev.SmoothTensor F a)
      (hb : CovariantSobolev.SmoothTensor F b) (heq : b = c • a) :
      (fun q => EndHigherCovariantJets.endFirstTensor E H g D.val b hb q) =
        c • (fun q => EndHigherCovariantJets.endFirstTensor E H g D.val a ha q) := by
    subst b
    exact hFirst' a c ha hb
  intro p a c ha hb
  let U (j : ℕ) := EndHigherCovariantJets.smoothEndJetTensor E H g A D a ha j
  let W (j : ℕ) := EndHigherCovariantJets.smoothEndJetTensor E H g A D (c • a) hb j
  have hLin (j : ℕ) : W j = c • U j := by
    induction j with
    | zero => simp only [W,U,EndHigherCovariantJets.smoothEndJetTensor_zero]
    | succ j ih =>
      have hs := EndHigherCovariantJets.smoothEndJetTensor_succ E H g A D a ha j
      have ht := EndHigherCovariantJets.smoothEndJetTensor_succ E H g A D (c • a) hb j
      change U (j+1) = _ at hs
      change W (j+1) = _ at ht
      rw [hs,ht]
      exact hFirst (U j) (W j) c
        (EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D a ha j)
        (EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D (c • a) hb j) ih
  intro j q v
  have hw := congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D (c • a) hb j q) v
  have hu := congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D a ha j q) v
  change W j q v = _ at hw
  change U j q v = _ at hu
  rw [← hw,← hu,hLin]
  rfl

end ActualEndNativeJetConstantScale

section ActualNormalizedGradeReads

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

private theorem originalContinuousRead_relabelExponent
    {P V Z : Type*} [MeasurableSpace P] {μ : Measure P}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] (hp : p = p') (read : V →L[ℝ] Lp Z p μ) :
    ∃ out : V →L[ℝ] Lp Z p' μ, ∀ x, (fun q => out x q) =ᵐ[μ] fun q => read x q := by
  subst p'
  exact ⟨read,fun _ => Filter.EventuallyEq.rfl⟩

/-- Use the original Hilbert projection, the verified H¹→L⁴ read, and the
verified four-remaining-derivative supremum read on the same normalized slot. -/
private theorem originalNormalizedScalarSlot_hasActualGrade :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  S.GeometryConditions → ∀ (q₀ : P) (k j : ℕ) (hj : j ≤ k) (e : ℕ),
    e ≤ 2 → (e = 0 → j+4 ≤ k) → (e = 1 → j+1 ≤ k) →
    let V := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ A D 0 k;
    let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j;
    ∃ read : V →L[ℝ] Lp Z (physicalProductExponent e) μ,
      ∀ x : V, (fun q => read x q) =ᵐ[μ] (fun q => x.val.ofLp ⟨j,by omega⟩ q) := by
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
  letI : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let μ := S.measure
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  intro hGeom q₀ k j hj e he h0 h1
  have hGrade : e=0 ∨ e=1 ∨ e=2 := by omega
  rcases hGrade with rfl | rfl | rfl
  · have h := h0 rfl
    obtain ⟨read,hRead⟩ :=
      (originalNormalizedScalar_hasItsHigherProductReads S hGeom q₀ k j (by omega)).2 h
    obtain ⟨out,hOut⟩ := originalContinuousRead_relabelExponent physicalProductExponent_zero.symm read
    exact ⟨out,fun x => (hOut x).trans (hRead x)⟩
  · have h := h1 rfl
    letI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    obtain ⟨read,hRead⟩ := (originalNormalizedScalar_hasItsHigherProductReads S hGeom q₀ k j h).1
    obtain ⟨out,hOut⟩ := originalContinuousRead_relabelExponent physicalProductExponent_one.symm read
    exact ⟨out,fun x => (hOut x).trans (hRead x)⟩
  · let V := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ A D 0 k
    have hP : ∃ read : V →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 j) 2 μ,
        ∀ x : V, (fun q => read x q) =ᵐ[μ] (fun q => x.val.ofLp ⟨j,by omega⟩ q) := by
      refine ⟨(PiLp.proj (𝕜 := ℝ) 2 _ ⟨j,by omega⟩).comp V.subtypeL,?_⟩
      intro x
      exact Filter.EventuallyEq.rfl
    obtain ⟨read,hRead⟩ := hP
    obtain ⟨out,hOut⟩ := originalContinuousRead_relabelExponent physicalProductExponent_two.symm read
    exact ⟨out,fun x => (hOut x).trans (hRead x)⟩

end ActualNormalizedGradeReads

section ActualSamePhiCartanGrades

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private scalarWord directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction

/-- For the original weighted core sequence and one fixed R Cartan
coefficient, all allowed actual operator reads share one finite bound. -/
private theorem originalPhiCartan_hasAllItsAllowedStrongSlots :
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
  let W := ASDAdjoint.Fiber E;
  let F := ASDAdjoint.AdjointModel;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let R := SU2Model →L[ℂ] SU2Model;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  let CF := fun q : P => CFCMetricReadout.originalFiberIsometry (V := W) F q b;
  let T := ASDAdjoint.CovariantTensor E 0;
  ∀ (m : ℕ) (v : ℕ → ASDDomains.OrbifoldCore E J S.atlas g μ A D 0 (m+1))
    (x : ℕ → AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ A D 0 (m+1))
    (x0 : AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ A D 0 (m+1))
    (cR : T) (c : ℝ),
    let phys (n : ℕ) : T := fun q => S.weight q • (v n).val.val q;
    let actual (n : ℕ) : T := phys n + c • cR;
    let weightRead (s : List (Fin 4)) (n : ℕ) (q : P) : R :=
      ASDAdjoint.conjugateInFrame E q
        (J.unitaryFrame q q (mem_baseSet_trivializationAt F W q))
        (CovariantSobolev.jetAt F g D.val (actual n) s.length q
          (directionMap (CovariantSobolev.metricFrame g q) (scalarWord s.get)));
    let cartan j := CovariantSobolev.weightedJet F g D.val b (fun _ => 1) cR j;
    Tendsto x atTop (𝓝 x0) →
    (∀ n, CovariantSobolev.SmoothTensor F (phys n)) →
    CovariantSobolev.SmoothTensor F cR →
    ((∀ j, MemLp (cartan j) ∞ μ) ∧ ∀ j, MemLp (cartan (j+1)) 2 μ ∧ MemLp (cartan (j+1)) 4 μ) →
    (∀ (s : List (Fin 4)) (e : ℕ), e ≤ 2 → (e = 0 → s.length+4 ≤ m+1) →
      (0 < e → 0 < s.length ∧ s.length+1 ≤ m+1) →
      ∃ L : AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ A D 0 (m+1) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin r)) (physicalProductExponent e) μ,
        ∀ n, (fun q => L (x n) q) =ᵐ[μ] fun q => CF q
          (CovariantSobolev.jetAt F g D.val (phys n) s.length q
            (directionMap (CovariantSobolev.metricFrame g q) (scalarWord s.get)))) →
    ∃ M ≥ (0 : ℝ), ∀ (s : List (Fin 4)) (e : ℕ), e ≤ 2 → (e = 0 → s.length+4 ≤ m+1) →
      (0 < e → 0 < s.length ∧ s.length+1 ≤ m+1) →
      ∃ f : ℕ → Lp R (physicalProductExponent e) μ, CauchySeq f ∧ (∀ n, ‖f n‖ ≤ M) ∧
        ∀ n, (fun q => f n q) =ᵐ[μ] weightRead s n := by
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
  intro m v x x0 cR c hx hs hSmooth hC hL
  apply originalFiniteSlotReads_haveOneCommonBound (μ := S.measure) m
  intro s e he h0 hp
  obtain ⟨L,hSlot⟩ := hL s e he h0 hp
  apply originalPhiCartan_sameOperatorSlotIsStrong S (m+1) s.length s.get (physicalProductExponent e)
    v x x0 cR c hx hs hSmooth L hSlot
  have he' : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases he' with h | h | h
  · simpa only [h,physicalProductExponent_zero] using hC.1 s.length
  · have jpos := (hp (by omega)).1
    rw [h,physicalProductExponent_one]
    cases s with
    | nil => simp at jpos
    | cons a s => exact (hC.2 s.length).2
  · have jpos := (hp (by omega)).1
    rw [h,physicalProductExponent_two]
    cases s with
    | nil => simp at jpos
    | cons a s => exact (hC.2 s.length).1

end ActualSamePhiCartanGrades

section ActualOriginalWeightedCoreGrades

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private scalarWord directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction

/-- The original weighted scalar completion supplies the actual φ slots,
in exactly the grade assigned to each native direction word. -/
private theorem originalPhysicalCore_hasAllItsWeightReads :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  S.GeometryConditions →
  S.EndWeightConditions (fun e : Bool => e = false) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    ∀ region : Bool → Set P,
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →

  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let D := S.nativeAdjoint;
  let Aref := S.reference.val.val;
  let ad := ASDAdjoint.AdjointModel;
  let F := ASDAdjoint.Fiber E;
  let r := ASDDomains.coefficientDimension;
  let b := ASDDomains.coefficientBasis;
  let μ := S.measure;
  let Target := EuclideanSpace ℝ (Fin r);
  ∀ (q₀ : P) (m : ℕ),
    let V := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref D 0 (m+1);
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref D 0 (m+1);
    ∀ (v : ℕ → Core) (x : ℕ → V),
      (∀ n, (x n).val = ASDDomains.jetMap E J S.atlas g μ Aref D 0 (m+1) (v n)) →
      ∀ (s : List (Fin 4)) (e : ℕ), e ≤ 2 → (e = 0 → s.length+4 ≤ m+1) →
        (0 < e → 0 < s.length ∧ s.length+1 ≤ m+1) →
        ∃ L : V →L[ℝ] Lp Target (physicalProductExponent e) μ,
          ∀ n, (fun q => L (x n) q) =ᵐ[μ] fun q =>
            CFCMetricReadout.originalFiberIsometry (V := F) ad q b
              (CovariantSobolev.jetAt ad g D.val (fun z => S.weight z • (v n).val.val z) s.length q
                (directionMap (CovariantSobolev.metricFrame g q) (scalarWord s.get))) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P
  intro hGeom hWeight hTan red hRegular region hOpen hEnd q₀ m v x hx s e he hZero hPositive
  have hLen : s.length ≤ m+1 := by
    by_cases h : e = 0
    · have := hZero h
      omega
    · have := (hPositive (by omega)).2
      omega
  obtain ⟨L,hL⟩ := originalPhysicalScalarSlot_fromNormalizedLp S hGeom hWeight hTan red hRegular
    region hOpen hEnd (m+1) s.length hLen (physicalProductExponent e)
    (fun l hl => originalNormalizedScalarSlot_hasActualGrade S hGeom q₀ (m+1) l
      (hl.trans hLen) e he (fun h => by
        have := hZero h
        omega) (fun h => by
        have := (hPositive (by omega)).2
        omega))
    s.get
  exact ⟨L,fun n => hL (v n) (x n) (hx n)⟩

end ActualOriginalWeightedCoreGrades

section ActualGaugeCoreNativeRead

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The native L² value of the same smooth gauge core reads as its
original covariant jet under the B101 inverse almost everywhere. -/
private theorem originalGaugeCore_pointInverseReadsItsNativeJet :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeEnd;
  let μ := S.measure;
  let bF := EndPositiveJetLimitRecovery.standardEndBasis;
  let r := ASDWeightedGauge.endCoefficientDimension;
  ∀ (m : ℕ) (c : ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m) (j : Fin m),
    let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E c.val);
    ∀ᵐ q ∂μ, EndTensorBorelInverse.pointInverse E H g bF q
        ((EndPositiveJetLimitRecovery.coreNativeLp E H S.atlas g μ A D m r bF c j) q) =
      EndHigherCovariantJets.smoothEndJetTensor E H g A D T c.property.2.1 (j.val+1) q := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeEnd
  let μ := S.measure
  let bF := EndPositiveJetLimitRecovery.standardEndBasis
  let r := ASDWeightedGauge.endCoefficientDimension
  intro m c j
  let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E c.val)
  have hm := EndHigherJetReadout.smoothCore_jetReadout_memLp E H S.atlas g μ A D m r bF c j
  filter_upwards [hm.coeFn_toLp] with q hq
  change EndTensorBorelInverse.pointInverse E H g bF q ((hm.toLp _) q) =
    EndHigherCovariantJets.smoothEndJetTensor E H g A D T c.property.2.1 (j.val+1) q
  rw [hq, EndHigherJetReadout.jetReadout_full_value, EndTensorBorelInverse.global_pointReadout,
    EndTensorBorelInverse.pointInverse_readout]

end ActualGaugeCoreNativeRead

section ActualNativeEndFirstExponential

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private frameSet frameSet_self actualFrame coordinate coordinate_end modelToEnd recoverFull
  gamma gammaForm localEndD fullBracketBilinear fullBracketOperator fullBracketValue
  localEndD_derivativeAction endCoordinates_differentiableAt constantCLM_mvfderiv from
    KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction

private def originalEndExpRealD {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
    (a c : X →L[ℂ] X) : X →L[ℂ] X :=
  fderiv ℝ (NormedSpace.exp : (X →L[ℂ] X) → (X →L[ℂ] X)) a c

/-- Differentiating the fixed-frame conjugation identity for the actual exp
transports its Fréchet derivative through the very same operator conjugation. -/
private theorem originalOperatorExp_fderiv_conjugates
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [IsScalarTower ℝ ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
    (F : X ≃L[ℂ] Y) (a c : X →L[ℂ] X) :
    let U := F.conjContinuousAlgEquiv;
    U (fderiv ℝ (NormedSpace.exp : (X →L[ℂ] X) → _) a c) =
      fderiv ℝ (NormedSpace.exp : (Y →L[ℂ] Y) → _) (U a) (U c) := by
  let R := X →L[ℂ] X
  let W := Y →L[ℂ] Y
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ W := NormedAlgebra.restrictScalars ℚ ℂ _
  let U := F.conjContinuousAlgEquiv
  let L : R →L[ℂ] W := (ContinuousLinearMap.compL ℂ Y X Y F.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℂ Y X X).flip F.symm.toContinuousLinearMap)
  let B := L.restrictScalars ℝ
  have hL (x : R) : B x = U x := by
    apply ContinuousLinearMap.ext
    intro y
    rfl
  have hh (x : R) : B (NormedSpace.exp x) = NormedSpace.exp (B x) := by
    rw [hL,hL]
    exact originalOperatorExponential_conj F x
  have ha : DifferentiableAt ℝ (NormedSpace.exp : R → R) a :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) a).differentiableAt.restrictScalars ℝ
  have hb : DifferentiableAt ℝ (NormedSpace.exp : W → W) (B a) :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (B a)).differentiableAt.restrictScalars ℝ
  have hA := ha.hasFDerivAt
  have hB := hb.hasFDerivAt
  have hp := B.hasFDerivAt.comp a hA
  have hq := hB.comp a B.hasFDerivAt
  have hw : (B ∘ (NormedSpace.exp : R → R)) = (NormedSpace.exp : W → W) ∘ B := funext hh
  rw [hw] at hp
  change U (fderiv ℝ (NormedSpace.exp : R → R) a c) =
    fderiv ℝ (NormedSpace.exp : W → W) (U a) (U c)
  simpa only [ContinuousLinearMap.comp_apply,hL] using
    congrArg (fun D : R →L[ℝ] W => D c) (hp.unique hq)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2300000 in
/-- The reference derivative of the actual smooth End exponential is its
pointwise Fréchet derivative on the same native reference first jet. -/
private theorem originalSmoothEndExp_derivativeIsActualReferenceChain :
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
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  ∀ (T U : ASDWeightedGauge.EndSection E),
    ASDWeightedGauge.SmoothEndSection E H T → ASDWeightedGauge.SmoothEndSection E H U →
    (∀ q : P, ASDAdjoint.FrobeniusEnd.toEnd (V q) (U q) =
      NormedSpace.exp (ASDAdjoint.FrobeniusEnd.toEnd (V q) (T q))) →
    ∀ q : P, ∀ v : TangentSpace (𝓡 4) q,
      ASDAdjoint.FrobeniusEnd.toEnd (V q) (S.nativeEnd.val U q v) =
        originalEndExpRealD (ASDAdjoint.FrobeniusEnd.toEnd (V q) (T q))
          (ASDAdjoint.FrobeniusEnd.toEnd (V q) (S.nativeEnd.val T q v)) := by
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
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let D := S.nativeEnd
  let R := SU2Model →L[ℂ] SU2Model
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ _
  intro T U hT hU hExp q v
  let A := S.reference
  let M (T : ASDWeightedGauge.EndSection E) (x : P) : R := modelToEnd (coordinate E q x (T x))
  let Φ := (actualFrame E q q).conjStarAlgEquiv
  let Γ : R := gamma E A q q v
  have hFrame := frameSet_self E q
  have hNative (T : ASDWeightedGauge.EndSection E) (hT : ASDWeightedGauge.SmoothEndSection E H T) :
      D.val T q v = localEndD E A q T q v := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (V q)).injective
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨s,hs,hsw⟩ := original_global_smooth_rank_two_section_with_value E q w
    rw [← hsw]
    exact (D.property.2 T s hT hs q v).trans (localEndD_derivativeAction E H A q q hFrame T s hT hs v).symm
  have hDifferentiable (T : ASDWeightedGauge.EndSection E) (hT : ASDWeightedGauge.SmoothEndSection E H T) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ,R) (M T) q := by
    have hc := endCoordinates_differentiableAt E H q q hFrame T (hT.mdifferentiableAt (by simp))
    exact modelToEnd.mdifferentiableAt.comp q hc
  have hFormula (T : ASDWeightedGauge.EndSection E) (hT : ASDWeightedGauge.SmoothEndSection E H T) :
      Φ (ASDAdjoint.FrobeniusEnd.toEnd (V q) (D.val T q v)) =
        mvfderiv (𝓡 4) (M T) q v + (Γ*M T q - M T q*Γ) := by
    rw [← coordinate_end E q q,hNative T hT]
    change modelToEnd ((coordinate E q q) ((coordinate E q q).symm
      (mvfderiv (𝓡 4) (fun x => coordinate E q x (T x)) q v +
        fullBracketBilinear (gammaForm E A q q v) (coordinate E q q (T q))))) = _
    rw [(coordinate E q q).apply_symm_apply,map_add]
    have hc := endCoordinates_differentiableAt E H q q hFrame T (hT.mdifferentiableAt (by simp))
    have hd := constantCLM_mvfderiv modelToEnd (fun x => coordinate E q x (T x)) q hc
    have hd' : mvfderiv (𝓡 4) (M T) q v =
        modelToEnd (mvfderiv (𝓡 4) (fun x => coordinate E q x (T x)) q v) :=
      congrFun (congrArg DFunLike.coe hd) v
    have hBr : modelToEnd (fullBracketBilinear (gammaForm E A q q v) (coordinate E q q (T q))) =
        Γ * M T q - M T q * Γ := by
      change modelToEnd (recoverFull (Γ.comp (M T q) - (M T q).comp Γ)) = _
      exact (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).apply_symm_apply _
    rw [hd',hBr]
  have hModel : M U = fun x => NormedSpace.exp (M T x) := by
    funext x
    letI : NormedAlgebra ℚ (V x →L[ℂ] V x) := NormedAlgebra.restrictScalars ℚ ℂ _
    change ASDAdjoint.FrobeniusEnd.toEnd _ (coordinate E q x (U x)) =
      NormedSpace.exp (ASDAdjoint.FrobeniusEnd.toEnd _ (coordinate E q x (T x)))
    rw [coordinate_end E q x,coordinate_end E q x,hExp x]
    exact originalOperatorExponential_conj (actualFrame E q x).toContinuousLinearEquiv _
  have hDiff : DifferentiableAt ℝ (NormedSpace.exp : R → R) (M T q) :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (M T q)).differentiableAt.restrictScalars ℝ
  have hChain := mvfderiv_comp_apply (x := q) hDiff.mdifferentiableAt (hDifferentiable T hT) v
  have h₁ := hFormula U hU
  rw [hModel] at h₁
  change _ = mvfderiv (𝓡 4) ((NormedSpace.exp : R → R) ∘ M T) q v + _ at h₁
  rw [hChain] at h₁
  let x := ASDAdjoint.FrobeniusEnd.toEnd (V q) (T q)
  let dx := ASDAdjoint.FrobeniusEnd.toEnd (V q) (D.val T q v)
  let du := ASDAdjoint.FrobeniusEnd.toEnd (V q) (D.val U q v)
  have hX : Φ x = M T q := (coordinate_end E q q (T q)).symm
  have hS : Φ du = fderiv ℝ (NormedSpace.exp : R → R) (M T q)
        (mvfderiv (𝓡 4) (M T) q v) +
      (Γ * NormedSpace.exp (M T q) - NormedSpace.exp (M T q) * Γ) := by
    rw [mvfderiv_eq_fderiv] at h₁
    exact h₁
  refine Φ.injective ?_
  change Φ du = Φ (originalEndExpRealD x dx)
  calc
    Φ du = _ := hS
    _ = fderiv ℝ (NormedSpace.exp : R → R) (M T q) (Φ dx) := by
      have hDX : Φ dx = mvfderiv (𝓡 4) (M T) q v + (Γ * M T q - M T q * Γ) := hFormula T hT
      rw [hDX, map_add, originalOperatorExponential_deriv_commutator]
    _ = Φ (originalEndExpRealD x dx) := by
      rw [← hX]
      exact (originalOperatorExp_fderiv_conjugates (actualFrame E q q).toContinuousLinearEquiv x dx).symm

end ActualNativeEndFirstExponential

section OriginalUniformZeroLpRead

variable {P Z : Type*} [TopologicalSpace P] [MeasurableSpace P]
  [NormedAddCommGroup Z] {μ : Measure P} [Measure.IsOpenPosMeasure μ]

/-- The actual continuous physical zero-order discrepancy inherits the
uniform bound of its almost-everywhere original L∞ coefficient. -/
private theorem originalContinuousZeroDiscrepancy_hasUniformLimit
    (x : ℕ → Lp Z ∞ μ) (x0 : Lp Z ∞ μ) (hx : Tendsto x atTop (𝓝 x0))
    (f : ℕ → P → ℝ) (hf : ∀ n, Continuous (f n))
    (hread : ∀ n, ∀ᵐ q ∂μ, f n q ≤ ‖x n q - x0 q‖) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q : P, f n q < ε := by
  have hEss (y : Lp Z ∞ μ) : ∀ᵐ q ∂μ, ‖y q‖ ≤ ‖y‖ := by
    have h := ENNReal.ae_le_essSup (μ := μ) (fun q => ‖y q‖ₑ)
    have hfin := (Lp.memLp y).eLpNorm_lt_top.ne
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable y),eLpNormEssSup_eq_essSup_enorm] at hfin
    rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable y),eLpNormEssSup_eq_essSup_enorm]
    exact h.mono (fun q hq => by simpa only [toReal_enorm] using ENNReal.toReal_mono hfin hq)
  have hpoint (n : ℕ) (q : P) : f n q ≤ ‖x n-x0‖ := by
    have hAE : ∀ᵐ p ∂μ, f n p ≤ ‖x n-x0‖ := by
      filter_upwards [hread n,Lp.coeFn_sub (x n) x0,hEss (x n-x0)] with p hp he hbound
      exact hp.trans ((congrArg norm he).symm.trans_le hbound)
    by_contra! hh
    have hopen : IsOpen {p : P | ‖x n-x0‖ < f n p} := isOpen_lt continuous_const (hf n)
    have hpos : 0 < μ {p : P | ‖x n-x0‖ < f n p} := hopen.measure_pos _ ⟨q,hh⟩
    have hzero : μ {p : P | ‖x n-x0‖ < f n p} = 0 := by
      simpa only [not_le] using (MeasureTheory.ae_iff.mp hAE)
    exact hpos.ne' hzero
  intro ε hε
  have hSmall : ∀ᶠ n in atTop, dist (x n) x0 < ε := (Metric.tendsto_nhds.mp hx) ε hε
  exact hSmall.mono fun n hn q => (hpoint n q).trans_lt (by simpa only [dist_eq_norm] using hn)

end OriginalUniformZeroLpRead

section OriginalFixedFibreIntertwining

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Changing from the reference to the actual base connection inserts the
same commutator through the differential of the exponential. The exact
original gauge intertwining is then an identity on that very operator. -/
private theorem originalFixedFibreAffineOperator_intertwines
    (ξ dref aRef a : R) :
    let br := ((ContinuousLinearMap.mul ℝ R) - (ContinuousLinearMap.mul ℝ R).flip).comp
      (ContinuousLinearMap.fst ℝ R R);
    let d := ContinuousLinearMap.snd ℝ R R;
    let dA := dref + (aRef*ξ-ξ*aRef);
    let G := NormedSpace.exp ξ;
    let dG := fderiv ℝ (NormedSpace.exp : R → R) ξ dref;
    let b := affineExponential br d (a,(ξ,dA));
    dG + (aRef+b)*G = G*(aRef+a) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ _
  let br := ((ContinuousLinearMap.mul ℝ R) - (ContinuousLinearMap.mul ℝ R).flip).comp
    (ContinuousLinearMap.fst ℝ R R)
  let d := ContinuousLinearMap.snd ℝ R R
  let χ := fderiv ℝ (NormedSpace.exp : R → R) ξ
  let G := NormedSpace.exp ξ
  let inv := NormedSpace.exp (-ξ)
  let dA := dref + (aRef*ξ-ξ*aRef)
  let b := affineExponential br d (a,(ξ,dA))
  change χ dref + (aRef+b)*G = G*(aRef+a)
  have hinv : inv * G = 1 := by
    dsimp only [inv,G]
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl ξ).neg_left),neg_add_cancel,NormedSpace.exp_zero]
  have hB : b = (G*a - χ dA)*inv :=
    originalAffineEndExp_eqItsDirectionalGaugeFormula ξ dA a
  have hComm : χ (aRef*ξ-ξ*aRef) = aRef*G-G*aRef :=
    originalOperatorExponential_deriv_commutator aRef ξ
  have hD : χ dA = χ dref + (aRef*G-G*aRef) := by
    dsimp only [dA]
    rw [map_add,hComm]
  rw [hB,add_mul,mul_assoc,hinv,mul_one,hD]
  noncomm_ring

end OriginalFixedFibreIntertwining

section ActualCoulombAssembly

variable {A X Y U : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Once the literal exponential has been admitted and its same affine
action identified, the exact residual and the AGY28 correction share that
same restricted chart and the actual prescribed high inverse. -/
private theorem originalPhysicalAffineAdmission_hasItsSameCoulombSlice
    (B : X →L[ℝ] A →L[ℝ] A) (dA : X →L[ℝ] A)
    (gauge : A →L[ℝ] Y) (Eh : X ≃L[ℝ] Y)
    (hEh : gauge.comp dA = Eh.toContinuousLinearMap)
    (expValue : X → U → Prop) (intertwines : U → A → A → Prop)
    (hPhysical : ∀ ξ : X, ∃ g : U, expValue ξ g ∧
      ∀ a : A, intertwines g a (affineExponential B dA (a,ξ)))
    (Oin : Set (A × X)) (hO : IsOpen Oin) (h0 : (0,0) ∈ Oin) :
    ∃ (O : Set (A × X)) (expG : X → U) (act : A × X → A),
      IsOpen O ∧ (0,0) ∈ O ∧ O ⊆ Oin ∧ ContDiffOn ℝ ∞ act O ∧
      (∀ a : A, (a,0) ∈ O → act (a,0) = a) ∧
      (∀ ξ : X, (0,ξ) ∈ O → expValue ξ (expG ξ)) ∧
      (∀ a ξ, (a,ξ) ∈ O → intertwines (expG ξ) a (act (a,ξ))) ∧
      HasStrictFDerivAt (fun z : A × X => gauge (act z))
        (gauge.comp (ContinuousLinearMap.fst ℝ A X) -
          Eh.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ A X)) (0,0) ∧
      (∀ η : ℝ, 0 < η → ∃ r > (0 : ℝ), ∀ a : A, ∀ ξ : X, ‖a‖ < r → ‖ξ‖ < r →
        ‖gauge (act (a,ξ)) - gauge a + Eh ξ‖ ≤ η * ‖ξ‖) ∧
      ∃ (V : Set A) (V0 : Set X) (σ : A → X),
        IsOpen V ∧ IsOpen V0 ∧ 0 ∈ V ∧ 0 ∈ V0 ∧ σ 0 = 0 ∧
        MapsTo σ V V0 ∧ ContDiffOn ℝ ∞ σ V ∧
        HasFDerivAt σ (Eh.symm.toContinuousLinearMap.comp gauge) 0 ∧
        (∀ a ∈ V, ∀ ξ ∈ V0, (a,ξ) ∈ O ∧ (gauge (act (a,ξ)) = 0 ↔ ξ = σ a)) ∧
        ∀ a ∈ V, gauge (act (a,σ a)) = 0 ∧ (act (a,σ a) = a ↔ gauge a = 0) := by
  choose expG hExp hInter using hPhysical
  let act := affineExponential B dA
  have hRes := normalizedResidual_strict_derivative B dA gauge Eh hEh
  refine ⟨Oin,expG,act,hO,h0,Subset.rfl,(affineExponential_smooth B dA).contDiffOn,
    fun a _ => affineExponential_zero B dA a,fun ξ _ => hExp ξ,fun a ξ _ => hInter ξ a,
    hRes,?_,affineExponential_localCoulombRetraction B dA gauge Eh hEh Oin hO h0⟩
  intro η hη
  obtain ⟨r,hr,hAbs⟩ := normalizedResidual_absorption act gauge Eh hRes η hη
  refine ⟨r,hr,fun a ξ ha hξ => ?_⟩
  have hAtZero : act (a,0) = a := affineExponential_zero B dA a
  simpa only [hAtZero] using hAbs a ξ ha hξ

end ActualCoulombAssembly

run_cmd Lean.logInfo "B1527:STRICT_SPLIT_6166_EOF:NOT_PASS"
end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice
