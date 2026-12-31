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

open private originalSmoothGaugeEnd_isItsSmoothCoreTensor actualAdjointExponential_preservesRankTwo originalSmoothAdjointExponentiates_inItsOriginalOrbifoldChart from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private originalCovariantPowerWords originalOrderedCovariantPower_eval originalNativeHomTotalExponential_continuous
  physicalProductExponent physicalProductExponent_two originalLpCauchy_relabelExponent
  originalPositiveOrderedSlot_isStrongL2 from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeOrderedExponential
open private originalGaugeCore_recoversItsSameWeakJets originalOrderedPowerWords_mapDirections originalNativeEndJet_commutesWithConstantScale
  originalGaugeCore_pointInverseReadsItsNativeJet originalEndExpRealD originalSmoothEndExp_derivativeIsActualReferenceChain from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
open private originalEndChartArray_hasItsBoundedActualEvaluation originalActualAdjointFirstSlots_assemblePhysicalLp originalAdjointFirstCFC_hasContinuousLiteralInverse
  originalPhysicalNormalizedAndCartan_giveTheirSamePositiveReads originalCutoffCartan_hasItsActualNativeMixedReads from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads



section ActualSameCartanCoreApproximation
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private smooth_add smooth_smul orbifold_add orbifold_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private scalarWord directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction

/-- The native normalized Sobolev core yields one physical smooth sequence
with the specified cutoff, uniform values and every allowed ordered slot. -/
private theorem originalPhysicalCartan_hasItsSameSmoothApproximation :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions → S.BoundaryIsFlat →
  S.EndWeightConditions (fun e : Bool => e = false) →
  (∀ s : Completion.Surface disk, ∃ w : Model 4 → ℝ,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    ContDiffOn ℝ ∞ w U ∧
    (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
      w z.val = S.weight (ASDAdjoint.coverPoint ν C.chart z)) ∧
    (∀ (j : ℤ) (z : Model 4), z ∈ U → w (ASDAdjoint.deckCoordinates ν j z) = w z) ∧
    (∀ z ∈ U, 0 < w z)) →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e q, readTime e q = actualCompletedHeight disk q.val) →
    (∀ e, Continuous (readTime e)) →
    (∀ e, ∃ z : cyl, off e z) →
    (∀ (e : Bool) (m : ℕ),
      let Am := em e '' {z : cyl | z.2.val ∈ Icc ((3 / 2 : ℝ)+m) (3+m)};
      let Bm := em e '' {z : cyl | z.2.val ∈ Ioo ((5 / 4 : ℝ)+m) (13/4+m)};
      IsCompact Am ∧ IsOpen Bm ∧ Am ⊆ Bm) →

  let F := ASDAdjoint.AdjointModel;
  let R := SU2Model →L[ℂ] SU2Model;
  let T := ASDAdjoint.CovariantTensor E 0;
  let W := ASDDomains.Sobolev E J S.atlas g S.measure Aref Dref 0 (S.order+1);
  ∀ ζ : T,
    (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt F g Dref.val ζ 1 q (fun _ => v) = 0) →
    let cR : T := fun q =>
      (@ite ℝ (q ∈ region false) (Classical.propDecidable _)
        (Real.smoothTransition (readTime false q - 2)) 0) • ζ q;
    CovariantSobolev.SmoothTensor F cR →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR →
    ∀ (w : W) (X : T) (c : ℝ),
      ASDDomains.PhysicalRealization E J S.atlas g S.measure Aref Dref 0 (S.order+1)
        S.weight w (X - c • cR) →
      Continuous (fun q : P => (⟨q,X q 0⟩ : TotalSpace F (ASDAdjoint.Fiber E))) →
      ∃ Xn : ℕ → T,
        (∀ n, CovariantSobolev.SmoothTensor F (Xn n)) ∧
        (∀ n, ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (Xn n)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q, ‖Xn n q 0-X q 0‖ < ε) ∧
        ∃ M ≥ (0 : ℝ), ∀ (s : List (Fin 4)) (e : ℕ), e ≤ 2 →
          (e = 0 → s.length+4 ≤ S.order+1) →
          (0 < e → 0 < s.length ∧ s.length+1 ≤ S.order+1) →
          ∃ f : ℕ → Lp R (physicalProductExponent e) S.measure, CauchySeq f ∧
            (∀ n, ‖f n‖ ≤ M) ∧ ∀ n, (fun q => f n q) =ᵐ[S.measure] fun q =>
              ASDAdjoint.conjugateInFrame E q
                (J.unitaryFrame q q (mem_baseSet_trivializationAt F (ASDAdjoint.Fiber E) q))
                (CovariantSobolev.jetAt F g Dref.val (Xn n) s.length q
                  (directionMap (CovariantSobolev.metricFrame g q) (scalarWord s.get))) := by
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
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let F := ASDAdjoint.AdjointModel
  let T := ASDAdjoint.CovariantTensor E 0
  let μ := S.measure
  intro hGeom hFlat hWeight hLift hRegular hAdj hTan region readTime
    hOpen hDisjoint hRegion hRead hHeight hReadCont hNonempty hShells ζ hζ hcR hoR w X c hw hX
  let cR : T := fun q =>
    (@ite ℝ (q ∈ region false) (Classical.propDecidable _)
      (Real.smoothTransition (readTime false q - 2)) 0) • ζ q
  obtain ⟨v,x,x0,hx,_hX0,hLim,hPhysical,hSX,hOX,hUniform⟩ :=
    originalPhysicalCartan_hasItsActualNormalizedCoreWitness S hGeom hFlat hWeight hLift
      hRegular hAdj hTan region readTime hOpen hDisjoint hRegion hRead hHeight hReadCont
      hNonempty hShells cR hcR hoR w X c hw hX
  obtain ⟨z,hz⟩ := hNonempty false
  let q0 : P := ASDGeometry.endPoint G false z hz
  let physical (n : ℕ) : T := fun q => S.weight q • (v n).val.val q
  let Xn (n : ℕ) : T := physical n + c • cR
  have hCartanRead := originalCutoffCartan_hasItsActualNativeMixedReads S hGeom hAdj hTan
    region readTime hOpen hDisjoint hRegion hRead hReadCont ζ hζ hcR hoR
  refine ⟨Xn,hSX,hOX,hUniform,?_⟩
  exact originalPhysicalNormalizedAndCartan_giveTheirSamePositiveReads S hGeom hWeight hTan
    (fun e => e = false) hRegular region hOpen hRegion q0 S.order v x x0 cR c
    hLim hPhysical hcR hCartanRead hx

end ActualSameCartanCoreApproximation


section ActualSmoothNativeEndPowers

open scoped Nat
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The constant identity and all finite powers are the actual globally
smooth End sections with their original fibrewise operator values. -/
private theorem originalNativeEndPowers_areSmooth :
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
  let F := ASDWeightedGauge.EndModel;
  let W := ASDWeightedGauge.EndFiber E;
  let T := CovariantSobolev.Tensor (n := 4) (V := W) 0;
  ∀ y : T, CovariantSobolev.SmoothTensor F y →
    ∀ (n : ℕ) (c : ℝ), CovariantSobolev.SmoothTensor F (fun q =>
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q)
        (show W q from c • (ASDAdjoint.FrobeniusEnd.toEnd _ (y q 0))^n)) := by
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
  let F := ASDWeightedGauge.EndModel
  let W := ASDWeightedGauge.EndFiber E
  let T := CovariantSobolev.Tensor (n := 4) (V := W) 0
  let R := SU2Model →L[ℝ] SU2Model
  let Hom := fun q : P => V q →L[ℝ] V q
  intro y hy
  let Y (q : P) : W q := y q 0
  let K (n : ℕ) (q : P) : W q := (ASDAdjoint.FrobeniusEnd.toEnd _ (Y q))^n
  let I (q : P) : W q := (1 : V q →L[ℂ] V q)
  have hIReal : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,R)) ∞
      (fun q => (⟨q,(1 : Hom q)⟩ : TotalSpace R Hom)) := by
    intro q
    apply (contMDiffAt_hom_bundle (fun x : P => (⟨x,(1 : Hom x)⟩ : TotalSpace R Hom))).mpr
    refine ⟨contMDiffAt_id,?_⟩
    apply (contMDiffAt_const (c := (1 : R))).congr_of_eventuallyEq
    let e := trivializationAt SU2Model V q
    filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt SU2Model V q)] with x hx
    rw [ContinuousLinearMap.inCoordinates_eq hx hx]
    change ((e.continuousLinearEquivAt ℝ x hx : V x →L[ℝ] SU2Model) ∘L
      (1 : V x →L[ℝ] V x) ∘L
      ((e.continuousLinearEquivAt ℝ x hx).symm : SU2Model →L[ℝ] V x)) = 1
    apply ContinuousLinearMap.ext
    intro w
    exact (e.continuousLinearEquivAt ℝ x hx).apply_symm_apply w
  have hI : ASDWeightedGauge.SmoothEndSection E H I := by
    apply originalEnd_sectionSmooth_of_itsActualRealHom S
    exact hIReal
  have hY : ASDWeightedGauge.SmoothEndSection E H Y := by
    have hEval := EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H y hy Set.univ isOpen_univ
      (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
    apply contMDiffOn_univ.mp
    apply hEval.congr
    intro p _
    exact congrArg (fun a => (⟨p,y p a⟩ : TotalSpace F W)) (Subsingleton.elim _ _)
  have hPower (n : ℕ) : ASDWeightedGauge.SmoothEndSection E H (K n) := by
    induction n with
    | zero => simpa only [K,pow_zero] using hI
    | succ n ih =>
      have hS := originalSmoothEnd_product S (K n) Y ih hY
      change ASDWeightedGauge.SmoothEndSection E H (fun q =>
        (show W q from (ASDAdjoint.FrobeniusEnd.toEnd _ (Y q))^n * ASDAdjoint.FrobeniusEnd.toEnd _ (Y q))) at hS
      simpa only [K,pow_succ] using hS
  intro n c
  have hSec : ASDWeightedGauge.SmoothEndSection E H (fun q => c • K n q) :=
    (hPower n).const_smul_section
  apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H _).mpr
  intro U hU X hX
  apply (hSec.contMDiffOn (s := U)).congr
  intro q hq
  rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  have hk : (show W q from c • (ASDAdjoint.FrobeniusEnd.toEnd (V q) (Y q))^n) = c • K n q := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (V q)).injective
    let op := (ASDAdjoint.FrobeniusEnd.operatorEquiv (V q)).toContinuousLinearMap.restrictScalars ℝ
    exact (op.map_smul c (K n q)).symm
  exact congrArg (fun x : W q => (⟨q,x⟩ : TotalSpace F W)) hk

end ActualSmoothNativeEndPowers

section ActualOrderedNativePowers

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private Rank pack parts from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

/-- The ordinary noncommutative words are precisely the ordered jets of the
same native smooth End powers, including the native derivative of the identity. -/
private theorem originalNativeEndPowers_exactOrderedWords :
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
  let F := ASDWeightedGauge.EndModel;
  let W := ASDWeightedGauge.EndFiber E;
  let T := CovariantSobolev.Tensor (n := 4) (V := W) 0;
  let Tan := TangentSpace (𝓡 4) (M := P);
  ∀ Y : T, CovariantSobolev.SmoothTensor F Y →
    let pow : ℕ → T := fun n q => ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 => Tan q) (show W q from (ASDAdjoint.FrobeniusEnd.toEnd (V q) (Y q 0))^n);
    let read : (q : P) → T → List (Tan q) → (V q →L[ℂ] V q) := fun q w l =>
      ASDAdjoint.FrobeniusEnd.toEnd (V q)
        (CovariantSobolev.jetAt F S.metricData.metric S.nativeEnd.val w l.length q
          (pack 0 l.length l.get 0));
    ∀ (q : P) (n : ℕ) (d : List (Tan q)),
      read q (pow n) d =
        ((originalCovariantPowerWords n d).map fun l => (l.map (read q Y)).prod).sum := by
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
  let F := ASDWeightedGauge.EndModel
  let W := ASDWeightedGauge.EndFiber E
  let T := CovariantSobolev.Tensor (n := 4) (V := W) 0
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Q := CovariantSobolev.VectorField (n := 4) (M := P)
  let g := S.metricData.metric
  let D := S.nativeEnd
  let A := S.reference.val.val
  intro Y hY q
  let pow : ℕ → T := fun n q => ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => Tan q) (show W q from (ASDAdjoint.FrobeniusEnd.toEnd (V q) (Y q 0))^n)
  let read (q : P) (z : T) (d : List (Tan q)) : V q →L[ℂ] V q :=
    ASDAdjoint.FrobeniusEnd.toEnd (V q)
      (CovariantSobolev.jetAt F g D.val z d.length q (pack 0 d.length d.get 0))
  have hpow (n : ℕ) : CovariantSobolev.SmoothTensor F (pow n) := by
    simpa only [one_smul] using originalNativeEndPowers_areSmooth S Y hY n 1
  have hValue (n : ℕ) (x : P) (v : Fin 0 → Tan x) :
      ASDAdjoint.FrobeniusEnd.toEnd (V x) (pow n x v) =
        (ASDAdjoint.FrobeniusEnd.toEnd (V x) (Y x 0))^n := rfl
  have hZeroValue (z : T) (x : P) (v : Fin 0 → Tan x) :
      CovariantSobolev.jetAt F g D.val z 0 x v = z x 0 :=
    congrArg (z x) (Subsingleton.elim _ _)
  have hMul (x : P) (a b : W x) : ASDAdjoint.FrobeniusEnd.toEnd (V x)
      (originalEndMultiplication (V x) a b) =
      ASDAdjoint.FrobeniusEnd.toEnd (V x) a * ASDAdjoint.FrobeniusEnd.toEnd (V x) b :=
    (ASDAdjoint.FrobeniusEnd.operatorEquiv (V x)).apply_symm_apply _
  let one : ASDWeightedGauge.EndSection E := fun x => pow 0 x 0
  have hOne (x : P) : ASDAdjoint.FrobeniusEnd.toEnd (V x) (one x) = 1 := by
    change ASDAdjoint.FrobeniusEnd.toEnd (V x) (pow 0 x 0) = _
    rw [hValue,pow_zero]
  have hOneSmooth : ASDWeightedGauge.SmoothEndSection E H one := by
    let Z : Fin 0 → Q := Fin.elim0
    have hs := EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H (pow 0) (hpow 0)
      Set.univ isOpen_univ Z (fun i => Fin.elim0 i)
    have hEq : (fun x : P => (⟨x,pow 0 x (fun i => Z i x)⟩ : TotalSpace F W)) =
        fun x : P => (⟨x,one x⟩ : TotalSpace F W) := by
      funext x
      exact congrArg (fun v => (⟨x,pow 0 x v⟩ : TotalSpace F W)) (Subsingleton.elim _ _)
    rw [hEq,contMDiffOn_univ] at hs
    exact hs
  have hOneDeriv (x : P) (v : Tan x) : D.val one x v = 0 := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (V x)).injective
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨s,hs,hsw⟩ := original_global_smooth_rank_two_section_with_value E x w
    have hProd : (fun p => ASDAdjoint.FrobeniusEnd.toEnd (V p) (one p) (s p)) = s := by
      funext y
      rw [hOne]; rfl
    rw [← hsw]
    change ASDAdjoint.FrobeniusEnd.toEnd (V x) (D.val one x v) (s x) = _
    rw [D.property.2 one s hOneSmooth hs x v,hProd,hOne]
    simp
  have hOneIter (k : ℕ) : CovariantSobolev.iteratedCovariantJet F g D.val (pow 0) (k+1) = 0 := by
    induction k with
    | zero =>
      funext X x
      have h0 (Z : Fin 0 → Q) : (fun p => pow 0 p (fun i => Z i p)) = one := by
        funext p
        exact congrArg (pow 0 p) (Subsingleton.elim _ _)
      simp only [CovariantSobolev.iteratedCovariantJet,CovariantSobolev.covariantStep,
        CovariantSobolev.tensorRank,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,Pi.zero_apply]
      rw [h0,hOneDeriv]
    | succ k ih =>
      rw [CovariantSobolev.iteratedCovariantJet,ih,CovariantSobolev.covariantStep_zero]
  apply originalOrderedCovariantPower_eval (read q Y) (fun n => read q (pow n))
  · intro d
    cases d with
    | nil =>
      change ASDAdjoint.FrobeniusEnd.toEnd (V q) (CovariantSobolev.jetAt F g D.val (pow 0) 0 q _) = 1
      rw [hZeroValue,hValue,pow_zero]
    | cons d ds =>
      change ASDAdjoint.FrobeniusEnd.toEnd (V q)
        (CovariantSobolev.iteratedCovariantJet F g D.val (pow 0) (ds.length+1) _ q) = 0
      rw [hOneIter]
      rfl
  · intro n d
    obtain ⟨C,hC,hProd⟩ := originalNativeEndTensorProduct_allOrderedJets S 0 0 (pow n) Y (hpow n) hY
    have hCValue : C = pow (n+1) := by
      funext x
      apply ContinuousMultilinearMap.ext
      intro v
      have h := hProd x 0 (0 : Fin 0 → Tan x) 0 0
      simp only [List.ofFn_zero,parts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
      have hL : CovariantSobolev.jetAt F g D.val C 0 x
          (pack (0+0) 0 (0 : Fin 0 → Tan x) (Fin.append 0 0)) = C x 0 :=
        hZeroValue C x _
      let nilDirs := ([] : List (Tan x))
      have hR₁ := hZeroValue (pow n) x (pack 0 nilDirs.length nilDirs.get 0)
      have hR₂ := hZeroValue Y x (pack 0 nilDirs.length nilDirs.get 0)
      rw [hL] at h
      have h' : C x 0 = originalEndMultiplication (V x) (pow n x 0) (Y x 0) :=
        h.trans (congrArg₂ (fun z w => originalEndMultiplication (V x) z w) hR₁ hR₂)
      apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (V x)).injective
      change ASDAdjoint.FrobeniusEnd.toEnd (V x) (C x v) = _
      have h0 : v = 0 := by
        funext i
        exact Fin.elim0 (show Fin 0 from i)
      rw [h0,h',hMul]
      change ASDAdjoint.FrobeniusEnd.toEnd (V x) ((pow n x) 0) *
        ASDAdjoint.FrobeniusEnd.toEnd (V x) (Y x 0) =
          ASDAdjoint.FrobeniusEnd.toEnd (V x) ((pow (n+1) x) 0)
      rw [hValue,hValue,pow_succ]
    have h := hProd q d.length d.get 0 0
    have h0 : (Fin.append (0 : Fin 0 → Tan q) 0 : Fin (0+0) → Tan q) = 0 := by
      funext i
      exact Fin.elim0 (show Fin 0 from i)
    rw [hCValue,List.ofFn_get,h0] at h
    change ASDAdjoint.FrobeniusEnd.toEnd (V q) (CovariantSobolev.jetAt F g D.val (pow (n+1)) d.length q
      (pack 0 d.length d.get 0)) = _
    rw [h]
    let L := (ASDAdjoint.FrobeniusEnd.operatorEquiv (V q)).toLinearEquiv.toLinearMap
    change L ((List.map _ (parts d)).sum) = _
    rw [map_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro word _
    exact hMul q _ _

end ActualOrderedNativePowers

section NativeEndExponentialAllDirectionSums
universe u

open scoped Nat
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The literal factorial power series persists after evaluation on any
actual tangent arguments in each original native covariant jet. -/
private theorem originalEndExp_hasSum_atEveryActualDirection :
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
  let F := ASDWeightedGauge.EndModel;
  let W := ASDWeightedGauge.EndFiber E;
  let T := CovariantSobolev.Tensor (n := 4) (V := W) 0;
  let g := S.metricData.metric;
  let D := S.nativeEnd;
  let tan := TangentSpace (𝓡 4) (M := P);
  ∀ (Y U : T), CovariantSobolev.SmoothTensor F Y → CovariantSobolev.SmoothTensor F U →
    (∀ q, ASDAdjoint.FrobeniusEnd.toEnd (V q) (U q 0) =
      NormedSpace.exp (ASDAdjoint.FrobeniusEnd.toEnd (V q) (Y q 0))) →
    let pow := fun n q => ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 => tan q) (show W q from (ASDAdjoint.FrobeniusEnd.toEnd (V q) (Y q 0))^n);
    ∀ j (a : P) (z : Model 4), z ∈ CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a →
      let q := (extChartAt (𝓡 4) a).symm z;
      ∀ args : Fin (CovariantSobolev.tensorRank 0 j) → tan q,
        HasSum (fun n : ℕ => (n ! : ℝ)⁻¹ • CovariantSobolev.jetAt F g D.val (pow n) j q args)
          (CovariantSobolev.jetAt F g D.val U j q args) := by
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
  let F := ASDWeightedGauge.EndModel
  let W := ASDWeightedGauge.EndFiber E
  let T := CovariantSobolev.Tensor (n := 4) (V := W) 0
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeEnd
  let tan := TangentSpace (𝓡 4) (M := P)
  intro Y U hY hU hExp j a z hz
  let q := (extChartAt (𝓡 4) a).symm z
  intro args
  let pow (n : ℕ) : T := fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => tan q) (show W q from (ASDAdjoint.FrobeniusEnd.toEnd (V q) (Y q 0))^n)
  let term (n : ℕ) : T := (n ! : ℝ)⁻¹ • pow n
  have hPow (n : ℕ) : CovariantSobolev.SmoothTensor F (pow n) := by
    simpa only [one_smul] using originalNativeEndPowers_areSmooth S Y hY n 1
  let opTerm (n : ℕ) : T := fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => tan q)
    (show W q from (show V q →L[ℂ] V q from (n ! : ℝ)⁻¹ •
      (ASDAdjoint.FrobeniusEnd.toEnd (V q) (Y q 0))^n))
  have hSyl (n : ℕ) (q : P) :
      ASDAdjoint.FrobeniusEnd.toEnd (V q) ((term n q) 0) =
        (n ! : ℝ)⁻¹ • (ASDAdjoint.FrobeniusEnd.toEnd (V q) (Y q 0))^n := by
    change ASDAdjoint.FrobeniusEnd.toEnd (V q) ((n ! : ℝ)⁻¹ • ((pow n q) 0)) = _
    exact ((ASDAdjoint.FrobeniusEnd.operatorEquiv (V q)).toContinuousLinearMap.restrictScalars ℝ).map_smul
      ((n ! : ℝ)⁻¹) ((pow n q) 0)
  have he (n : ℕ) : term n = opTerm n := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    have hv : v = 0 := Subsingleton.elim _ _
    rw [hv]
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (V q)).injective
    exact hSyl n q
  have hTerm (n : ℕ) : CovariantSobolev.SmoothTensor F (term n) := by
    have h : CovariantSobolev.SmoothTensor F (opTerm n) :=
      originalNativeEndPowers_areSmooth S Y hY n ((n ! : ℝ)⁻¹)
    exact (he n).symm ▸ h
  obtain ⟨read,hRead⟩ := originalEndChartArray_hasItsBoundedActualEvaluation S a z
    (CovariantSobolev.tensorRank 0 j) hz args
  have hExpSum := originalEndExponential_atEachNativeJet_isItsPowerSeries S Y hY term U hTerm hU
    hSyl hExp a z hz j
  have hTermValue (n : ℕ) : read (EndTensorChartWeakGreen.tensorCoefficientArray E H ASDWeightedGauge.endCoefficientBasis
      (EndHigherCovariantJets.smoothEndJetTensor E H g A D (term n) (hTerm n) j) a z) =
      (n ! : ℝ)⁻¹ • CovariantSobolev.jetAt F g D.val (pow n) j q args := by
    rw [hRead]
    rw [congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D (term n) (hTerm n) j q) args]
    exact originalNativeEndJet_commutesWithConstantScale S 0 (pow n) ((n ! : ℝ)⁻¹)
      (hPow n) (hTerm n) j q args
  have hValue : read (EndTensorChartWeakGreen.tensorCoefficientArray E H ASDWeightedGauge.endCoefficientBasis
      (EndHigherCovariantJets.smoothEndJetTensor E H g A D U hU j) a z) =
      CovariantSobolev.jetAt F g D.val U j q args := by
    rw [hRead]
    exact congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D U hU j q) args
  have h := read.hasSum hExpSum
  convert h using 1
  · funext n
    exact (hTermValue n).symm
  · exact hValue.symm

end NativeEndExponentialAllDirectionSums


section ActualAdjointExponentialPositiveSlots
universe u

open scoped Nat
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private scalarWord directionMap pack_directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
open private pack from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

private theorem originalFinArguments_sameLengthRead {D R : Type*}
    (read : ∀ n : ℕ, (Fin n → D) → R) {n m : ℕ} (h : n = m)
    (x : Fin n → D) (y : Fin m → D) (hxy : ∀ i, x i = y (Fin.cast h i)) :
    read n x = read m y := by
  subst m
  exact congrArg (read n) (funext hxy)

/- The dimension is transported before evaluating the actual tensor. -/

/-- Each actual positive End jet of the smooth exponential is the ordered
factorial sum of the same physical adjoint jets in its chosen unitary frame. -/
private theorem originalAdjointExp_hasOrderedSumInItsActualFrame :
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
  let Gm := S.metricData.metric;
  let I := fun (q : P) => (ASDAdjoint.adjointSubmodule (V q)).subtypeL;
  ∀ (X : ASDAdjoint.CovariantTensor E 0) (U : CovariantSobolev.Tensor (n := 4)
    (V := ASDWeightedGauge.EndFiber E) 0),
    CovariantSobolev.SmoothTensor F X → CovariantSobolev.SmoothTensor B U →
    (∀ q : P, ASDAdjoint.FrobeniusEnd.toEnd (V q) (U q 0) =
      NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (X q 0))) →
    ∀ (q : P) (d : List (Fin 4)),
      let frame := CovariantSobolev.metricFrame Gm q;
      let e := J.unitaryFrame q q (mem_baseSet_trivializationAt F (ASDAdjoint.Fiber E) q);
      let read := fun (s : List (Fin 4)) =>
        ASDAdjoint.conjugateInFrame E q e
          (CovariantSobolev.jetAt F Gm S.nativeAdjoint.val X s.length q
            (directionMap frame (scalarWord s.get)));
      HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ •
        ((originalCovariantPowerWords k d).map (fun w => (w.map read).prod)).sum)
        (e.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd (V q)
          (CovariantSobolev.jetAt B Gm S.nativeEnd.val U d.length q
            (directionMap frame (scalarWord d.get))))) := by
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
  let I := fun (q : P) => (ASDAdjoint.adjointSubmodule (V q)).subtypeL
  intro X U hX hU hExp q d
  let Y := fun q => (I q).compContinuousMultilinearMap (X q)
  obtain ⟨hY,hJ⟩ := originalAdjointEnd_inclusion_commutesWithNativeJets S 0 X hX
  have hUY (x : P) : ASDAdjoint.FrobeniusEnd.toEnd (V x) (U x 0) =
      NormedSpace.exp (ASDAdjoint.FrobeniusEnd.toEnd (V x) (Y x 0)) := hExp x
  let a := q
  let chart := extChartAt (𝓡 4) a
  let z := chart q
  have hSource : q ∈ chart.source := mem_extChartAt_source q
  have hInv : chart.symm z = q := chart.left_inv hSource
  have hz : z ∈ CovariantWeakSobolev.chartDomain (n := 4) B (V := ASDWeightedGauge.EndFiber E) a :=
    ⟨chart.map_source hSource,by
      change chart.symm z ∈ (trivializationAt B (ASDWeightedGauge.EndFiber E) q).baseSet
      rw [hInv]
      exact mem_baseSet_trivializationAt B (ASDWeightedGauge.EndFiber E) q⟩
  let tan := TangentSpace (𝓡 4) (M := P)
  let pow (k : ℕ) := fun x => ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => tan x) (show ASDWeightedGauge.EndFiber E x from (ASDAdjoint.FrobeniusEnd.toEnd (V x) (Y x 0))^k)
  let frame := CovariantSobolev.metricFrame g q
  let args (s : List (Fin 4)) := directionMap frame (scalarWord s.get)
  have hAny (x : P) (hx : chart.symm z = x) (v : Fin (CovariantSobolev.tensorRank 0 d.length) → tan x) :
      HasSum (fun n : ℕ => (n ! : ℝ)⁻¹ • CovariantSobolev.jetAt B g S.nativeEnd.val (pow n) d.length x v)
        (CovariantSobolev.jetAt B g S.nativeEnd.val U d.length x v) := by
    subst x
    exact originalEndExp_hasSum_atEveryActualDirection S Y U hY hU hUY d.length a z hz v
  let e := J.unitaryFrame q q (mem_baseSet_trivializationAt F (ASDAdjoint.Fiber E) q)
  let V0 := V q
  let R := SU2Model →L[ℂ] SU2Model
  let C := e.conjStarAlgEquiv
  let LC : (V0 →L[ℂ] V0) →L[ℂ] R :=
    (ContinuousLinearMap.compL ℂ SU2Model V0 SU2Model e.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℂ SU2Model V0 V0).flip e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let L := (LC.restrictScalars ℝ).comp
    ((ASDAdjoint.FrobeniusEnd.operatorEquiv V0).toContinuousLinearMap.restrictScalars ℝ)
  have hL (x : ASDWeightedGauge.EndFiber E q) : L x = C (ASDAdjoint.FrobeniusEnd.toEnd V0 x) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hSum := L.hasSum (hAny q hInv (args d))
  let r (l : List (tan q)) := ASDAdjoint.FrobeniusEnd.toEnd V0
    (CovariantSobolev.jetAt B g S.nativeEnd.val Y l.length q (pack 0 l.length l.get 0))
  let rX (s : List (Fin 4)) := ASDAdjoint.conjugateInFrame E q e
    (CovariantSobolev.jetAt F g S.nativeAdjoint.val X s.length q (args s))
  have hArgs (s : List (Fin 4)) :
      args s = pack 0 s.length (fun i => frame (s.get i)) 0 := by
    simp only [args,scalarWord,pack_directionMap,directionMap]
    congr 1
    exact Subsingleton.elim _ _
  have hConverted (T : CovariantSobolev.Tensor (n := 4)
      (V := ASDWeightedGauge.EndFiber E) 0) (s : List (Fin 4)) :
      ASDAdjoint.FrobeniusEnd.toEnd V0 (CovariantSobolev.jetAt B g S.nativeEnd.val T
        (s.map frame).length q (pack 0 (s.map frame).length (s.map frame).get 0)) =
      ASDAdjoint.FrobeniusEnd.toEnd V0 (CovariantSobolev.jetAt B g S.nativeEnd.val T s.length q (args s)) := by
    rw [hArgs s]
    apply originalFinArguments_sameLengthRead (fun k directions =>
      ASDAdjoint.FrobeniusEnd.toEnd V0 (CovariantSobolev.jetAt B g S.nativeEnd.val T
        k q (pack 0 k directions 0))) (List.length_map _)
    intro i
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  have hRead (s : List (Fin 4)) : C (r (s.map frame)) = rX s := by
    rw [show r (s.map frame) = _ from hConverted Y s,hJ s.length q (args s)]
    rfl
  have hTerms (k : ℕ) : L (CovariantSobolev.jetAt B g S.nativeEnd.val (pow k) d.length q (args d)) =
      ((originalCovariantPowerWords k d).map (fun w => (w.map rX).prod)).sum := by
    rw [hL,← hConverted (pow k) d]
    have hNative := originalNativeEndPowers_exactOrderedWords S Y hY q k (d.map frame)
    change ASDAdjoint.FrobeniusEnd.toEnd V0
      (CovariantSobolev.jetAt B g S.nativeEnd.val (pow k) (d.map frame).length q _) =
        ((originalCovariantPowerWords k (d.map frame)).map fun w => (w.map r).prod).sum at hNative
    rw [hNative,originalOrderedPowerWords_mapDirections,map_list_sum]
    apply congrArg List.sum
    simp only [List.map_map]
    apply List.map_congr_left
    intro w hw
    simp only [Function.comp_apply,List.map_map,map_list_prod]
    apply congrArg List.prod
    apply List.map_congr_left
    intro s _
    exact hRead s
  convert hSum using 1
  · funext n
    exact ((L.map_smul _ _).trans (congrArg (fun x => (n ! : ℝ)⁻¹ • x) (hTerms n))).symm
  · exact (hL _).symm

end ActualAdjointExponentialPositiveSlots


section ActualDerivativeJointLimit

variable {P A B : Type*} [MeasurableSpace P] [NormedAddCommGroup A] [NormedAddCommGroup B]
  {X Y : P → Type*} [∀ q, TopologicalSpace (X q)] [∀ q, TopologicalSpace (Y q)]
  [∀ q, T2Space (Y q)] {V : P → Type*} (μ : Measure P)

/-- Use one common a.e. subsequence of both original L² arrays. Fixed-fibre
continuity then gives the actual identity simultaneously for every vector. -/
private theorem originalActualFirstDerivatives_passSamePointwiseLimit
    (ξ : ℕ → ∀ q, X q) (ξ0 : ∀ q, X q)
    (f : ℕ → Lp A 2 μ) (f0 : Lp A 2 μ) (hf : Tendsto f atTop (𝓝 f0))
    (g : ℕ → Lp B 2 μ) (g0 : Lp B 2 μ) (hg : Tendsto g atTop (𝓝 g0))
    (L : ∀ q, V q → X q × A → Y q) (R : ∀ q, V q → B → Y q)
    (hL : ∀ q v, Continuous (L q v)) (hR : ∀ q v, Continuous (R q v))
    (hξ : ∀ q, Tendsto (fun n => ξ n q) atTop (𝓝 (ξ0 q)))
    (hEq : ∀ n, ∀ᵐ q ∂μ, ∀ v, L q v (ξ n q,f n q) = R q v (g n q)) :
    ∀ᵐ q ∂μ, ∀ v, L q v (ξ0 q,f0 q) = R q v (g0 q) := by
  obtain ⟨s,hs,hsae⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hgs : Tendsto (fun n => g (s n)) atTop (𝓝 g0) := hg.comp hs.tendsto_atTop
  obtain ⟨t,ht,htae⟩ := (tendstoInMeasure_of_tendsto_Lp hgs).exists_seq_tendsto_ae
  filter_upwards [hsae,htae,ae_all_iff.mpr hEq] with q hfq hgq he
  intro v
  have hX : Tendsto (fun n => ξ (s (t n)) q) atTop (𝓝 (ξ0 q)) :=
    (hξ q).comp (hs.tendsto_atTop.comp ht.tendsto_atTop)
  have hF : Tendsto (fun n => f (s (t n)) q) atTop (𝓝 (f0 q)) :=
    hfq.comp ht.tendsto_atTop
  have hI := ((hL q v).tendsto (ξ0 q,f0 q)).comp (hX.prodMk_nhds hF)
  have hII := ((hR q v).tendsto (g0 q)).comp hgq
  have hRel : (fun n => L q v (ξ (s (t n)) q,f (s (t n)) q)) =
      (fun n => R q v (g (s (t n)) q)) := funext fun n => he (s (t n)) v
  change Tendsto (fun n => R q v (g (s (t n)) q)) atTop (𝓝 (R q v (g0 q))) at hII
  rw [← hRel] at hII
  exact tendsto_nhds_unique hI hII

end ActualDerivativeJointLimit

section ActualExpDerivativeContinuity

/-- The real derivative of the genuine complex End exponential is jointly
continuous in its operator input and its directional argument. -/
private theorem originalEndExpRealD_isJointlyContinuous
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [IsScalarTower ℝ ℂ X] [CompleteSpace X] :
    let R := X →L[ℂ] X;
    Continuous (fun p : R × R => originalEndExpRealD p.1 p.2) := by
  let R := X →L[ℂ] X
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  let E := (NormedSpace.exp : R → R)
  have hE : ContDiff ℂ ∞ E :=
    (show AnalyticOnNhd ℂ E Set.univ from fun a _ => NormedSpace.exp_analytic a).contDiff
  have hRestrict (a : R) : fderiv ℝ E a = (fderiv ℂ E a).restrictScalars ℝ :=
    (((hE.differentiable (by simp)) a).hasFDerivAt.restrictScalars ℝ).fderiv
  have hEq : (fun p : R × R => originalEndExpRealD p.1 p.2) =
      (fun p : R × R => (fderiv ℂ E p.1) p.2) := by
    funext p
    change (fderiv ℝ E p.1) p.2 = _
    rw [hRestrict]
    rfl
  change Continuous (fun p : R × R => originalEndExpRealD p.1 p.2)
  rw [hEq]
  exact ((hE.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd

end ActualExpDerivativeContinuity

section ActualCoreFirstChain

universe u

/-- The literal rank-zero first jet evaluates the native covariant derivative
on the very same vector. -/
private theorem originalScalarJetOne_evaluatesNativeDerivative
    {P F : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : P → Type*} [∀ q, NormedAddCommGroup (W q)] [∀ q, InnerProductSpace ℝ (W q)]
    [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
    [ContMDiffVectorBundle ∞ F W (𝓡 4)]
    (g : SmoothMetric (n := 4) P) (A : CovariantDerivative (𝓡 4) F W)
    (T : CovariantSobolev.Tensor (n := 4) (V := W) 0)
    (q : P) (v : TangentSpace (𝓡 4) q) :
    CovariantSobolev.jetAt F g A T 1 q (fun _ => v) = A (fun x => T x 0) q v := by
  have hT (X : Fin 0 → CovariantSobolev.VectorField (n := 4) (M := P)) :
      (fun x => T x (fun j => X j x)) = fun x => T x 0 := by
    funext x
    exact congrArg (T x) (Subsingleton.elim _ _)
  simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
    CovariantSobolev.covariantStep,CovariantSobolev.tensorRank,hT,
    Finset.univ_eq_empty,Finset.sum_empty,sub_zero,FiberBundle.extend_apply_self]

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- At each actual smooth approximant the usual native End first tensor is the
Fréchet derivative at that same physical adjoint value and first tensor. -/
private theorem originalSmoothGaugeFirst_tensorIsItsActualExponentialChain :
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
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let DE := S.nativeEnd;
  ∀ (X : ASDAdjoint.CovariantTensor E 0) (hX : CovariantSobolev.SmoothTensor F X)
    (U : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) 0)
    (hU : CovariantSobolev.SmoothTensor B U),
    (∀ q : P, ASDAdjoint.FrobeniusEnd.toEnd (V q) (U q 0) =
      NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (X q 0))) →
    ∀ (q : P) (v : TangentSpace (𝓡 4) q),
      ASDAdjoint.FrobeniusEnd.toEnd (V q)
        (EndHigherCovariantJets.smoothEndJetTensor E H g A DE U hU 1 q (fun _ => v)) =
      originalEndExpRealD (ASDAdjoint.AdjointFiber.toEnd _ (X q 0))
        (ASDAdjoint.AdjointFiber.toEnd _
          (AdjointHigherCovariantJets.smoothJetTensor E J g A D X hX 1 q (fun _ => v))) := by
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
  let W := ASDWeightedGauge.EndFiber E
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let DE := S.nativeEnd
  intro X hX U hU hExp q v
  let σ : ASDAdjoint.Section E := fun x => X x 0
  let I (x : P) : ASDAdjoint.Fiber E x →L[ℝ] W x := (ASDAdjoint.adjointSubmodule (V x)).subtypeL
  let T : ASDWeightedGauge.EndSection E := fun x => I x (σ x)
  let UT : ASDWeightedGauge.EndSection E := fun x => U x 0
  have hσ : ASDAdjoint.SmoothSection E J σ :=
    OriginalASDDataToCoulombQuotient.original_smooth_scalar_tensor_section E J X hX
  have hT : ASDWeightedGauge.SmoothEndSection E H T := by
    apply originalEnd_sectionSmooth_of_itsActualRealHom S
    exact J.inclusion_smooth.comp hσ
  have hUT : ASDWeightedGauge.SmoothEndSection E H UT := by
    apply contMDiffOn_univ.mp
    apply ((EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H U).mp hU Set.univ isOpen_univ
      (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)).congr
    intro x _
    exact congrArg (fun d => (⟨x,U x d⟩ : TotalSpace B W)) (Subsingleton.elim _ _)
  have hExpT (x : P) : ASDAdjoint.FrobeniusEnd.toEnd (V x) (UT x) =
      NormedSpace.exp (ASDAdjoint.FrobeniusEnd.toEnd (V x) (T x)) := hExp x
  have hEnd := originalSmoothEndExp_derivativeIsActualReferenceChain S T UT hT hUT hExpT q v
  have hIncl := originalNativeEndCovariantDerivative_adjointValue S σ hσ hT q v
  have hURead :=
    congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A DE U hU 1 q) (fun _ => v)
  have hXRead :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D X hX 1 q) (fun _ => v)
  exact (congrArg (ASDAdjoint.FrobeniusEnd.toEnd (V q))
    (hURead.trans (originalScalarJetOne_evaluatesNativeDerivative g DE.val U q v))).trans
      (hEnd.trans (congrArg (originalEndExpRealD (ASDAdjoint.AdjointFiber.toEnd _ (X q 0)))
        (hIncl.trans (congrArg (ASDAdjoint.AdjointFiber.toEnd (V q))
          (originalScalarJetOne_evaluatesNativeDerivative g D.val X q v).symm |>.trans
            (congrArg (ASDAdjoint.AdjointFiber.toEnd (V q)) hXRead.symm)))))

end ActualCoreFirstChain


section ActualJointFirstWeakGauge
universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The B114 weak family of the admitted gauge has its literal first End
derivative, because the same smooth adjoint and End arrays converge together. -/
private theorem originalAdmittedGaugeFirst_hasItsLiteralWeakExponentialChain :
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
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let DE := S.nativeEnd;
  let μ := S.measure;
  let b := ASDDomains.coefficientBasis;
  let bF := EndPositiveJetLimitRecovery.standardEndBasis;
  let r := ASDDomains.coefficientDimension;
  let rE := ASDWeightedGauge.endCoefficientDimension;
  let R := CovariantSobolev.JetValue (n := 4) (r := r) 0 1;
  let RE := CovariantSobolev.JetValue (n := 4) (r := rE) 0 1;
  let read := fun q : P => CFCMetricReadout.originalTensorReadout (V := W) (p := 1) F g q b;
  ASDGeometry.MetricVolumeCondition G g μ →
  ∀ (m : ℕ) (hm : 0 < m) (u : ASDWeightedGauge.Gauge E H S.atlas g μ A DE m)
    (core : ℕ → ASDWeightedGauge.SmoothCore E H S.atlas g μ A DE m)
    (Xn : ℕ → ASDAdjoint.CovariantTensor E 0) (X : ASDAdjoint.CovariantTensor E 0)
    (hXn : ∀ n, CovariantSobolev.SmoothTensor F (Xn n))
    (T0 : ASDAdjoint.CovariantTensor E 1)
    (f : ℕ → Lp R 2 μ) (f0 : Lp R 2 μ),
    Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H S.atlas g μ A DE m (core n))
      atTop (𝓝 u.val) →
    (∀ n q, ((core n).val.map q).toContinuousLinearMap =
      NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (Xn n q 0))) →
    (∀ q, Tendsto (fun n => Xn n q 0) atTop (𝓝 (X q 0))) →
    Tendsto f atTop (𝓝 f0) →
    (∀ n, ∀ᵐ q ∂μ, f n q =
      read q (AdjointHigherCovariantJets.smoothJetTensor E J g A D (Xn n) (hXn n) 1 q)) →
    (∀ q, read q (T0 q) = f0 q) →
    ∃ L : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4) (r := rE) 0 (j.val+1)) 2 μ,
      ASDWeightedGauge.WeakJetRealization E H g μ A DE m u.val.1 u.val.2
        (EndPositiveJetLimitRecovery.recoveredJetFamily E H g μ bF u.val.1 L) ∧
      ∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q,
        ASDAdjoint.FrobeniusEnd.toEnd (V q)
          (EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ bF L (⟨0,hm⟩ : Fin m) q
            (fun _ => v)) =
        originalEndExpRealD (ASDAdjoint.AdjointFiber.toEnd _ (X q 0))
          (ASDAdjoint.AdjointFiber.toEnd _ (T0 q (fun _ => v))) := by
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
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let DE := S.nativeEnd
  let μ := S.measure
  let b := ASDDomains.coefficientBasis
  let bF := EndPositiveJetLimitRecovery.standardEndBasis
  let r := ASDDomains.coefficientDimension
  let rE := ASDWeightedGauge.endCoefficientDimension
  let R := CovariantSobolev.JetValue (n := 4) (r := r) 0 1
  let RE := CovariantSobolev.JetValue (n := 4) (r := rE) 0 1
  let read := fun q : P => CFCMetricReadout.originalTensorReadout (V := W) (p := 1) F g q b
  intro hμ m hm u core Xn X hXn T0 f f0 hCore hExp hξ hF hFn hF0
  let j : Fin m := ⟨0,hm⟩
  obtain ⟨L,hL,hWeak⟩ := originalGaugeCore_recoversItsSameWeakJets S hμ m u core hCore
  refine ⟨L,hWeak,?_⟩
  let enum (n : ℕ) : Lp RE 2 μ :=
    EndPositiveJetLimitRecovery.coreNativeLp E H S.atlas g μ A DE m rE bF (core n) j
  let enum0 : Lp RE 2 μ := L j
  have hG : Tendsto enum atTop (𝓝 enum0) := hL j
  choose I hLeft hRight using originalAdjointFirstCFC_hasContinuousLiteralInverse S
  let IE (q : P) := (EndTensorBorelInverse.pointInverse E H (p := 1) g bF q).toContinuousLinearMap
  let op (q : P) : W q → (V q →L[ℂ] V q) := ASDAdjoint.AdjointFiber.toEnd (V q)
  let out (q : P) := ASDAdjoint.FrobeniusEnd.toEnd (V q)
  let M (q : P) (v : TangentSpace (𝓡 4) q) (x : W q × R) :=
    originalEndExpRealD (op q x.1) (op q (I q x.2 (fun _ => v)))
  let N (q : P) (v : TangentSpace (𝓡 4) q) (y : RE) := out q (IE q y (fun _ => v))
  have hM (q : P) (v : TangentSpace (𝓡 4) q) : Continuous (M q v) := by
    let Q := V q →L[ℂ] V q
    have hOp : Continuous (op q) :=
      (ASDAdjoint.FrobeniusEnd.operatorEquiv (V q)).continuous.comp continuous_subtype_val
    have hX : Continuous (fun x : W q × R => op q x.1) := hOp.comp continuous_fst
    have hI : Continuous (fun x : W q × R => op q (I q x.2 (fun _ => v))) :=
      hOp.comp ((continuous_eval_const (fun _ : Fin 1 => v)).comp
        ((I q).continuous.comp continuous_snd))
    have hExp : Continuous (fun x : Q × Q => originalEndExpRealD x.1 x.2) :=
      @originalEndExpRealD_isJointlyContinuous (V q)
        (ASDSectors.FramedSU2Bundle.normedFiber E q) (inferInstanceAs (NormedSpace ℂ (V q)))
        (ASDSectors.FramedSU2Bundle.realNormedFiber E q)
        (ASDSectors.FramedSU2Bundle.scalarTower E q) (ASDAdjoint.fiberCompleteSpace E q)
    exact hExp.comp (hX.prodMk hI)
  have hN (q : P) (v : TangentSpace (𝓡 4) q) : Continuous (N q v) := by
    exact (ASDAdjoint.FrobeniusEnd.operatorEquiv (V q)).continuous.comp
      ((continuous_eval_const (fun _ : Fin 1 => v)).comp ((IE q).continuous))
  have hEq (n : ℕ) : ∀ᵐ q ∂μ, ∀ v, M q v (Xn n q 0,f n q) = N q v (enum n q) := by
    filter_upwards [hFn n,originalGaugeCore_pointInverseReadsItsNativeJet S m (core n) j] with q hj he
    intro v
    let U := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (core n).val)
    have hU := (core n).property.2.1
    have h1 : I q (f n q) = AdjointHigherCovariantJets.smoothJetTensor E J g A D (Xn n) (hXn n) 1 q :=
      (congrArg (I q) hj).trans (hLeft q _)
    have h2 : IE q (enum n q) = EndHigherCovariantJets.smoothEndJetTensor E H g A DE U hU 1 q := he
    have hChain :=
      originalSmoothGaugeFirst_tensorIsItsActualExponentialChain S (Xn n) (hXn n) U hU (hExp n) q v
    change originalEndExpRealD (op q (Xn n q 0)) (op q (I q (f n q) (fun _ => v))) =
      out q (IE q (enum n q) (fun _ => v))
    rw [h1,h2]
    exact hChain.symm
  have hResult := originalActualFirstDerivatives_passSamePointwiseLimit μ
    (fun n q => Xn n q 0) (fun q => X q 0) f f0 hF enum enum0 hG M N hM hN hξ hEq
  filter_upwards [hResult] with q hq
  intro v
  have h0 : I q (f0 q) = T0 q := (congrArg (I q) (hF0 q).symm).trans (hLeft q _)
  have h := (hq v).symm
  change out q (IE q (enum0 q) (fun _ => v)) =
    originalEndExpRealD (op q (X q 0)) (op q (I q (f0 q) (fun _ => v))) at h
  rw [h0] at h
  exact h

end ActualJointFirstWeakGauge


section DegreeOneFromTheSameOrderedOperatorFamily

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private scalarWord directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction

/-- Reading a singleton word from the original ordered strong operator
family gives exactly the corresponding physical first tensor direction. -/
private theorem originalSameOrderedPhysicalFamily_hasItsActualFirstOperatorSlots :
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
  4 ≤ S.order →
  ∀ (Xn : ℕ → T) (hXn : ∀ n, CovariantSobolev.SmoothTensor F (Xn n)) (M : ℝ),
    let frame := fun q : P => J.unitaryFrame q q (mem_baseSet_trivializationAt F W q);
    let read (s : List (Fin 4)) (n : ℕ) (q : P) :=
      ASDAdjoint.conjugateInFrame E q (frame q)
        (CovariantSobolev.jetAt F g D.val (Xn n) s.length q
          (directionMap (CovariantSobolev.metricFrame g q) (scalarWord s.get)));
    (∀ (s : List (Fin 4)) (e : ℕ), e ≤ 2 → (e = 0 → s.length+4 ≤ S.order+1) →
      (0 < e → 0 < s.length ∧ s.length+1 ≤ S.order+1) →
      ∃ (f : ℕ → Lp R (physicalProductExponent e) μ), CauchySeq f ∧
        (∀ n, ‖f n‖ ≤ M) ∧ ∀ n, (fun q => f n q) =ᵐ[μ] read s n) →
    ∀ d : Fin 1 → Fin 4, ∃ f : ℕ → Lp R 2 μ, CauchySeq f ∧
      ∀ n, (fun q => f n q) =ᵐ[μ] fun q =>
        ASDAdjoint.conjugateInFrame E q (frame q)
          (AdjointHigherCovariantJets.smoothJetTensor E J g A D (Xn n) (hXn n) 1 q
            (fun i => CovariantSobolev.metricFrame g q (d i))) := by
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
  let T := ASDAdjoint.CovariantTensor E 0
  intro hm Xn hXn M hRead d
  let s : List (Fin 4) := [d 0]
  have hLen : 0 < s.length ∧ s.length + 1 ≤ S.order + 1 := by
    change 0 < 1 ∧ 1 + 1 ≤ S.order + 1
    omega
  obtain ⟨f,hF,hBound,hRaw⟩ := hRead s 2 (by decide) (by omega) (fun _ => hLen)
  obtain ⟨f2,hF2,_,hRel⟩ := originalLpCauchy_relabelExponent physicalProductExponent_two f hF M hBound
  refine ⟨f2,hF2,fun n => (hRel n).trans ((hRaw n).trans (Eventually.of_forall fun q => ?_))⟩
  apply congrArg (ASDAdjoint.conjugateInFrame E q (J.unitaryFrame q q (mem_baseSet_trivializationAt F W q)))
  have hArgs (q : P) : directionMap (CovariantSobolev.metricFrame g q) (scalarWord s.get) =
      (fun i : Fin 1 => CovariantSobolev.metricFrame g q (d i)) := by
    funext i
    change Fin 1 at i
    rw [Subsingleton.elim i (0 : Fin 1)]
    rfl
  rw [hArgs]
  exact (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D (Xn n) (hXn n) 1 q)
    (fun i => CovariantSobolev.metricFrame g q (d i))).symm

end DegreeOneFromTheSameOrderedOperatorFamily

section ActualFirstArrayFromItsStrongOperatorReads
universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- Recover the original first CFC array from the strong first operator reads
of the very same physical approximants. -/
theorem originalSameFirstOperatorSlots_giveTheirActualCFCArray :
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
  let AdjMap := F →L[ℝ] F;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F W a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ (Xn : ℕ → T) (hXn : ∀ n, CovariantSobolev.SmoothTensor F (Xn n)),
    let DX (n : ℕ) := AdjointHigherCovariantJets.smoothJetTensor E J g A D (Xn n) (hXn n) 1;
    (∀ d : Fin 1 → Fin 4, ∃ f : ℕ → Lp R 2 μ, CauchySeq f ∧
      ∀ n, (fun q => f n q) =ᵐ[μ] fun q =>
        ASDAdjoint.conjugateInFrame E q
          (J.unitaryFrame q q (mem_baseSet_trivializationAt F W q))
          (DX n q (fun i => CovariantSobolev.metricFrame g q (d i)))) →
    ∃ (f : ℕ → Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 1) 2 μ) (f0 : Lp _ 2 μ),
      Tendsto f atTop (𝓝 f0) ∧ ∀ n, (fun q => f n q) =ᵐ[μ] fun q =>
        CFCMetricReadout.originalTensorReadout (V := W) (p := 1) F g q b (DX n q) := by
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
  let T := ASDAdjoint.CovariantTensor E 0
  intro hAdj hTan Xn hXn hOp
  let Z := EuclideanSpace ℝ (Fin r)
  let recovering := (originalModelCFCCoefficientEquiv r b).symm
  let direct := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  let inclusion : Z →L[ℝ] R := direct.comp recovering.toContinuousLinearMap
  have hOne (x y : F) (hxy : direct x = direct y) : x = y := by
    apply Subtype.ext
    exact (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective hxy
  have hInjective : Function.Injective inclusion := by
    intro p q hpq
    apply recovering.injective
    exact hOne _ _ hpq
  let e := (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).toLinearEquiv.restrictScalars ℝ
  letI : FiniteDimensional ℝ R := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  have hi : Function.Injective inclusion.toLinearMap := hInjective
  obtain ⟨linearRead,hLeft⟩ := inclusion.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let readZ : R →L[ℝ] Z := linearRead.toContinuousLinearMap
  have hComp (z : Z) : readZ (inclusion z) = z :=
    congrArg (fun f : Z →ₗ[ℝ] Z => f z) hLeft
  have hQ (q : P) (a : W q) : inclusion (CFCMetricReadout.originalFiberIsometry (V := W) F q b a) =
      ASDAdjoint.conjugateInFrame E q (J.unitaryFrame q q (mem_baseSet_trivializationAt F W q)) a := by
    let native := CovariantSobolev.fiberCoordinates F (V := W) q
    have hc := original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q a
    change direct (recovering (CFCMetricReadout.originalFiberIsometry (V := W) F q b a)) = _
    rw [hc]
    change direct (recovering ((originalModelCFCCoefficientEquiv r b) (native a))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact J.frame_conjugation q q (mem_baseSet_trivializationAt F W q) a
  apply originalActualAdjointFirstSlots_assemblePhysicalLp S hAdj hTan Xn hXn
  intro d
  obtain ⟨fs,hfs,hRead⟩ := hOp d
  let L := readZ.compLpL 2 μ
  refine ⟨fun n => L (fs n),L.uniformContinuous.comp_cauchySeq hfs,?_⟩
  intro n
  filter_upwards [readZ.coeFn_compLpL (fs n),hRead n] with q hq hr
  let t := AdjointHigherCovariantJets.smoothJetTensor E J g A D (Xn n) (hXn n) 1 q
    (fun i => CovariantSobolev.metricFrame g q (d i))
  calc
    _ = readZ (fs n q) := hq
    _ = readZ (inclusion (CFCMetricReadout.originalFiberIsometry (V := W) F q b t)) :=
      congrArg readZ (hr.trans (hQ q t).symm)
    _ = _ := hComp _

end ActualFirstArrayFromItsStrongOperatorReads


section ActualGaugePositiveSlotsOfTheSameExponentials
universe u

open scoped Nat
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private scalarWord directionMap pack_directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
open private Rank pack pack_cons from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

private theorem originalRankZeroPacking {C : Type*}
    (r0 : ∀ k, CovariantSobolev.tensorRank 0 k = k) (k : ℕ) (e : Fin k → C) :
    pack 0 k e (fun i => Fin.elim0 i) = fun i => e (Fin.cast (r0 k) i) := by
  induction k with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    have hE : Fin.cons (e 0) (fun i => e i.succ) = e := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    conv_lhs => rw [← hE,pack_cons,ih]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      congr 1
    · simp only [Fin.cons_succ]
      congr 1

/-- Every actual native positive jet of the same smooth physical
exponentials converges strongly in its original metric frame. -/
private theorem originalSameAdjointSmoothExp_hasItsPositiveL2Slots :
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
  let Gm := S.metricData.metric;
  let W := ASDAdjoint.Fiber E;
  let R := SU2Model →L[ℂ] SU2Model;
  let P0 := ASDAdjoint.CovariantTensor E 0;
  let g := S.metricData.metric;
  let μ := S.measure;
  let A := S.reference.val.val;
  let D := S.nativeEnd;
  letI : MeasurableSpace P := borel P;
  let S0 := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) 0;
  4 ≤ S.order →
  ∀ (Xn : ℕ → P0) (U : ℕ → S0),
    (∀ n, CovariantSobolev.SmoothTensor F (Xn n)) →
    (∀ n, CovariantSobolev.SmoothTensor B (U n)) →
    (∀ n q, ASDAdjoint.FrobeniusEnd.toEnd (V q) (U n q 0) =
      NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (Xn n q 0))) →
    let read (s : List (Fin 4)) (n : ℕ) (q : P) : R :=
      ASDAdjoint.conjugateInFrame E q
        (J.unitaryFrame q q (mem_baseSet_trivializationAt F W q))
        (CovariantSobolev.jetAt F g S.nativeAdjoint.val (Xn n) s.length q
          (directionMap (CovariantSobolev.metricFrame g q) (scalarWord s.get)));
    ∀ (M : ℝ), 0 ≤ M →
      (∀ (s : List (Fin 4)) (a : ℕ), a ≤ 2 → (a = 0 → s.length+4 ≤ S.order+1) →
        (0 < a → 0 < s.length ∧ s.length+1 ≤ S.order+1) →
        ∃ f : ℕ → Lp R (physicalProductExponent a) μ, CauchySeq f ∧ (∀ n, ‖f n‖ ≤ M) ∧
          ∀ n, (fun q => f n q) =ᵐ[μ] read s n) →
      ∀ (j : Fin S.order) (d : Fin (CovariantSobolev.tensorRank 0 (j.val+1)) → Fin 4),
        ∃ f : ℕ → Lp R 2 μ, CauchySeq f ∧ ∀ n, (fun q => f n q) =ᵐ[μ] fun q =>
          (J.unitaryFrame q q (mem_baseSet_trivializationAt F W q)).conjStarAlgEquiv
            (ASDAdjoint.FrobeniusEnd.toEnd (V q)
              (CovariantSobolev.jetAt B g D.val (U n) (j.val+1) q
                (fun i => CovariantSobolev.metricFrame g q (d i)))) := by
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
  let Gm := S.metricData.metric
  let W := ASDAdjoint.Fiber E
  let R := SU2Model →L[ℂ] SU2Model
  let P0 := ASDAdjoint.CovariantTensor E 0
  let g := S.metricData.metric
  let μ := S.measure
  let A := S.reference.val.val
  let D := S.nativeEnd
  letI : MeasurableSpace P := borel P
  intro hm Xn U hXn hU hExp M hM hRead j d
  let form (q : P) := J.unitaryFrame q q (mem_baseSet_trivializationAt F W q)
  have hRank (k : ℕ) : CovariantSobolev.tensorRank 0 k = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [CovariantSobolev.tensorRank,ih]
  let dd (i : Fin (j.val+1)) := d (Fin.cast (hRank (j.val+1)).symm i)
  let w := List.ofFn dd
  have hOrder : w.length = j.val+1 := by simp [w]
  let read (s : List (Fin 4)) (n : ℕ) (q : P) : R :=
    ASDAdjoint.conjugateInFrame E q (form q)
      (CovariantSobolev.jetAt F g S.nativeAdjoint.val (Xn n) s.length q
        (directionMap (CovariantSobolev.metricFrame g q) (scalarWord s.get)))
  let phys (n : ℕ) (q : P) : R := (form q).conjStarAlgEquiv
    (ASDAdjoint.FrobeniusEnd.toEnd (V q)
      (CovariantSobolev.jetAt B g D.val (U n) (j.val+1) q
        (fun i => CovariantSobolev.metricFrame g q (d i))))
  change ∃ f : ℕ → Lp R 2 μ, CauchySeq f ∧ ∀ n, (fun q => f n q) =ᵐ[μ] phys n
  refine originalPositiveOrderedSlot_isStrongL2 (μ := μ) S.order hm w
    (by rw [hOrder]; omega) (by rw [hOrder]; omega) M hM read hRead phys ?_
  intro n q
  let frame := CovariantSobolev.metricFrame g q
  let eval (k : ℕ) (e : Fin k → Fin 4) : R := (form q).conjStarAlgEquiv
    (ASDAdjoint.FrobeniusEnd.toEnd (V q)
      (CovariantSobolev.jetAt B g D.val (U n) k q (directionMap frame (scalarWord e))))
  have hArgs : directionMap frame (scalarWord dd) = fun i => frame (d i) := by
    have hPack : directionMap frame (scalarWord dd) = pack 0 (j.val+1)
        (fun i => frame (dd i)) (fun i => Fin.elim0 i) := by
      simp only [scalarWord,pack_directionMap,directionMap]
      congr 1
      exact Subsingleton.elim _ _
    rw [hPack,originalRankZeroPacking hRank]
    funext i
    simp [dd]
  have hCast : eval (j.val+1) dd = eval w.length w.get := by
    apply originalFinArguments_sameLengthRead eval hOrder.symm
    intro i
    simp only [w,List.get_ofFn,Fin.cast_cast,Fin.cast_refl,id_eq]
  have hPhys : eval w.length w.get = phys n q := by
    rw [← hCast]
    dsimp only [eval,phys]
    rw [hArgs]
  rw [← hPhys]
  exact originalAdjointExp_hasOrderedSumInItsActualFrame S (Xn n) (U n)
    (hXn n) (hU n) (hExp n) q w

end ActualGaugePositiveSlotsOfTheSameExponentials


section ActualContinuousPhysicalExponential
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The continuous physical representative exponentiates in the original
rank-two bundle, including its inverse as the negative exponential. -/
private theorem originalContinuousAdjointExponentiates :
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
  ∀ ξ : ASDAdjoint.Section E,
    Continuous (fun q : P => (⟨q,ξ q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) →
    ∃ u : ASDWeightedGauge.ContinuousGauge E,
      (∀ q : P, (u.map q).toContinuousLinearMap = NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (ξ q))) ∧
      (∀ q : P, (u.map q).symm.toContinuousLinearMap = NormedSpace.exp (-(ASDAdjoint.AdjointFiber.toEnd _ (ξ q)))) := by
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
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (V q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (V q)))
  letI : ∀ q : P, NormedAlgebra ℚ (V q →L[ℂ] V q) :=
    fun q => NormedAlgebra.restrictScalars ℚ ℂ _
  letI : ∀ q : P, NormedAlgebra ℚ (V q →L[ℝ] V q) :=
    fun q => NormedAlgebra.restrictScalars ℚ ℝ _
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let R := SU2Model →L[ℝ] SU2Model
  let Hom := fun q : P => V q →L[ℝ] V q
  intro ξ hξ
  let D := fun q : P => ASDAdjoint.AdjointFiber.toEnd _ (ξ q)
  let pos := fun q : P => NormedSpace.exp (D q)
  let neg := fun q : P => NormedSpace.exp (-D q)
  let map (q : P) : V q ≃L[ℂ] V q :=
    ContinuousLinearEquiv.equivOfInverse' (pos q) (neg q)
      (by
        change NormedSpace.exp (D q) * NormedSpace.exp (-D q) = 1
        rw [← NormedSpace.exp_add_of_commute (Commute.refl (D q)).neg_right,
          add_neg_cancel, NormedSpace.exp_zero])
      (by
        change NormedSpace.exp (-D q) * NormedSpace.exp (D q) = 1
        rw [← NormedSpace.exp_add_of_commute (Commute.refl (D q)).neg_left,
          neg_add_cancel, NormedSpace.exp_zero])
  have pres (q : P) :=
    actualAdjointExponential_preservesRankTwo
      ((EuclideanSpace.basisFun (Fin 2) ℂ).map
        (H.unitaryFrame q q (mem_baseSet_trivializationAt ASDWeightedGauge.EndModel
          (ASDWeightedGauge.EndFiber E) q)).symm) (ξ q) (E.bundle.determinant q.val).toAlternatingMap
  have hInc : Continuous (fun q : P => (⟨q,(D q).restrictScalars ℝ⟩ : TotalSpace R Hom)) :=
    J.inclusion_smooth.continuous.comp hξ
  have hPosHom := (originalNativeHomTotalExponential_continuous S 1).comp hInc
  have hNegHom := (originalNativeHomTotalExponential_continuous S (-1)).comp hInc
  have hPosHom' : Continuous (fun q : P => (⟨q,(pos q).restrictScalars ℝ⟩ : TotalSpace R Hom)) := by
    simpa only [pos,originalComplexExponential_restrictScalars,one_smul,Function.comp_def] using hPosHom
  have hNegHom' : Continuous (fun q : P => (⟨q,(neg q).restrictScalars ℝ⟩ : TotalSpace R Hom)) := by
    convert hNegHom using 1
    funext q
    apply congrArg (fun L : Hom q => (⟨q,L⟩ : TotalSpace R Hom))
    change (NormedSpace.exp (-D q)).restrictScalars ℝ =
      NormedSpace.exp ((-1 : ℝ) • (D q).restrictScalars ℝ)
    rw [originalComplexExponential_restrictScalars,ContinuousLinearMap.restrictScalars_neg]
    exact congrArg (fun L : Hom q => NormedSpace.exp L)
      (neg_one_smul ℝ ((D q).restrictScalars ℝ)).symm
  have hp : Continuous (π SU2Model V) := FiberBundle.continuous_proj _ _
  let u : ASDWeightedGauge.ContinuousGauge E :=
    { map := map
      hermitian := fun q v w => (pres q).1 v w
      determinant := fun q v w => by
        have h := (pres q).2 ![v,w]
        have hv : (fun i => pos q (![v,w] i)) = ![(map q) v,(map q) w] := by
          funext i
          fin_cases i <;> rfl
        rw [hv] at h
        exact h
      continuous := (hPosHom'.comp hp).clm_bundle_apply continuous_id
      inverse_continuous := (hNegHom'.comp hp).clm_bundle_apply continuous_id }
  exact ⟨u,fun _ => rfl,fun _ => rfl⟩

end ActualContinuousPhysicalExponential

section SameActualSmoothGaugeApproximation
universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- A full-axis smooth zero tensor induces the same full-axis smooth section
when evaluated on its unique empty list of tangent arguments. -/
private theorem originalOrbifoldZero_tensorGivesSameSection
    {G : Completion.Geometry disk} (E : FramedSU2Bundle.{u} disk G)
    (C : ASDAdjoint.OrbifoldChart E ν angle) :
    ∀ T : ASDAdjoint.CovariantTensor E 0, ASDAdjoint.OrbifoldSmoothTensorInChart E C 0 T →
      ASDAdjoint.OrbifoldSmoothInChart E C (fun q => T q 0) := by
  intro T h
  obtain ⟨f,hf,hLift,hDeck⟩ := h
  let P := continuousMultilinearCurryFin0 ℝ (Model 4) ASDAdjoint.AdjointModel
  refine ⟨fun z => P (f z),?_,?_,?_⟩
  · exact (P.toContinuousLinearEquiv.comp_contDiffOn_iff).2 hf
  · intro z
    have h := hLift z (0 : Fin 0 → Model 4)
    have he : (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart z ((0 : Fin 0 → Model 4) i)) = 0 :=
      Subsingleton.elim _ _
    simpa only [P,continuousMultilinearCurryFin0_apply,he] using h
  · intro k z hz
    have h := hDeck k z hz (0 : Fin 0 → Model 4)
    have he : (fun i : Fin 0 => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z ((0 : Fin 0 → Model 4) i)) = 0 :=
      Subsingleton.elim _ _
    simpa only [P,continuousMultilinearCurryFin0_apply,he] using h

end SameActualSmoothGaugeApproximation

section ActualSmoothGaugesHaveTheirSameSignedLimits
universe u

open scoped Nat
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

/-- The original smooth physical approximants have the same full-axis
exponentials, and both maps converge in the original gauge topology. -/
private theorem originalGaugeSmoothFamily_hasItsSameSignedLimits :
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
  let Gm := S.metricData.metric;
  let W := ASDAdjoint.Fiber E;
  let R := SU2Model →L[ℂ] SU2Model;
  let P0 := ASDAdjoint.CovariantTensor E 0;
  let g := S.metricData.metric;
  let μ := S.measure;
  let A := S.reference.val.val;
  let D := S.nativeEnd;
  ∀ (Xn : ℕ → P0) (X : P0),
    (∀ n, CovariantSobolev.SmoothTensor F (Xn n)) →
    (∀ n, ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (Xn n)) →
    Continuous (fun q => (⟨q,X q 0⟩ : TotalSpace F W)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q, ‖Xn n q 0-X q 0‖ < ε) →
    ∃ (sn : ℕ → ASDConfiguration.SmoothGauge E) (G : ASDWeightedGauge.ContinuousGauge E),
      (∀ n, ASDWeightedGauge.OrbifoldSmoothGauge E S.atlas (sn n)) ∧
      (∀ n, CovariantSobolev.SmoothTensor B (ASDWeightedGauge.gaugeTensor E
        (ASDWeightedGauge.ContinuousGauge.ofSmooth E (sn n)))) ∧
      (∀ n q, ((sn n).map q).toContinuousLinearMap =
        NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (Xn n q 0))) ∧
      (∀ q, (G.map q).toContinuousLinearMap =
        NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (X q 0))) ∧
      Tendsto (fun n => ASDWeightedGauge.ContinuousGauge.ofSmooth E (sn n)) atTop (𝓝 G) := by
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
  let Gm := S.metricData.metric
  let W := ASDAdjoint.Fiber E
  let R := SU2Model →L[ℂ] SU2Model
  let P0 := ASDAdjoint.CovariantTensor E 0
  let g := S.metricData.metric
  let μ := S.measure
  let A := S.reference.val.val
  let D := S.nativeEnd
  letI : ∀ q : P, NormedAlgebra ℚ (V q →L[ℂ] V q) := fun _ => NormedAlgebra.restrictScalars ℚ ℂ _
  intro Xn X hXn hOrb hX hUniform
  let ξn (n : ℕ) (q : P) := Xn n q 0
  let ξ (q : P) := X q 0
  have hξn (n : ℕ) : ASDAdjoint.SmoothSection E J (ξn n) :=
    OriginalASDDataToCoulombQuotient.original_smooth_scalar_tensor_section E J (Xn n) (hXn n)
  choose sn hs hSEnd using fun n => originalSmoothAdjointExponentiates S (ξn n) (hξn n)
  have hSmoothGauge (n : ℕ) : ASDWeightedGauge.OrbifoldSmoothGauge E S.atlas (sn n) := by
    intro s
    exact originalSmoothAdjointExponentiates_inItsOriginalOrbifoldChart E (S.atlas.charts s) (ξn n)
      (sn n) (originalOrbifoldZero_tensorGivesSameSection E (S.atlas.charts s) (Xn n) (hOrb n s)) (hs n)
  let U (n : ℕ) := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (sn n))
  have hU (n : ℕ) : CovariantSobolev.SmoothTensor B (U n) :=
    originalSmoothGaugeEnd_isItsSmoothCoreTensor S (sn n) (hSEnd n)
  obtain ⟨g,hg,hgInv⟩ := originalContinuousAdjointExponentiates S ξ hX
  have hsnInv (n : ℕ) (q : P) : ((sn n).map q).symm.toContinuousLinearMap =
      NormedSpace.exp (-ASDAdjoint.AdjointFiber.toEnd _ (ξn n q)) := by
    let Dq := ASDAdjoint.AdjointFiber.toEnd (V q) (ξn n q)
    let Pq := ((sn n).map q).toContinuousLinearMap
    let Nq := ((sn n).map q).symm.toContinuousLinearMap
    have hπ : Pq = NormedSpace.exp Dq := hs n q
    have hT : Nq*Pq = 1 := by
      apply ContinuousLinearMap.ext
      intro z
      exact ((sn n).map q).symm_apply_apply z
    have hI : Pq * NormedSpace.exp (-Dq) = 1 := by
      rw [hπ, ← NormedSpace.exp_add_of_commute (Commute.refl Dq).neg_right,
        add_neg_cancel, NormedSpace.exp_zero]
    change Nq = NormedSpace.exp (-Dq)
    calc
      _ = Nq * 1 := (mul_one _).symm
      _ = Nq * (Pq * NormedSpace.exp (-Dq)) := by rw [hI]
      _ = _ := by rw [← mul_assoc,hT,one_mul]
  have hMaps := originalGaugeExp_bothActualCompactOpenLimits S ξn ξ hX hUniform
    (fun n => ASDWeightedGauge.ContinuousGauge.ofSmooth E (sn n)) g hs hg hsnInv hgInv
  exact ⟨sn,g,hSmoothGauge,hU,hs,hg,hMaps⟩

end ActualSmoothGaugesHaveTheirSameSignedLimits


section ActualGaugeFromItsSameApproximation
universe u

open scoped Nat
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

open private scalarWord directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
open private pack_zero from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

/-- The literal exponential of the physical section is represented by the
same smooth approximants and belongs to the original gauge graph. -/
private theorem originalGauge_isAdmittedFromItsSamePhysicalApproximation :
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
  let Gm := S.metricData.metric;
  let W := ASDAdjoint.Fiber E;
  let R := SU2Model →L[ℂ] SU2Model;
  let P0 := ASDAdjoint.CovariantTensor E 0;
  let g := S.metricData.metric;
  let μ := S.measure;
  let A := S.reference.val.val;
  let D := S.nativeEnd;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A D S.order;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P (B →L[ℝ] B) (borel P) (borel (B →L[ℝ] B))
    (fun q => ((trivializationAt B (ASDWeightedGauge.EndFiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt B (ASDWeightedGauge.EndFiber E) a).symmL ℝ q))) →
  4 ≤ S.order →
  ∀ (Xn : ℕ → P0) (X : P0),
    (∀ n, CovariantSobolev.SmoothTensor F (Xn n)) →
    (∀ n, ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (Xn n)) →
    Continuous (fun q => (⟨q,X q 0⟩ : TotalSpace F W)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q, ‖Xn n q 0-X q 0‖ < ε) →
    let read (s : List (Fin 4)) (n : ℕ) (q : P) : R :=
      ASDAdjoint.conjugateInFrame E q
        (J.unitaryFrame q q (mem_baseSet_trivializationAt F W q))
        (CovariantSobolev.jetAt F g S.nativeAdjoint.val (Xn n) s.length q
          (directionMap (CovariantSobolev.metricFrame g q) (scalarWord s.get)));
    ∀ (M : ℝ), 0 ≤ M →
      (∀ (s : List (Fin 4)) (a : ℕ), a ≤ 2 → (a = 0 → s.length+4 ≤ S.order+1) →
        (0 < a → 0 < s.length ∧ s.length+1 ≤ S.order+1) →
        ∃ f : ℕ → Lp R (physicalProductExponent a) μ, CauchySeq f ∧ (∀ n, ‖f n‖ ≤ M) ∧
          ∀ n, (fun q => f n q) =ᵐ[μ] read s n) →
      ∃ (u : S.Gauge) (v : ℕ → core),
        (∀ q, (u.val.1.map q).toContinuousLinearMap =
          NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (X q 0))) ∧
        (∀ n q, ((v n).val.map q).toContinuousLinearMap =
          NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (Xn n q 0))) ∧
        Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H S.atlas g μ A D S.order (v n))
          atTop (𝓝 u.val) := by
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
  let W := ASDAdjoint.Fiber E
  let R := SU2Model →L[ℂ] SU2Model
  let μ := S.measure
  let A := S.reference.val.val
  let D := S.nativeEnd
  letI : MeasurableSpace P := borel P
  letI : ∀ q : P, NormedAlgebra ℚ (V q →L[ℂ] V q) := fun _ => NormedAlgebra.restrictScalars ℚ ℂ _
  intro hTan hEnd hm Xn X hXn hOrb hX hUniform M hM hRead
  obtain ⟨sn,g,hSmoothGauge,hU,hs,hg,hMaps⟩ :=
    originalGaugeSmoothFamily_hasItsSameSignedLimits S Xn X hXn hOrb hX hUniform
  let U (n : ℕ) := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (sn n))
  let form (q : P) := J.unitaryFrame q q (mem_baseSet_trivializationAt F W q)
  have slots := originalSameAdjointSmoothExp_hasItsPositiveL2Slots S hm Xn U hXn hU hs M hM hRead
  obtain ⟨u,v,hu,hv,hTendsto⟩ :=
    originalGauge_admittedByItsActualPositiveSlots S hTan hEnd sn g form hSmoothGauge hU hMaps slots
  refine ⟨u,v,?_,?_,hTendsto⟩
  · intro q
    rw [hu]
    exact hg q
  · intro n q
    rw [hv n]
    exact hs n q

end ActualGaugeFromItsSameApproximation

run_cmd Lean.logInfo "B1527:STRICT_SPLIT_9861_EOF:NOT_PASS"
end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice
