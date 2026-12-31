import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCutSuppliesTheSameOrdinaryOrbitTest
import KnotHolonomy.ProofExecution20261113.OriginalASingleSmoothHighExponentialActsSimultaneouslyAtEveryOriginalPoint
import KnotHolonomy.ProofExecution20261113.OriginalOneFixedGaugeExtendsEachPhysicalHighPair
import KnotHolonomy.ProofExecution20261113.OriginalOneCommonGaugeSuppliesTheExponentialAndProperReturn
import KnotHolonomy.ProofExecution20261113.OriginalTheActualHighSliceRecoversEveryArrowAndSign
import KnotHolonomy.ProofExecution20261113.OriginalTheOneOriginReturnFactorsTheWholeAdmissibleAction
import KnotHolonomy.ProofExecution20261113.OriginalOneActualGreenActionRetainsItsHighPhysicalRows
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePerturbedPlaneLiesInTheZeroTimeSlice
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTwoEndsUseOnlyTheSelectedConstantWeight
import KnotHolonomy.ProofExecution20261113.OriginalTheActualWeightAndTheSameHighZeroSetHaveCompactQuotient
import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheSignedRowsBeforeCuttingAreNeeded
import KnotHolonomy.ProofExecution20261113.OriginalOneActualDiagonalFeedsEverySlowerOriginalWeight
import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
import KnotHolonomy.ProofExecution20261113.OriginalEveryReducibleHighZeroReturnsToTheSameActualOrbit
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSurgeryDeterminesTheRemainingRows
import KnotHolonomy.ProofExecution20261113.OriginalOneFreeRepresentativeProtectsEveryOrdinaryWindow
import KnotHolonomy.ProofExecution20261113.OriginalCuttingLastKeepsTheSameProjectedZerosAndRegularArc
import KnotHolonomy.ProofExecution20261113.OriginalIntegerCompatibilityAlreadySuppliesBothActualEndGaps

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1510000000

open Topology TopologicalSpace
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open scoped Topology ContDiff Manifold BigOperators Classical
set_option linter.style.haveILetI false
open OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry
open Pro002V004.OriginalActualCutoffLocalSlot
open OriginalASDSelectedSourceUsesItsActualFrames
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open ASDSectors WithLp
open scoped InnerProductSpace
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open scoped NNReal Pointwise
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDPhysicalSmallGaugeAndCoulombSlice OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open CovariantSobolev
open scoped Bundle

open OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
open scoped MeasureTheory
open OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open OriginalOnePhysicalCutSuppliesTheSameOrdinaryOrbitTest
open OriginalASingleSmoothHighExponentialActsSimultaneouslyAtEveryOriginalPoint
open OriginalOneFixedGaugeExtendsEachPhysicalHighPair
open OriginalOneCommonGaugeSuppliesTheExponentialAndProperReturn
open OriginalTheActualHighSliceRecoversEveryArrowAndSign
open OriginalTheOneOriginReturnFactorsTheWholeAdmissibleAction
open OriginalOneActualGreenActionRetainsItsHighPhysicalRows
open OriginalTheSamePerturbedPlaneLiesInTheZeroTimeSlice
open OriginalTheSameTwoEndsUseOnlyTheSelectedConstantWeight
open OriginalTheActualWeightAndTheSameHighZeroSetHaveCompactQuotient
open OriginalOnlyTheSignedRowsBeforeCuttingAreNeeded
open OriginalOneActualDiagonalFeedsEverySlowerOriginalWeight
open OriginalEveryReducibleHighZeroReturnsToTheSameActualOrbit
open OriginalTheSamePhysicalSurgeryDeterminesTheRemainingRows
open OriginalOneFreeRepresentativeProtectsEveryOrdinaryWindow
open OriginalCuttingLastKeepsTheSameProjectedZerosAndRegularArc
open private extract_affine_blocks from
  KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative
open private weightedSectorJet from
  KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
open private smaller_threshold from KnotHolonomy.ProofExecution20261113.OriginalOneActualGreenActionRetainsItsHighPhysicalRows
open private the_actual_signs_and_the_slice_arrows_are_equalities_of_whole_maps from KnotHolonomy.ProofExecution20261113.OriginalTheActualHighSliceRecoversEveryArrowAndSign
open private every_noncentral_old_label_is_the_origin from KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSurgeryDeterminesTheRemainingRows
open private ambient_and_old_labels the_same_small_slice from KnotHolonomy.ProofExecution20261113.OriginalOneFreeRepresentativeProtectsEveryOrdinaryWindow
open private original_b2238_regions_supply_their_actual_uncut_b2481_reads from KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalOneIndexThresholdRulesOutThatOrderFourBranch

private theorem unpack_pair.{v₁, v₂} {X : Type v₁} {Y : Type v₂}
    {R : X → Y → Prop} {G : Prop} (h : ∃ x y, R x y) (k : ∀ x y, R x y → G) : G :=
  Exists.elim h fun x hx => Exists.elim hx (k x)

private theorem unpack_triple.{v₁, v₂, v₃} {X : Type v₁} {Y : Type v₂} {Z : Type v₃}
    {R : X → Y → Z → Prop} {G : Prop}
    (h : ∃ x y z, R x y z) (k : ∀ x y z, R x y z → G) : G :=
  Exists.elim h fun x hx => unpack_pair hx (k x)

private theorem with_three {A B C Tail Goal : Prop} (h : A ∧ B ∧ C ∧ Tail)
    (k : A → B → C → Tail → Goal) : Goal :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem after_three {A B C Tail : Prop} (h : A ∧ B ∧ C ∧ Tail) : Tail :=
  h.2.2.2

private theorem with_four {A B C D Tail Goal : Prop} (h : A ∧ B ∧ C ∧ D ∧ Tail)
    (k : A → B → C → D → Tail → Goal) : Goal :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

private theorem with_six {A B C D E F Tail Goal : Prop} (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ Tail)
    (k : A → B → C → D → E → F → Tail → Goal) : Goal :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2

private theorem below_common_threshold {l C' r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (h : 1 / r ≤ C') (hc : 8 * l * C' < 1) :
    l < r := by
  have hdiv : 8 * l * (1 / r) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) hc
  rw [← mul_div_assoc, mul_one] at hdiv
  have hsmall := (div_lt_iff₀ hr).mp hdiv
  linarith

-- Form the operator exponential with the same normed-space instances as the affine blocks.
private abbrev high_action
    {W X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)) (ξ : W) (x : X) : X :=
  (NormedSpace.exp (H ξ) (x, 1)).1

private theorem high_action_continuous
    {W X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X)
    (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ))
    (hH : ∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) (x : X) :
    Continuous (fun ξ => high_action H ξ x) := by
  obtain ⟨E,b,hE,hb,_,_,ha,_⟩ := extract_affine_blocks d B H hH
  have h : (fun ξ => high_action H ξ x) = fun ξ => E ξ x + b ξ :=
    funext (fun ξ => ha ξ x)
  rw [h]
  exact ((hE.clm_apply contDiff_const).add hb).continuous

private theorem with_two {A B Tail Goal : Prop} (h : A ∧ B ∧ Tail)
    (k : A → B → Tail → Goal) : Goal :=
  k h.1 h.2.1 h.2.2

private theorem with_five {A B C D E Tail Goal : Prop} (h : A ∧ B ∧ C ∧ D ∧ E ∧ Tail)
    (k : A → B → C → D → E → Tail → Goal) : Goal :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

-- Keep the affine return on abstract complete spaces until the radius is fixed.
private theorem return_at_half_radius :
    ∀ (W X Z : Type) (Y : Type)
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let a := high_action H
    ∀ (q : Y →L[ℝ] Z) (Λ : Z →L[ℝ] ℝ) (T Tcorr : X →L[ℝ] Y)
      (e : W ≃L[ℝ] Λ.ker),
    Tcorr.range = (Λ.comp q).ker →
    (∀ x, q (Tcorr x) = q (T x)) →
    (∀ p, q (T (d p)) = -(e p).val) →
    ∀ (Ad : (X → X) → Prop) (ρ : ℂ → X →L[ℝ] X) (rot : ℝ → X →L[ℝ] X),
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ ξ, Ad (a ξ)) → (∀ w : ℂ, ‖w‖ = 1 → ∃ r : ℝ, ρ w = rot r) →
    ∀ ε : ℝ, 0 < ε →
    (∀ x y, ‖x‖ + ‖y‖ ≤ ε → q (T x) = 0 → q (T y) = 0 →
      ∀ F, Ad F → F x = y → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X)) →
    (∀ ξ z, a (-ξ) (a ξ z) = z) ∧
    ContDiff ℝ ∞ (fun p : W × X => a p.1 p.2) ∧
    ∃ (c : X → W) (O : Set X),
      IsOpen O ∧ 0 ∈ O ∧ ContDiffOn ℝ ∞ c O ∧
      let ret := fun z => a (c z) z
      ret 0 = 0 ∧ ContDiffOn ℝ ∞ ret O ∧
      (∀ z ∈ O, q (T (ret z)) = 0 ∧ (q (T z) = 0 → ret z = z)) ∧
      (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
        ∀ K : X → X, Ad K → K 0 = v → ∀ b : X, ∃ r : ℝ, b = rot r (a ξ (K b))) ∧
        let D := {x | x ∈ Metric.closedBall (0:X) (ε/2) ∧ q (T x) = 0}
        ∀ F, Ad F → ∀ x ∈ D, F x ∈ D → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X) := by
  intro W X Z Y _ _ _ _ _ _ _ _ _ _ _ d B H hH a q Λ T Tcorr e hrange hcol hd
    Ad ρ rot hcomp hinv ha hρ ε hε hs
  have h := the_one_origin_return_factors_the_whole_admissible_action
    W X Z Y d B H hH q Λ T Tcorr e hrange hcol hd Ad ρ rot hcomp hinv ha hρ ε hε hs
  refine with_four h fun _ hrev hsm _ hdata =>
    unpack_triple hdata fun _ c O hrows =>
    with_four hrows fun _ _ _ _ hwindow =>
    with_three hwindow fun hO hO0 hc hret =>
    with_six hret fun hr heq _ hr0 _ _ hfac =>
    ⟨hrev,hsm,c,O,hO,hO0,hc,hr0,hr,
      (fun z hz => ⟨(heq z hz).1,fun hzero => ((heq z hz).2 hzero).2⟩),
      hfac.2.1,hfac.2.2 (ε/2) le_rfl⟩

section
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
attribute [local instance high] actualBothScalarGaugeBorel158
attribute [local instance high] KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows.actualBothEndOperatorTopology158

-- The gauge, quotient and cut depend only on S and the rows at that weight.
-- Keeping S abstract prevents expansion of the entire selection in this proof.
private theorem close_at_selected_weight :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{0} disk ν omega),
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  Measured S → S.OriginalDomainGaugeAdmissionOutput →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    let NativeX := originalNativeSobolevSubmodule S;
      let enc (p k : ℕ) (x : NativeX p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val, (Set.ext_iff.mp
          (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k) x.val).mp x.property⟩;
      let Phys := fun (p k : ℕ) (x : NativeX p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let m := S.order;
        let X := NativeX 1 m;
        ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
              (ASDAdjoint.addToConnection E Aref β))
          (jEnd : Tensor 0), SmoothTensor ad jEnd → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 jEnd →
          (∀ p : P, ‖jEnd p 0‖ = 1) → ∀ aH : X, Phys 1 m aH β →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let Rend := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let cutoff := fun (e : Bool) (q : P) => @ite ℝ (q ∈ Rend e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => cutoff true q • jEnd q;
  ∀ (_hcR : SmoothTensor ad cR)
    (dA : (NativeX 0 (m+1) × ℝ) →L[ℝ] X)
    (bracket : (NativeX 0 (m+1) × ℝ) →L[ℝ] X →L[ℝ] X)
    (H : (NativeX 0 (m+1) × ℝ) →L[ℝ] ((X × ℝ) →L[ℝ] (X × ℝ))),
    (∀ (u : Core 0 (m+1)) (x : NativeX 0 (m+1)), x.val = coreJet 0 (m+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, Phys 1 m (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : NativeX 0 (m+1) × ℝ) (a : X) (x : Tensor 0) (y : Tensor 1),
      Phys 0 (m+1) z.1 (x - z.2 • cR) → Phys 1 m a y →
      ∃ b : Tensor 1, Phys 1 m (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1);
    ∀ incl : X → S.Configuration, Continuous incl → Function.Injective incl →
      (∀ (a : X) (t : Tensor 1), Phys 1 m a t → read (incl a) (β+t)) →
    IsClosed {p : S.Configuration × S.Configuration | S.Equivalent p.1 p.2} →
    ActualFlatNormalConvention S → S.UnperturbedPDEAdmissionOutput →
    S.EndWeightConditions (fun _ => True) →
    ∀ (_q₀ : P) (a₀ : S.Solution), read a₀.val β → read (incl 0) β →
    let PhysOne := fun (x : X) (t : Tensor 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m (fun _ => 1) (enc 1 m x) t;
    (∀ x t, PhysOne x t → read (incl x) (fun p => β p + S.weight p • t p)) →
    let Y₁ := ASDLinearization.TargetSpace μ 1;
    ∀ (TY : Submodule ℝ Y₁), (TY : Set Y₁) = ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref 1 →
    ∀ IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ ≃L[ℝ] TY,
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
  let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.reference S.nativeEnd;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
    let Hread := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    ∀ (Aall : Y →L[ℝ] Hread)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Hread, (fun p : P => (WithLp.toLp 2
        ((WithLp.ofLp (IY f : Y₁)).1 0 p,(WithLp.ofLp (IY f : Y₁)).2 0 p) : NativePointRows)) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
      Function.Injective Aall →
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    let W := ↥(originalNativeSobolevSubmodule S 0 (S.order + 1)) × ℝ;
    ∀ (δ : ℂ → S.Gauge) (ρ : ℂ → X →L[ℝ] X),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : S.bundle.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (jEnd q 0) s) ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ z, inter (δ w) (incl z) (incl (ρ w z)))) →
    let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩;
    let R₁ := ρ w₀;
    let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁);
    let J₁ := R₁.comp P₁;
    (∀ z, R₁ (R₁ (R₁ (R₁ z))) = z) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ z,
      ρ w z = z - P₁ z + (w*w).re • P₁ z + (w*w).im • J₁ z) →
  ∀ (B : X →L[ℝ] X →L[ℝ] Y)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P₁ a = 0 ∧ p = (-B a (J₁ z), B a (P₁ z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
    (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = S.weight q • (u - v)) →

    (∀ x z, B x z = B z x) →
    ∀ (T Tcorr : X →L[ℝ] Y) (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ)
      (Daug : WithLp 2 (X × ℝ) →L[ℝ] Y),
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref m S.weight β X Y T →
    (∀ y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ p z, q (B p z) = 0) →
    IsCompactOperator (L : WithLp 2 (X × ℝ) → Y) →
    (∀ v, Λ (q ((Daug + L) v)) = 0 → (ofLp v).2 = 0) →
    (∀ v, q (L v) = 0) →
    (∀ x, Tcorr x = T x + L (toLp 2 (x, (0 : ℝ)))) →
    Tcorr.range = (Λ.comp q).ker →
    Module.finrank ℝ Tcorr.ker = 2 →
    (∀ x, Tcorr x = 0 → P₁ x = x ∧ Tcorr (J₁ x) = 0) →
    (∀ x, R₁ (R₁ x) = x → R₁ x = x) →
    (∀ x, J₁ (P₁ x) = J₁ x) → (∀ x, J₁ (J₁ x) = -P₁ x) →
    Continuous (fun p : Circle × X => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    ∀ (Zg : Type) [AddCommGroup Zg] [Module ℝ Zg]
      (ι : Y →ₗ[ℝ] Zg) (Uturn : Zg →ₗ[ℝ] Zg), Function.Injective ι →
    (∀ x, ι (T (R₁ x)) = Uturn (ι (T x))) →
    (∀ x z, ι (B (R₁ x) (R₁ z)) = Uturn (ι (B x z))) →
    let V₁ := WithLp 2 (X × ℝ);
    let Q := (1 / 2 : ℝ) • ((LinearMap.id : Zg →ₗ[ℝ] Zg) - Uturn.comp Uturn);
    ∀ (P' J' : V₁ →L[ℝ] V₁),
      (∀ v, P' v = toLp 2 (P₁ (ofLp v).1, 0)) →
      (∀ v, J' v = toLp 2 (J₁ (ofLp v).1, 0)) →
      (∀ v, P' v = 0 → L v = 0) →
      (∀ v, ι (L (P' v)) = Q (ι (L v))) →
      (∀ v, ι (L (J' v)) = Uturn (Q (ι (L v)))) →
    ((∀ v, Λ v = 0 ↔ ∃ x, q (T x) = v) →
      ∃ E₀ : W ≃L[ℝ] Λ.ker, ∀ w, q (T (dA w)) = -(E₀ w).val) →
    ∀ ε : ℝ, 0 < ε →
    (∀ x y : X, ‖x‖ + ‖y‖ ≤ ε → q (T x) = 0 → q (T y) = 0 →
      ∀ u, inter u (incl x) (incl y) → ∃ w : ℂ, ‖w‖ = 1 ∧ u = δ w) →
    (∀ (x : X) (s : S.Solution), s.val = incl x →
      S.Reducible s.val → S.Equivalent a₀.val s.val) →
    let Z := {x : X | (WithLp.ofLp (T x + (1/2:ℝ) • B x x).val).2 = 0};
    (∀ x ∈ Z, ∃ s : S.Solution, s.val = incl x) →
    (∀ x ∈ Z, ∀ y, S.Equivalent (incl x) (incl y) → y ∈ Z) →
    CompactSpace (Quot (fun x y : ↥Z => S.Equivalent (incl x.val) (incl y.val))) →
    False := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  intro E J g Aref Dref μ ad Tan hG hMS hDom hreg
    Tensor Core coreJet NativeX enc Phys m X β DA j hsmj hOrbj hj0 aH' hWeighted
    endMap height domain Rend cutoff cR hcR dA bracket H hGrad hBracket hH read
    incl hcont hinj hPhys hclosed hnormal hpde hEnd q₀ a₀ hRep hzero PhysOne hread
    Y₁ TY hTY IY inter central Y hY V Hread Aall targetFrame hframe hinjA hslot
    W δ ρ hδall w₀ R₁ P₁ J₁ hfour hρ B Lc pairs hpairs hspan hpair hsym
    T Tcorr q Λ Daug hT hq hqB hLc hlast hqL hcorr hrange hdim hstable
    hfix hjp hjj hρc hρmul Zg _ _ ι Uturn hi hturnT hturnB V₁ Q
    P' J' hP' hJ' hkill hLP hLJ hE ε hε hsmall hred Z hSol hsat hcompactZ
  have hX := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S
  let _ : CompleteSpace ↥X := hT.2.2.1.isComplete.completeSpace_coe
  let _ : CompleteSpace ↥Y := hT.2.2.2.1.isComplete.completeSpace_coe
  let _ : CompleteSpace ↥V :=
    Submodule.topologicalClosure.completeSpace (originalCoreJetRangeSubmodule S 0 (m-1))
  let _ : CompleteSpace ↥(NativeX 0 (m+1)) :=
    Submodule.topologicalClosure.completeSpace (originalCoreJetRangeSubmodule S 0 (m+1))
  let _ : CompleteSpace W := inferInstanceAs (CompleteSpace (↥(NativeX 0 (m+1)) × ℝ))
  let arr := fun (u : S.Gauge) (x y : X) => inter u (incl x) (incl y)
  let Ad := fun F : X → X => ∃ u, ∀ x, arr u x (F x)
  let free := fun x : X => ∀ u, arr u x x → central u
  have hδpair (w : ℂ) (hw : ‖w‖ = 1) := (hδall w hw).2
  have hrhoAd (w : ℂ) (hw : ‖w‖ = 1) : Ad (ρ w) :=
    ⟨δ w,(hδpair w hw).2⟩
  -- The restrictions are full affine maps. The exponential is the same H as above.
  have hfixedGauge :=
    one_fixed_gauge_extends_each_physical_high_pair S hG
      (fun p => (hMS.1 p).2.2.2) (fun p => (hMS.1 p).1) hMS.2
      hDom q₀ (NativeX 1 m) (hX 1 m) β incl hinj hPhys
  refine Exists.elim hfixedGauge fun Uact hactions =>
    with_six hactions fun hbound _ hid hcomp hinv horb hallMaps => ?_
  have hfull := hallMaps.2
  have haff (F : X → X) (hF : Ad F) :
      ∃ U : X →ₗ[ℝ] X, ∀ x z, F (x+z) = F x + U z := by
    obtain ⟨u,_,hf,_⟩ := hfull F hF
    exact ⟨(Uact u).toContinuousLinearMap.toLinearMap,hf⟩
  have hsm (F : X → X) (hF : Ad F) := (hfull F hF).choose_spec.2.2.2
  let act : W → X → X := high_action (W := W) (X := X) H
  have hactcont (x : X) : Continuous (fun ξ => incl (act ξ x)) :=
    hcont.comp (high_action_continuous (W := W) (X := X) dA bracket H hH x)
  have hDense :=
    (a_single_smooth_high_exponential_acts_simultaneously_at_every_original_point
      S hG hMS hreg NativeX hX β DA j hsmj hOrbj hj0 aH' hWeighted
        hcR dA bracket H hGrad hBracket hH incl hPhys).2
  have hcommon :=
    one_common_gauge_supplies_the_exponential_and_proper_return
      S hG hMS X incl hcont W act hactcont hDense
  have ha : ∀ ξ : W, Ad (act ξ) := hcommon.1
  have hproper := hcommon.2 hDom hclosed Uact hbound hinv horb hfull
  have hcl := hproper.2.1
  have hseq' := hproper.2.2
  let rot := fun r : ℝ =>
    ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P₁ + Real.sin (2 * r) • J₁
  have hrotation :=
    the_actual_signs_and_the_slice_arrows_are_equalities_of_whole_maps
      S hG hDom X incl δ ρ (fun p => j p 0) hδall P₁ J₁ hρ hinj
  refine with_three hrotation fun hrot hrotρ hfree _ => ?_

  -- The Fredholm test uses the signed Daug+Lc row. No sign is chosen for dA.
  have hsurgery :=
    the_original_surgery_data_already_determine_the_other_rows S hG hnormal hMS hpde
      hEnd q₀ a₀ β hRep incl hcont hinj hzero hread TY hTY IY targetFrame hframe
      Y Aall B hinjA hslot hpair hsym T Tcorr q Λ Lc Daug hT hq hqB hLc hlast hqL
      hcorr hrange hdim hid hcomp hinv
  refine with_five hsurgery fun hFred hidx hBc hcol hker hscalarRows =>
    unpack_triple hscalarRows fun y σ π₁ hyRows =>
    with_four hyRows fun hy hσ _ hπ huniqRows =>
    with_four huniqRows fun _ _ _ hproj hlinear =>
    Exists.elim hlinear fun A hArows =>
    with_four hArows fun hI hA hAi hf hcarry => ?_
  refine Exists.elim (hE hker) fun E₀ hd => ?_
  have hzeroZ : (0:X) ∈ Z := by
    change (WithLp.ofLp (T 0 + (1/2:ℝ) • B 0 0).val).2 = 0
    simp
  have hEq := (the_original_weak_gauge_composes_and_inverts_any_pair_of_arrows_simultaneously
      S hG (fun p => (hMS.1 p).2.2.2) hDom).1
  have horigin :=
    every_noncentral_old_label_is_the_origin S hG hDom incl hinj hEq δ ρ
      hδpair Z hzeroZ hSol a₀ hred
  refine with_two horigin fun huniq _ hred0 => ?_
  let Rel := fun x y : X => S.Equivalent (incl x) (incl y)
  let proj : X → Quot Rel := Quot.mk Rel
  let f₀ := fun x => (T - σ.comp (q.comp T)) x + (1/2:ℝ) • B x x
  let Old := proj '' Z
  have hlabelsData :=
    ambient_and_old_labels incl S.Equivalent hEq hcont hclosed Ad horb
      (fun F hF => (hsm F hF).continuous) f₀ Z hproj hsat
      hcompactZ free hred0
  refine with_six hlabelsData fun hT2 hop hprojcont hπeq hmove hπfix holdData =>
    with_two holdData fun hOld hlabels hfro => ?_
  let _ : T2Space (Quot Rel) := hT2
  have hsurj : Function.Surjective proj := fun v => Quot.exists_rep v
  obtain ⟨hwhole,haxis⟩ :=
    the_same_small_slice arr central δ ρ P₁ J₁ huniq hδpair hjp hjj hρ
      (fun x => q (T x)) (by rw [map_zero,map_zero]) ε hε
      hsmall
  have hreturnData :=
    return_at_half_radius
      W X V ↥Y dA bracket H hH q Λ T Tcorr E₀ hrange hcol hd
      Ad ρ rot hcomp hinv ha hrotρ ε hε hwhole
  refine with_two hreturnData fun haInv haSm hpatch =>
    unpack_pair hpatch fun c O hwindow =>
    with_six hwindow fun hO hO0 hcSm hret0 hretSm hret htRows => ?_
  have hreturn := htRows.1
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have hcut :=
    cut_last_on_the_selected_rows X ↥Y Zg R₁ Tcorr B (Λ.comp q) ι Uturn
      hi hfour hfix hrange
      (fun x z => by rw [ContinuousLinearMap.comp_apply,hqB,map_zero])
      hsym hturnB ρ hρc hρmul hρ hdim hstable y hy T Lc hLc hcorr hturnT
      P' J' hP' hJ' hkill hLP hLJ V q hqB hqL pairs hpairs hspan σ π₁ hπ
      (Quot Rel) proj Ad A hsurj hop hprojcont hmove hπfix hid hcomp hinv
      haff hsm hrhoAd hI hA hAi hf hcarry Old free hOld hlabels hfro
      W act ha haInv haSm c O hO hO0 hcSm hret0 hretSm
      hret t ht htRows.2 (haxis t ht le_rfl)
  refine unpack_pair hcut fun χ G₁ hsets =>
    unpack_pair hsets fun U₀ M' hcutRows =>
    with_six hcutRows fun hχ hone hG₁ hqG hown _ hcompact =>
    with_six hcompact fun hMU hMc hMb hΩ hlocal _ hray =>
    with_two hray fun hlabels' hrep hpath =>
    unpack_pair hpath fun s d hpathRows =>
    with_six hpathRows fun hd' hs hcs hfr _ hi' hhomeo =>
    Exists.elim hhomeo.2 fun eray heray => ?_
  have horay := hhomeo.1
  exact the_selected_regular_arc_and_physical_rows_contradict_one_another
    S hG hMS hDom hreg β DA j hsmj hOrbj hj0 aH' hWeighted
    hcR dA bracket H hGrad hBracket hH incl hcont hinj hPhys Y hY Aall
    targetFrame hinjA hslot δ ρ hδall hfour hρ B Lc pairs hpairs hspan hBc hsym
    χ hχ G₁ (proj ⁻¹' U₀) hΩ hlocal T q Λ Tcorr hq hqB hFred hidx hcorr
    hrange (q y) hy E₀ hd hT.2.2.2.1 σ π₁ hσ hπ (Quot Rel) proj A
    hsurj hop hprojcont hπeq hmove hπfix hid hcomp hinv haff hsm hI hA hAi hf
    hcarry hG₁ hqG hcol t ht hone hown M' hMc hMb (fun _ hx => hMU hx)
    hlabels' hrep s d hd' hs hcs
    (hfr.mono fun _ h => h.2.2) hi' horay eray heray ha hrot hfree
    (fun x => (hcl x).1) hreturn (fun x => hseq' x x)

end

/-- The selected order-four, single-weight contradiction.  The initial raw data
are the actual degree-zero split setup.  The low index is supplied *after*
selection, on that very same weight. -/
theorem the_order_four_setup_cannot_carry_the_actual_index_threshold :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{0} disk ν omega) (_hS : S₀.GeometryConditions),
  S₀.order = 4 → S₀.UnperturbedPDEAdmissionOutput →
  let G := S₀.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let Sol₀ : Set S₀.Configuration := {x | ASDClosedGraph.IsSolution S₀.bundle S₀.adjoint S₀.atlas
        S₀.metricData.metric S₀.measure S₀.reference S₀.nativeAdjoint S₀.order (fun _ => 1) x};
  (∀ y : ℕ → S₀.Configuration, (∀ j, y j ∈ Sol₀) →
        ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S₀.Configuration) (zlim : S₀.Configuration),
          StrictMono φ ∧ (∀ n, S₀.Equivalent (y (φ n)) (z₀ n)) ∧
          (∀ n, z₀ n ∈ Sol₀) ∧ zlim ∈ Sol₀ ∧ Tendsto z₀ atTop (𝓝 zlim)) →
  let g := S₀.metricData.metric;
  let μ := S₀.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  Measured S₀ →
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let complement : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  (¬ ∃ (Γ : ℕ → Forms)
    (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (h : P → V₂)
    (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
    (u : ℕ → P → V₂)
    (D : ℕ → P → ℝ),
    (∀ m, CovariantSobolev.SmoothTensor ℝ (tensor (Γ m))) ∧
    (∀ m s, ContDiffOn ℝ ∞ (liftΓ m s)
      (ASDGeometry.uniformizingSource G ν (S₀.atlas.charts s).chart)) ∧
    (∀ m s, let C := (S₀.atlas.charts s).chart
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftΓ m s y.val v = Γ m (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
    (∀ m (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val → ∀ q : P,
        q.val = ASDGeometry.openEndMap (d := disk) side p → Γ m q = 0) ∧
    (∀ m s (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val →
      let C := (S₀.atlas.charts s).chart
      ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
        ASDGeometry.uniformizingMap G ν C z = ASDGeometry.openEndMap (d := disk) side p →
          liftΓ m s z = 0) ∧
    (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
    (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
    (∀ m, MemLp (u m) 2 μ) ∧
    MemLp h 2 μ ∧
    Tendsto (fun m => ∫ q, ‖u m q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ q, inner ℝ (u m q) (complement (u m q)) ∂μ)
      atTop (𝓝 1) ∧
    (∀ m, ∀ᵐ q ∂μ,
      let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ m p)
      let c := chartAt (Model 4) q
      let t := extChartAt (𝓡 4) q
      let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
      let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
        fun y => (α (t.symm y)).compContinuousLinearMap (L y)
      let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y q j) : Model 4)
      ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
      (∀ i j, S₀.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
      let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
      let z := c q
      let V := EuclideanSpace ℝ (Fin 3)
      let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
        WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
      (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
        (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧
      ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
      let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
      a₀ =ᶠ[𝓝 z] a ∧
      l z = d ∧
      fderiv ℝ l z (f 0) = -(σ * ρ) ∧
      (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
          extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      σ ^ 2 = 1 ∧
      u m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
      2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
      (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (A : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      u m q = six A A ∧
      2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) ∧
    (∀ m, Integrable (D m) μ) ∧
    Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0)) →
  Nonempty P → ActualFlatNormalConvention S₀ →
  ∀ (ell : ℕ) (_z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
    (∀ side : Bool, ∀ p v, ∃ t : ℝ, (S₀.boundary side).val p v = t • BoundaryModel.generator) →
  ∀ εind : ℝ, 0 < εind →
  (∀ (l : ℝ) (φ : P → ℝ), 0 < l → l < εind →
    let S := EndpointIndexContracts.withWeight S₀ (fun _ => l) φ;
    S.GeometryConditions →
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    ∃ u : S.Configuration, S.IndexRelation u 1) →
  letI := S₀.adjoint.fiberBundle;
  letI := S₀.adjoint.vectorBundle;
  letI := S₀.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S₀.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S₀.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S₀.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S₀.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S₀.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S₀.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S₀.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S₀.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S₀.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S₀.bundle q;
  letI : ∀ q : P, CompleteSpace (S₀.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S₀.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S₀.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S₀.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S₀.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S₀.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S₀.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S₀.bundle.Fiber q)));
  let E := S₀.bundle;
  let Aref := S₀.reference.val.val;
  let Tan := TangentSpace (𝓡 4) (M := P);
    ∀ (L : ASDSectors.LineSector.{0} disk G (fun _ => -(0 : ℤ)))
      (split : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      split.val q (((split.val q).symm w).1, 0)
    (∀ q : S₀.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S₀.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        Aref (fun p => pr p.val (s p)) q v = pr q.val (Aref s q v)) →
    ∀ j₀ : ∀ q : P, ASDAdjoint.Fiber E q,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j₀ q) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
  ∀ γ : Forms,
  ASDClosedGraph.CurvatureRepresents E Aref (fun q => (γ q).smulRight (j₀ q)) →
  (∀ q, ‖j₀ q‖ = 1) →
  letI := E.bundle.normedFiber;
  letI := E.bundle.hermitianFiber;
  letI := E.bundle.realNormedFiber;
  letI := E.bundle.scalarTower;
  letI := E.bundle.totalTopology;
  letI := E.bundle.fiberBundle;
  letI := E.bundle.complexVectorBundle;
  letI := E.bundle.realVectorBundle;
  letI := E.bundle.smoothVectorBundle;
    E.outer.baseSet = Set.univ →
    (∀ q (v w : SU2Model),
      inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = inner ℂ v w) →
    (∀ q (v w : SU2Model), E.bundle.determinant q
      ![E.outer.symmL ℂ q v,E.outer.symmL ℂ q w] = v 0*w 1 - v 1*w 0) →
    let p₀ := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    (∀ q w, pr q w = p₀ q w) → False := by
  classical
  intro K disk ν omega S₀ hS hOrder hpde₀ G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  refine fun hseq hMeas hno hne hnormal ell z₀ hν he hω hu hflat hcollar hAb
    εind hind hIndex => ?_
  let _ := S₀.adjoint.fiberBundle
  let _ := S₀.adjoint.vectorBundle
  let _ := S₀.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S₀.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S₀.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S₀.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S₀.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S₀.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S₀.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S₀.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S₀.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S₀.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S₀.bundle q
  let _ : ∀ q : P, CompleteSpace (S₀.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S₀.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S₀.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S₀.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S₀.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S₀.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S₀.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S₀.bundle.Fiber q)))
  intro E Aref Tan Line split pr hpr hpar₀ j₀ hact γ hCurv hunit
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  intro hcover hinner hdet p₀ hsplit
  have hνNat : 0 < ν := by exact_mod_cast hν
  let q₀ : P := Classical.choice hne
  have hfastData :=
    one_actual_diagonal_correction_feeds_every_slower_original_weight S₀ hS hMeas hno
      hνNat hne hnormal hflat Line split hpr hpar₀ j₀ hact γ hCurv hunit
  refine unpack_triple hfastData fun lFast β α hdiagData =>
    unpack_pair hdiagData fun U DA hdiagRows =>
    with_six hdiagRows fun hFast hβ hOrbβ hdiag hU hpar hjData =>
    Exists.elim hjData fun j hjRows =>
    with_six hjRows fun hj hsmj hOrbj hj0 hDj hCom hslow => ?_
  let zEnd : Bool → Circle := fun _ => 1
  obtain ⟨ηEnd,hFixed⟩ :=
    OriginalIntegerCompatibilityAlreadySuppliesBothActualEndGaps.integer_compatibility_already_supplies_both_actual_end_gaps
      S₀ ell z₀ hν he hω hu hflat hcollar hAb zEnd
  let εgap := min (ηEnd false / 2) (ηEnd true / 2)
  have hεgap : 0 < εgap :=
    lt_min (half_pos (hFixed false).2.1) (half_pos (hFixed true).2.1)
  have hfamily₁ :=
    one_green_action S₀ ell z₀ hν he hω hu hflat hcollar
  refine unpack_pair hfamily₁ fun C₁ M₁ hbounds₁ =>
    with_two hbounds₁ fun hC₁ hM₁ hGreen => ?_
  have hfamily₂ :=
    the_same_actual_high_projection_exhausts_all_small_weak_arrows
      S₀ ell z₀ hν he hω hu hflat hcollar
  refine unpack_pair hfamily₂ fun C₂ M₂ hbounds₂ =>
    with_two hbounds₂ fun hC₂ hM₂ hSmall => ?_
  have hfamily₃ :=
    every_reducible_high_zero_returns_to_the_same_actual_orbit
      S₀ ell z₀ hν he hω hu hflat hcollar
  refine unpack_pair hfamily₃ fun C₃ M₃ hbounds₃ =>
    with_two hbounds₃ fun hC₃ hM₃ hRed => ?_
  let C := max C₁ (max C₂ C₃)
  let M := max M₁ (max M₂ M₃)
  have hfamily₄ :=
    compact_same_high_zero_set S₀ ell z₀ hν he hω hu hflat hcollar
  refine unpack_pair hfamily₄ fun C₄ M₄ hbounds₄ =>
    with_two hbounds₄ fun hC₄ hM₄ hCompact => ?_
  have hfamily₅ :=
    the_same_two_ends_use_only_the_selected_constant_weight
      S₀ ell z₀ hν he hω hu hflat hcollar zEnd ηEnd hFixed hAb
  refine unpack_pair hfamily₅ fun C₅ M₅ hbounds₅ =>
    with_two hbounds₅ fun hC₅ hM₅ hSplit => ?_
  let r := min (min εind εgap) lFast
  have hr : 0 < r := lt_min (lt_min hind hεgap) hFast
  let Call := max (1 / r) (max C (max C₄ C₅))
  let Mall := max M (max M₄ M₅)
  have hCp : 0 < C := hC₁.trans_le (le_max_left _ _)
  have hMp : 0 < M := hM₁.trans_le (le_max_left _ _)
  have hCup : C ≤ Call := le_trans (le_max_left C (max C₄ C₅)) (le_max_right (1 / r) _)
  have hC45 : max C₄ C₅ ≤ Call := le_trans (le_max_right C (max C₄ C₅)) (le_max_right (1 / r) _)
  have hsel :=
    the_same_perturbed_plane_lies_in_the_zero_time_slice
      S₀ hS hMeas.1 hno hνNat hne hnormal hflat Call Mall
      (hCp.trans_le hCup) (hMp.trans_le (le_max_left _ _))
  refine unpack_triple hsel fun _ _ _ hcorrect =>
    unpack_pair (after_three (after_three hcorrect)) fun l φ hw =>
    with_three hw fun hl hAll hAllM hresult =>
    with_six hresult fun hG hreg hEnd _ _ _ haxes => ?_
  have hlr : l < r := below_common_threshold hl hr (le_max_left _ _) hAll
  have hlg : l < min εind εgap := hlr.trans_le (min_le_left _ _)
  have hlind : l < εind := hlg.trans_le (min_le_left _ _)
  have hlgap : l < εgap := hlg.trans_le (min_le_right _ _)
  have hlfast : l < lFast := hlr.trans_le (min_le_right _ _)
  obtain ⟨hC,hM⟩ := smaller_threshold hCp hMp hCup (le_max_left _ _) hAll hAllM
  have h₄ := smaller_threshold hC₄ hM₄ ((le_max_left _ _).trans hC45)
    ((le_max_left _ _).trans (le_max_right _ _)) hAll hAllM
  have h₅ := smaller_threshold hC₅ hM₅ ((le_max_right _ _).trans hC45)
    ((le_max_right _ _).trans (le_max_right _ _)) hAll hAllM
  let S := EndpointIndexContracts.withWeight S₀ (fun _ => l) φ
  have hMS : Measured S := hMeas
  have hpde : S.UnperturbedPDEAdmissionOutput :=
    ⟨hpde₀.flat_ends,hpde₀.extension,hpde₀.weakPDE,hpde₀.invariant⟩
  have h₁ := smaller_threshold hC₁ hM₁ (le_max_left _ _) (le_max_left _ _) hC hM
  have h₂ := smaller_threshold hC₂ hM₂
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) hC hM
  have h₃ := smaller_threshold hC₃ hM₃
    ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hC hM
  have hlη (e : Bool) : S.delta e < ηEnd e / 2 := by
    cases e
    · exact hlgap.trans_le (min_le_left _ _)
    · exact hlgap.trans_le (min_le_right _ _)
  let _ := G.ambientSecondCountable
  have hslowData :=
    hslow l φ hlfast.le hG hreg hν zEnd ηEnd
      (fun e => ⟨(hFixed e).1,(hFixed e).2.1,(hFixed e).2.2.1,(hFixed e).2.2.2,
        fun _ => hlη e⟩)
  let NativeX := originalNativeSobolevSubmodule S
  have hX := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S
  refine unpack_pair hslowData fun SX TY hlow => ?_
  have hLow : SX = NativeX 1 1 := SetLike.coe_injective (hlow.1.trans (hX 1 1).symm)
  subst SX
  refine Exists.elim hlow.2.2 fun Pref hprefData =>
    unpack_pair hprefData.2 fun IY targetFrame hframes =>
    unpack_pair hframes.2 fun a₀ aH hphysical =>
    with_three hphysical fun hRep hWeighted hall hscalar =>
    Exists.elim hscalar fun L hL => ?_
  have hTY := hlow.2.1
  have hPref := hprefData.1
  have hframe := hframes.1
  obtain ⟨u,hu1⟩ := hIndex l φ hl hlind hG hreg
  -- One call supplies the physical inclusion, both derivatives and every circle column.
  have hspl := hSplit l φ h₅.1 h₅.2 hG hMS hreg β DA aH hWeighted hMS.1 a₀ hRep
    U Line split hpr hpar hU j₀ α hact hdiag L hL (NativeX 1 1) TY IY targetFrame
    (hX 1 1) hTY hframe Pref hPref hMS.2
  refine Exists.elim hspl fun Y htarget =>
    unpack_pair htarget.2 fun sourceIndex value hvalues =>
    with_three hvalues fun _ hvalue _ hjRaw =>
    Exists.elim hjRaw fun j' hjRows' =>
    with_six hjRows' fun hjEnd hj' hjSmooth hjPar hjNorm hline hcore =>
    Exists.elim hcore fun c₀' hcData =>
    Exists.elim hcData.2.2 fun incl hinc =>
    with_four hinc fun hcont hinj hzero hread hops =>
    unpack_pair hops fun Pa T hmaps =>
    unpack_pair hmaps fun Aall B hfamily =>
    with_six hfamily.1 fun hPa hT hslot hpair hinjA hsym hindices =>
    with_six hindices fun hFredPa hrangePa hFredT _ _ hrelation _ =>
    unpack_pair hfamily.2 fun δ ρ hcircle =>
    with_six hcircle fun hρc hρmul hδ hw₀ _ hrotCore hturn =>
    with_six hturn fun hfour hfix _ _ hjp hjj hformula =>
    with_four hformula fun hρ hcommCore _ hkerCore htestsData =>
    unpack_pair htestsData.2 fun Λ fJ hfJData =>
    unpack_triple hfJData.2 fun Ehigh dA₀ _ hgauge =>
    Exists.elim hgauge.2 fun f hfData => ?_
  have hY := htarget.1
  have hc₀' := hcData.1
  have htests := htestsData.1
  have hfJ := hfJData.1
  have hfval := hfData.1
  have hftest := hfData.2.1
  have hqCore := hfData.2.2
  -- Compactness is obtained for precisely this inclusion and second row.
  have hsolutionRows := hCompact S rfl (fun _ => h₄.1) (fun _ => h₄.2)
    hG hMS hreg hOrder hnormal hpde hseq β DA aH hWeighted a₀ hRep
    Line split hpr j' hjSmooth hjEnd hjPar hjNorm
    (fun p v => ⟨_,hline p v⟩) c₀' hc₀' L hL incl hcont hinj hread
    TY IY targetFrame hTY hframe Y hY Pa T Aall B hPa hT hslot hpair hinjA hsym
    hFredPa hFredT ρ (fun w hw x => ⟨δ w,(hδ w hw).2.2.2 x⟩)
    hw₀ hrotCore hfour hjp hjj hρ hcommCore hkerCore htests Λ
    (fun q₀ hq₀ => (hqCore q₀ hq₀).2.2.2)
  have hsol := hsolutionRows.1
  have hquot := hsolutionRows.2
  have hcoords :=
    OriginalASDHasItsActualSignedPhysicalEndCoordinates.the_original_asd_has_its_actual_signed_physical_end_coordinates S
  refine unpack_triple hcoords fun _ endRegion _ hend =>
    with_six hend fun _ _ _ hOpen _ hRegion _ => ?_
  let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
  let R₁ := ρ w₀
  have hphysicalAxis := haxes j' hjSmooth hjPar hjNorm
  have htest := hphysicalAxis.2 β α hline endRegion hOpen hRegion
    (NativeX 1 1) TY hTY (hX 1 1) Pref hPref IY targetFrame hframe sourceIndex value hvalue
    Pa hPa R₁ hrotCore Y hY B Aall hslot hpair hinjA hsym
    T f htests hftest hFredPa hrangePa hFredT (hrelation u hu1).2 Λ fJ hfJ hfval
    (↥(NativeX 0 (S.order + 1)) × ℝ) dA₀ Ehigh hkerCore
    (fun q₀ hq₀ => (hqCore q₀ hq₀).2.2)
  have hsigned :=
    only_the_signed_rows_before_cutting_are_needed
      S hG j' hjNorm ρ hρc hρmul hrotCore Y hY B Aall targetFrame hslot hpair hsym
      T f Λ hρ htest
  refine Exists.elim hsigned fun q hfirst =>
    unpack_pair hfirst.2 fun ι Uturn hturnRows =>
    with_four hturnRows fun hi _ hturnT hturnB haug =>
    unpack_pair haug fun _ Daug hblocks =>
    unpack_pair hblocks fun P' J' hprojRows =>
    with_three hprojRows fun _ hP' hJ' hcompactRows =>
    Exists.elim hcompactRows fun Lc hcorrRows =>
    with_six hcorrRows fun hLc hpData hkill hsignRows hqB hqL hcorrected =>
    Exists.elim hpData fun pairs hsp =>
    Exists.elim hcorrected fun Tcorr hfinalRows => ?_
  have hq := hfirst.1
  have hpairs := hsp.1
  have hspan := hsp.2
  refine with_two hsignRows fun hLP hLJ hlast =>
    with_three hfinalRows fun hcorr hrange hdim hstable => ?_
  let m := S.order
  let X : Type := ↥(NativeX 1 m)
  have hjEqual (p : P) : j' p 0 = j p 0 := (hj' p).trans (hj p).symm
  have hδmap (w : ℂ) (hw : ‖w‖ = 1) (p : P) (s : E.Fiber p) :
      (δ w).val.1.map p s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j p 0) s := by
    exact ((hδ w hw).1 p s).trans (congrArg
      (fun z : ASDAdjoint.Fiber E p =>
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ z s) (hjEqual p))
  have hδpair (w : ℂ) (hw : ‖w‖ = 1) := (hδ w hw).2.2
  have hδall (w : ℂ) (hw : ‖w‖ = 1) := And.intro (hδmap w hw) (hδpair w hw)
  let aH' : X := ⟨aH.val,(Set.ext_iff.mp (hX 1 m) aH.val).mpr aH.property⟩
  have hweightedCore := weightedSectorJet S hG (fun a => (hMS.1 a).2.2.2)
    (fun a => (hMS.1 a).1) hEnd j hsmj hOrbj hj0 (fun q _ => hDj q)
  refine Exists.elim hweightedCore fun c₀ hc₀ => ?_
  have hgreenRows :=
    hGreen S rfl (fun _ => h₁.1) (fun _ => h₁.2) hG hMS hreg
      NativeX hX β DA aH hWeighted j hsmj hOrbj hj0 hCom c₀ hc₀ L hL
      incl hcont hinj hread a₀ hRep
  refine with_two hgreenRows fun hDom hclosed henergy =>
    Exists.elim henergy fun _ hbounds =>
    with_five hbounds fun _ _ _ hPhys hcR hgenerators =>
    unpack_triple hgenerators fun dA bracket H hderivs =>
    with_three hderivs fun hGrad hBracket hH hE => ?_
  have hsmallRows :=
    hSmall S rfl (fun _ => h₂.1) (fun _ => h₂.2) hG hMS hreg
      (NativeX 0 2) (NativeX 0 0) (hX 0 2) (hX 0 0)
      β DA aH hWeighted j hsmj hOrbj hj0 hCom c₀ hc₀ L hL
      a₀.val hRep (NativeX 1 m) (hX 1 m) incl hPhys δ hδmap q₀
  refine Exists.elim hsmallRows fun ε hslice => ?_
  have hε := hslice.1
  have hsmall := hslice.2
  have hregions :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads S hG
  refine Exists.elim hregions.2.2 fun cEnd hcEnd => ?_
  have heqpr : pr = p₀ := funext fun p => funext (hsplit p)
  have hnormal' (p : S₀.normalReduction.neighborhood) (w : E.AmbientFiber p.val) :
      p₀ p.val w = S₀.normalReduction.projection p w :=
    (hsplit p.val w).symm.trans (hpr p w)
  have hpar' := Eq.mp (congrArg (fun proj : ∀ p : Completion.Ambient disk,
      E.AmbientFiber p → E.AmbientFiber p =>
      ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => proj p.val (s p)) q v = proj q.val (U.val.val s q v)) heqpr) hpar
  have hred :=
    hRed S rfl (fun _ => h₃.1) (fun _ => h₃.2) hG hMS hreg
      β hβ DA aH hWeighted j hsmj hOrbj hj0 hCom hDj L hL q₀
      (NativeX 1 1) TY (hX 1 1) hTY Pref hPref IY targetFrame hframe hall a₀ hRep
      (fun side => ⟨hflat side,hAb side⟩) U hcover hinner hdet ⟨Line,split,hsplit⟩
      hnormal' hpar' hU hOrbβ hpde.weakPDE hnormal
      (fun e => ⟨cEnd e,hcEnd e⟩) incl hread
  exact close_at_selected_weight S hG hMS hDom hreg
    β DA j hsmj hOrbj hj0 aH' hWeighted hcR dA bracket H hGrad hBracket hH
    incl hcont hinj hPhys hclosed hnormal hpde hEnd q₀ a₀ hRep hzero hread
    TY hTY IY Y hY Aall targetFrame hframe hinjA hslot δ ρ hδall hfour hρ
    B Lc pairs hpairs hspan hpair hsym T Tcorr q Λ Daug hT hq hqB hLc hlast hqL
    hcorr hrange hdim hstable hfix hjp hjj hρc hρmul
    (Filter.Germ (ae S.measure) NativePointRows) ι Uturn hi hturnT hturnB
    P' J' hP' hJ' hkill hLP hLJ (hE Y T T hT (fun _ => rfl) q hq Λ)
    ε hε (hsmall Y (NativeX 0 (m-1)) T q hT hq) hred
    (fun x hx => ⟨⟨incl x,(hsol x).mpr hx⟩,rfl⟩) hquot.2.1 hquot.2.2.2.1

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{0} disk ν omega) (_hS : S₀.GeometryConditions),
  S₀.order = 4 → S₀.UnperturbedPDEAdmissionOutput →
  let G := S₀.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let Sol₀ : Set S₀.Configuration := {x | ASDClosedGraph.IsSolution S₀.bundle S₀.adjoint S₀.atlas
        S₀.metricData.metric S₀.measure S₀.reference S₀.nativeAdjoint S₀.order (fun _ => 1) x};
  (∀ y : ℕ → S₀.Configuration, (∀ j, y j ∈ Sol₀) →
        ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S₀.Configuration) (zlim : S₀.Configuration),
          StrictMono φ ∧ (∀ n, S₀.Equivalent (y (φ n)) (z₀ n)) ∧
          (∀ n, z₀ n ∈ Sol₀) ∧ zlim ∈ Sol₀ ∧ Tendsto z₀ atTop (𝓝 zlim)) →
  let g := S₀.metricData.metric;
  let μ := S₀.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  Measured S₀ →
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let complement : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  (¬ ∃ (Γ : ℕ → Forms)
    (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (h : P → V₂)
    (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
    (u : ℕ → P → V₂)
    (D : ℕ → P → ℝ),
    (∀ m, CovariantSobolev.SmoothTensor ℝ (tensor (Γ m))) ∧
    (∀ m s, ContDiffOn ℝ ∞ (liftΓ m s)
      (ASDGeometry.uniformizingSource G ν (S₀.atlas.charts s).chart)) ∧
    (∀ m s, let C := (S₀.atlas.charts s).chart
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftΓ m s y.val v = Γ m (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
    (∀ m (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val → ∀ q : P,
        q.val = ASDGeometry.openEndMap (d := disk) side p → Γ m q = 0) ∧
    (∀ m s (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val →
      let C := (S₀.atlas.charts s).chart
      ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
        ASDGeometry.uniformizingMap G ν C z = ASDGeometry.openEndMap (d := disk) side p →
          liftΓ m s z = 0) ∧
    (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
    (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
    (∀ m, MemLp (u m) 2 μ) ∧
    MemLp h 2 μ ∧
    Tendsto (fun m => ∫ q, ‖u m q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ q, inner ℝ (u m q) (complement (u m q)) ∂μ)
      atTop (𝓝 1) ∧
    (∀ m, ∀ᵐ q ∂μ,
      let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ m p)
      let c := chartAt (Model 4) q
      let t := extChartAt (𝓡 4) q
      let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
      let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
        fun y => (α (t.symm y)).compContinuousLinearMap (L y)
      let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y q j) : Model 4)
      ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
      (∀ i j, S₀.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
      let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
      let z := c q
      let V := EuclideanSpace ℝ (Fin 3)
      let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
        WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
      (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
        (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧
      ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
      let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
      a₀ =ᶠ[𝓝 z] a ∧
      l z = d ∧
      fderiv ℝ l z (f 0) = -(σ * ρ) ∧
      (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
          extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      σ ^ 2 = 1 ∧
      u m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
      2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
      (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (A : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      u m q = six A A ∧
      2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) ∧
    (∀ m, Integrable (D m) μ) ∧
    Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0)) →
  Nonempty P → ActualFlatNormalConvention S₀ →
  ∀ (ell : ℕ) (_z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
    (∀ side : Bool, ∀ p v, ∃ t : ℝ, (S₀.boundary side).val p v = t • BoundaryModel.generator) →
  ∀ εind : ℝ, 0 < εind →
  (∀ (l : ℝ) (φ : P → ℝ), 0 < l → l < εind →
    let S := EndpointIndexContracts.withWeight S₀ (fun _ => l) φ;
    S.GeometryConditions →
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    ∃ u : S.Configuration, S.IndexRelation u 1) →
  letI := S₀.adjoint.fiberBundle;
  letI := S₀.adjoint.vectorBundle;
  letI := S₀.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S₀.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S₀.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S₀.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S₀.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S₀.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S₀.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S₀.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S₀.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S₀.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S₀.bundle q;
  letI : ∀ q : P, CompleteSpace (S₀.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S₀.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S₀.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S₀.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S₀.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S₀.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S₀.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S₀.bundle.Fiber q)));
  let E := S₀.bundle;
  let Aref := S₀.reference.val.val;
  let Tan := TangentSpace (𝓡 4) (M := P);
    ∀ (L : ASDSectors.LineSector.{0} disk G (fun _ => -(0 : ℤ)))
      (split : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      split.val q (((split.val q).symm w).1, 0)
    (∀ q : S₀.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S₀.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        Aref (fun p => pr p.val (s p)) q v = pr q.val (Aref s q v)) →
    ∀ j₀ : ∀ q : P, ASDAdjoint.Fiber E q,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j₀ q) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
  ∀ γ : Forms,
  ASDClosedGraph.CurvatureRepresents E Aref (fun q => (γ q).smulRight (j₀ q)) →
  (∀ q, ‖j₀ q‖ = 1) →
  letI := E.bundle.normedFiber;
  letI := E.bundle.hermitianFiber;
  letI := E.bundle.realNormedFiber;
  letI := E.bundle.scalarTower;
  letI := E.bundle.totalTopology;
  letI := E.bundle.fiberBundle;
  letI := E.bundle.complexVectorBundle;
  letI := E.bundle.realVectorBundle;
  letI := E.bundle.smoothVectorBundle;
    E.outer.baseSet = Set.univ →
    (∀ q (v w : SU2Model),
      inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = inner ℂ v w) →
    (∀ q (v w : SU2Model), E.bundle.determinant q
      ![E.outer.symmL ℂ q v,E.outer.symmL ℂ q w] = v 0*w 1 - v 1*w 0) →
    let p₀ := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    (∀ q w, pr q w = p₀ q w) → False := the_order_four_setup_cannot_carry_the_actual_index_threshold

end KnotHolonomy.ProofExecution20261113.OriginalOneIndexThresholdRulesOutThatOrderFourBranch
