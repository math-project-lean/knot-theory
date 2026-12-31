import KnotHolonomy.ProofExecution20261113.OriginalTheCartanRowsCommuteWithEveryPhysicalAction
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalPhaseAndItsDerivativeUseOneCenteredSection
import KnotHolonomy.ProofExecution20261113.OriginalTheParallelPhaseHasOneBoundedCenter
import KnotHolonomy.ProofExecution20261113.OriginalOneCenteredPhaseControlsTheDenseSpatialRows
import KnotHolonomy.ProofExecution20261113.OriginalCompactScalarInputsAreDenseAndKeepTheSameBodyAfterReweighting
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalARealPhaseSequenceRetainsTheActualHighEquationAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalOneFullGreenInverseHasBothPhysicalZeroSlotBounds
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalScalarResponseControlsBothBrackets
import KnotHolonomy.ProofExecution20261113.OriginalTheOnePhysicalProjectionControlsBothThreeJetReadings
import KnotHolonomy.ProofExecution20261113.OriginalTheActualObservedInverseSplitsTheScalarAndParallelComponents
import KnotHolonomy.ProofExecution20261113.OriginalTheSameHighInclusionsSupplyTheSaturatedEquation
import KnotHolonomy.ProofExecution20261113.OriginalTheWeightedSlotIsTheEntireCompactCoefficient
import KnotHolonomy.ProofExecution20261113.OriginalTheProjectedFaithfulTargetSuppliesItsWholeDenseTestFamily
import KnotHolonomy.ProofExecution20261113.OriginalTheSplitAxisNeedsNoAdditionalHighCarriersOrSourceRead
import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDPhysicalSmallGaugeAndCoulombSlice OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalTheSameHighInclusionsSupplyTheSaturatedEquation
open OriginalTheWeightedSlotIsTheEntireCompactCoefficient
open OriginalTheProjectedFaithfulTargetSuppliesItsWholeDenseTestFamily
open CovariantSobolev
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false
open OriginalOneFullGreenInverseHasBothPhysicalZeroSlotBounds
open OriginalEveryGoodScalarAndOffsetGivesTheSameGreenRows
open OriginalTheSamePhysicalScalarResponseControlsBothBrackets
open OriginalTheOnePhysicalProjectionControlsBothThreeJetReadings
open OriginalTheActualObservedInverseSplitsTheScalarAndParallelComponents
open OriginalThePhysicalQuarterTurnRecoversTheAxisBracketAndPreservesTheObservedKernel
open OriginalEveryNativeOrderCarriesTheSameParallelBracketIndependent
open private smooth_add smooth_smul orbifold_add orbifold_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
open OriginalCompactScalarInputsAreDenseAndKeepTheSameBodyAfterReweighting
open OriginalTheCartanRowsCommuteWithEveryPhysicalAction
open OriginalThePhysicalPhaseAndItsDerivativeUseOneCenteredSection
open OriginalTheParallelPhaseHasOneBoundedCenter
open OriginalOneCenteredPhaseControlsTheDenseSpatialRows
open OriginalARealPhaseSequenceRetainsTheActualHighEquationAndOrbit
open private recover_turns from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualObservedInverseSplitsTheScalarAndParallelComponents
open private the_zero_orbit_determines_every_pure_gauge_row from
  KnotHolonomy.ProofExecution20261113.OriginalSaturationAndOneExponentialRecoverBothHighSequences

namespace KnotHolonomy.ProofExecution20261113.OriginalOneObservedGaugeInverseGivesTheActualHighPhaseSequence

universe u

private theorem assemble_high.{v,w,z,yu,ku} :
    ∀ {E : Type u} {U : Type v} {F : Type w} {X : Type z} {V : Type yu} {Y : Type ku}
    {Ω : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (incl : E → Ω) (Rel : Ω → Ω → Prop),
    (∀ x y z, Rel x y → Rel y z → Rel x z) →
    ∀ (ι : E →L[ℝ] F) (A : E →L[ℝ] E) (A₀ : U →L[ℝ] U) (Af : F →L[ℝ] F)
      (Γ : E →L[ℝ] V) (ρ : ℂ → E →L[ℝ] E) (w₀ : ℂ), ‖w₀‖ = 1 →
    let R := ρ w₀;
    let P := (1/2:ℝ) • (ContinuousLinearMap.id ℝ E - R.comp R);
    let J := R.comp P;
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, Rel (incl x) (incl (ρ w x))) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
      ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    (∀ x, R (R (R (R x))) = x) →
    (∀ x, J (P x) = J x) → (∀ x, J (J x) = -P x) →
    (∀ x, A x = R (R (R x)) - R x) → (∀ x, ι (A x) = Af (ι x)) →
    ∀ (dA : (U × ℝ) →L[ℝ] E) (G : E →L[ℝ] (U × ℝ))
      (L : (U × ℝ) →L[ℝ] E →L[ℝ] E)
      (H : (U × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ)),
    (∀ z p, H z p = (L z p.1 - p.2 • dA z, 0)) →
    (∀ x z, Rel (incl x) (incl (
        letI : IsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((E × ℝ) →L[ℝ] (E × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (E × ℝ))));
        (NormedSpace.exp (H z) (x,1)).1))) →
    let PU := (-1/4:ℝ) • (A₀.comp A₀);
    let d := dA.comp (ContinuousLinearMap.inl ℝ U ℝ);
    let K := L.comp (ContinuousLinearMap.inl ℝ U ℝ);
    let Gw := (ContinuousLinearMap.fst ℝ U ℝ).comp (G.comp P);
    ((∀ x, Γ (dA (G x)) = Γ x) ∧
     (∀ x, G (P x) = (PU (G x).1,0)) ∧
     (∀ x, G (P x) = (Gw x,0)) ∧
     (∀ x, PU (Gw x) = Gw x) ∧
     (∀ x, Γ (d (Gw x)) = Γ (P x)) ∧
     (∀ x, P (d (Gw x)) = d (Gw x)) ∧
     (∀ x, Γ (P (d (Gw x))) = Γ (P x)) ∧
     (∀ x, P x = 0 → A₀ (G x).1 = 0 ∧ P (dA (G x)) = 0) ∧
     (∀ z : U × ℝ, P (dA z) = dA (PU z.1,0)) ∧
     (∀ u, PU (PU u) = PU u)) →
    ∀ (T : E →L[ℝ] Y) (B : E →L[ℝ] E →L[ℝ] Y) (σ : V →L[ℝ] Y),
    let f := fun x => T x + (1/2:ℝ) • B x x;
    (∀ x y, Rel (incl x) (incl y) → f x = σ (-Γ x) → f y = σ (-Γ y)) →
    (∀ x y, B x y = B y x) → (∀ x, P x = 0 → B x x = 0) →
    T.IsFredholm → Function.Injective ι → (∀ x, P x = 0 → T x = 0 → x = 0) →
    ∀ (C : F →L[ℝ] E →L[ℝ] Y),
    (∀ p, IsCompactOperator (C p : E → Y)) → (∀ p, B p = C (ι p)) →
    ∀ (slot : F → ℝ) (scalar : X → ℝ),
    (∀ a, 0 ≤ slot a) → (∀ a, slot a ≤ ‖a‖) →
    (∃ c : ℝ, 0 < c ∧ ∀ x y, T y = σ (-Γ x) →
      ‖ι y‖ ≤ c * (‖ι x‖ + slot (ι y))) →
    ∀ read : (U →L[ℝ] X) → Prop,
    (∃ (j : U →L[ℝ] X) (K₀ : U →L[ℝ] F →L[ℝ] F),
      read j ∧ (∀ z v, ι (K z v) = K₀ z (ι v)) ∧
      ∃ a cd ck cl : ℝ, 0 < a ∧ 0 < cd ∧ 0 < ck ∧ 0 < cl ∧
      (∀ x, ‖j x‖ ≤ a * (scalar (j x) + ‖ι (d x)‖)) ∧
      (∀ x, ‖ι (d x)‖ ≤ cd * ‖j x‖) ∧
      (∀ x, ‖K x‖ ≤ ck * ‖j x‖) ∧
      (∀ x, ‖K₀ x‖ ≤ cl * ‖j x‖)) →
    (∀ j, read j →
      ∃ h : ℝ, 0 < h ∧
        (∀ u : U, scalar (j (PU u))^2 ≤ h * slot (ι (d u))^2) ∧
        ∀ (P' : E →L[ℝ] E) (G' : E →L[ℝ] U),
          (∀ x, PU (G' x) = G' x) →
          (∀ x, Γ (d (G' x)) = Γ (P' x)) →
          (∀ x, slot (ι (d (G' x))) ≤ slot (ι (P' x))) ∧
          (∀ x, scalar (j (G' x))^2 ≤ h * slot (ι (d (G' x)))^2)) →
    (∃ (b : (U × ℝ) →L[ℝ] ℝ) (c : ℝ) (S₀ : Set E),
      let D := L + b.smulRight A;
      0 ≤ c ∧ Dense S₀ ∧
      (∀ z : U × ℝ, A₀ z.1 = 0 →
        (∀ x, A x = 0 → L z x = 0) ∧ Commute A (L z) ∧
        (∀ w : U × ℝ, A₀ w.1 = 0 → Commute (L z) (L w)) ∧
        ∀ v : E, |⟪v,D z v⟫_ℝ| ≤ c * ‖ι (dA z)‖ * ‖v‖^2) ∧
      ∀ v ∈ S₀, ∃ M : ℝ, 0 ≤ M ∧
        ∀ z : U × ℝ, A₀ z.1 = 0 → ‖D z v‖ ≤ M * ‖ι (dA z)‖) →
    ∀ a : ℕ → E, CauchySeq (fun n => ι (a n)) →
      (∀ n, f (a n) = σ (-Γ (a n))) →
      ∃ (k : ℕ) (y : ℕ → E), (∀ n, Rel (incl (a (n+k))) (incl (y n))) ∧
        CauchySeq y ∧ ∀ n, f (y n) = σ (-Γ (y n)) := by
  intro E U F X V Y Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    incl Rel htrans ι A A₀ Af Γ ρ w₀ hw₀ R P J hρ hform hR hJP hJJ hTurn hShift
    dA G L H hH heq PU d K Gw hInv T B σ f hSat hsym hcart hFred hinj hker
    C hC hfactor slot scalar hnonneg hslot hPair read hScalar hLow hRows a ha heqn
  obtain ⟨hProjEq,hA,_,hPP⟩ := recover_turns R A hR hTurn
  let P₀ := (-1/4:ℝ) • (Af.comp Af)
  have hP₀ (x : E) : ι (P x) = P₀ (ι x) := by
    have heqP : P = (-1/4:ℝ) • (A.comp A) := hProjEq
    rw [heqP]
    change ι ((-1/4:ℝ) • A (A x)) = (-1/4:ℝ) • Af (Af (ι x))
    rw [map_smul,hShift,hShift]
  have h0 (z) : (H z (0,1)).1 = -dA z := by
    rw [hH]
    change L z 0 - (1:ℝ) • dA z = _
    rw [map_zero,one_smul,zero_sub]
  have hpure := the_zero_orbit_determines_every_pure_gauge_row
    incl Rel T B σ Γ hSat dA H h0 (heq 0)
  obtain ⟨Cobs,pCobs,hobs⟩ := hPair
  obtain ⟨hΓ,_,_,hPU,hdG,_,hΓGw,hG,_⟩ := hInv
  obtain ⟨j₀,K₀,hj₀,hK₀,Aobs,Cd,Ck,Cl,pAobs,pd,pk,pl,huObs,hd',hk,hl⟩ := hScalar
  obtain ⟨H₁,hH₁,_,finish⟩ := hLow j₀ hj₀
  obtain ⟨hfirst,hsecond⟩ := finish P Gw hPU hdG
  let Cg := Aobs * (Real.sqrt H₁ + 2*Cobs) * (‖P₀‖+1)
  have pg : 0 < Cg := by unfold Cg; positivity
  have hg (x : E) : ‖j₀ (Gw x)‖ ≤ Cg * ‖ι x‖ := by
    have hTread : T (d (Gw x)) = σ (-Γ (P x)) := by
      exact (hpure (Gw x,0)).trans (congrArg (fun v => σ (-v)) (hdG x))
    have he := (hfirst x).trans (hslot _)
    have h1 : scalar (j₀ (Gw x)) ≤ Real.sqrt H₁ * ‖ι (P x)‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
      refine le_of_sq_le_sq ?_ ?_
      · rw [mul_pow,Real.sq_sqrt hH₁.le]
        exact hsecond x
      · exact mul_nonneg (Real.sqrt_nonneg _) (hnonneg _)
    have h2 : ‖ι (d (Gw x))‖ ≤ (2*Cobs) * ‖ι (P x)‖ := by
      linarith only [hobs (P x) (d (Gw x)) hTread,
        mul_le_mul_of_nonneg_left he pCobs.le]
    have h3 : ‖ι (P x)‖ ≤ (‖P₀‖+1) * ‖ι x‖ := by
      rw [hP₀]
      exact (P₀.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    calc
      _ ≤ Aobs * (scalar (j₀ (Gw x)) + ‖ι (d (Gw x))‖) := huObs _
      _ ≤ Aobs * ((Real.sqrt H₁ + 2*Cobs) * ‖ι (P x)‖) := by
        rw [add_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) pAobs.le
      _ ≤ Aobs * ((Real.sqrt H₁ + 2*Cobs) * ((‖P₀‖+1) * ‖ι x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) pAobs.le
      _ = Cg * ‖ι x‖ := by unfold Cg; ring
  obtain ⟨m₀,B₀,S₀,hB₀,hS₀,hacts,hden⟩ := hRows
  exact high_representatives incl Rel htrans j₀ ι P J A A₀ Γ
    ρ hρ hform w₀ hw₀ rfl hPP hJP hJJ hA dA G L H hG hH heq m₀ B₀ S₀
    hB₀ hS₀ hacts hden hΓ Gw K₀ hΓGw hK₀ Cg Cd Ck Cl pg pd pk pl hg hd' hk hl
    T B σ hSat hsym hcart P₀ hP₀ hFred hinj hker C hC hfactor a ha heqn

theorem high_from_same_observed_inverse :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  Measured S →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ m : ℕ, m = 4 → S.order = m →
  let Ah := X 1 m;
  let U := X 0 (m+1);
  let F := X 1 (m-1);
  let V := X 0 (m-1);
  let φ := S.weight;
  let b := ASDDomains.coefficientBasis;
  let Adj := ASDAdjoint.Fiber E;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let One := fun q : P =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q b;
  ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
    (ASDAdjoint.addToConnection E Aref β)) (aH : Ah), WPhys 1 m aH β →
  ∀ (j : Tensor 0) (χ : P → ℝ),
  let cR : Tensor 0 := fun p => χ p • j p;
  ∀ (hj : SmoothTensor ad j), ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q, ‖j q 0‖ = 1) → (∀ q, Module.finrank ℂ (E.Fiber q) = 2) →
    (∀ (q : P) (v : Fin 1 → Tan q), First 0 j hj q v = 0) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
    (∀ (q : P) (v : Fin 1 → Tan q), ∃ r : ℝ, β q v = r • j q 0) →
    (∀ (q : P) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) = -s) →
    SmoothTensor ad cR → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR →
    (∀ q : P, ‖cR q 0‖ ≤ 1) → Measurable χ → (∀ q : P, 0 ≤ χ q ∧ χ q ≤ 1) →
    (∃ (n : ℕ) (c₀ : Core 0 n), c₀.val.val = (fun q : P => φ q • j q)) →
  let firstA := fun (V : Tensor 0) (hV : SmoothTensor ad V) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val V hV q;
  let d := fun (V : Tensor 0) (q : P) (i : Fin 4) =>
    DA.val (fun p => V p 0) q (metricFrame g q i);
  let energy := fun (V : Tensor 0) (q : P) => ∑ i : Fin 4, ‖d V q i‖^2;
  let Fit := fun (V : Tensor 0) => SmoothTensor ad V ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ q : P, ‖V q 0‖ ≤ B) ∧ Integrable (energy V) μ;
  let row := fun (a : Tensor 1) (V : Tensor 0) (q : P) =>
    ∑ i : Fin 4, inner ℝ (a q ![metricFrame g q i]) (d V q i);
  let sliced := fun (a : Tensor 1) =>
    ∃ w ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref m φ β,
      (WithLp.ofLp w.2).1.ofLp 0 = 0 ∧ ∀ᵐ q ∂μ, One q (a q) = φ q • w.1.ofLp 0 q;
    ∀ H₀ : ℝ, 0 < H₀ → (∀ V : Tensor 0, Fit V →
      (∃ s : ℝ,
        Integrable (fun p : P => φ p^2 * ‖V p 0 - s • j p 0‖^2) μ ∧
        (∫ p, φ p^2 * ‖V p 0 - s • j p 0‖^2 ∂μ) ≤ H₀ * (∫ p, energy V p ∂μ)) ∧
      ∀ a : Tensor 1, sliced a → Integrable (row a V) μ ∧ (∫ p, row a V p ∂μ) = 0) →
  ∀ (ell : ℕ) (z₀ : Circle),
    0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
    S.BoundaryIsFlat →
    (∀ e : Bool, ∃ (b : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => b z.proj z.2) ∧ 0 < r ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S.boundary e).val omega b r) →
  let TY := fun k => ASDLinearization.TargetSpace μ k;
  let W := EuclideanSpace ℝ (Fin 12);
  ∀ (Q₁ : Submodule ℝ (TY 1)) (Y : Submodule ℝ (TY m)) (IY : Lp W 2 μ ≃L[ℝ] Q₁)
    (targetFrame : P → W →ₗᵢ[ℝ] NativePointRows),
    (∀ f : Lp W 2 μ, (fun q => WithLp.toLp 2
      ((WithLp.ofLp (IY f : TY 1)).1 0 q,(WithLp.ofLp (IY f : TY 1)).2 0 q)) =ᵐ[μ]
      fun q => targetFrame q (f q)) →
  ∀ (Pa : X 1 1 →L[ℝ] Q₁) (T : Ah →L[ℝ] Y) (B : Ah →L[ℝ] Ah →L[ℝ] Y)
    (q : Y →L[ℝ] V) (σ : V →L[ℝ] Y) (ι : Ah →L[ℝ] F),
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref 1 φ β (X 1 1) Q₁ Pa →
    (IY.symm.toContinuousLinearMap.comp Pa).IsFredholm →
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref m φ β Ah Y T → T.IsFredholm →
    (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ v : V, (σ v).val = WithLp.toLp 2 (v.val,0)) →
    (∀ x, ∀ᵐ p ∂μ, (ι x).val 0 p = φ p • x.val 0 p) → Function.Injective ι →
    (∀ x y, B x y = B y x) →
  ∀ (C : F →L[ℝ] Ah →L[ℝ] Y),
    (∀ p, IsCompactOperator (C p : Ah → Y)) → (∀ p, B p = C (ι p)) →
  let N := q.comp T;
  let Γ := -N;
  let f := fun x => T x + (1/2:ℝ) • B x x;
  ∀ incl : Ah → S.Configuration,
    (∀ x y z, S.Equivalent x y → S.Equivalent y z → S.Equivalent x z) →
    (∀ x y, S.Equivalent (incl x) (incl y) → f x = σ (-Γ x) → f y = σ (-Γ y)) →
  ∀ (dA : (U × ℝ) →L[ℝ] Ah) (L : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (U × ℝ) →L[ℝ] (Ah × ℝ) →L[ℝ] (Ah × ℝ)),
    (∀ (a : Core 0 (m+1)) (x : U), x.val = jet 0 (m+1) a →
      ∀ c : ℝ, let V := (fun p => φ p • a.val.val p) + c • cR;
        ∀ hV : SmoothTensor ad V, WPhys 1 m (dA (x,c)) (firstA V hV)) →
    (∀ (z : U × ℝ) (x : Ah) (g' : Tensor 0) (t : Tensor 1),
      WPhys 0 (m+1) z.1 (g' - z.2 • cR) → WPhys 1 m x t →
      ∃ w : Tensor 1, WPhys 1 m (L z x) w ∧
        ∀ (q : P) (v : Tan q), w q ![v] = Br q (g' q 0) (t q ![v])) →
    (∀ z p, H z p = (L z p.1 - p.2 • dA z,0)) →
    (∀ x z, S.Equivalent (incl x) (incl (
        letI : IsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))));
        (NormedSpace.exp (H z) (x,1)).1))) →
  ∀ (Λ : V →L[ℝ] ℝ) (e : (U × ℝ) ≃L[ℝ] ↥Λ.ker),
    (∀ x, Λ (N x) = 0) → (∀ z, N (dA z) = -(e z).val) →
  ∀ (ρ : ℂ → Ah →L[ℝ] Ah) (w₀ : ℂ), ‖w₀‖ = 1 →
  let R := ρ w₀;
  let projOne := (1/2:ℝ) • (ContinuousLinearMap.id ℝ Ah - R.comp R);
  let J₁ := R.comp projOne;
  let rot := fun (p : P) (x z : ASDAdjoint.Fiber E p) =>
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber p);
    ∀ t : E.Fiber p, (2 : ℂ) • op z t =
      (op x t - op x (op (j p 0) t)) +
      (op (j p 0) (op x t) - op (j p 0) (op x (op (j p 0) t)));
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, S.Equivalent (incl x) (incl (ρ w x))) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
      ρ w x = x - projOne x + (w*w).re • projOne x + (w*w).im • J₁ x) →
    (∀ x, R (R (R (R x))) = x) →
    (∀ x, J₁ (projOne x) = J₁ x) → (∀ x, J₁ (J₁ x) = -projOne x) →
    (∀ x, projOne x = 0 → B x x = 0) → (∀ x, projOne x = 0 → T x = 0 → x = 0) →
    (∀ (x : Ah) (t t' : Tensor 1), Phys 1 m x t → Phys 1 m (R x) t' →
      ∀ᵐ p ∂μ, ∀ v : Tan p, rot p (t p ![v]) (t' p ![v])) →
    (∀ x, ∀ᵐ p ∂μ, ∃ y z : Tensor 0,
      CFCMetricReadout.originalTensorReadout (V := Adj) ad g p b (y p) = (N x).val 0 p ∧
      CFCMetricReadout.originalTensorReadout (V := Adj) ad g p b (z p) = (N (R x)).val 0 p ∧
      rot p (y p 0) (z p 0)) →
    ∀ a : ℕ → Ah, CauchySeq (fun n => ι (a n)) →
      (∀ n, f (a n) = σ (-Γ (a n))) →
      ∃ (k : ℕ) (y : ℕ → Ah), (∀ n, S.Equivalent (incl (a (n+k))) (incl (y n))) ∧
         CauchySeq y ∧ ∀ n, f (y n) = σ (-Γ (y n)) := by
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
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc Phys WPhys First
    hM hReg m hm
  subst m
  intro hOrder Ah U F V φ b Adj Br One β DA aH hAW j χ cR hj hjo hu hr hDj hCom hcol hsq
    hcR hcO hb hχ hχb hc₀ firstA d₀ energy Fit row sliced H₀ hH₀ hGreen
    ell z₀ hν he hω homega hflat hcollar TY W Q₁ Y IY targetFrame hframe
    Pa T B q σ ι hPa hQ hT hFred hq hσ hι hinj hsym C hC hfactor N Γ f incl htrans hSat
    dA L H hdA hL hH heq Λ e hΛ hE ρ w₀ hw₀ R projOne J₁ rot hρ hform hR hJP hJJ hcart hker hrot hN
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) =
      closure (Set.range (jet p k)) :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  let _ : CompleteSpace Ah := hT.2.2.1.isComplete.completeSpace_coe
  let _ : CompleteSpace Y := hT.2.2.2.1.isComplete.completeSpace_coe
  have hClosed (p k : ℕ) : IsClosed (X p k : Set (ASDDomains.JetSpace μ p k)) := by
    rw [hX]
    exact isClosed_closure
  let _ : CompleteSpace F := (hClosed 1 3).isComplete.completeSpace_coe
  let _ : CompleteSpace U := (hClosed 0 5).isComplete.completeSpace_coe
  have hTan := fun a => (hM.1 a).2.2.2
  have hAdj := fun a => (hM.1 a).1
  refine Exists.elim (observed_parallel_inverse S hGeom hTan hAdj j hj hjo hu β hcol hCom DA χ
    hReg.1.1 (fun p => (hReg.1.2.1 p).1.ne') hcR) ?_
  intro A hA
  have hSlots := hA.1
  let gInv := e.symm.toContinuousLinearMap.comp
    ((-N).codRestrict Λ.ker (fun x => by
      change Λ (-N x) = 0
      rw [map_neg,hΛ,neg_zero]))
  have hInv := hA.2.2 4 3 dA hdA hsq R hR hrot N hN Λ hΛ e hE
  have hTurn := (quarter_turn_and_row S hGeom).1 j A hSlots hsq 4 R hR hrot
  have hShift : ∀ x, ι (A 1 4 x) = A 1 3 (ι x) := by
    refine Exists.elim (physical_slot S hGeom j A hSlots) ?_
    intro _ hs
    exact hs.2.2.2.2.1 1 4 3 φ ι hι
  refine Exists.elim (
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hGeom) ?_
  intro region hRgn
  refine Exists.elim hRgn ?_
  intro t ht
  refine Exists.elim ht ?_
  intro q₀ hEnds
  have hOpen := hEnds.2.2.1
  have hRegion := hEnds.2.2.2.1
  have hTime := hEnds.2.2.2.2.2.2.1
  have hOrigin := hEnds.2.2.2.2.2.2.2.1
  let basePoint : P := ASDGeometry.endPoint G false (q₀ false) (hOrigin false).1
  let read := fun j₀ : U →L[ℝ] X 0 4 => ∀ x, ∀ᵐ p ∂μ, (j₀ x).val 0 p = φ p • x.val 0 p
  refine assemble_high (E := ↥Ah) (U := ↥U) (F := ↥F) (X := ↥(X 0 4)) (V := ↥V) (Y := ↥Y)
    incl S.Equivalent htrans ι (A 1 4) (A 0 5) (A 1 3)
    Γ ρ w₀ hw₀ hρ hform hR hJP hJJ hTurn hShift dA gInv L H hH heq hInv
    T B σ hSat hsym hcart hFred hinj hker C hC hfactor
    (fun y : F => ‖y.val 0‖) (fun y : X 0 4 => ‖y.val 0‖)
    (fun a => norm_nonneg (a.val 0)) (fun a => PiLp.norm_apply_le a.val 0) ?_ read ?_ ?_ ?_
  · let Q := IY.symm.toContinuousLinearMap.comp Pa
    have hIQ : IY.toContinuousLinearMap.comp Q = Pa := by
      apply ContinuousLinearMap.ext
      intro x
      exact IY.apply_symm_apply (Pa x)
    have hPair := physical_projected_estimate S hM.1 (Nat.cast_pos.mp hν) hGeom
      basePoint hReg hTan hAdj region t hOpen hRegion hTime Q₁ Y IY targetFrame
      hframe β aH hAW Q T ι hQ (by rw [hIQ]; exact hPa) hT hι
    obtain ⟨c,pc,hobs⟩ := hPair
    refine ⟨c,pc,?_⟩
    intro x y hxy
    refine hobs x y ?_
    have hqΓ (v : Ah) : q (T v) = -Γ v := (neg_neg (q (T v))).symm
    rw [hxy,← hqΓ,hσ,hq]
  · let I := ContinuousLinearMap.inl ℝ U ℝ
    let d := dA.comp I
    let K := L.comp I
    have hd (a : Core 0 5) (x : U) (hx : x.val = jet 0 5 a) :
        ∀ hv : SmoothTensor ad (fun p => φ p • a.val.val p),
          WPhys 1 4 (d x) (firstA (fun p => φ p • a.val.val p) hv) := by
      have h := hdA a x hx 0
      dsimp only at h
      let v : Tensor 0 := fun p => φ p • a.val.val p
      have hred : (fun p => φ p • a.val.val p) + (0:ℝ) • cR = v := by
        funext p
        exact (congrArg (fun y => v p + y) (zero_smul ℝ (cR p))).trans (add_zero (v p))
      rw [hred] at h
      exact h
    have hK (x : U) (a : Ah) (v : Tensor 0) (w : Tensor 1)
        (hv : WPhys 0 5 x v) (hw : WPhys 1 4 a w) :
        ∃ y : Tensor 1, WPhys 1 4 (K x a) y ∧
          ∀ (p : P) (s : Tan p), y p ![s] = Br p (v p 0) (w p ![s]) := by
      refine hL (x,0) a v w ?_ hw
      change WPhys 0 5 x (v - (0:ℝ) • cR)
      have hred : v - (0:ℝ) • cR = v := by
        funext p
        exact (congrArg (fun y => v p - y) (zero_smul ℝ (cR p))).trans (sub_zero (v p))
      rw [hred]
      exact hv
    exact scalar_response S hGeom hReg β DA aH hAW ι d K hι hd hK
      basePoint hTan region hOpen hRegion
  · intro j₀ hj₀
    have hS : ∃ y : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order,
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ y β := by
      rw [hOrder]
      exact ⟨enc 1 4 aH,hAW⟩
    refine Exists.elim hS ?_
    intro aH' hAW'
    exact (both_low_bounds S hGeom β DA j cR 4 hcR hb Y T q ι dA hT hq hι hdA H₀ hGreen
      hReg hTan hAdj ell z₀ hν he hω homega hflat hcollar hj hjo hu hCom aH' hAW'
      hH₀ (A 0 5) j₀ hj₀ (fun x => hSlots 0 5 x 0)).2.2
  · as_aux_lemma =>
      have hgreen := smooth_green S hGeom β DA j cR 4 hReg.1.1 hReg.1.2.1
        hcR hb Y T q ι dA hT hq hι hdA H₀ hGreen
      let _ := G.ambientSecondCountable
      let phaseField : Core 0 5 → ℝ → Tensor 0 := fun (a : Core 0 5) (c : ℝ) => (fun q => φ q • a.val.val q) + c • cR
      let _ : BorelSpace P := ⟨rfl⟩
      have hLift := the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
        S hGeom (fun _ => True) hReg
      have hp := hLift.2.2.1
      have hs := hLift.2.1
      have hφ : ∀ q, φ q ≠ 0 := fun q => (hp q).1.ne'
      have hO : ASDDomains.OrbifoldScalar E S.atlas φ :=
        KnotHolonomy.ContractRevision20261020.ASDDomains.positiveOrbifoldScalar_to_original
          S.bundle S.atlas hReg.2
      obtain ⟨hdense,hcore,_⟩ := (compact_scalar_inputs S hGeom hReg).1 hTan hAdj
      obtain ⟨m₀,Cavg,Kavg,hKavg,hMean,hval⟩ := phase_center S hGeom j χ hs.continuous.measurable hp hχ hχb
        hc₀ (hdense 5) (ι.comp dA) H₀ hH₀.le
        (fun a x hx r hr c => (hgreen a x hx r hr c).2.1.imp (fun _ hs => hs.2))
      let D := L + m₀.smulRight (A 1 4)
      let coarse := ι.comp (dA + L.flip aH)
      have hbound := phase_product S hGeom hReg hTan hAdj j hj hjo hu
        (fun q => (hp q).1) D coarse Cavg
      have hphys := physical_pair S hGeom j χ A hSlots 4 L hL hφ hj β aH DA hAW hDj ι hι
      have hSmooth : ∃ (B₀ : ℝ) (S₀ : Set Ah), 0 ≤ B₀ ∧ Dense S₀ ∧
          (∀ (v : Ah) (z : U × ℝ), |⟪v,D z v⟫_ℝ| ≤ B₀ * ‖coarse z‖ * ‖v‖^2) ∧
          ∀ v ∈ S₀, ∃ A : ℝ, 0 ≤ A ∧
            ∀ z : U × ℝ, ‖D z v‖ ≤ B₀ * (A * ‖Cavg z‖ + ‖coarse z‖ * ‖v‖) := by
        apply hbound
        rintro x ⟨a,R,hx,_⟩ c
        let v := phaseField a c
        let s := m₀ (x,c)
        have hv : SmoothTensor ad v := smooth_add E J _ _
          (original_smooth_scalar_mul_tensor E J _ hs 0 _ a.val.property.1)
          (smooth_smul E J cR hcR c)
        have hvo : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v :=
          orbifold_add E S.atlas 0 _ _
            (original_orbifold_scalar_mul_tensor E S.atlas _ hO 0 _ a.property)
            (orbifold_smul E S.atlas 0 cR hcO c)
        have hvw : WPhys 0 5 x (v - c • cR) := by
          dsimp only [v,phaseField]
          rw [add_sub_cancel_right]
          exact hcore 5 a x hx
        have hh := hphys (x,c) v hv (dA (x,c)) s hvw (hdA a x hx c hv)
        let u := v + (-s) • j
        have hs' : SmoothTensor ad u := smooth_add E J _ _ hv (smooth_smul E J j hj (-s))
        have hjo' : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 u :=
          orbifold_add E S.atlas 0 _ _ hvo (orbifold_smul E S.atlas 0 j hjo (-s))
        exact ⟨u,hs',hjo',hval a x hx c,hh.2 hs',hh.1⟩
      obtain ⟨B₀,S₀,hB₀,hS₀,hen,hmask⟩ := hSmooth
      have hComm := physical_commutation S hGeom j χ A hSlots 4 L hL hφ hu hr
      have hcoarse (z : U × ℝ) (hz : A 0 5 z.1 = 0) : coarse z = ι (dA z) := by
        change ι (dA z + L z aH) = _
        rw [(hComm.2 z hz).1 aH (hComm.1 β aH hAW hcol),add_zero]
      refine ⟨m₀,B₀,S₀,hB₀,hS₀,?_,?_⟩
      · intro z hz
        have hc := hComm.2 z hz
        refine ⟨hc.1,hc.2.1,hc.2.2,?_⟩
        intro v
        rw [← hcoarse z hz]
        exact hen v z
      intro v hv
      obtain ⟨A',hA',ha'⟩ := hmask v hv
      refine ⟨B₀ * (A' * Kavg + ‖v‖),
        mul_nonneg hB₀ (add_nonneg (mul_nonneg hA' hKavg) (norm_nonneg _)),?_⟩
      intro z hz
      calc
        ‖D z v‖ ≤ _ := ha' z
        _ ≤ B₀ * (A' * (Kavg * ‖ι (dA z)‖) + ‖ι (dA z)‖ * ‖v‖) := by
          rw [hcoarse z hz]
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left (hMean z) hA') le_rfl) hB₀
        _ = _ := by
          rw [mul_assoc B₀,add_mul,mul_assoc A',mul_comm ‖v‖]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  Measured S →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ m : ℕ, m = 4 → S.order = m →
  let Ah := X 1 m;
  let U := X 0 (m+1);
  let F := X 1 (m-1);
  let V := X 0 (m-1);
  let φ := S.weight;
  let b := ASDDomains.coefficientBasis;
  let Adj := ASDAdjoint.Fiber E;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let One := fun q : P =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q b;
  ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
    (ASDAdjoint.addToConnection E Aref β)) (aH : Ah), WPhys 1 m aH β →
  ∀ (j : Tensor 0) (χ : P → ℝ),
  let cR : Tensor 0 := fun p => χ p • j p;
  ∀ (hj : SmoothTensor ad j), ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q, ‖j q 0‖ = 1) → (∀ q, Module.finrank ℂ (E.Fiber q) = 2) →
    (∀ (q : P) (v : Fin 1 → Tan q), First 0 j hj q v = 0) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
    (∀ (q : P) (v : Fin 1 → Tan q), ∃ r : ℝ, β q v = r • j q 0) →
    (∀ (q : P) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) = -s) →
    SmoothTensor ad cR → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR →
    (∀ q : P, ‖cR q 0‖ ≤ 1) → Measurable χ → (∀ q : P, 0 ≤ χ q ∧ χ q ≤ 1) →
    (∃ (n : ℕ) (c₀ : Core 0 n), c₀.val.val = (fun q : P => φ q • j q)) →
  let firstA := fun (V : Tensor 0) (hV : SmoothTensor ad V) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val V hV q;
  let d := fun (V : Tensor 0) (q : P) (i : Fin 4) =>
    DA.val (fun p => V p 0) q (metricFrame g q i);
  let energy := fun (V : Tensor 0) (q : P) => ∑ i : Fin 4, ‖d V q i‖^2;
  let Fit := fun (V : Tensor 0) => SmoothTensor ad V ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ q : P, ‖V q 0‖ ≤ B) ∧ Integrable (energy V) μ;
  let row := fun (a : Tensor 1) (V : Tensor 0) (q : P) =>
    ∑ i : Fin 4, inner ℝ (a q ![metricFrame g q i]) (d V q i);
  let sliced := fun (a : Tensor 1) =>
    ∃ w ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref m φ β,
      (WithLp.ofLp w.2).1.ofLp 0 = 0 ∧ ∀ᵐ q ∂μ, One q (a q) = φ q • w.1.ofLp 0 q;
    ∀ H₀ : ℝ, 0 < H₀ → (∀ V : Tensor 0, Fit V →
      (∃ s : ℝ,
        Integrable (fun p : P => φ p^2 * ‖V p 0 - s • j p 0‖^2) μ ∧
        (∫ p, φ p^2 * ‖V p 0 - s • j p 0‖^2 ∂μ) ≤ H₀ * (∫ p, energy V p ∂μ)) ∧
      ∀ a : Tensor 1, sliced a → Integrable (row a V) μ ∧ (∫ p, row a V p ∂μ) = 0) →
  ∀ (ell : ℕ) (z₀ : Circle),
    0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
    S.BoundaryIsFlat →
    (∀ e : Bool, ∃ (b : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => b z.proj z.2) ∧ 0 < r ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S.boundary e).val omega b r) →
  let TY := fun k => ASDLinearization.TargetSpace μ k;
  let W := EuclideanSpace ℝ (Fin 12);
  ∀ (Q₁ : Submodule ℝ (TY 1)) (Y : Submodule ℝ (TY m)) (IY : Lp W 2 μ ≃L[ℝ] Q₁)
    (targetFrame : P → W →ₗᵢ[ℝ] NativePointRows),
    (∀ f : Lp W 2 μ, (fun q => WithLp.toLp 2
      ((WithLp.ofLp (IY f : TY 1)).1 0 q,(WithLp.ofLp (IY f : TY 1)).2 0 q)) =ᵐ[μ]
      fun q => targetFrame q (f q)) →
  ∀ (Pa : X 1 1 →L[ℝ] Q₁) (T : Ah →L[ℝ] Y) (B : Ah →L[ℝ] Ah →L[ℝ] Y)
    (q : Y →L[ℝ] V) (σ : V →L[ℝ] Y) (ι : Ah →L[ℝ] F),
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref 1 φ β (X 1 1) Q₁ Pa →
    (IY.symm.toContinuousLinearMap.comp Pa).IsFredholm →
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref m φ β Ah Y T → T.IsFredholm →
    (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ v : V, (σ v).val = WithLp.toLp 2 (v.val,0)) →
    (∀ x, ∀ᵐ p ∂μ, (ι x).val 0 p = φ p • x.val 0 p) → Function.Injective ι →
    (∀ x y, B x y = B y x) →
  ∀ (C : F →L[ℝ] Ah →L[ℝ] Y),
    (∀ p, IsCompactOperator (C p : Ah → Y)) → (∀ p, B p = C (ι p)) →
  let N := q.comp T;
  let Γ := -N;
  let f := fun x => T x + (1/2:ℝ) • B x x;
  ∀ incl : Ah → S.Configuration,
    (∀ x y z, S.Equivalent x y → S.Equivalent y z → S.Equivalent x z) →
    (∀ x y, S.Equivalent (incl x) (incl y) → f x = σ (-Γ x) → f y = σ (-Γ y)) →
  ∀ (dA : (U × ℝ) →L[ℝ] Ah) (L : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (U × ℝ) →L[ℝ] (Ah × ℝ) →L[ℝ] (Ah × ℝ)),
    (∀ (a : Core 0 (m+1)) (x : U), x.val = jet 0 (m+1) a →
      ∀ c : ℝ, let V := (fun p => φ p • a.val.val p) + c • cR;
        ∀ hV : SmoothTensor ad V, WPhys 1 m (dA (x,c)) (firstA V hV)) →
    (∀ (z : U × ℝ) (x : Ah) (g' : Tensor 0) (t : Tensor 1),
      WPhys 0 (m+1) z.1 (g' - z.2 • cR) → WPhys 1 m x t →
      ∃ w : Tensor 1, WPhys 1 m (L z x) w ∧
        ∀ (q : P) (v : Tan q), w q ![v] = Br q (g' q 0) (t q ![v])) →
    (∀ z p, H z p = (L z p.1 - p.2 • dA z,0)) →
    (∀ x z, S.Equivalent (incl x) (incl (
        letI : IsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))));
        (NormedSpace.exp (H z) (x,1)).1))) →
  ∀ (Λ : V →L[ℝ] ℝ) (e : (U × ℝ) ≃L[ℝ] ↥Λ.ker),
    (∀ x, Λ (N x) = 0) → (∀ z, N (dA z) = -(e z).val) →
  ∀ (ρ : ℂ → Ah →L[ℝ] Ah) (w₀ : ℂ), ‖w₀‖ = 1 →
  let R := ρ w₀;
  let projOne := (1/2:ℝ) • (ContinuousLinearMap.id ℝ Ah - R.comp R);
  let J₁ := R.comp projOne;
  let rot := fun (p : P) (x z : ASDAdjoint.Fiber E p) =>
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber p);
    ∀ t : E.Fiber p, (2 : ℂ) • op z t =
      (op x t - op x (op (j p 0) t)) +
      (op (j p 0) (op x t) - op (j p 0) (op x (op (j p 0) t)));
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, S.Equivalent (incl x) (incl (ρ w x))) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
      ρ w x = x - projOne x + (w*w).re • projOne x + (w*w).im • J₁ x) →
    (∀ x, R (R (R (R x))) = x) →
    (∀ x, J₁ (projOne x) = J₁ x) → (∀ x, J₁ (J₁ x) = -projOne x) →
    (∀ x, projOne x = 0 → B x x = 0) → (∀ x, projOne x = 0 → T x = 0 → x = 0) →
    (∀ (x : Ah) (t t' : Tensor 1), Phys 1 m x t → Phys 1 m (R x) t' →
      ∀ᵐ p ∂μ, ∀ v : Tan p, rot p (t p ![v]) (t' p ![v])) →
    (∀ x, ∀ᵐ p ∂μ, ∃ y z : Tensor 0,
      CFCMetricReadout.originalTensorReadout (V := Adj) ad g p b (y p) = (N x).val 0 p ∧
      CFCMetricReadout.originalTensorReadout (V := Adj) ad g p b (z p) = (N (R x)).val 0 p ∧
      rot p (y p 0) (z p 0)) →
    ∀ a : ℕ → Ah, CauchySeq (fun n => ι (a n)) →
      (∀ n, f (a n) = σ (-Γ (a n))) →
      ∃ (k : ℕ) (y : ℕ → Ah), (∀ n, S.Equivalent (incl (a (n+k))) (incl (y n))) ∧
         CauchySeq y ∧ ∀ n, f (y n) = σ (-Γ (y n)) := high_from_same_observed_inverse.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneObservedGaugeInverseGivesTheActualHighPhaseSequence
