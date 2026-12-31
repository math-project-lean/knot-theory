import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRepresentativeIdentifiesItsActualFirstNativeJet
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice

import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightDriftAndCartanColumnWithMetricTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

import KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000





namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualHighCoulombCoreChartAndOperators
universe u

private def expectedCoreOperators : Prop :=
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
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
      readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    ∀ ζ : Tensor 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : Tan q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ (region false) then Real.smoothTransition (readTime false q-2) else 0;
      let cR : Tensor 0 := fun q => χ q • ζ q;
      let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
      let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
      let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
      let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
      ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
        (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
        let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
          ⟨x.val,by
            change x.val ∈ Native p k
            rw [← hX p k]
            exact x.property⟩;
        let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let s := S.order;
        let Sob := fun (p k : ℕ) => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
        let Ah := X 1 s;
        let Xh := WithLp 2 (X 0 (s+1) × ℝ);
        let Yh := X 0 (s-1);
        ∀ (q₀ : P) (A : S.Solution) (aRef : Tensor 1) (aH : Ah),
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1)
            (fun _ => 1) A.val aRef →
          Phys 1 s aH aRef → CovariantSobolev.SmoothTensor ad aRef →
          let Ac := ASDAdjoint.addToConnection E Aref aRef;
          ∀ DA : ASDAdjoint.NativeAdjointConnection E J Ac,
            let ΔA := scalarNativeDeltaCore E J g Ac DA;
            let firstA := fun (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) =>
              fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q;
            let scalar := fun (T : Tensor 0) (q : P) => S.weight q • T q;
            let invScale := fun (T : Tensor 0) (q : P) => (S.weight q)⁻¹ • T q;
            let coeff := fun (T : Tensor 0) =>
              CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T 0;
              ∃ (encAh : Ah ≃ₜ Sob 1 s) (encXh : Xh → Sob 0 (s+1))
                (readAh : Ah → Tensor 1) (readDh : Xh → Tensor 0)
                (cartan : Xh →L[ℝ] ℝ) (incl : Ah → S.Configuration)
                (dA : Xh →L[ℝ] Ah) (gauge : Ah →L[ℝ] Yh)
                (bracket : Xh →L[ℝ] Ah →L[ℝ] Ah),
                (∀ x, (encAh x).val = x.val) ∧
                Continuous encXh ∧ (∀ d, (encXh d).val = (WithLp.ofLp d).1.val) ∧
                (∀ d, cartan d = (WithLp.ofLp d).2) ∧
                CovariantSobolev.SmoothTensor ad cR ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR ∧
                (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s
                  S.weight (encAh x) (readAh x)) ∧
                (∀ d, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 (s+1)
                  S.weight (encXh d) (readDh d - cartan d • cR)) ∧
                (∀ d : Xh, Continuous (fun q : P =>
                  (⟨q,readDh d q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E)))) ∧
                (∀ x y : Ah, ∀ t : ℝ, readAh (x+t•y) = readAh x+t•readAh y) ∧
                (∀ d e : Xh, ∀ t : ℝ, readDh (d+t•e) = readDh d+t•readDh e) ∧
                Continuous incl ∧ Function.Injective incl ∧ incl 0 = A.val ∧
                (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1)
                  (fun _ => 1) (incl x) (aRef+readAh x)) ∧
                (∀ (d : Xh) (a : Ah), ∀ᵐ q ∂μ, ∀ v : Tan q,
                  readAh (bracket d a) q ![v] =
                    originalAdjointCommutator (E.Fiber q) (readDh d q 0) (readAh a q ![v])) ∧
                (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
                  ∀ c : ℝ, readDh (WithLp.toLp 2 (x,c)) = scalar u.val.val + c • cR) ∧
                (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
                  ∀ c : ℝ,
                    let f := scalar u.val.val + c • cR;
                    ∀ hf : CovariantSobolev.SmoothTensor ad f,
                      Phys 1 s (dA (WithLp.toLp 2 (x,c))) (firstA 0 f hf)) ∧
                ∀ (b : Ah) (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T),
                  Phys 1 s b T →
                  (fun q : P => (gauge b).val.ofLp 0 q) =ᵐ[μ]
                    coeff (invScale (originalScalarMetricTrace E g (firstA 1 T hT)))

open private maps_core_closure from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
open private originalNativeAdjoint_difference_on_smoothGerm from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations

private def initialSlots {m n : ℕ} (h : m ≤ n) (V : ℕ → Type*)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] :
    PiLp 2 (fun i : Fin (n+1) => V i.val) →L[ℝ] PiLp 2 (fun i : Fin (m+1) => V i.val) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun i : Fin (m+1) => V i.val)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin (m+1) =>
      PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin (n+1) => V j.val) (Fin.castLE (Nat.succ_le_succ h) i)))


open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped MeasureTheory

open private smooth_smul first_add first_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private originalTensorReadout_bijective from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

open private smooth_smul_fun first_weight first_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace

theorem the_same_original_high_chart_has_its_literal_gradient_codifferential_and_bracket :
    expectedCoreOperators.{u} := by
  classical
  intro K disk ν omega S G P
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
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ ad Tan TanMap AdjMap cyl em off hGeom hReg hWeight hTan hAdj
    region readTime hOpen hDis hRegion hTime Tensor ζ hζ hζPar χ cR Jet Native Core coreJet
    X hX enc Phys s Sob Ah Xh Yh q₀ A aRef aH hRef haH haRef Ac DA ΔA firstA scale invScale
    coeff
  obtain ⟨encAh,encXh,readAh,readDh,cartan,Wphi,incl,hEncAh,hEncXh,hEncXhVal,hCart,
    hcR,hcRO,hReadAh,hReadDh,hReadDhCont,hReadAhAdd,hReadDhAdd,hReadAhCore,hReadDhCore,
    hInclCont,hInclInj,hInclZero,hInclVal,hInclPhys,hLowerRead⟩ :=
    OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration.the_actual_high_native_chart_recovers_the_same_physical_reads_and_original_configuration
      S hGeom hReg hWeight hTan hAdj region readTime hOpen hDis hRegion hTime ζ hζ hζPar X hX
      q₀ A aRef hRef
  obtain ⟨D,dStar,hDnorm,hStarnorm,hDCore,hStarCore,hDSlots,hStarSlots,hLap⟩ :=
    OriginalASDActualNativeReferenceGradientAndCodifferential.the_same_original_reference_first_derivatives_extend_and_compose_on_the_high_native_domain
      S hGeom X hX
  obtain ⟨B01,B11,BR,B,h01Core,h01Phys,h11Core,h11Phys,hBRCore,hBVal,hBPhys⟩ :=
    OriginalASDActualHighWeightedCommutatorProducts.the_original_high_commutator_respects_both_native_products_and_the_same_cartan_value
      S hGeom hReg hWeight hTan hAdj region readTime hOpen hDis hRegion hTime ζ hζ hζPar X hX
  obtain ⟨hcR',M,tau,trc,hMCore,hMPhys,hTauCore,hTraceNorm,hTraceCore,hTraceSlots⟩ :=
    OriginalASDActualWeightDriftAndCartanColumnWithMetricTrace.the_same_original_weight_drift_cartan_derivative_and_negative_metric_trace_extend_on_native_jets
      S hGeom hReg hWeight hTan hAdj region readTime hOpen hDis hRegion hTime ζ hζ hζPar X hX
  let W := ASDAdjoint.Fiber E
  let b := ASDDomains.coefficientBasis
  let jv (p j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j
  let jread {p : ℕ} (T : Tensor p) := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T
  have hjRead (p k : ℕ) (u : Core p k) (j : Fin (k+1)) :
      (fun q => (coreJet p k u).ofLp j q) =ᵐ[μ]
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) u.val.val j.val :=
    (u.val.property.2 j).coeFn_toLp
  have hs : 4 ≤ s := hGeom.order_admissible
  have hk : s-1+1 = s := by omega
  let lowCore (p m n : ℕ) (h : m ≤ n) (u : Core p n) : Core p m :=
    ⟨⟨u.val.val,u.val.property.1,
      fun j => u.val.property.2 (Fin.castLE (Nat.succ_le_succ h) j)⟩,u.property⟩
  let downRaw (p m n : ℕ) (h : m ≤ n) : Jet p n →L[ℝ] Jet p m :=
    initialSlots h (fun j => Lp (jv p j) 2 μ)
  have downVal (p m n : ℕ) (h : m ≤ n) (x : Jet p n) (j : Fin (m+1)) :
      (downRaw p m n h x).ofLp j = x.ofLp (Fin.castLE (Nat.succ_le_succ h) j) := rfl
  have downCore (p m n : ℕ) (h : m ≤ n) (u : Core p n) :
      downRaw p m n h (coreJet p n u) = coreJet p m (lowCore p m n h u) := by
    apply PiLp.ext
    intro j
    exact Lp.ext ((hjRead p n u (Fin.castLE (Nat.succ_le_succ h) j)).trans
      (hjRead p m (lowCore p m n h u) j).symm)
  let down (p m n : ℕ) (h : m ≤ n) : X p n →L[ℝ] X p m :=
    ((downRaw p m n h).domRestrict (X p n)).codRestrict (X p m)
      (maps_core_closure (downRaw p m n h) (coreJet p n) (coreJet p m)
        (hX p n) (hX p m) (fun u => ⟨lowCore p m n h u,downCore p m n h u⟩))
  have downZero (p m n : ℕ) (h : m ≤ n) (x : X p n) :
      (down p m n h x).val.ofLp 0 = x.val.ofLp 0 := by
    change (downRaw p m n h x.val).ofLp 0 = x.val.ofLp 0
    rw [downVal]
    rfl
  let downScalar : X 0 (s+1) →L[ℝ] X 0 s := down 0 s (s+1) (Nat.le_succ s)
  let downForm : Ah →L[ℝ] X 1 (s-1) := down 1 (s-1) s (Nat.sub_le s 1)
  let pr : Xh →L[ℝ] X 0 (s+1) :=
    (ContinuousLinearMap.fst ℝ (X 0 (s+1)) ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (X 0 (s+1)) ℝ).toContinuousLinearMap
  let dA : Xh →L[ℝ] Ah :=
    (D 0 s + (M 0 s).comp downScalar - B01.flip aH).comp pr +
      cartan.smulRight (tau s - BR aH)
  let starIn : Ah →L[ℝ] X 1 (s-1+1) := down 1 (s-1+1) s hk.le
  let star : Ah →L[ℝ] Yh := (dStar (s-1)).comp starIn
  let gauge : Ah →L[ℝ] Yh :=
    star + (trc (s-1)).comp ((M 1 (s-1)).comp downForm + B11 aH)
  have readPhys (x : Ah) : Phys 1 s x (readAh x) := by
    have hEq : encAh x = enc 1 s x := Subtype.ext (hEncAh x)
    simpa only [hEq] using hReadAh x
  have scalarReadPhys (d : Xh) :
      Phys 0 (s+1) (WithLp.ofLp d).1 (readDh d - (WithLp.ofLp d).2 • cR) := by
    have hEq : encXh d = enc 0 (s+1) (WithLp.ofLp d).1 := Subtype.ext (hEncXhVal d)
    simpa only [hEq,hCart] using hReadDh d
  obtain ⟨_,hw,_⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hReg
  have hw0 (q : P) : S.weight q ≠ 0 := (hWeight q).1.ne'
  have hwInv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (S.weight q)⁻¹) := hw.inv₀ hw0
  let reads (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := W) (p := p) ad g q b
  have cfc_read {p : ℕ} (T : Tensor p) (q : P) :
      jread T q = reads p q (T q) := by
    apply PiLp.ext
    intro a
    simp [jread,reads,CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value] <;> rfl
  have j0_read {p : ℕ} (T : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0 q = jread T q := by
    apply PiLp.ext
    intro a
    simp only [jread,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    change CovariantSobolev.metricFiberCoefficient ad b q
      (T q (fun j => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (a.1 j)) q)) a.2 =
      CovariantSobolev.metricFiberCoefficient ad b q
      (T q (fun j => CovariantSobolev.metricFrame g q (a.1 j))) a.2
    simp only [FiberBundle.extend_apply_self] <;> rfl
  have physical_congr {p k : ℕ} {x : X p k} {U V : Tensor p}
      (h : ∀ᵐ q ∂μ, U q = V q) (hU : Phys p k x U) : Phys p k x V := by
    change jread U =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at hU
    change jread V =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q)
    filter_upwards [h,hU] with q hq hr
    simp only [cfc_read] at hr ⊢
    rwa [← hq]
  have physical_from_core (p k : ℕ) (u : Core p k) (x : X p k)
      (hx : x.val = coreJet p k u) : Phys p k x (fun q => S.weight q • u.val.val q) := by
    change jread (fun q => S.weight q • u.val.val q) =ᵐ[μ]
      (fun q => S.weight q • x.val.ofLp 0 q)
    rw [hx]
    filter_upwards [hjRead p k u 0] with q hq
    change (coreJet p k u).ofLp 0 q = CovariantSobolev.weightedJet ad g Dref.val b
      (fun _ => 1) u.val.val 0 q at hq
    have hq' : (coreJet p k u).ofLp 0 q = jread u.val.val q :=
      hq.trans (j0_read u.val.val q)
    simp only [cfc_read] at hq' ⊢
    rw [hq']
    exact map_smul (reads p q) _ _
  have physical_add (p k : ℕ) (x y : X p k) (U V : Tensor p)
      (hU : Phys p k x U) (hV : Phys p k y V) : Phys p k (x+y) (U+V) := by
    change jread U =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at hU
    change jread V =ᵐ[μ] (fun q => S.weight q • y.val.ofLp 0 q) at hV
    change jread (U+V) =ᵐ[μ] (fun q => S.weight q • (x.val.ofLp 0 + y.val.ofLp 0) q)
    filter_upwards [hU,hV,Lp.coeFn_add (x.val.ofLp 0) (y.val.ofLp 0)] with q hUq hVq hxy
    simp only [cfc_read] at hUq hVq ⊢
    change (reads p q) (U q + V q) = _
    rw [map_add,hUq,hVq,hxy]
    change _ = S.weight q • (x.val.ofLp 0 q + y.val.ofLp 0 q)
    exact (smul_add _ _ _).symm
  have physical_smul (p k : ℕ) (x : X p k) (U : Tensor p) (c : ℝ)
      (hU : Phys p k x U) : Phys p k (c • x) (c • U) := by
    change jread U =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at hU
    change jread (c • U) =ᵐ[μ] (fun q => S.weight q • (c • x.val.ofLp 0) q)
    filter_upwards [hU,Lp.coeFn_smul c (x.val.ofLp 0)] with q hUq hc
    simp only [cfc_read] at hUq ⊢
    change (reads p q) (c • U q) = _
    rw [map_smul,hUq,hc,Pi.smul_apply,smul_comm c (S.weight q)]
  have physical_sub (p k : ℕ) (x y : X p k) (U V : Tensor p)
      (hU : Phys p k x U) (hV : Phys p k y V) : Phys p k (x-y) (U-V) := by
    have hNeg : ((-1 : ℝ) • V) = -V := by
      funext q
      exact neg_one_smul ℝ (V q)
    simpa only [hNeg,neg_one_smul,sub_eq_add_neg] using
      physical_add p k x ((-1 : ℝ) • y) U ((-1 : ℝ) • V)
        hU (physical_smul p k y V (-1) hV)
  have physical_down (p m n : ℕ) (h : m ≤ n) (x : X p n) (T : Tensor p)
      (hT : Phys p n x T) : Phys p m (down p m n h x) T := by
    change jread T =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at hT
    change jread T =ᵐ[μ] (fun q => S.weight q • (down p m n h x).val.ofLp 0 q)
    rw [downZero]
    exact hT
  have physical_normalized (p k : ℕ) (x : X p k) (T : Tensor p) (hT : Phys p k x T) :
      (fun q => x.val.ofLp 0 q) =ᵐ[μ] jread (fun q => (S.weight q)⁻¹ • T q) := by
    change jread T =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at hT
    filter_upwards [hT] with q hq
    simp only [cfc_read] at hq ⊢
    change _ = (reads p q) ((S.weight q)⁻¹ • T q)
    rw [map_smul,hq,inv_smul_smul₀ (hw0 q)]
  have brSwap (q : P) (u v : W q) :
      originalAdjointCommutator (E.Fiber q) u v = -originalAdjointCommutator (E.Fiber q) v u := by
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ u).comp (ASDAdjoint.AdjointFiber.toEnd _ v) -
      (ASDAdjoint.AdjointFiber.toEnd _ v).comp (ASDAdjoint.AdjointFiber.toEnd _ u) = -(_ - _)
    rw [neg_sub]
  let firstRef (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) : Tensor (p+1) :=
    fun q => AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q
  let drift (q : P) (v : Tan q) := (S.weight q)⁻¹ * mvfderiv (𝓡 4) S.weight q v
  have weightCancel (q : P) (v : Tan q) (z : W q) :
      drift q v • (S.weight q • z) = mvfderiv (𝓡 4) S.weight q v • z := by
    rw [smul_smul]
    have hh : drift q v * S.weight q = mvfderiv (𝓡 4) S.weight q v := by
      dsimp [drift]
      field_simp [hw0 q]
    rw [hh]
  have brCartan : ∃ T : Tensor 1, Phys 1 s (BR aH) T ∧
      ∀ᵐ q ∂μ, ∀ v : Tan q, T q ![v] =
        originalAdjointCommutator (E.Fiber q) (cR q 0) (aRef q ![v]) := by
    have hZ : Phys 0 (s+1) (0 : X 0 (s+1)) (0 : Tensor 0) := by
      change jread (0 : Tensor 0) =ᵐ[μ] (fun q => S.weight q • (0 : Lp (jv 0 0) 2 μ) q)
      filter_upwards [Lp.coeFn_zero (E := jv 0 0) (p := 2) (μ := μ)] with q hq
      rw [cfc_read]
      change (reads 0 q) 0 = _
      rw [map_zero]
      change _ = S.weight q • (0 : Lp (jv 0 0) 2 μ) q
      simpa only [Pi.zero_apply,smul_zero] using congrArg (fun v : jv 0 0 => S.weight q • v) hq.symm
    let w : Xh := WithLp.toLp 2 ((0 : X 0 (s+1)),(1 : ℝ))
    have h0 : Phys 0 (s+1) (WithLp.ofLp w).1 (cR - (WithLp.ofLp w).2 • cR) := by
      change Phys 0 (s+1) 0 (cR - (1 : ℝ) • cR)
      simpa only [one_smul,sub_self] using hZ
    obtain ⟨T,hT,hC⟩ := hBPhys w aH cR aRef h0 haH
    have he : B w aH = BR aH := by
      rw [hBVal]
      change B01 0 aH + (1 : ℝ) • BR aH = _
      simp
    exact ⟨T,he ▸ hT,hC⟩
  have gradient_core (u : Core 0 (s+1)) (x : X 0 (s+1))
      (hx : x.val = coreJet 0 (s+1) u) (c : ℝ)
      (hf : CovariantSobolev.SmoothTensor ad (scale u.val.val + c • cR)) :
      Phys 1 s (dA (WithLp.toLp 2 (x,c))) (firstA 0 (scale u.val.val + c • cR) hf) := by
    let U := u.val.val
    let PU := scale U
    have hu : CovariantSobolev.SmoothTensor ad U := u.val.property.1
    have hpu : CovariantSobolev.SmoothTensor ad PU := smooth_smul_fun E J S.weight hw U hu
    have hcu : CovariantSobolev.SmoothTensor ad (c • cR) := smooth_smul E J cR hcR c
    have hU : Phys 0 (s+1) x PU := physical_from_core 0 (s+1) u x hx
    obtain ⟨v,hv,hD⟩ := hDCore 0 s u x hx
    have hD' : Phys 1 s (D 0 s x) (fun q => S.weight q • firstRef 0 U hu q) := by
      have ht := physical_from_core 1 s v (D 0 s x) hD
      have he : v.val.val = firstRef 0 U hu := hv
      rwa [he] at ht
    obtain ⟨TD,hTD,hDrift⟩ := hMPhys 0 s (downScalar x) PU
      (physical_down 0 s (s+1) (Nat.le_succ s) x PU hU)
    obtain ⟨TB,hTB,hBracket⟩ := h01Phys x aH PU aRef hU haH
    obtain ⟨tv,htv,hTau⟩ := hTauCore s
    have hT' : Phys 1 s (tau s) (firstRef 0 cR hcR) := by
      apply physical_congr (U := fun q => S.weight q • tv.val.val q)
        _ (physical_from_core 1 s tv (tau s) htv)
      filter_upwards with q
      rw [hTau q,smul_inv_smul₀ (hw0 q)]
    obtain ⟨TR,hTR,hCartanBr⟩ := brCartan
    have h := physical_add 1 s
      (D 0 s x + M 0 s (downScalar x) - B01 x aH) (c • (tau s - BR aH))
      ((fun q => S.weight q • firstRef 0 U hu q) + TD - TB) (c • (firstRef 0 cR hcR - TR))
      (physical_sub 1 s _ _ _ _ (physical_add 1 s _ _ _ _ hD' hTD) hTB)
      (physical_smul 1 s _ _ c (physical_sub 1 s _ _ _ _ hT' hTR))
    have he : dA (WithLp.toLp 2 (x,c)) =
        D 0 s x + M 0 s (downScalar x) - B01 x aH + c • (tau s - BR aH) := by
      change D 0 s x + M 0 s (downScalar x) - B01 x aH +
        cartan (WithLp.toLp 2 (x,c)) • (tau s - BR aH) = _
      rw [hCart] <;> rfl
    rw [he]
    apply physical_congr _ h
    filter_upwards [hDrift,hBracket,hCartanBr] with q hDr hBr hCr
    apply ContinuousMultilinearMap.ext
    intro v
    let t := v 0
    have hv1 : v = ![t] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have hv2 : v = Fin.cons t (0 : Fin 0 → Tan q) := funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl
    have hAppend : Fin.append (0 : Fin 0 → Tan q) ![t] = ![t] := by
      funext i
      change Fin 1 at i
      rw [Subsingleton.elim i 0]
      rfl
    have hDA := first_connection S aRef DA (PU + c • cR) hf q v
    have hAdd := congrArg (fun Z : Tensor 1 => Z q v)
      (first_add E J g Aref Dref PU (c • cR) hpu hcu)
    have hSm := congrArg (fun Z : Tensor 1 => Z q v)
      (first_smul E J g Aref Dref cR hcR c)
    have hW := first_weight S S.weight hw U hu q v
    have hV : (fun i : Fin 0 => v i.succ) = 0 := Subsingleton.elim _ _
    have hA : (fun _ : Fin 1 => v 0) = ![t] := funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl
    have hDr' : TD q v = mvfderiv (𝓡 4) S.weight q t • U q 0 := by
      rw [hv2,hDr]
      exact weightCancel q t (U q 0)
    have hBr' : TB q v = originalAdjointCommutator (E.Fiber q) (PU q 0) (aRef q ![t]) := by
      calc
        TB q v = TB q (Fin.append (0 : Fin 0 → Tan q) ![t]) :=
          congrArg (TB q) (hv1.trans hAppend.symm)
        _ = _ := hBr 0 ![t]
    have hCr' : TR q v = originalAdjointCommutator (E.Fiber q) (cR q 0) (aRef q ![t]) := by
      rw [hv1]
      exact hCr t
    have hLin : originalAdjointCommutator (E.Fiber q) (aRef q ![t])
        ((PU + c • cR) q 0) =
        originalAdjointCommutator (E.Fiber q) (aRef q ![t]) (PU q 0) +
        c • originalAdjointCommutator (E.Fiber q) (aRef q ![t]) (cR q 0) := by
      let L := originalAdjointCommutatorLinear (E.Fiber q) (aRef q ![t])
      change L (PU q 0 + c • cR q 0) = L (PU q 0) + c • L (cR q 0)
      rw [map_add,map_smul]
    change ((S.weight q • firstRef 0 U hu q v + TD q v) - TB q v) +
      c • (firstRef 0 cR hcR q v - TR q v) = firstA 0 (PU + c • cR) hf q v
    change firstA 0 (PU + c • cR) hf q v = _ at hDA
    change firstRef 0 (PU + c • cR) hf q v = firstRef 0 PU hpu q v +
      firstRef 0 (c • cR) hcu q v at hAdd
    change firstRef 0 (c • cR) hcu q v = c • firstRef 0 cR hcR q v at hSm
    change firstRef 0 PU hpu q v = _ at hW
    rw [hDA,hA,hV,hAdd,hSm,hW,hV,hLin,hDr',hBr',hCr']
    rw [brSwap q (PU q 0) (aRef q ![t]),brSwap q (cR q 0) (aRef q ![t])]
    simp only [sub_neg_eq_add,smul_add]
    dsimp only [t, firstRef]
    abel
  have bracketPhysical (d : Xh) (a : Ah) : ∀ᵐ q ∂μ, ∀ v : Tan q,
      readAh (B d a) q ![v] =
        originalAdjointCommutator (E.Fiber q) (readDh d q 0) (readAh a q ![v]) := by
    obtain ⟨T,hT,hBracket⟩ := hBPhys d a (readDh d) (readAh a) (scalarReadPhys d) (readPhys a)
    have h1 := readPhys (B d a)
    change jread (readAh (B d a)) =ᵐ[μ] (fun q => S.weight q • (B d a).val.ofLp 0 q) at h1
    change jread T =ᵐ[μ] (fun q => S.weight q • (B d a).val.ofLp 0 q) at hT
    filter_upwards [h1.trans hT.symm,hBracket] with q hq hb v
    have he : readAh (B d a) q = T q := by
      change jread (readAh (B d a)) q = jread T q at hq
      apply (originalTensorReadout_bijective E J g q 1).1
      simpa only [cfc_read,reads] using hq
    rw [he]
    exact hb v
  have j1_read (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 1 q =
        jread (firstRef p T hT) q := by
    apply PiLp.ext
    intro a
    simp only [jread,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    let v := fun i : Fin (p+1) => CovariantSobolev.metricFrame g q (a.1 i)
    have he := congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val T hT q) v
    change CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g Dref.val T 1 q v) a.2 =
      CovariantSobolev.metricFiberCoefficient ad b q (firstRef p T hT q v) a.2
    rw [← he] <;> rfl
  have diagIndex (a : Fin 0 → Fin 4) (i : Fin 4) (e : 2 = 0+2) :
      (fun z : Fin 2 => Fin.addCases (m := 0) (n := 2) a
        (fun _ : Fin 2 => i) (Fin.cast e z)) = fun _ : Fin 2 => i := by
    funext z
    fin_cases z <;> rfl
  have gauge_physical (x : Ah) (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T)
      (hx : Phys 1 s x T) :
      (fun q : P => (gauge x).val.ofLp 0 q) =ᵐ[μ]
        coeff (invScale (originalScalarMetricTrace E g (firstA 1 T hT))) := by
    let k := s-1
    let U : Tensor 1 := fun q => (S.weight q)⁻¹ • T q
    have hU : CovariantSobolev.SmoothTensor ad U :=
      smooth_smul_fun E J (fun q => (S.weight q)⁻¹) hwInv T hT
    let j : Fin (k+1+1) := ⟨1,by omega⟩
    have hsP : Phys 1 (k+1) (starIn x) T := physical_down 1 (k+1) s hk.le x T hx
    have hFirst :
        (fun q : P => (starIn x).val.ofLp j q) =ᵐ[μ] jread (firstRef 1 U hU) := by
      have h := (OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets.same_smooth_normalized_physical_value_has_all_its_actual_closure_jets
        S hGeom 1 (k+1) S.weight hw (fun q => (hWeight q).1) (enc 1 (k+1) (starIn x))
        T hT hsP j).1
      filter_upwards [h] with q hq
      exact hq.trans (j1_read 1 U hU q)
    obtain ⟨TD,hTD,hDR⟩ := hMPhys 1 k (downForm x) T
      (physical_down 1 k s (Nat.sub_le s 1) x T hx)
    obtain ⟨TB,hTB,hBR⟩ := h11Phys aH x aRef T haH hx
    let mix : X 2 k := M 1 k (downForm x) + B11 aH x
    have hPhysMix := physical_add 2 k _ _ TD TB hTD hTB
    have hMix :
        (fun q : P => mix.val.ofLp 0 q) =ᵐ[μ] jread (fun q => (S.weight q)⁻¹ • (TD+TB) q) :=
      physical_normalized 2 k mix (TD+TB) hPhysMix
    have hStar := hStarSlots k (starIn x) 0
    have hTr := hTraceSlots k mix 0
    have hAdd := Lp.coeFn_add ((star x).val.ofLp 0) ((trc k mix).val.ofLp 0)
    have hDriftDiag : ∀ᵐ q ∂μ, ∀ v : Tan q, TD q ![v,v] = drift q v • T q ![v] := by
      filter_upwards [hDR] with q hq v
      change TD q (Fin.cons v ![v]) = _
      exact hq v ![v]
    have hBracketDiag : ∀ᵐ q ∂μ, ∀ v : Tan q, TB q ![v,v] =
        originalAdjointCommutator (E.Fiber q) (aRef q ![v]) (T q ![v]) := by
      filter_upwards [hBR] with q hq v
      have hAppend : Fin.append (![v] : Fin 1 → Tan q) (![v] : Fin 1 → Tan q) = ![v,v] := by
        funext i
        fin_cases i <;> rfl
      rw [← hAppend]
      exact hq ![v] ![v]
    let diag (i : Fin 4) (l : (Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension) :
        (Fin 2 → Fin 4) × Fin ASDDomains.coefficientDimension := (fun _ => i,l.2)
    have hStarRead : ∀ᵐ q ∂μ, ∀ l, (star x).val.ofLp 0 q l =
        -(∑ i : Fin 4, jread (firstRef 1 U hU) q (diag i l)) := by
      filter_upwards [hFirst,hStar] with q hF hs l
      change (starIn x).val.ofLp j q = jread (firstRef 1 U hU) q at hF
      have h := hs l
      simp only [Fin.val_zero,CovariantSobolev.tensorRank,diagIndex] at h
      change (star x).val.ofLp 0 q l =
        -(∑ i : Fin 4, (starIn x).val.ofLp j q (diag i l)) at h
      rw [hF] at h
      exact h
    have hTraceRead : ∀ᵐ q ∂μ, ∀ l, (trc k mix).val.ofLp 0 q l =
        -(∑ i : Fin 4, jread (fun q => (S.weight q)⁻¹ • (TD+TB) q) q (diag i l)) := by
      filter_upwards [hMix,hTr] with q hM ht l
      change mix.val.ofLp 0 q = jread (fun q => (S.weight q)⁻¹ • (TD+TB) q) q at hM
      have h := ht l
      simp only [Fin.val_zero,CovariantSobolev.tensorRank,diagIndex] at h
      change (trc k mix).val.ofLp 0 q l = -(∑ i : Fin 4, mix.val.ofLp 0 q (diag i l)) at h
      rw [hM] at h
      exact h
    have hGaugeRead : (fun q : P => (gauge x).val.ofLp 0 q) =ᵐ[μ]
        (fun q => (star x).val.ofLp 0 q + (trc k mix).val.ofLp 0 q) := by
      filter_upwards [hAdd] with q hq
      exact hq
    exact OriginalASDHighGaugePhysicalDiagonalTrace.the_same_original_high_gauge_diagonal_reads_give_its_literal_physical_trace
      S hw0 hw aRef haRef DA T hT hU TD TB hDriftDiag hBracketDiag
      (fun q => (star x).val.ofLp 0 q) (fun q => (trc k mix).val.ofLp 0 q)
      (fun q => (gauge x).val.ofLp 0 q) hStarRead hTraceRead hGaugeRead
  exact ⟨encAh, encXh, readAh, readDh, cartan, incl, dA, gauge, B,
    hEncAh, hEncXh, hEncXhVal, hCart, hcR, hcRO, hReadAh, hReadDh, hReadDhCont,
    hReadAhAdd, hReadDhAdd, hInclCont, hInclInj, hInclZero, hInclPhys, bracketPhysical,
    hReadDhCore, gradient_core, gauge_physical⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDActualHighCoulombCoreChartAndOperators
