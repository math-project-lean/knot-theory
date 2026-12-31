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
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations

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

section ExpectedPhysicalContract
universe u v

def the_actual_weighted_small_gauge_has_its_physical_action_and_same_coulomb_correctionExpected : Prop :=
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
  (letI := S.endGeometry.fiberBundle;
    letI := S.endGeometry.vectorBundle;
    let EM := ASDWeightedGauge.EndModel;
    let EF := ASDWeightedGauge.EndFiber E;
    ∀ a : P, @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
      (fun q => ((trivializationAt EM EF q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt EM EF a).symmL ℝ q))) →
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
  let Tensor := ASDAdjoint.CovariantTensor E;
  let W := fun (p k : ℕ) => ASDDomains.Sobolev E J S.atlas g S.measure Aref Dref p k;
  let Phys := fun (p k : ℕ) (w : P → ℝ) (x : W p k) (T : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g S.measure Aref Dref p k w x T;
  let Gauge := S.Gauge;
  let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g
    S.measure S.order J S.reference Dref S.nativeEnd (fun _ => 1);
  let gm := ASDWeightedGauge.gaugeMap E S.endGeometry S.atlas g
    S.measure Aref S.nativeEnd S.order;
  ∀ (A : S.Solution) (aRef : Tensor 1) (aH : W 1 S.order),
    Phys 1 (S.order-1) (fun _ => 1) A.val aRef → Phys 1 S.order S.weight aH aRef →
    let Ac := ASDAdjoint.addToConnection E Aref aRef;
    ∀ (DA : ASDAdjoint.NativeAdjointConnection E J Ac),
    ∀ (Ah Xh Yh : Type v)
      [NormedAddCommGroup Ah] [NormedSpace ℝ Ah] [CompleteSpace Ah]
      [NormedAddCommGroup Xh] [NormedSpace ℝ Xh] [CompleteSpace Xh]
      [NormedAddCommGroup Yh] [NormedSpace ℝ Yh] [CompleteSpace Yh],
    ∀ (encAh : Ah ≃ₜ W 1 S.order) (encXh : Xh → W 0 (S.order+1))
      (readAh : Ah → Tensor 1) (readDh : Xh → Tensor 0) (cartan : Xh →L[ℝ] ℝ)
      (zeta : Tensor 0),
      Continuous encXh →
      (∀ q ∈ region false, ‖zeta q 0‖ = 1 ∧
        ∀ v : TangentSpace (𝓡 4) q, CovariantSobolev.jetAt ad g Dref.val zeta 1 q ![v] = 0) →
      let cR : Tensor 0 := fun q =>
        (@ite ℝ (q ∈ region false) (Classical.propDecidable _) (Real.smoothTransition (readTime false q - 2)) 0) • zeta q;
      CovariantSobolev.SmoothTensor ad cR →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR →
      (∀ a, Phys 1 S.order S.weight (encAh a) (readAh a)) →
      (∀ ξ, Phys 0 (S.order+1) S.weight (encXh ξ) (readDh ξ - cartan ξ • cR)) →
      (∀ ξ : Xh, Continuous (fun q =>
        (⟨q,readDh ξ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E)))) →
      (∀ a b : Ah, ∀ c : ℝ, readAh (a+c•b) = readAh a+c•readAh b) →
      (∀ ξ η : Xh, ∀ c : ℝ, readDh (ξ+c•η) = readDh ξ+c•readDh η) →
      ∀ (incl : Ah → S.Configuration), Continuous incl → Function.Injective incl → incl 0 = A.val →
        (∀ a : Ah, Phys 1 (S.order-1) (fun _ => 1) (incl a) (aRef+readAh a)) →
      ∀ (dA : Xh →L[ℝ] Ah) (bracket : Xh →L[ℝ] Ah →L[ℝ] Ah)
        (gauge : Ah →L[ℝ] Yh) (Eh : Xh ≃L[ℝ] Yh),
        (∀ ξ : Xh, CovariantWeakSobolev.WeakCovariantDerivative ad g DA.val
          ASDDomains.coefficientBasis (readDh ξ) (readAh (dA ξ))) →
        (∀ ξ : Xh, ∀ a : Ah, ∀ᵐ q ∂S.measure, ∀ v : TangentSpace (𝓡 4) q,
          readAh (bracket ξ a) q ![v] =
            originalAdjointCommutator (E.Fiber q) (readDh ξ q 0) (readAh a q ![v])) →
        gauge.comp dA = Eh.toContinuousLinearMap →
        let Stab := {h : Gauge // inter h A.val A.val};
        ∀ (Oin : Set (Ah × Xh)) (tab : Stab → Ah → Ah),
          IsOpen Oin → (0,0) ∈ Oin →
          (∀ h : Stab, ∀ a : Ah, inter h.val (incl a) (incl (tab h a))) →
          ∃ (O : Set (Ah × Xh)) (expG : Xh → Gauge) (act : Ah × Xh → Ah),
            IsOpen O ∧ (0,0) ∈ O ∧ O ⊆ Oin ∧ ContDiffOn ℝ ∞ act O ∧
            (∀ a : Ah, (a,0) ∈ O → act (a,0)=a) ∧
            (∀ ξ : Xh, (0,ξ) ∈ O → ∀ q : P,
              ((gm (expG ξ)).map q).toContinuousLinearMap =
                NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (readDh ξ q 0))) ∧
            (∀ a ξ, (a,ξ) ∈ O → inter (expG ξ) (incl a) (incl (act (a,ξ)))) ∧
            HasStrictFDerivAt (fun z : Ah × Xh => gauge (act z))
              (gauge.comp (ContinuousLinearMap.fst ℝ Ah Xh) -
                Eh.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ Ah Xh)) (0,0) ∧
            (∀ η : ℝ, 0 < η → ∃ r > (0 : ℝ),
              ∀ a : Ah, ∀ ξ : Xh, ‖a‖ < r → ‖ξ‖ < r →
                ‖gauge (act (a,ξ)) - gauge a + Eh ξ‖ ≤ η * ‖ξ‖) ∧
            ∃ (U : Set Ah) (V0 : Set Xh) (σ : Ah → Xh),
              IsOpen U ∧ IsOpen V0 ∧ 0 ∈ U ∧ 0 ∈ V0 ∧ σ 0 = 0 ∧
              MapsTo σ U V0 ∧ ContDiffOn ℝ ∞ σ U ∧
              HasFDerivAt σ (Eh.symm.toContinuousLinearMap.comp gauge) 0 ∧
              (∀ a ∈ U, ∀ ξ ∈ V0, (a,ξ) ∈ O ∧ (gauge (act (a,ξ)) = 0 ↔ ξ = σ a)) ∧
              ∀ a ∈ U, gauge (act (a,σ a)) = 0 ∧ (act (a,σ a) = a ↔ gauge a = 0)

end ExpectedPhysicalContract

open private actualGaugeMap actualIntertwining actualPositiveJets actualWeakJets actualWeakJetRealization
  originalNativeEndCovariantDerivative_adjointValue originalCutoffCartan_has_compact_positiveJets
  originalPhysicalCompactCoreSequence originalOperatorExponential_conj
  originalComplexExponential_restrictScalars originalNativeHomExponential_smooth
  originalEnd_sectionSmooth_of_itsActualRealHom originalSmoothEnd_product
  originalEndMultiplication originalNativeEndTensorProduct_allOrderedJets from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

open private affineExponential from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private originalEndExpRealD originalPhysicalAffineAdmission_hasItsSameCoulombSlice from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
open private originalPhysicalCartan_hasItsSameSmoothApproximation originalSameOrderedPhysicalFamily_hasItsActualFirstOperatorSlots originalGauge_isAdmittedFromItsSamePhysicalApproximation from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeSmoothApproximation
open private originalActualGaugeIntertwinesItsPhysicalAffineExponential originalSamePhysicalApproximation_hasItsTwoNativeWeakFirstJets from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations



section ActualGaugeAdmissionAndItsSameCoulombSlice
universe u v
set_option synthInstance.maxHeartbeats 340000 in
set_option maxHeartbeats 3000000 in
private def originalActualGaugeReferencePackageExpected : Prop :=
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
  (letI := S.endGeometry.fiberBundle;
    letI := S.endGeometry.vectorBundle;
    let EM := ASDWeightedGauge.EndModel;
    let EF := ASDWeightedGauge.EndFiber E;
    ∀ a : P, @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
      (fun q => ((trivializationAt EM EF q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt EM EF a).symmL ℝ q))) →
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
  let Tensor := ASDAdjoint.CovariantTensor E;
  let W := fun (p k : ℕ) => ASDDomains.Sobolev E J S.atlas g S.measure Aref Dref p k;
  let Phys := fun (p k : ℕ) (w : P → ℝ) (x : W p k) (T : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g S.measure Aref Dref p k w x T;
  let Gauge := S.Gauge;
  let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g
    S.measure S.order J S.reference Dref S.nativeEnd (fun _ => 1);
  let gm := ASDWeightedGauge.gaugeMap E S.endGeometry S.atlas g
    S.measure Aref S.nativeEnd S.order;
  ∀ (A : S.Solution) (aRef : Tensor 1) (aH : W 1 S.order),
    Phys 1 (S.order-1) (fun _ => 1) A.val aRef → Phys 1 S.order S.weight aH aRef →
    let Ac := ASDAdjoint.addToConnection E Aref aRef;
    ∀ (DA : ASDAdjoint.NativeAdjointConnection E J Ac),
    ∀ (Ah Xh Yh : Type v)
      [NormedAddCommGroup Ah] [NormedSpace ℝ Ah] [CompleteSpace Ah]
      [NormedAddCommGroup Xh] [NormedSpace ℝ Xh] [CompleteSpace Xh]
      [NormedAddCommGroup Yh] [NormedSpace ℝ Yh] [CompleteSpace Yh],
    ∀ (encAh : Ah ≃ₜ W 1 S.order) (encXh : Xh → W 0 (S.order+1))
      (readAh : Ah → Tensor 1) (readDh : Xh → Tensor 0) (cartan : Xh →L[ℝ] ℝ)
      (zeta : Tensor 0),
      Continuous encXh →
      (∀ q ∈ region false, ‖zeta q 0‖ = 1 ∧
        ∀ v : TangentSpace (𝓡 4) q, CovariantSobolev.jetAt ad g Dref.val zeta 1 q ![v] = 0) →
      let cR : Tensor 0 := fun q =>
        (@ite ℝ (q ∈ region false) (Classical.propDecidable _) (Real.smoothTransition (readTime false q - 2)) 0) • zeta q;
      CovariantSobolev.SmoothTensor ad cR →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR →
      (∀ a, Phys 1 S.order S.weight (encAh a) (readAh a)) →
      (∀ ξ, Phys 0 (S.order+1) S.weight (encXh ξ) (readDh ξ - cartan ξ • cR)) →
      (∀ ξ : Xh, Continuous (fun q =>
        (⟨q,readDh ξ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E)))) →
      (∀ a b : Ah, ∀ c : ℝ, readAh (a+c•b) = readAh a+c•readAh b) →
      (∀ ξ η : Xh, ∀ c : ℝ, readDh (ξ+c•η) = readDh ξ+c•readDh η) →
      ∀ (incl : Ah → S.Configuration), Continuous incl → Function.Injective incl → incl 0 = A.val →
        (∀ a : Ah, Phys 1 (S.order-1) (fun _ => 1) (incl a) (aRef+readAh a)) →
      ∀ (dA : Xh →L[ℝ] Ah) (bracket : Xh →L[ℝ] Ah →L[ℝ] Ah)
        (gauge : Ah →L[ℝ] Yh) (Eh : Xh ≃L[ℝ] Yh),
        (∀ ξ : Xh, CovariantWeakSobolev.WeakCovariantDerivative ad g DA.val
          ASDDomains.coefficientBasis (readDh ξ) (readAh (dA ξ))) →
        (∀ ξ : Xh, ∀ a : Ah, ∀ᵐ q ∂S.measure, ∀ v : TangentSpace (𝓡 4) q,
          readAh (bracket ξ a) q ![v] =
            originalAdjointCommutator (E.Fiber q) (readDh ξ q 0) (readAh a q ![v])) →
        ∀ ξ : Xh, ∃ (u : Gauge) (dref : Tensor 1) (jets : actualWeakJets S),
          (∀ q : P, ((gm u).map q).toContinuousLinearMap =
            NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (readDh ξ q 0))) ∧
          CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val
            ASDDomains.coefficientBasis (readDh ξ) dref ∧
          actualWeakJetRealization S (gm u) u.val.2 jets ∧
          ∀ hm : 0 < S.order, ∀ᵐ q ∂S.measure, ∀ w : TangentSpace (𝓡 4) q,
            ASDAdjoint.FrobeniusEnd.toEnd _ (jets ⟨1,by omega⟩ q (fun _ => w)) =
              originalEndExpRealD (ASDAdjoint.AdjointFiber.toEnd _ (readDh ξ q 0))
                (ASDAdjoint.AdjointFiber.toEnd _ (dref q (fun _ => w)))


set_option maxHeartbeats 950000 in
private theorem originalActualGaugeReferencePackage :
    originalActualGaugeReferencePackageExpected.{u,v} := by
  unfold originalActualGaugeReferencePackageExpected
  intro K disk ν angle S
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
  let Aref := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  let b := ASDDomains.coefficientBasis
  intro hGeom hFlat hWeight hLift hReg hAdj hTan hEnd region readTime hOpen hDisj hRegion hRead hHeight
    hTimeCont hNonempty hShells A aRef aH hA hHigh DA Ah Xh Yh _ _ _ _ _ _ _ _ _ encAh encXh
    readAh readDh cartan ζ hEnc hζ hcR hoR hReadAh hReadDh hCont hAddAh hAddDh incl hInclCont
    hInclInj hInclZero hIncl dA bracket gauge Eh hWeakDA hBracket ξ
  have hm : 0 < S.order := by have hh := hGeom.order_admissible; omega
  have hCartanParallel : ∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt F g D.val ζ 1 q (fun _ => v) = 0 := by
    intro q hq
    refine ⟨(hζ q hq).1,?_⟩
    intro v
    have hDirection : (fun _ : Fin 1 => v) = ![v] := by
      funext i
      fin_cases i
      rfl
    have hEval := congrArg (fun d : Fin 1 → TangentSpace (𝓡 4) q =>
      CovariantSobolev.jetAt F g D.val ζ 1 q d) hDirection
    exact hEval.trans ((hζ q hq).2 v)
  obtain ⟨Xn,hSmooth,hOrb,hUniform,⟨M,hM,hReads⟩⟩ :=
    originalPhysicalCartan_hasItsSameSmoothApproximation S hGeom hFlat hWeight hLift hReg
      hAdj hTan region readTime hOpen hDisj hRegion hRead hHeight hTimeCont hNonempty hShells ζ hCartanParallel
      hcR hoR (encXh ξ) (readDh ξ) (cartan ξ) (hReadDh ξ) (hCont ξ)
  obtain ⟨f,f0,hF,hFRead⟩ := originalSameFirstOperatorSlots_giveTheirActualCFCArray S hAdj hTan Xn hSmooth
    (originalSameOrderedPhysicalFamily_hasItsActualFirstOperatorSlots S hGeom.order_admissible Xn hSmooth M hReads)
  let X := readDh ξ
  obtain ⟨u,c,hExp,hExpCore,hGaugeCore⟩ :=
    originalGauge_isAdmittedFromItsSamePhysicalApproximation S hTan hEnd hGeom.order_admissible Xn X
      hSmooth hOrb (hCont ξ) hUniform M hM hReads
  obtain ⟨dref,jets,hWref,hWg,hChain⟩ := originalSamePhysicalApproximation_hasItsTwoNativeWeakFirstJets S hGeom
    Xn X hSmooth u c f f0 (hCont ξ) hUniform hGaugeCore hExpCore hF hFRead
  exact ⟨u,dref,jets,hExp,hWref,hWg,hChain⟩


set_option synthInstance.maxHeartbeats 340000 in
set_option maxHeartbeats 3000000 in
private def originalActualPhysicalAdmissionExpected : Prop :=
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
  (letI := S.endGeometry.fiberBundle;
    letI := S.endGeometry.vectorBundle;
    let EM := ASDWeightedGauge.EndModel;
    let EF := ASDWeightedGauge.EndFiber E;
    ∀ a : P, @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
      (fun q => ((trivializationAt EM EF q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt EM EF a).symmL ℝ q))) →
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
  let Tensor := ASDAdjoint.CovariantTensor E;
  let W := fun (p k : ℕ) => ASDDomains.Sobolev E J S.atlas g S.measure Aref Dref p k;
  let Phys := fun (p k : ℕ) (w : P → ℝ) (x : W p k) (T : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g S.measure Aref Dref p k w x T;
  let Gauge := S.Gauge;
  let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g
    S.measure S.order J S.reference Dref S.nativeEnd (fun _ => 1);
  let gm := ASDWeightedGauge.gaugeMap E S.endGeometry S.atlas g
    S.measure Aref S.nativeEnd S.order;
  ∀ (A : S.Solution) (aRef : Tensor 1) (aH : W 1 S.order),
    Phys 1 (S.order-1) (fun _ => 1) A.val aRef → Phys 1 S.order S.weight aH aRef →
    let Ac := ASDAdjoint.addToConnection E Aref aRef;
    ∀ (DA : ASDAdjoint.NativeAdjointConnection E J Ac),
    ∀ (Ah Xh Yh : Type v)
      [NormedAddCommGroup Ah] [NormedSpace ℝ Ah] [CompleteSpace Ah]
      [NormedAddCommGroup Xh] [NormedSpace ℝ Xh] [CompleteSpace Xh]
      [NormedAddCommGroup Yh] [NormedSpace ℝ Yh] [CompleteSpace Yh],
    ∀ (encAh : Ah ≃ₜ W 1 S.order) (encXh : Xh → W 0 (S.order+1))
      (readAh : Ah → Tensor 1) (readDh : Xh → Tensor 0) (cartan : Xh →L[ℝ] ℝ)
      (zeta : Tensor 0),
      Continuous encXh →
      (∀ q ∈ region false, ‖zeta q 0‖ = 1 ∧
        ∀ v : TangentSpace (𝓡 4) q, CovariantSobolev.jetAt ad g Dref.val zeta 1 q ![v] = 0) →
      let cR : Tensor 0 := fun q =>
        (@ite ℝ (q ∈ region false) (Classical.propDecidable _) (Real.smoothTransition (readTime false q - 2)) 0) • zeta q;
      CovariantSobolev.SmoothTensor ad cR →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR →
      (∀ a, Phys 1 S.order S.weight (encAh a) (readAh a)) →
      (∀ ξ, Phys 0 (S.order+1) S.weight (encXh ξ) (readDh ξ - cartan ξ • cR)) →
      (∀ ξ : Xh, Continuous (fun q =>
        (⟨q,readDh ξ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E)))) →
      (∀ a b : Ah, ∀ c : ℝ, readAh (a+c•b) = readAh a+c•readAh b) →
      (∀ ξ η : Xh, ∀ c : ℝ, readDh (ξ+c•η) = readDh ξ+c•readDh η) →
      ∀ (incl : Ah → S.Configuration), Continuous incl → Function.Injective incl → incl 0 = A.val →
        (∀ a : Ah, Phys 1 (S.order-1) (fun _ => 1) (incl a) (aRef+readAh a)) →
      ∀ (dA : Xh →L[ℝ] Ah) (bracket : Xh →L[ℝ] Ah →L[ℝ] Ah)
        (gauge : Ah →L[ℝ] Yh) (Eh : Xh ≃L[ℝ] Yh),
        (∀ ξ : Xh, CovariantWeakSobolev.WeakCovariantDerivative ad g DA.val
          ASDDomains.coefficientBasis (readDh ξ) (readAh (dA ξ))) →
        (∀ ξ : Xh, ∀ a : Ah, ∀ᵐ q ∂S.measure, ∀ v : TangentSpace (𝓡 4) q,
          readAh (bracket ξ a) q ![v] =
            originalAdjointCommutator (E.Fiber q) (readDh ξ q 0) (readAh a q ![v])) →
        ∀ ξ : Xh, ∃ u : Gauge,
          (∀ q : P, ((gm u).map q).toContinuousLinearMap =
            NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (readDh ξ q 0))) ∧
          ∀ a : Ah, inter u (incl a) (incl (affineExponential bracket dA (a,ξ)))



run_cmd Lean.logInfo "B1527:BEGIN:WHOLE_ACTUAL_PHYSICAL_ADMISSION:NOT_PASS"
set_option maxHeartbeats 1450000 in
private theorem originalActualGaugeAction_hasItsTrueAdmission :
    originalActualPhysicalAdmissionExpected.{u,v} := by
  have actualGaugeReferencePackage : originalActualGaugeReferencePackageExpected.{u,v} := originalActualGaugeReferencePackage
  unfold originalActualPhysicalAdmissionExpected
  intro K disk ν angle S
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
  let Aref := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  let b := ASDDomains.coefficientBasis
  intro hGeom hFlat hWeight hLift hReg hAdj hTan hEnd region readTime hOpen hDisj hRegion hRead hHeight
    hTimeCont hNonempty hShells A aRef aH hA hHigh DA Ah Xh Yh _ _ _ _ _ _ _ _ _ encAh encXh
    readAh readDh cartan ζ hEnc hζ hcR hoR hReadAh hReadDh hCont hAddAh hAddDh incl hInclCont
    hInclInj hInclZero hIncl dA bracket gauge Eh hWeakDA hBracket ξ
  have hm : 0 < S.order := by have hh := hGeom.order_admissible; omega
  unfold originalActualGaugeReferencePackageExpected at actualGaugeReferencePackage
  obtain ⟨u,dref,jets,hExp,hWref,hWg,hChain⟩ :=
    actualGaugeReferencePackage S hGeom hFlat hWeight hLift hReg hAdj hTan hEnd region readTime hOpen hDisj
      hRegion hRead hHeight hTimeCont hNonempty hShells A aRef aH hA hHigh DA Ah Xh Yh
      encAh encXh readAh readDh cartan ζ hEnc hζ hcR hoR hReadAh hReadDh hCont hAddAh hAddDh
      incl hInclCont hInclInj hInclZero hIncl dA bracket gauge Eh hWeakDA hBracket ξ
  let X := readDh ξ
  refine ⟨u,hExp,?_⟩
  have hPhysicalDA := originalInducedWeakDerivative_hasItsActualReferenceOperator S hGeom aRef DA X dref
    (readAh (dA ξ)) hWref (hWeakDA ξ)
  apply originalActualGaugeIntertwinesItsPhysicalAffineExponential S hWeight aRef Ah Xh
    encAh readAh incl bracket dA ξ X dref u jets hm hReadAh hAddAh hIncl
  · intro a
    exact (hBracket ξ a).mono (fun q hq w => by
      have hw : (fun _ : Fin 1 => w) = ![w] := funext (fun j => by fin_cases j; rfl)
      simpa only [hw] using hq w)
  · exact hPhysicalDA
  · exact hWg
  · exact hExp
  · exact hChain hm



run_cmd Lean.logInfo "B1527:BEGIN:WHOLE_PUBLIC_EXACT_COULOMB_SLICE:NOT_PASS"
set_option maxHeartbeats 650000 in
theorem the_actual_weighted_small_gauge_has_its_physical_action_and_same_coulomb_correction :
    the_actual_weighted_small_gauge_has_its_physical_action_and_same_coulomb_correctionExpected.{u,v} := by
  have actualPhysicalAdmission : originalActualPhysicalAdmissionExpected.{u,v} := originalActualGaugeAction_hasItsTrueAdmission
  unfold the_actual_weighted_small_gauge_has_its_physical_action_and_same_coulomb_correctionExpected
  intro K disk ν angle S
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
  let Aref := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  let b := ASDDomains.coefficientBasis
  intro hGeom hFlat hWeight hLift hReg hAdj hTan hEnd region readTime hOpen hDisj hRegion hRead hHeight
    hTimeCont hNonempty hShells A aRef aH hA hHigh DA Ah Xh Yh _ _ _ _ _ _ _ _ _ encAh encXh
    readAh readDh cartan ζ hEnc hζ hcR hoR hReadAh hReadDh hCont hAddAh hAddDh incl hInclCont
    hInclInj hInclZero hIncl dA bracket gauge Eh hWeakDA hBracket hEh Oin tab hOin h0 hStab
  let expValue (ξ : Xh) (u : S.Gauge) : Prop := ∀ q : P,
    ((actualGaugeMap S u).map q).toContinuousLinearMap = NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (readDh ξ q 0))
  let actRel (u : S.Gauge) (a c : Ah) : Prop := actualIntertwining S u (incl a) (incl c)
  apply originalPhysicalAffineAdmission_hasItsSameCoulombSlice bracket dA gauge Eh hEh
    expValue actRel ?_ Oin hOin h0
  unfold originalActualPhysicalAdmissionExpected at actualPhysicalAdmission
  exact actualPhysicalAdmission S hGeom hFlat hWeight hLift hReg hAdj hTan hEnd
    region readTime hOpen hDisj hRegion hRead hHeight hTimeCont hNonempty hShells
    A aRef aH hA hHigh DA Ah Xh Yh encAh encXh readAh readDh cartan ζ hEnc hζ hcR hoR
    hReadAh hReadDh hCont hAddAh hAddDh incl hInclCont hInclInj hInclZero hIncl
    dA bracket gauge Eh hWeakDA hBracket


end ActualGaugeAdmissionAndItsSameCoulombSlice
run_cmd Lean.logInfo "B1527:SOURCE_EOF:NOT_PASS"
end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice
