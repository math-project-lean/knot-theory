import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondRowCutsOutTheSameWeakSolutions
import KnotHolonomy.ProofExecution20261113.OriginalEveryActualGaugeSuppliesItsOwnCommonSignedStrip
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReferenceCutGivesMeasuredHighRepresentatives
import KnotHolonomy.ProofExecution20261113.OriginalTheSameHighInclusionsSupplyTheSaturatedEquation
import KnotHolonomy.ProofExecution20261113.OriginalTheWeightedSlotIsTheEntireCompactCoefficient
import KnotHolonomy.ProofExecution20261113.OriginalTheProjectedFaithfulTargetSuppliesItsWholeDenseTestFamily
import KnotHolonomy.ProofExecution20261113.OriginalTheSplitAxisNeedsNoAdditionalHighCarriersOrSourceRead
import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalOneSplitAxisCarriesTheTwoEndGraphAndItsRightCutoff
import KnotHolonomy.ProofExecution20261113.OriginalOneActualGreenActionRetainsItsHighPhysicalRows
import KnotHolonomy.ProofExecution20261113.OriginalOneObservedGaugeInverseGivesTheActualHighPhaseSequence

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
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
open KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondRowCutsOutTheSameWeakSolutions
open private cofinal_cauchy_representatives_of_the_same_high_equation_suffice_for_the_actual_compact_quotient from KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondRowCutsOutTheSameWeakSolutions
open OriginalEveryActualGaugeSuppliesItsOwnCommonSignedStrip
open OriginalASDMeasuredAffineCoreGraphUsesItsPublishedProjection
open OriginalOneSplitAxisCarriesTheTwoEndGraphAndItsRightCutoff
open OriginalOneActualGreenActionRetainsItsHighPhysicalRows
open OriginalOneObservedGaugeInverseGivesTheActualHighPhaseSequence
open private same_axis from KnotHolonomy.ProofExecution20261113.OriginalOneSplitAxisCarriesTheTwoEndGraphAndItsRightCutoff
open private maps_core_closure from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
open private both_weight_oneform from
  KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
open Topology TopologicalSpace
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000000
set_option maxRecDepth 154000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false
namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualWeightAndTheSameHighZeroSetHaveCompactQuotient

universe u

private theorem actual_weight_inclusion :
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
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let _jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  Measured S →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let m := S.order;
  ∃ (_q₀ : P) (ι : X 1 m →L[ℝ] X 1 (m-1)),
     ∀ x, ∀ᵐ q ∂μ, (ι x).val 0 q = S.weight q • x.val 0 q := by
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
  intro E J g Aref Dref μ hGeom X jet
    hM hReg m
  refine Exists.elim (
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hGeom) ?_
  intro region hRgn
  refine Exists.elim hRgn ?_
  intro _t ht
  refine Exists.elim ht ?_
  intro q₀ hEnds
  have hOpen := hEnds.2.2.1
  have hRegion := hEnds.2.2.2.1
  have hOrigin := hEnds.2.2.2.2.2.2.2.1
  let basePoint : P := ASDGeometry.endPoint G false (q₀ false) (hOrigin false).1
  have hX (p k : ℕ) :
      (X p k : Set (ASDDomains.JetSpace μ p k)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  obtain ⟨U,hU,hU₀⟩ :=
    both_weight_oneform S hGeom m (m-1) (Nat.sub_le _ _) hReg.1.2.1
      (fun p => (hM.1 p).2.2.2) region hOpen hRegion hReg
  let ι : X 1 m →L[ℝ] X 1 (m-1) :=
    (U.domRestrict (X 1 m)).codRestrict (X 1 (m-1))
      (maps_core_closure U (jet 1 m) (jet 1 (m-1)) (hX 1 m) (hX 1 (m-1))
       (fun a => ⟨(hU a).choose,(hU a).choose_spec.1⟩))
  exact ⟨basePoint,ι,hU₀ _ (hX 1 m)⟩

theorem compact_same_high_zero_set :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
  ∀ (S : ASDSetup.Raw.{u} disk ν omega), S.boundary = S₀.boundary →
  (∀ e, 8 * S.delta e * C < 1) → (∀ e, 2 * S.delta e ^ 2 * M ^ 2 ≤ 1) →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  Measured S →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let _χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let Ts := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : Ts) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let h := S.order-1;
  S.order = 4 → ActualFlatNormalConvention S → S.UnperturbedPDEAdmissionOutput →
    let Sol : Set S.Configuration := {x | ASDClosedGraph.IsSolution S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) x};
    (∀ y : ℕ → S.Configuration, (∀ j, y j ∈ Sol) →
        ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Configuration) (zlim : S.Configuration),
          StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)) (z₀ n)) ∧
          (∀ n, z₀ n ∈ Sol) ∧ zlim ∈ Sol ∧ Tendsto z₀ atTop (𝓝 zlim)) →
  let Xall := originalNativeSobolevSubmodule S;
  let Xs := Xall 0;
  let X := Xs 2;
  let Y := Xs 0;
  let Ah := Xall 1 S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (a : Ah) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    ⟨a.val,a.property⟩;
  let PhysOne := fun (x : Ah) (v : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order (fun _ => 1) (enc x) v;
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1);
  ∀ a : S.Solution, read a.val β →
  ∀ (Line : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
    (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
  let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
    e.val q (((e.val q).symm w).1, 0);
  (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
    pr q.val w = S.normalReduction.projection q w) →
  ∀ (j : Tensor 0) (hj : SmoothTensor ad j),
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j q 0) w =
      Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    (∀ᵐ q ∂μ, ∀ v : Tan q, Dref.val (fun p => j p 0) q v = 0) →
    (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Fin 1 → Tan q), ∃ r : ℝ, β q v = r • j q 0) →
    ∀ (c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order), c₀.val.val = (fun q : P => S.weight q • j q) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  let V := Xs h;
  ∀ incl : Ah → S.Configuration, Continuous incl → Function.Injective incl →
    (∀ (x : Ah) (v : Tensor 1), PhysOne x v → read (incl x) (fun q => β q + φ q • v q)) →
  let D := S.nativeAdjoint;
  let m := S.order;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  let N := EuclideanSpace ℝ (Fin 12);
  let Yread := Lp N 2 μ;
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  let SX₁ := Xall 1 1;
  ∀ (TY₁ : Submodule ℝ (YT 1))
    (IY : Yread ≃L[ℝ] TY₁)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    (∀ f : Yread, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
  ∀ TYm : Submodule ℝ (YT m),
    (TYm : Set (YT m)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    ∀ (Pa : SX₁ →L[ℝ] TY₁) (T : Ah →L[ℝ] TYm)
      (Aall : TYm →L[ℝ] Yread) (B : Ah →L[ℝ] Ah →L[ℝ] TYm),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ β SX₁ TY₁ Pa →
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ β Ah TYm T →
      (∀ y : TYm, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
          (∀ (p z : Ah) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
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
                F ![x,w] = φ q • (u - v)) →
          Function.Injective Aall →
          (∀ x z, B x z = B z x) →
      let Q₀ := IY.symm.toContinuousLinearMap.comp Pa;
      Q₀.IsFredholm → T.IsFredholm →
  ∀ (ρ : ℂ → Ah →L[ℝ] Ah),
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, S.Equivalent (incl x) (incl (ρ w x))) →
      let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩;
      ‖w₀‖ = 1 →
      let R₁ := ρ w₀;
      (∀ (x : Ah) (D D' : ASDAdjoint.CovariantTensor E 1), PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v : Tan q,
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          let x := D q ![v]
          let z := D' q ![v]
          ∀ t : S.bundle.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (j q 0) t)) +
              (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))) →
      let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ Ah - R₁.comp R₁);
      let J₁ := R₁.comp P₁;
      (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) →
      (∀ x, J₁ (P₁ x) = J₁ x) →
      (∀ x, J₁ (J₁ x) = -P₁ x) →
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
        ρ w x = x - P₁ x + (w*w).re • P₁ x + (w*w).im • J₁ x) →
      (∀ (x : Ah) (T : ASDAdjoint.CovariantTensor E 1), PhysOne x T →
        (P₁ x = 0 ↔ ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (j q 0)
            (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
          ASDAdjoint.AdjointFiber.toEnd _ (T q ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s))) →
      (∀ x, P₁ x = 0 → T x = 0 → x = 0) →
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)));
      let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
        (WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 0) ad g q ASDDomains.coefficientBasis (a q),
           CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 2) ad g q ASDDomains.coefficientBasis
            ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
              NativePointRows);
      let read := fun (y : TYm) (q : P) => targetFrame q ((Aall y) q);
      let test := fun x : Ah => ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
        (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
        read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
        rot q (a q 0) (a' q 0) ∧
        ∀ v w, rot q (F ![v,w]) (F' ![v,w]);
      (∀ x, test x) →
  ∀ (Λ : V →L[ℝ] ℝ),
    (∀ q : TYm →L[ℝ] V, (∀ y : TYm, (q y).val = (WithLp.ofLp y.val).1) →
        ∀ v : V, Λ v = 0 ↔ ∃ x, q (T x) = v) →
    let f := fun x : Ah => T x + (1/2 : ℝ) • B x x;
    let c := fun x : Ah => (WithLp.ofLp (f x).val).2;
    (∀ x, incl x ∈ Sol ↔ c x = 0) ∧
    let Z := {x : Ah | c x = 0};
    let R := fun a b : ↥Z => S.Equivalent (incl a.val) (incl b.val);
    let j : Quot R → Ambient S :=
      Quot.lift (fun a => Quot.mk S.Equivalent (incl a.val)) (fun _ _ h => Quot.sound h);
    IsClosed Z ∧
    (∀ x ∈ Z, ∀ y, S.Equivalent (incl x) (incl y) → y ∈ Z) ∧
    IsClosedEmbedding j ∧ CompactSpace (Quot R) ∧ T2Space (Quot R) ∧
    SecondCountableTopology (Quot R) := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he hω homega hflat₀ hcollar
  obtain ⟨C,M,hC,hM,hRaw⟩ := one_green_action S₀ ell z₀ hν he hω homega hflat₀ hcollar
  refine ⟨C,M,hC,hM,?_⟩
  intro S hs hgap hsmall G P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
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
  intro E J g Aref Dref b ad hS Adj Tan hMeas μ Zs endMap height domain R χ Ts coef φ
    Core coreJet hReg h hOrder hNormal hpde Sol hseq Xall Xs X Y Ah Tensor enc PhysOne
    zeroY β A DA aH hAW phys a hRep Line e pr hN j hj hAct hpar hunit hcol c₀ hc₀ Δ L hL
    V incl hcont hinj hi D m YT N Yread J0 J2 SX₁ TY₁ IY targetFrame hTY hframe TYm hYm
    Pa T Aall B hPa hT hslots hpair hinjA hsym Q₀ hQ hFred
    ρ hρ w₀ hw₀ R₁ hrot P₁ J₁ hR hJP hJJ hform hcomm hker rot pair read test htest
    Λ hrange f c
  have hX (p n : ℕ) :
      (Xall p n : Set (ASDDomains.JetSpace μ p n)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p n
  obtain ⟨q₀,ι,hι⟩ := actual_weight_inclusion S hS hMeas hReg
  obtain ⟨horb,hu,hrank,hsq,hCom,hDj⟩ :=
    same_axis S hS hReg Line e hN β j hj hAct hpar hunit hcol c₀ hc₀
  obtain ⟨hDom,hClosed,H₀,hH₀,hGreen,_,hRead,hcR,dA,Lhigh,H,hdA,hBracket,hH,hKernel⟩ :=
    hRaw S hs hgap hsmall hS hMeas hReg Xall hX β DA aH hAW j hj horb hu hCom
      c₀ hc₀ L hL incl hcont hinj hi a hRep
  have hadm : S.OriginalAdmissionOutput := ⟨hDom,hpde⟩
  have hSat : ∀ x ∈ Sol, ∀ y, S.Equivalent x y → y ∈ Sol :=
    fun x hx y hxy => (hpde.invariant x y hxy).mp hx
  obtain ⟨⟨hcO,hb,hχ,hχb⟩,incl₀,_,_,_,hi₀,hArrow⟩ :=
    same_arrow_and_right_cutoff S hS hMeas hClosed hReg β DA j hj horb hu aH hAW
      hcR dA Lhigh H hdA hBracket hH
  have hn : 0 < ν := Nat.cast_pos.mp hν
  have hcut := (actual_signed_strips S hn hS hMeas).2 hOrder
  obtain ⟨_,_,_,_,_,happrox⟩ :=
    OriginalOneSmoothReferenceCutGivesMeasuredHighRepresentatives.one_smooth_reference_cut_gives_measured_high_representatives
      S hn hS hMeas hReg q₀ Ah (Xall 1 h) (hX 1 m) (hX 1 h)
      β aH incl ι hinj hAW hRead hι hcut.2
  have hLift :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hReg
  obtain ⟨_,_,_,_,_,hc,hread⟩ :=
    the_same_high_weighted_quadratic_second_component_cuts_out_exactly_the_original_weak_solutions
      S hS hNormal hMeas.1 hadm (fun _ => True) hLift.1 a β hRep Ah (hX 1 m) incl hi
      TYm targetFrame Aall B hslots hpair T hT hcont
  have hpos : ∀ q, 0 < φ q := fun q => (hLift.2.2.1 q).1
  have hinjι : Function.Injective ι := by
    intro x y hxy
    have hz : enc x = enc y := by
      apply hDom.deformation.faithful
      apply Lp.ext
      filter_upwards [hι x,hι y] with p hx hy
      apply smul_right_injective _ (hpos p).ne'
      rw [hxy] at hx
      exact hx.symm.trans hy
    exact Subtype.ext (congrArg Subtype.val hz)
  obtain ⟨q,σ,_,hq,hσ,_⟩ :=
    the_projected_faithful_target_supplies_its_whole_dense_test_family
      S hS m TYm hYm Aall targetFrame hslots
  obtain ⟨C₀,hC₀,hzero,hfactor,_⟩ :=
    the_weighted_slot_is_the_entire_compact_coefficient S (fun _ => True) hLift.1
      (fun p => (hMeas.1 p).1) (fun p => (hMeas.1 p).2.2.2) hS q₀ TY₁ hTY IY targetFrame hframe
      TYm hYm ι hι hpos Aall B hinjA hslots hpair
  let Nq := q.comp T
  let Γ := -Nq
  have hΓ (x) : q (T x) = -Γ x := (neg_neg (q (T x))).symm
  have hB (x) : q (B x x) = 0 := by
    apply Subtype.ext
    rw [hq,hfactor]
    exact hzero _ _
  obtain ⟨hinc,hsol,hsat,hCartan⟩ :=
    the_same_two_literal_high_inclusions_supply_the_saturated_solution_equation
      S hDom β Ah (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m)
      incl hi incl₀ hi₀ hSat TYm T B q σ Γ hq hσ hΓ hB (fun x => (hread x).2)
      targetFrame Aall hinjA hpair j hunit P₁ hcomm
  have hcart : ∀ x, P₁ x = 0 → B x x = 0 := fun x hx => hCartan x x hx hx
  have hNrot : ∀ x, ∀ᵐ p ∂μ, ∃ y z : Tensor 0,
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g p
          ASDDomains.coefficientBasis (y p) = (Nq x).val 0 p ∧
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g p
          ASDDomains.coefficientBasis (z p) = (Nq (R₁ x)).val 0 p ∧
        rot p (y p 0) (z p 0) := by
    intro x
    filter_upwards [htest x,hslots (T x),hslots (T (R₁ x))] with p hp hx hy
    obtain ⟨u,v,F₁,F₂,hu,hv,hrot,_⟩ := hp
    let fstRow := fun y : NativePointRows => (WithLp.ofLp y).1
    refine ⟨u,v,?_,?_,hrot⟩
    · change _ = (q (T x)).val 0 p
      rw [hq]
      exact congrArg fstRow (hu.symm.trans hx)
    · change _ = (q (T (R₁ x))).val 0 p
      rw [hq]
      exact congrArg fstRow (hv.symm.trans hy)
  rw [hinc] at hArrow
  obtain ⟨Ehigh,hE⟩ := hKernel TYm T T hT (fun x => rfl) q hq Λ (hrange q hq)
  have hΛ (x : Ah) : Λ (q (T x)) = 0 := (hrange q hq _).mpr ⟨x,rfl⟩
  have hEq : Equivalence S.Equivalent := hDom.original_orbits
  have hCollar := hcollar
  rw [← hs] at hCollar
  refine ⟨fun x => (hread x).2,?_⟩
  let _ : CompleteSpace Ah := hT.2.2.1.isComplete.completeSpace_coe
  apply cofinal_cauchy_representatives_of_the_same_high_equation_suffice_for_the_actual_compact_quotient
    S hS hMeas hSat hseq incl c hcont hc (fun x => (hread x).2)
  intro u hu₀ z hz hc
  obtain ⟨t,hxt,_,_,hct⟩ := happrox u z hz hc
  have heqn n := (hsol (t n)).mp (hSat _ ((hread _).2.mpr (hu₀ n)) _ (hxt n))
  obtain ⟨k₀,y,hRy,hcy,_⟩ :=
    high_from_same_observed_inverse S hS hMeas hReg m hOrder rfl β DA aH hAW
      j (χ true) hj horb hu hrank hDj hCom hcol hsq hcR hcO hb hχ hχb ⟨h,c₀,hc₀⟩
      H₀ hH₀ hGreen ell z₀ hν he hω homega hadm.unperturbed.flat_ends hCollar
      TY₁ TYm IY targetFrame hframe Pa T B q σ ι hPa hQ hT hFred hq hσ hι hinjι
      hsym C₀ hC₀ hfactor incl (fun _ _ _ => hEq.trans) hsat dA Lhigh H hdA hBracket hH
      hArrow Λ Ehigh hΛ hE ρ w₀ hw₀ hρ hform hR hJP hJJ hcart hker hrot hNrot t hct heqn
  refine ⟨fun n => n+k₀,y,?_,hcy,fun n => hEq.trans (hxt _) (hRy n)⟩
  exact tendsto_atTop_mono (fun n => Nat.le_add_right n k₀) tendsto_id

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
  ∀ (S : ASDSetup.Raw.{u} disk ν omega), S.boundary = S₀.boundary →
  (∀ e, 8 * S.delta e * C < 1) → (∀ e, 2 * S.delta e ^ 2 * M ^ 2 ≤ 1) →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  Measured S →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let _χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let Ts := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : Ts) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let h := S.order-1;
  S.order = 4 → ActualFlatNormalConvention S → S.UnperturbedPDEAdmissionOutput →
    let Sol : Set S.Configuration := {x | ASDClosedGraph.IsSolution S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) x};
    (∀ y : ℕ → S.Configuration, (∀ j, y j ∈ Sol) →
        ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Configuration) (zlim : S.Configuration),
          StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)) (z₀ n)) ∧
          (∀ n, z₀ n ∈ Sol) ∧ zlim ∈ Sol ∧ Tendsto z₀ atTop (𝓝 zlim)) →
  let Xall := originalNativeSobolevSubmodule S;
  let Xs := Xall 0;
  let X := Xs 2;
  let Y := Xs 0;
  let Ah := Xall 1 S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (a : Ah) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    ⟨a.val,a.property⟩;
  let PhysOne := fun (x : Ah) (v : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order (fun _ => 1) (enc x) v;
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1);
  ∀ a : S.Solution, read a.val β →
  ∀ (Line : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
    (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
  let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
    e.val q (((e.val q).symm w).1, 0);
  (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
    pr q.val w = S.normalReduction.projection q w) →
  ∀ (j : Tensor 0) (hj : SmoothTensor ad j),
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j q 0) w =
      Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    (∀ᵐ q ∂μ, ∀ v : Tan q, Dref.val (fun p => j p 0) q v = 0) →
    (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Fin 1 → Tan q), ∃ r : ℝ, β q v = r • j q 0) →
    ∀ (c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order), c₀.val.val = (fun q : P => S.weight q • j q) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  let V := Xs h;
  ∀ incl : Ah → S.Configuration, Continuous incl → Function.Injective incl →
    (∀ (x : Ah) (v : Tensor 1), PhysOne x v → read (incl x) (fun q => β q + φ q • v q)) →
  let D := S.nativeAdjoint;
  let m := S.order;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  let N := EuclideanSpace ℝ (Fin 12);
  let Yread := Lp N 2 μ;
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  let SX₁ := Xall 1 1;
  ∀ (TY₁ : Submodule ℝ (YT 1))
    (IY : Yread ≃L[ℝ] TY₁)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    (∀ f : Yread, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
  ∀ TYm : Submodule ℝ (YT m),
    (TYm : Set (YT m)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    ∀ (Pa : SX₁ →L[ℝ] TY₁) (T : Ah →L[ℝ] TYm)
      (Aall : TYm →L[ℝ] Yread) (B : Ah →L[ℝ] Ah →L[ℝ] TYm),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ β SX₁ TY₁ Pa →
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ β Ah TYm T →
      (∀ y : TYm, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
          (∀ (p z : Ah) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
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
                F ![x,w] = φ q • (u - v)) →
          Function.Injective Aall →
          (∀ x z, B x z = B z x) →
      let Q₀ := IY.symm.toContinuousLinearMap.comp Pa;
      Q₀.IsFredholm → T.IsFredholm →
  ∀ (ρ : ℂ → Ah →L[ℝ] Ah),
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, S.Equivalent (incl x) (incl (ρ w x))) →
      let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩;
      ‖w₀‖ = 1 →
      let R₁ := ρ w₀;
      (∀ (x : Ah) (D D' : ASDAdjoint.CovariantTensor E 1), PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v : Tan q,
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          let x := D q ![v]
          let z := D' q ![v]
          ∀ t : S.bundle.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (j q 0) t)) +
              (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))) →
      let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ Ah - R₁.comp R₁);
      let J₁ := R₁.comp P₁;
      (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) →
      (∀ x, J₁ (P₁ x) = J₁ x) →
      (∀ x, J₁ (J₁ x) = -P₁ x) →
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
        ρ w x = x - P₁ x + (w*w).re • P₁ x + (w*w).im • J₁ x) →
      (∀ (x : Ah) (T : ASDAdjoint.CovariantTensor E 1), PhysOne x T →
        (P₁ x = 0 ↔ ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (j q 0)
            (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
          ASDAdjoint.AdjointFiber.toEnd _ (T q ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s))) →
      (∀ x, P₁ x = 0 → T x = 0 → x = 0) →
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)));
      let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
        (WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 0) ad g q ASDDomains.coefficientBasis (a q),
           CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 2) ad g q ASDDomains.coefficientBasis
            ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
              NativePointRows);
      let read := fun (y : TYm) (q : P) => targetFrame q ((Aall y) q);
      let test := fun x : Ah => ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
        (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
        read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
        rot q (a q 0) (a' q 0) ∧
        ∀ v w, rot q (F ![v,w]) (F' ![v,w]);
      (∀ x, test x) →
  ∀ (Λ : V →L[ℝ] ℝ),
    (∀ q : TYm →L[ℝ] V, (∀ y : TYm, (q y).val = (WithLp.ofLp y.val).1) →
        ∀ v : V, Λ v = 0 ↔ ∃ x, q (T x) = v) →
    let f := fun x : Ah => T x + (1/2 : ℝ) • B x x;
    let c := fun x : Ah => (WithLp.ofLp (f x).val).2;
    (∀ x, incl x ∈ Sol ↔ c x = 0) ∧
    let Z := {x : Ah | c x = 0};
    let R := fun a b : ↥Z => S.Equivalent (incl a.val) (incl b.val);
    let j : Quot R → Ambient S :=
      Quot.lift (fun a => Quot.mk S.Equivalent (incl a.val)) (fun _ _ h => Quot.sound h);
    IsClosed Z ∧
    (∀ x ∈ Z, ∀ y, S.Equivalent (incl x) (incl y) → y ∈ Z) ∧
    IsClosedEmbedding j ∧ CompactSpace (Quot R) ∧ T2Space (Quot R) ∧
    SecondCountableTopology (Quot R) := compact_same_high_zero_set.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualWeightAndTheSameHighZeroSetHaveCompactQuotient
