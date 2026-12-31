import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsHaveTheirBoundedHighInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighCoulombInputsFromScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty
import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmAtlasFoundation
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualBothScalarGaugeBorel153
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombOnBothEndsUsesItsSameActualHighInverse
universe u

section
open private dense_core from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighCoulombInputsFromScalarInverse
open private compactGreen physicalCutoff from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis
private theorem actual_parallel_column_annihilates_gauge :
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
    (fun _ => True) →
  (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    let Tensor := ASDAdjoint.CovariantTensor E;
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
        let Ah := X 1 s;
        let Xh := X 0 (s+1) × ℝ;
        let Yh := X 0 (s-1);
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let Adj := ASDAdjoint.Fiber E;
  let b := ASDDomains.coefficientBasis;
  let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q b;
  ∀ (β : Tensor 1),
    let A := ASDAdjoint.addToConnection E Aref β;
    ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A) (ax : Tensor 0)
      (j : Lp Z 2 μ), SmoothTensor ad ax → (∀ q : P, ‖ax q 0‖ = 1) →
      (∀ q : P, DA.val (fun p => ax p 0) q = 0) →
      (∀ᵐ q : P ∂μ, j q = S.weight q • Read q (ax q)) →
            let firstA := fun (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) =>
              fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q;
            let scalar := fun (T : Tensor 0) (q : P) => S.weight q • T q;
            let invScale := fun (T : Tensor 0) (q : P) => (S.weight q)⁻¹ • T q;
            let coeff := fun (T : Tensor 0) =>
              CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T 0;
      ∀ (gauge : Ah →L[ℝ] Yh),
        (∀ (b : Ah) (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T),
                  Phys 1 s b T →
                  (fun q : P => (gauge b).val.ofLp 0 q) =ᵐ[μ]
                    coeff (invScale (originalScalarMetricTrace E g (firstA 1 T hT)))) →
      ∀ x : Ah, inner ℝ j ((gauge x).val.ofLp 0) = 0 := by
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
      Tensor Jet Native Core coreJet X hX enc Phys s Ah Xh Yh Z Adj b Read
      β A DA ax j hJsm hJ hpar hj firstA scale invScale coeff gauge hgauge
  letI := G.ambientSecondCountable
  let φ := S.weight
  let m := s
  have hφ (q : P) : 0 < φ q := (hWeight q).1
  have hφsm := (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hReg).2.1
  let aRef := β
  let model := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification
  have hSmoothA : CovariantSobolev.SmoothTensor ad aRef :=
    original_actual_adjoint_connection_difference_oneform_is_native_smooth E J model Aref Dref aRef DA
  refine Exists.elim (OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection.the_actual_smooth_adjoint_one_form_gives_the_original_su2_and_native_adjoint_connections
      S β hSmoothA) ?_
  intro Aactual hAE
  have hAc := hAE.1
  let smoothA : E.SmoothConnection := ⟨A, by
    have hAeq : Aactual.val.val = A := hAc
    rw [← hAeq]
    exact Aactual.val.property⟩
  have hSmoothConnection : Aactual.val = smoothA := Subtype.ext hAc
  let Aphys : ASDConfiguration.SmoothSU2Connection E :=
    ⟨smoothA, hSmoothConnection ▸ Aactual.property⟩
  let coreRep (p k : ℕ) (u : Core p k) : X p k :=
    ⟨coreJet p k u, by
      change coreJet p k u ∈ (X p k : Set (Jet p k))
      rw [hX p k]
      exact subset_closure (mem_range_self u)⟩
  have coreDense (p k : ℕ) : DenseRange (coreRep p k) :=
    dense_core (X p k) (coreJet p k) (hX p k)
  have hread (q : P) (x : TangentSpace (𝓡 4) q [×0]→L[ℝ] Adj q) :
      ‖Read q x‖ ^ 2 = ‖x 0‖ ^ 2 := by
    let e₀ := CFCMetricReadout.originalMetricONB g q
    refine (CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) ad g q b e₀ x).trans ?_
    letI : Unique (Fin 0 → Fin 4) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → TangentSpace (𝓡 4) (M := P) q => ‖x v‖ ^ 2)
      (Subsingleton.elim _ _)
  have hφ2 : Integrable (fun q => φ q ^ 2) μ := by
    refine (Lp.memLp j).norm.integrable_sq.congr ?_
    filter_upwards [hj] with q hq
    change ‖j q‖ ^ 2 = (φ q)^2
    rw [hq,norm_smul,mul_pow,hread,hJ,one_pow,mul_one,Real.norm_eq_abs,sq_abs]
  have hloc (K₀ : Set (Completion.Ambient disk)) (_ : IsCompact K₀) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ q : P, q.val ∈ K₀ → φ q ≤ C :=
    ⟨1,zero_le_one,fun q _ => (hWeight q).2⟩
  let p₀ : Yh →L[ℝ] Lp Z 2 μ := (PiLp.proj (𝕜 := ℝ) (p := 2)
      (β := fun i : Fin (s-1+1) => Lp (JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 i.val) 2 μ) 0).comp Yh.subtypeL
  let Λ := (innerSL ℝ j).comp p₀
  let f := fun z : Yh => fun q : P => φ q * inner ℝ (Read q (ax q)) (p₀ z q)
  have hphys (z : Yh) : Integrable (f z) μ ∧ Λ z = ∫ q, f z q ∂μ := by
    have he : (fun q => inner ℝ (j q) (p₀ z q)) =ᵐ[μ] f z := by
      filter_upwards [hj] with q hq
      dsimp only [f]
      rw [hq,real_inner_smul_left]
    refine ⟨(L2.integrable_inner (𝕜 := ℝ) j (p₀ z)).congr he,?_⟩
    change inner ℝ j (p₀ z) = _
    rw [L2.inner_def, integral_congr_ae he]
  intro x
  refine (coreDense 1 s).induction_on (p := fun t => Λ (gauge t) = 0) x
    (isClosed_eq (Λ.continuous.comp gauge.continuous) continuous_const) ?_
  intro v
  let z := gauge (coreRep 1 s v)
  change Λ z = 0
  rw [(hphys z).2]
  let T : Tensor 1 := fun q => φ q • v.val.val q
  have hT : SmoothTensor ad T :=
    original_smooth_scalar_mul_tensor E J φ hφsm 1 v.val.val v.val.property.1
  let r₀ := originalScalarMetricTrace E g (firstA 1 T hT)
  have hTread : Phys 1 s (coreRep 1 s v) T := by
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T =ᵐ[μ]
      (fun q => φ q • (coreJet 1 s v).ofLp 0 q)
    filter_upwards [(v.val.property.2 (0 : Fin (s+1))).coeFn_toLp] with q hq
    change (coreJet 1 s v).ofLp 0 q = weightedJet ad g Dref.val b
      (fun _ => 1) v.val.val 0 q at hq
    rw [hq]
    have he (B : Tensor 1) : weightedJet ad g Dref.val b (fun _ => 1) B 0 q =
        CFCMetricReadout.originalTensorReadout (p := 1) (V := Adj) ad g q b (B q) := by
      apply WithLp.ofLp_injective 2
      funext t
      change (1 : ℝ) * metricFiberCoefficient ad b q (jetAt ad g Dref.val B 0 q
          (fun l => metricFrame g q (t.1 l))) t.2 = metricFiberCoefficient ad b q
          (B q (fun l => metricFrame g q (t.1 l))) t.2
      simp only [one_mul,jetAt,iteratedCovariantJet,FiberBundle.extend_apply_self] <;> rfl
    rw [he v.val.val]; refine Eq.trans ?_ (map_smul (CFCMetricReadout.originalTensorReadout (p := 1) (V := Adj) ad g q b) (φ q) (v.val.val q))
    apply PiLp.ext
    intro a
    change (1 : ℝ) * metricFiberCoefficient ad b q (T q (fun l => metricFrame g q (a.1 l))) a.2 = metricFiberCoefficient ad b q (T q (fun l => metricFrame g q (a.1 l))) a.2; rw [one_mul]
  have hr : ∀ᵐ q ∂μ, Read q (r₀ q) = φ q • p₀ z q := by
    filter_upwards [hgauge (coreRep 1 s v) T hT hTread] with q hq
    have hz : p₀ z q = Read q ((φ q)⁻¹ • r₀ q) := by
      refine hq.trans ?_
      apply WithLp.ofLp_injective 2
      funext i
      change (1:ℝ) * metricFiberCoefficient ad b q
        (((φ q)⁻¹ • r₀ q) (fun l => metricFrame g q (i.1 l))) i.2 =
        metricFiberCoefficient ad b q
          (((φ q)⁻¹ • r₀ q) (fun l => metricFrame g q (i.1 l))) i.2
      rw [one_mul]
    rw [hz,map_smul,smul_inv_smul₀ (hφ q).ne']
  have hf : ∀ᵐ q ∂μ, inner ℝ (ax q 0) (r₀ q 0) = f z q := by
    filter_upwards [hr] with q hq
    have hp := hread q (ax q + r₀ q)
    rw [map_add,ContinuousMultilinearMap.add_apply,norm_add_sq_real,norm_add_sq_real,
      hread q (ax q),hread q (r₀ q)] at hp
    have he : inner ℝ (ax q 0) (r₀ q 0) = inner ℝ (Read q (ax q)) (Read q (r₀ q)) := by
      linarith only [hp]
    rw [he,hq,real_inner_smul_right]
  let H := fun q : P => ‖weightedJet ad g Dref.val b (fun _ => 1) v.val.val 0 q‖
  have hH2 : Integrable (fun q => H q ^ 2) μ :=
    (v.val.property.2 (0 : Fin (m+1))).norm.integrable_sq
  let y := fun q i => -inner ℝ (T q ![metricFrame g q i]) (ax q 0)
  have hbound (q : P) (i : Fin 4) : |y q i| ≤ φ q * H q := by
    let read₁ := CFCMetricReadout.originalTensorReadout (p := 1) (V := Adj) ad g q b
    have he : weightedJet ad g Dref.val b (fun _ => 1) v.val.val 0 q = read₁ (v.val.val q) := by
      apply WithLp.ofLp_injective 2
      funext t
      change (1 : ℝ) * metricFiberCoefficient ad b q (jetAt ad g Dref.val v.val.val 0 q
        (fun l => metricFrame g q (t.1 l))) t.2 = metricFiberCoefficient ad b q
        (v.val.val q (fun l => metricFrame g q (t.1 l))) t.2
      simp only [one_mul,jetAt,iteratedCovariantJet,FiberBundle.extend_apply_self] <;> rfl
    have hsq : ‖v.val.val q ![metricFrame g q i]‖ ^ 2 ≤ H q ^ 2 := by
      dsimp only [H]
      rw [he]
      have hs := CFCMetricReadout.originalTensorReadout_norm_sq
        (V := Adj) ad g q b (CFCMetricReadout.originalMetricONB g q) (v.val.val q)
      simp only [CFCMetricReadout.originalMetricONB_full_value,physicalTensor_apply] at hs
      refine le_trans ?_ hs.ge
      let t : Fin 1 → Fin 4 := fun _ => i
      have hv : ![metricFrame g q i] = (fun l : Fin 1 => metricFrame g q (t l)) := by
        funext l; fin_cases l; rfl
      rw [hv]
      exact Finset.single_le_sum (f := fun e : Fin 1 → Fin 4 =>
        ‖v.val.val q (fun l => metricFrame g q (e l))‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ t)
    have hi : ‖v.val.val q ![metricFrame g q i]‖ ≤ H q := by
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    rw [show |y q i| = |inner ℝ (T q ![metricFrame g q i]) (ax q 0)| from abs_neg _]
    refine (abs_real_inner_le_norm _ _).trans ?_
    change ‖φ q • v.val.val q ![metricFrame g q i]‖ * ‖ax q 0‖ ≤ _
    rw [hJ,mul_one,norm_smul,Real.norm_eq_abs,abs_of_pos (hφ q)]
    exact mul_le_mul_of_nonneg_left hi (hφ q).le
  refine physicalCutoff S hGeom hTan hφsm (f z) H (hphys z).1 hH2 hφ2
    (fun _ => norm_nonneg _) hφ hloc y hbound ?_
  intro χ hχ hk flux
  let W : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ax q
  have hW : SmoothTensor ad W :=
    original_smooth_scalar_mul_tensor E S.adjoint χ hχ 0 ax hJsm
  have hw : IsCompact (closure {q : P | W q 0 ≠ 0}) := by
    apply IsCompact.of_isClosed_subset hk isClosed_closure
    apply closure_mono
    intro q hq he
    change χ q = 0 at he
    apply hq
    change χ q • ax q 0 = 0
    rw [he,zero_smul]
  let firstT := fun q : P => (T q).toContinuousLinearMap 0 0
  have hfst (q : P) (v : Tan q) : firstT q v = T q ![v] := by
    change T q (Function.update 0 (0 : Fin 1) v) = _
    apply congrArg (T q)
    funext i; fin_cases i; simp
  let jet := fun q => jetAt ad g DA.val T 1 q
  let tr := fun q => ∑ i : Fin 4, jet q ![metricFrame g q i,metricFrame g q i]
  let J' := DA.val (fun p => ax p 0)
  let Φ := fun q => inner ℝ (-(tr q)) (W q 0)
  let Ξ := fun q => ∑ i : Fin 4, inner ℝ (firstT q (metricFrame g q i))
      (DA.val (fun p => W p 0) q (metricFrame g q i))
  obtain ⟨hΦ,hΞ,he⟩ := compactGreen S hGeom Aphys DA T W hT hW hw
  change Integrable Φ μ at hΦ
  change Integrable Ξ μ at hΞ
  change (∫ q, Φ q ∂μ) = ∫ q, Ξ q ∂μ at he
  have hJsect := original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint ax hJsm
  have heq : (fun q => Φ q - Ξ q) =ᵐ[μ] (fun q => χ q * f z q + flux q) := by
    filter_upwards [hf] with q hfq
    have htr : r₀ q 0 = -(tr q) := by
      let V := AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q
      have hv : ⇑V = jet q := AdjointFirstCovariantTensor.firstTensor_full_value E J g DA.val T hT q
      change -(∑ i : Fin 4, V ![metricFrame g q i,metricFrame g q i]) = -(tr q)
      rw [hv]
    have hWder : DA.val (fun p => W p 0) q =
        χ q • J' q + (mvfderiv (𝓡 4) χ q).smulRight (ax q 0) :=
      DA.val.isCovariantDerivativeOnUniv.leibniz (σ := fun p => ax p 0) (g := χ)
        ((hJsect q).mdifferentiableAt (by simp)) (hχ.mdifferentiableAt (by simp))
    have hphi : Φ q = χ q * f z q := by
      change inner ℝ (-(tr q)) (χ q • ax q 0) = _
      rw [← htr,real_inner_smul_right,real_inner_comm,hfq]
    have hxi : -Ξ q = flux q := by
      change -(∑ i : Fin 4, inner ℝ (firstT q (metricFrame g q i))
        (DA.val (fun p => W p 0) q (metricFrame g q i))) = _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hz : J' q = 0 := hpar q
      rw [hWder,hz,smul_zero,zero_add]
      change -inner ℝ (firstT q (metricFrame g q i))
        ((mvfderiv (𝓡 4) χ q (metricFrame g q i) : ℝ) • ax q 0) =
          mvfderiv (𝓡 4) χ q (metricFrame g q i) * (-inner ℝ (T q ![metricFrame g q i]) (ax q 0))
      rw [real_inner_smul_right,hfst,mul_neg]
    rw [sub_eq_add_neg,hphi,hxi]
  refine ⟨(hΦ.sub hΞ).congr heq,?_⟩
  rw [← integral_congr_ae heq,integral_sub hΦ hΞ,he,sub_self]
end

section
open private dense_core from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighCoulombInputsFromScalarInverse
private theorem actual_native_scalar_composite :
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
    (fun _ => True) →
  (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
    let Tensor := ASDAdjoint.CovariantTensor E;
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
        let Ah := X 1 s;
        let Xh := X 0 (s+1) × ℝ;
        let Yh := X 0 (s-1);
  let Adj := ASDAdjoint.Fiber E;
  let b := ASDDomains.coefficientBasis;
  let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q b;
  ∀ (β : Tensor 1),
    let Ac := ASDAdjoint.addToConnection E Aref β;
    ∀ (DA : ASDAdjoint.NativeAdjointConnection E J Ac),
            let ΔA := scalarNativeDeltaCore E J g Ac DA;
            let firstA := fun (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) =>
              fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q;
            let scale := fun (T : Tensor 0) (q : P) => S.weight q • T q;
            let invScale := fun (T : Tensor 0) (q : P) => (S.weight q)⁻¹ • T q;
            let coeff := fun (T : Tensor 0) =>
              CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T 0;
            ∀ (cR : Tensor 0) (hcR : CovariantSobolev.SmoothTensor ad cR) (tau : Ah),
              Phys 1 s tau (firstA 0 cR hcR) →
              ∀ (dA : Xh →L[ℝ] Ah) (gauge : Ah →L[ℝ] Yh),
                dA (0,1) = tau →
                (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
                  ∀ c : ℝ,
                    let f := scale u.val.val + c • cR;
                    ∀ hf : CovariantSobolev.SmoothTensor ad f,
                      Phys 1 s (dA (x,c)) (firstA 0 f hf)) →
                (∀ (b : Ah) (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T),
                  Phys 1 s b T →
                  (fun q : P => (gauge b).val.ofLp 0 q) =ᵐ[μ]
                    coeff (invScale (originalScalarMetricTrace E g (firstA 1 T hT)))) →
              ∀ (Lk : X 0 (s+1) →L[ℝ] Yh) (dplus : Yh),
                (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
                  ∀ᵐ q : P ∂μ, (Lk x).val.ofLp 0 q = (S.weight q)⁻¹ •
                    Read q (ΔA (scale u.val.val) q)) →
                (∀ᵐ q : P ∂μ, dplus.val.ofLp 0 q = (S.weight q)⁻¹ • Read q (ΔA cR q)) →
                ∀ z : Xh, gauge (dA z) = Lk z.1 + z.2 • dplus := by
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
  intro E J g Aref Dref μ ad Tan TanMap AdjMap cyl em off hGeom hReg hWeight
    Tensor Jet Native Core coreJet X hX enc Phys s Ah Xh Yh Adj b Read
    β Ac DA ΔA firstA scale invScale coeff cR hcR tau htau
    dA gauge hτ gradient_core gauge_physical Lk dplus hk hd
  let Sob := fun p n => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p n
  let coreRep (p k : ℕ) (u : Core p k) : X p k :=
    ⟨coreJet p k u, by
      change coreJet p k u ∈ (X p k : Set (Jet p k))
      rw [hX p k]
      exact subset_closure (mem_range_self u)⟩
  have coreDense (p k : ℕ) : DenseRange (coreRep p k) :=
    dense_core (X p k) (coreJet p k) (hX p k)
  have hw := (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hReg).2.1
  have hfix (f : Tensor 0) (hf : SmoothTensor ad f) (w : Ah)
      (hphys : Phys 1 s w (firstA 0 f hf)) (r : Yh)
      (hr : ∀ᵐ q : P ∂μ, r.val.ofLp 0 q = (S.weight q)⁻¹ • Read q (ΔA f q)) :
      gauge w = r := by
    let T := firstA 0 f hf
    have hT : CovariantSobolev.SmoothTensor ad T :=
      AdjointFirstTensorSmooth.firstTensor_smooth E J g DA.val f hf
        (AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J Ac DA)
    have hGT := gauge_physical w T hT hphys
    have hDelta : originalScalarMetricTrace E g (firstA 1 T hT) = ΔA f := by
      rw [show ΔA f = scalarNativeDeltaCore E J g Ac DA f from rfl,
        original_scalar_native_delta_core_eq_metric_trace E J g Ac DA f hf,
        AdjointHigherCovariantJets.smoothJetTensor_succ]
      rfl
    have hZero : (gauge w).val.ofLp 0 = r.val.ofLp 0 := by
      apply Lp.ext
      rw [hDelta] at hGT
      filter_upwards [hGT,hr] with q hq hrq
      refine hq.trans (Eq.trans ?_ hrq.symm)
      rw [← map_smul]
      apply WithLp.ofLp_injective 2
      funext i
      change (1:ℝ) * metricFiberCoefficient ad b q
        (((S.weight q)⁻¹ • ΔA f q) (fun l => FiberBundle.extend (Model 4) (metricFrame g q (i.1 l)) q)) i.2 =
        metricFiberCoefficient ad b q
          (((S.weight q)⁻¹ • ΔA f q) (fun l => metricFrame g q (i.1 l))) i.2
      simp only [one_mul,FiberBundle.extend_apply_self] <;> rfl
    have hEnc : enc 0 (s-1) (gauge w) = enc 0 (s-1) r :=
      AdjointZeroJetFaithfulness.zeroJet_injective
        E J S.atlas g μ Aref Dref 0 (s-1) hGeom.volume hZero
    exact Subtype.ext (congrArg (fun z : Sob 0 (s-1) => z.val) hEnc)
  have hc : gauge (dA (0,1)) = dplus := by
    rw [hτ]
    exact hfix cR hcR tau htau dplus hd
  have hzero (x : X 0 (s+1)) : gauge (dA (x,0)) = Lk x := by
    refine (coreDense 0 (s+1)).induction_on (p := fun x => gauge (dA (x,0)) = Lk x) x
      (isClosed_eq (gauge.continuous.comp (dA.continuous.comp
        (continuous_id.prodMk continuous_const))) Lk.continuous) ?_
    intro u
    have hφ : SmoothTensor ad (scale u.val.val) :=
      original_smooth_scalar_mul_tensor E J _ hw _ u.val.val u.val.property.1
    refine hfix (scale u.val.val) hφ _ ?_ _ (hk u (coreRep 0 (s+1) u) rfl)
    let good (T : Tensor 0) := ∀ hT : SmoothTensor ad T,
      Phys 1 s (dA (coreRep 0 (s+1) u,(0 : ℝ))) (firstA 0 T hT)
    have hd0 : good (scale u.val.val + (0 : ℝ) • cR) :=
      gradient_core u (coreRep 0 (s+1) u) rfl 0
    have hz : scale u.val.val + (0 : ℝ) • cR = scale u.val.val := by
      exact (congrArg (fun t : Tensor 0 => scale u.val.val + t) (zero_smul ℝ cR)).trans (add_zero _)
    exact ((congrArg good hz).mp hd0) hφ
  intro z
  have hz : z = (z.1, (0:ℝ)) + z.2 • ((0,1) : Xh) := by
    apply Prod.ext <;> simp
  calc
    gauge (dA z) = gauge (dA ((z.1,0) + z.2 • ((0,1) : Xh))) := congrArg (fun v => gauge (dA v)) hz
    _ = _ := by rw [map_add,map_smul,map_add,map_smul,hzero,hc]
end

section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
  KnotHolonomy.ProofExecution20261113 Module

open private blockProduct blockProduct_append from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
open private denseCoreBilinearCodRestrict orderedSplits orderedSplits_length packOrderedSlots
  selectCFCSlot selectCFCSlot_apply fixedCFCBracketTerm nativeBracketHasFixedCFCValue
  measuredBracketTerm measuredBracketTerm_apply measuredListSumCoe measuredListSumValues
  measuredDependentJetProduct measuredDependentJetProduct_apply packedDirectionsSurjective
  packOrderedSlots_map measuredDirections measuredDirections_apply packOrderedSlots_zero
  noDir appendEmptyOne orderedSplits_right_length mapAppendDirections mappedListDirections mappedOrderedSplitsSum from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
open private smooth_native_first_and_codiff gradientIndex orderRankShift selectCoefficients CoeffIndex from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential

set_option linter.unusedTactic false in
private theorem bounded_cartan_action_on_forms :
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
  S.GeometryConditions →
  P →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;
    ∀ (s : ℕ), 4 ≤ s →
    ∀ (cR : Tensor 0) (hcSmooth : CovariantSobolev.SmoothTensor ad cR),
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR → (∀ q : P, ‖cR q 0‖ ≤ 1) →
      let acts := fun (n : ℕ) (B : X 1 s →L[ℝ] X 1 n) =>
        ∀ (y : X 1 s) (b : Tensor 1), Phys 1 s y b →
          ∃ a : Tensor 1, Phys 1 n (B y) a ∧
            ∀ (q : P) (v : Tan q), a q ![v] =
              originalAdjointCommutator (E.Fiber q) (cR q 0) (b q ![v]);
      (∀ (n : ℕ), n < s → ∀ (B : X 1 s →L[ℝ] X 1 n), acts n B →
        ∃ x : X 1 n, Phys 1 n x (fun q : P =>
          AdjointFirstCovariantTensor.firstTensor E J g Dref.val cR hcSmooth q)) →
      ∃ B : X 1 s →L[ℝ] X 1 s, acts s B := by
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
  intro E J g Aref Dref μ ad Tan TanMap AdjMap hGeom q₀ hTan hAdj Tensor Jet Native Core coreJet X hX enc Phys
  let d := ASDDomains.coefficientDimension
  let basis := ASDDomains.coefficientBasis
  let Z (p j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := d) p j
  let frame (q : P) := CovariantSobolev.metricFrame g q
  let CF (q : P) := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q basis
  let Br (q : P) := originalAdjointCommutator (E.Fiber q)
  let W {p : ℕ} (a : Tensor p) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) a j
  let covJet {p : ℕ} (a : Tensor p) (j : ℕ) :=
    CovariantSobolev.jetAt ad g Dref.val a j
  let F {p : ℕ} (a : Tensor p) (q : P) := CovariantWeakSobolev.weightedTensor ad g basis
    (fun _ => 1) a q
  let modelBr := originalModelCFCCommutator d basis

  have hCFC (q : P) (a b : ASDAdjoint.Fiber E q) :
      CF q (Br q a b) = modelBr (CF q a) (CF q b) :=
    nativeBracketHasFixedCFCValue E J d basis q a b
  have jetZero {p : ℕ} (a : Tensor p) (q : P) (v : Fin p → Tan q) :
      covJet a 0 q v = a q v := by
    change a q (fun i => FiberBundle.extend (Model 4) (v i) q) = a q v
    exact congrArg (a q) (funext fun i => FiberBundle.extend_apply_self _ _)
  have readSlot {p : ℕ} (a : Tensor p) (j : ℕ) (q : P)
      (α : Fin (CovariantSobolev.tensorRank p j) → Fin 4) :
      selectCFCSlot d p j α (W a j q) = CF q (covJet a j q (fun i => frame q (α i))) := by
    apply PiLp.ext
    intro k
    simp only [selectCFCSlot_apply, W, CovariantSobolev.weightedJet, one_mul]
    rfl
  have pointRead {p : ℕ} (a : Tensor p) (q : P) :
      F a q = CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q basis (a q) := by
    apply PiLp.ext
    intro i
    simp [F, CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout_full_value]
  have zeroRead {p : ℕ} (a : Tensor p) (q : P) : W a 0 q = F a q := by
    apply PiLp.ext
    intro i
    simp only [W, F, CovariantSobolev.weightedJet, CovariantWeakSobolev.weightedTensor, one_mul]
    change CovariantSobolev.metricFiberCoefficient ad basis q
      (covJet a 0 q (fun j => frame q (i.1 j))) i.2 = _
    rw [jetZero]
    rfl
  have coreRead (p k : ℕ) (a : Core p k) (j : Fin (k+1)) :
      (fun q => coreJet p k a j q) =ᵐ[μ] W a.val.val j.val :=
    (a.val.property.2 j).coeFn_toLp

  let inCore (p k : ℕ) (a : Core p k) : X p k :=
    ⟨coreJet p k a, by
      have hh : coreJet p k a ∈ Native p k := subset_closure (mem_range_self a)
      rwa [← hX p k] at hh⟩
  have closedX (p k : ℕ) : IsClosed (X p k : Set (Jet p k)) := by
    rw [hX p k]
    exact isClosed_closure
  have dense (p k : ℕ) : DenseRange (inCore p k) := by
    intro x
    apply closure_subtype.mpr
    have hImage : ((Subtype.val : X p k → Jet p k) '' range (inCore p k)) =
        range (coreJet p k) := by
      ext a
      constructor
      · rintro ⟨_,⟨c,rfl⟩,rfl⟩
        exact ⟨c,rfl⟩
      · rintro ⟨c,rfl⟩
        exact ⟨inCore p k c,mem_range_self c,rfl⟩
    rw [hImage]
    change x.val ∈ Native p k
    rw [← hX p k]
    exact x.property
  let proj (p k : ℕ) (j : Fin (k+1)) : X p k →L[ℝ] Lp (Z p j.val) 2 μ :=
    (PiLp.proj 2 (fun i : Fin (k+1) => Lp (Z p i.val) 2 μ) j).domRestrict (X p k)
  have higherFour (p k j : ℕ) (hj : j+1 ≤ k) :
      ∃ L : X p k →L[ℝ] Lp (Z p j) 4 μ, ∀ x,
        (fun q => L x q) =ᵐ[μ] fun q => proj p k ⟨j,by omega⟩ x q := by
    obtain ⟨C,hC,hB⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hGeom p j
    let i : Fin (k+1) := ⟨j,by omega⟩
    have hProj (x : X p k) : eLpNorm (proj p k i x) 4 μ ≤ C * ENNReal.ofReal ‖x‖ :=
      hB k hj (enc p k x)
    obtain ⟨L,hL,_⟩ := original_L2_clm_with_global_L4_bound_has_same_value_L4_clm
      μ (proj p k i) C hC hProj
    exact ⟨L,hL⟩
  choose four fourRead using higherFour
  let full (p k j : ℕ) (x : X p k) (q : P) : Z p j :=
    if h : j ≤ k then proj p k ⟨j, by omega⟩ x q else 0
  have fullCore (p k j : ℕ) (hj : j ≤ k) (a : Core p k) :
      full p k j (inCore p k a) =ᵐ[μ] W a.val.val j := by
    simp only [full,dite_eq_left hj]
    change (fun q => coreJet p k a ⟨j,by omega⟩ q) =ᵐ[μ] W a.val.val j
    exact coreRead p k a ⟨j,by omega⟩

  let block {p r : ℕ} (a : Tensor p) (b : Tensor r) : Tensor (p+r) :=
    fun q => blockProduct (originalAdjointCommutatorFamily (E.Fiber q)) (a q) (b q)
  have blockAppend {p r : ℕ} (a : Tensor p) (b : Tensor r)
      (q : P) (v : Fin p → Tan q) (t : Fin r → Tan q) :
      block a b q (Fin.append v t) = Br q (a q v) (b q t) :=
    blockProduct_append _ _ _ _ _
  have hBracket {p r : ℕ} (a : Tensor p) (b : Tensor r)
      (ha : CovariantSobolev.SmoothTensor ad a) (hb : CovariantSobolev.SmoothTensor ad b) :
      CovariantSobolev.SmoothTensor ad (block a b) ∧
      (ASDAdjoint.OrbifoldSmoothTensor E S.atlas p a →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas r b →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas (p+r) (block a b)) ∧
      ∀ (q : P) (j : ℕ) (ds : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q),
        covJet (block a b) j q (packOrderedSlots (p+r) j ds (Fin.append v w)) =
          ((orderedSplits (List.ofFn ds)).map (fun t =>
            Br q (covJet a t.1.length q (packOrderedSlots p t.1.length t.1.get v))
              (covJet b t.2.length q (packOrderedSlots r t.2.length t.2.get w)))).sum := by
    obtain ⟨c,hc,ho,hJets⟩ :=
      OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz.the_same_native_bracket_has_the_literal_ordered_covariant_Leibniz_expansion
        S hGeom p r a b ha hb
    have hSpec (q : P) (j : ℕ) (ds : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q) :
        covJet c j q (packOrderedSlots (p+r) j ds (Fin.append v w)) =
          ((orderedSplits (List.ofFn ds)).map (fun t =>
            Br q (covJet a t.1.length q (packOrderedSlots p t.1.length t.1.get v))
              (covJet b t.2.length q (packOrderedSlots r t.2.length t.2.get w)))).sum :=
      hJets q j ds v w
    have hEq : c = block a b := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro α
      obtain ⟨ds,v,w,rfl⟩ := packedDirectionsSurjective p r 0 α
      rw [packOrderedSlots_zero, blockAppend]
      simpa only [packOrderedSlots_zero, List.ofFn_zero, orderedSplits, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_nil, jetZero, add_zero] using hSpec q 0 ds v w
    subst c
    exact ⟨hc,ho,hSpec⟩

  have framePack (q : P) {p j : ℕ} (d : Fin j → Fin 4) (v : Fin p → Fin 4) :
      (fun i => frame q (packOrderedSlots p j d v i)) =
        packOrderedSlots p j (frame q ∘ d) (frame q ∘ v) :=
    packOrderedSlots_map (frame q) p j d v
  have blockZero (p r : ℕ) (a : Tensor p) (b : Tensor r) (q : P)
      (v : Fin p → Fin 4) (w : Fin r → Fin 4) :
      selectCFCSlot d (p+r) 0 (Fin.append v w) (F (block a b) q) =
        modelBr (selectCFCSlot d p 0 v (F a q)) (selectCFCSlot d r 0 w (F b q)) := by
    calc
      _ = CF q (block a b q (fun i => frame q (Fin.append v w i))) := by
        rw [← zeroRead,readSlot,jetZero]
        rfl
      _ = CF q (block a b q (Fin.append (frame q ∘ v) (frame q ∘ w))) :=
        congrArg (fun u : Fin (p+r) → Tan q => CF q (block a b q u))
          (mapAppendDirections (frame q) v w)
      _ = _ := by
        rw [blockAppend,hCFC,← zeroRead,← zeroRead,readSlot,readSlot,jetZero,jetZero]
        rfl
  intro s hs cR hcSmooth hcOrb hcNorm acts advance
  let Ah := X 1 s
  have hCNormZero (q : P) : ‖W cR 0 q‖ = ‖cR q 0‖ := by
    rw [zeroRead, pointRead]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let e := CFCMetricReadout.originalMetricONB g q
    have h := CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber E) ad g q basis e (cR q)
    refine h.trans ?_
    letI : Unique (Fin 0 → Fin 4) := ⟨⟨Fin.elim0⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → Tan q => ‖cR q v‖ ^ 2) (Subsingleton.elim _ _)
  have cMem : MemLp (W cR 0) ∞ μ := by
    letI : MeasurableSpace (Z 0 0) := borel _
    letI : BorelSpace (Z 0 0) := ⟨rfl⟩
    have hMeas : Measurable (W cR 0) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 cR hcSmooth (fun _ => 1) measurable_const 0
    exact memLp_top_of_bound hMeas.aestronglyMeasurable 1
      (ae_of_all _ fun q => (le_of_eq (hCNormZero q)).trans (hcNorm q))
  obtain ⟨_, _, hInfinity⟩ :=
    OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty.the_actual_native_sobolev_slot_with_four_remaining_derivatives_has_a_bounded_Linfty_read
      S hGeom q₀ 1 0
  obtain ⟨directionInfinity, _, hInfinityRead⟩ := hInfinity s (by omega) (X 1 s) (hX 1 s)
  have directionInfinityRead (y : X 1 s) :
      (fun q => directionInfinity y q) =ᵐ[μ] fun q => proj 1 s ⟨0, by omega⟩ y q :=
    hInfinityRead y
  let Pos (n : ℕ) := ∀ i : ℕ, i + 1 ≤ n →
    MemLp (W cR (i+1)) 2 μ ∧ (i+1 < n → MemLp (W cR (i+1)) 4 μ)
  have build (n : ℕ) (hn : n ≤ s) (pos : Pos n) :
      ∃ B : Ah →L[ℝ] X 1 n, acts n B := by
    have termProduct (i j : ℕ) (hij : i+j ≤ n)
        (α : Fin (CovariantSobolev.tensorRank 0 i) → Fin 4)
        (β : Fin (CovariantSobolev.tensorRank 1 j) → Fin 4) :
        ∃ L : ℝ →L[ℝ] Ah →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ,
          ∀ y, (fun q => L 1 y q) =ᵐ[μ] fun q =>
            fixedCFCBracketTerm d 0 1 i j basis α β (W cR i q) (full 1 s j y q) := by
      cases i with
      | zero =>
        let f := fixedCFCBracketTerm d 0 1 0 j basis α β
        let La := ContinuousLinearMap.toSpanSingleton ℝ (cMem.toLp (W cR 0))
        let Lb := proj 1 s ⟨j,by omega⟩
        refine ⟨measuredBracketTerm μ ∞ 2 La Lb f, fun y => ?_⟩
        filter_upwards [measuredBracketTerm_apply μ ∞ 2 La Lb f 1 y, cMem.coeFn_toLp] with q hq hc
        simpa only [La,Lb,ContinuousLinearMap.toSpanSingleton_apply_one,hc,full,
          dite_eq_left (show j ≤ s by omega),f] using hq
      | succ i =>
        by_cases hj : j = 0
        · subst j
          letI : ENNReal.HolderTriple (2 : ℝ≥0∞) ∞ 2 := ENNReal.HolderTriple.instInfty 2
          let f := fixedCFCBracketTerm d 0 1 (i+1) 0 basis α β
          have ha := (pos i (by omega)).1
          let La := ContinuousLinearMap.toSpanSingleton ℝ (ha.toLp (W cR (i+1)))
          refine ⟨measuredBracketTerm μ 2 ∞ La directionInfinity f, fun y => ?_⟩
          filter_upwards [measuredBracketTerm_apply μ 2 ∞ La directionInfinity f 1 y,
            ha.coeFn_toLp, directionInfinityRead y] with q hq hc hy
          simp only [full,dite_eq_left (Nat.zero_le s)]
          refine Eq.trans ?_ (congrArg (fun v => f (W cR (i+1) q) v) hy)
          simpa only [La,ContinuousLinearMap.toSpanSingleton_apply_one,hc,f] using hq
        · have hjm : j+1 ≤ s := by omega
          letI : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
            have h := congrArg (fun x : NNReal => (x : ℝ≥0∞))
              (show (4 : NNReal)⁻¹ + (4 : NNReal)⁻¹ = (2 : NNReal)⁻¹ by norm_num)
            simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : NNReal) ≠ 0),
              ENNReal.coe_inv_two, ENNReal.coe_ofNat] using h⟩
          let f := fixedCFCBracketTerm d 0 1 (i+1) j basis α β
          have ha := (pos i (by omega)).2 (by omega)
          let La := ContinuousLinearMap.toSpanSingleton ℝ (ha.toLp (W cR (i+1)))
          let Lb := four 1 s j hjm
          refine ⟨measuredBracketTerm μ 4 4 La Lb f, fun y => ?_⟩
          filter_upwards [measuredBracketTerm_apply μ 4 4 La Lb f 1 y,
            ha.coeFn_toLp, fourRead 1 s j hjm y] with q hq hc hy
          change Lb y q = proj 1 s ⟨j,by omega⟩ y q at hy
          simpa only [La,ContinuousLinearMap.toSpanSingleton_apply_one,hc,hy,full,
            dite_eq_left (show j ≤ s by omega),f] using hq
    choose term termRead using termProduct
    let BRterm (v : Fin 1 → Fin 4) (t : List (Fin 4) × List (Fin 4)) :
        ℝ →L[ℝ] Ah →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ :=
      if h : t.1.length + t.2.length ≤ n then
        term t.1.length t.2.length h
          (packOrderedSlots 0 t.1.length t.1.get noDir) (packOrderedSlots 1 t.2.length t.2.get v)
      else 0
    let cartanDirection (j : Fin (n+1))
        (α : Fin (CovariantSobolev.tensorRank 1 j.val) → Fin 4) :=
      let h := packedDirectionsSurjective 0 1 j.val α
      ((orderedSplits (List.ofFn h.choose)).map (BRterm h.choose_spec.choose_spec.choose)).sum
    let R : Ah →L[ℝ] Jet 1 n :=
      measuredDependentJetProduct (fun j : Fin (n+1) => measuredDirections μ (cartanDirection j)) 1
    have hR (x : Ah) (j : Fin (n+1)) :
        ∀ᵐ q ∂μ, ∀ (α : Fin (CovariantSobolev.tensorRank 1 j.val) → Fin 4) (k : Fin d),
          let h := packedDirectionsSurjective 0 1 j.val α
          R x j q (α,k) =
            (((orderedSplits (List.ofFn h.choose)).map (fun t =>
              fixedCFCBracketTerm d 0 1 t.1.length t.2.length basis
                (packOrderedSlots 0 t.1.length t.1.get noDir)
                (packOrderedSlots 1 t.2.length t.2.get h.choose_spec.choose_spec.choose)
                (W cR t.1.length q) (full 1 s t.2.length x q))).sum) k := by
      have hd (α : Fin (CovariantSobolev.tensorRank 1 j.val) → Fin 4) :
          (fun q => cartanDirection j α 1 x q) =ᵐ[μ] fun q =>
            let h := packedDirectionsSurjective 0 1 j.val α
            ((orderedSplits (List.ofFn h.choose)).map (fun t =>
              fixedCFCBracketTerm d 0 1 t.1.length t.2.length basis
                (packOrderedSlots 0 t.1.length t.1.get noDir)
                (packOrderedSlots 1 t.2.length t.2.get h.choose_spec.choose_spec.choose)
                (W cR t.1.length q) (full 1 s t.2.length x q))).sum := by
        let h := packedDirectionsSurjective 0 1 j.val α
        let ds := h.choose
        let v := h.choose_spec.choose_spec.choose
        let words := orderedSplits (List.ofFn ds)
        refine (measuredListSumCoe μ words (BRterm v) 1 x).trans ?_
        apply measuredListSumValues
        rintro ⟨a,b⟩ ht
        have hl := orderedSplits_length ht
        rw [List.length_ofFn] at hl
        have hab : a.length + b.length ≤ n := by omega
        simp only [BRterm,dite_eq_left hab]
        exact termRead a.length b.length hab _ _ x
      filter_upwards [measuredDirections_apply μ (cartanDirection j) 1 x, ae_all_iff.mpr hd] with q hq hs
      intro α k
      rw [show R x j = measuredDirections μ (cartanDirection j) 1 x from measuredDependentJetProduct_apply _ _ _ _,hq,hs]

    have hCartanCore (b : Core 1 s) :
        ∃ c : Core 1 n, R (inCore 1 s b) = coreJet 1 n c ∧ c.val.val = block cR b.val.val := by
      let c := block cR b.val.val
      obtain ⟨hc,hco,hcj⟩ := hBracket cR b.val.val hcSmooth b.val.property.1
      have hRead (j : Fin (n+1)) :
          (fun q => R (inCore 1 s b) j q) =ᵐ[μ] W c j.val := by
        have hB : ∀ᵐ q ∂μ, ∀ i : Fin (s+1), full 1 s i.val (inCore 1 s b) q = W b.val.val i.val q :=
          ae_all_iff.mpr fun i => fullCore 1 s i.val (by omega) b
        filter_upwards [hR (inCore 1 s b) j,hB] with q hVal hB
        apply PiLp.ext
        rintro ⟨α,k⟩
        let h := packedDirectionsSurjective 0 1 j.val α
        let ds := h.choose
        let v := h.choose_spec.choose_spec.choose
        have hn : h.choose_spec.choose = (noDir : Fin 0 → Fin 4) := Subsingleton.elim _ _
        have hα : α = packOrderedSlots 1 j.val ds (Fin.append noDir v) :=
          h.choose_spec.choose_spec.choose_spec.trans
            (congrArg (fun u : Fin 0 → Fin 4 => packOrderedSlots 1 j.val ds (Fin.append u v)) hn)
        rw [hVal α k]
        change _ = selectCFCSlot d 1 j.val α (W c j.val q) k
        have hJoin : frame q ∘ Fin.append (noDir : Fin 0 → Fin 4) v =
            Fin.append (frame q ∘ noDir) (frame q ∘ v) :=
          mapAppendDirections (frame q) noDir v
        conv_rhs =>
          rw [readSlot,hα,framePack,hJoin,hcj,map_list_sum,List.map_map,
            mappedOrderedSplitsSum (frame q) ds]
        apply congrArg (fun u : EuclideanSpace ℝ (Fin d) => u k)
        apply congrArg List.sum
        apply List.map_congr_left
        rintro ⟨u,w⟩ hmem
        have hl := orderedSplits_right_length hmem
        rw [List.length_ofFn] at hl
        have hw' : w.length < s+1 := by omega
        dsimp only [Function.comp_apply]
        rw [hB ⟨w.length,hw'⟩]
        change modelBr (selectCFCSlot d 0 u.length _ (W cR u.length q))
          (selectCFCSlot d 1 w.length _ (W b.val.val w.length q)) = _
        rw [readSlot,readSlot,hCFC]
        rw [mappedListDirections (frame q) 0 (fun j τ => covJet cR j q τ) u noDir,
          mappedListDirections (frame q) 1 (fun j τ => covJet b.val.val j q τ) w v]
      have hMem (j : Fin (n+1)) : MemLp (W c j.val) 2 μ :=
        (memLp_congr_ae (hRead j)).mp (Lp.memLp _)
      let cCore : Core 1 n := ⟨⟨c,hc,hMem⟩, hco hcOrb b.property⟩
      refine ⟨cCore,?_,rfl⟩
      apply PiLp.ext
      intro j
      exact Lp.ext ((hRead j).trans (coreRead 1 n cCore j).symm)
    have hRRange (x : Ah) : R x ∈ X 1 n :=
      ((closedX 1 n).preimage R.continuous).closure_subset_iff.mpr (by
        rintro _ ⟨b,rfl⟩
        obtain ⟨c,hc,_⟩ := hCartanCore b
        change R (inCore 1 s b) ∈ (X 1 n : Set (Jet 1 n))
        rw [hc]
        rw [hX]
        exact subset_closure (mem_range_self c)) (dense 1 s x)
    let BR : Ah →L[ℝ] X 1 n := R.codRestrict (X 1 n) hRRange
    have BRPhysical (y : Ah) (b : Tensor 1) (hy : Phys 1 s y b) :
        Phys 1 n (BR y) (block cR b) := by
      change (fun q => F (block cR b) q) =ᵐ[μ] fun q => (1 : ℝ) • R y 0 q
      change (fun q => F b q) =ᵐ[μ] fun q => (1 : ℝ) • y.val 0 q at hy
      filter_upwards [hR y 0,hy] with q hR hy
      apply PiLp.ext
      rintro ⟨α,k⟩
      let h := packedDirectionsSurjective 0 1 0 α
      let dn := h.choose
      let v := h.choose_spec.choose_spec.choose
      have hn : h.choose_spec.choose = (noDir : Fin 0 → Fin 4) := Subsingleton.elim _ _
      have hα : α = Fin.append noDir v :=
        (h.choose_spec.choose_spec.choose_spec.trans
          (packOrderedSlots_zero 1 dn (Fin.append h.choose_spec.choose v))).trans
            (congrArg (fun u : Fin 0 → Fin 4 => Fin.append u v) hn)
      have hR0 := hR α k
      change R y 0 q (α,k) = _ at hR0
      simp only [orderedSplits,List.ofFn_zero,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero,List.length_nil,packOrderedSlots_zero,full,dite_eq_left (Nat.zero_le _),zeroRead] at hR0
      have hr := blockZero 0 1 cR b q noDir v
      simp only [hy,map_smul] at hr
      have hLeft : F (block cR b) q (α,k) =
          ((1 : ℝ) • modelBr (selectCFCSlot d 0 0 noDir (F cR q))
            (selectCFCSlot d 1 0 v (y.val 0 q))) k := by
        rw [hα]
        exact congrArg (fun u : EuclideanSpace ℝ (Fin d) => u k) hr
      rw [hLeft]
      change (1 : ℝ) * _ = (1 : ℝ) * R y 0 q (α,k)
      rw [hR0]
      rfl
    refine ⟨BR, fun y b hy => ⟨block cR b,BRPhysical y b hy,?_⟩⟩
    intro q v
    rw [← appendEmptyOne (noDir : Fin 0 → Tan q) ![v],blockAppend]
    simp only [appendEmptyOne]
    exact congrArg (fun e : Fin 0 → Tan q => Br q (cR q e) (b q ![v])) (Subsingleton.elim _ _)
  let first : Tensor 1 := fun q : P =>
    AdjointFirstCovariantTensor.firstTensor E J g Dref.val cR hcSmooth q
  have hFirst := (smooth_native_first_and_codiff S hGeom).1 0 cR hcSmooth
  have strip (i : ℕ) (r : ℝ≥0∞) (hi : MemLp (W first i) r μ) :
      MemLp (W cR (i+1)) r μ := by
    let idx (a : CoeffIndex d 0 (i+1)) : CoeffIndex d 1 i :=
      ((fun z => a.1 (Fin.cast (orderRankShift 0 i).symm z)),a.2)
    have hidx (a : CoeffIndex d 0 (i+1)) : gradientIndex d 0 i (idx a) = a := by
      refine Prod.ext ?_ rfl
      funext z
      exact congrArg a.1 (Fin.ext rfl)
    let rev : CoeffIndex d 0 (i+1) ↪ CoeffIndex d 1 i :=
      ⟨idx,fun a b h => (hidx a).symm.trans ((congrArg (gradientIndex d 0 i) h).trans (hidx b))⟩
    have hr : (fun q => selectCoefficients rev (W first i q)) = W cR (i+1) := by
      funext q
      apply PiLp.ext
      intro a
      change W first i q (idx a) = W cR (i+1) q a
      exact (hFirst.2.2 i q (idx a)).trans (congrArg (fun z => W cR (i+1) q z) (hidx a))
    rw [← hr]
    exact (selectCoefficients rev).comp_memLp' hi
  have hp (n : ℕ) (hn : n ≤ s) : Pos n := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      obtain ⟨B,hB⟩ := build n (by omega) (ih (by omega))
      obtain ⟨u,hu⟩ := advance n hn B hB
      obtain ⟨f,hf,_⟩ :=
        OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore.the_same_smooth_physical_realization_identifies_the_actual_native_core
          S hGeom 1 n (enc 1 n u) first hFirst.1 (hFirst.2.1 hcOrb) hu
      intro i hi
      have hcore := fullCore 1 n i (by omega) f
      rw [hf] at hcore
      simp only [full,dite_eq_left (show i ≤ n by omega)] at hcore
      refine ⟨strip i 2 ((memLp_congr_ae hcore).mp (Lp.memLp _)),fun hi' => ?_⟩
      have hh := (fourRead 1 n i (by omega) (inCore 1 n f)).trans hcore
      exact strip i 4 ((memLp_congr_ae hh).mp (Lp.memLp _))
  exact build s le_rfl (hp s le_rfl)

end

section
open private maps_core_closure from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
open private first_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace

private def actualLowerSlots {m n : ℕ} (h : m ≤ n) (V : ℕ → Type*)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] :
    PiLp 2 (fun i : Fin (n+1) => V i.val) →L[ℝ] PiLp 2 (fun i : Fin (m+1) => V i.val) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun i : Fin (m+1) => V i.val)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin (m+1) =>
      PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin (n+1) => V j.val) (Fin.castLE (Nat.succ_le_succ h) i)))


private theorem physicalAffineColumn
    {A U : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (T : A →L[ℝ] U →L[ℝ] A) (M BR : A →L[ℝ] A) :
    ∃ B : (U × ℝ) →L[ℝ] A →L[ℝ] A, ∀ (z : U × ℝ) (a : A),
      B z a = -(T (M a) z.1) + z.2 • BR a := by
  let B01 : U →L[ℝ] A →L[ℝ] A :=
    -((ContinuousLinearMap.compL ℝ A A A).flip M |>.comp T.flip)
  let B : (U × ℝ) →L[ℝ] A →L[ℝ] A :=
    B01.comp (ContinuousLinearMap.fst ℝ U ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ BR).comp (ContinuousLinearMap.snd ℝ U ℝ)
  exact ⟨B, fun _ _ => rfl⟩

private theorem actual_weighted_affine_bracket :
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
  S.GeometryConditions →
  P →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;
    let s := S.order;
    let Ah := X 1 s;
    let Xh := X 0 (s+1) × ℝ;
    let WPhys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
    (∀ q : P, S.weight q ≠ 0) →
    ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
        (ASDAdjoint.addToConnection E Aref β)) (aH : Ah),
      WPhys 1 s aH β →
    ∀ (cR : Tensor 0) (hcSmooth : CovariantSobolev.SmoothTensor ad cR),
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR → (∀ q : P, ‖cR q 0‖ ≤ 1) →
    ∀ (τ : Ah),
      WPhys 1 s τ (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val cR hcSmooth q) →
    ∀ M : Ah →L[ℝ] Ah, (∀ a : Ah, ∀ᵐ q ∂μ, (M a).val.ofLp 0 q = S.weight q • a.val.ofLp 0 q) →
      ∃ bracket : Xh →L[ℝ] Ah →L[ℝ] Ah,
        ∀ (z : Xh) (a : Ah) (x : Tensor 0) (y : Tensor 1),
          WPhys 0 (s+1) z.1 (x - z.2 • cR) → WPhys 1 s a y →
          ∃ b : Tensor 1, WPhys 1 s (bracket z a) b ∧
            ∀ (q : P) (v : Tan q), b q ![v] =
              originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v]) := by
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
  intro E J g Aref Dref μ ad Tan TanMap AdjMap hGeom q₀ hTan hAdj Tensor Jet Native Core coreJet X hX enc Phys
  intro s Ah Xh WPhys hw β DA aH haH cR hcSmooth hcOrb hcNorm τ hτ M hM
  let W := ASDAdjoint.Fiber E
  let b := ASDDomains.coefficientBasis
  let jv (p j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j
  let jread {p : ℕ} (T : Tensor p) := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T
  have hjRead (p k : ℕ) (u : Core p k) (j : Fin (k+1)) :
      (fun q => (coreJet p k u).ofLp j q) =ᵐ[μ]
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) u.val.val j.val :=
    (u.val.property.2 j).coeFn_toLp
  have hs : 4 ≤ s := hGeom.order_admissible
  let lowCore (p m n : ℕ) (h : m ≤ n) (u : Core p n) : Core p m :=
    ⟨⟨u.val.val,u.val.property.1,
      fun j => u.val.property.2 (Fin.castLE (Nat.succ_le_succ h) j)⟩,u.property⟩
  let downRaw (p m n : ℕ) (h : m ≤ n) : Jet p n →L[ℝ] Jet p m :=
    actualLowerSlots h (fun j => Lp (jv p j) 2 μ)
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
  let reads (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := W) (p := p) ad g q b
  have cfc_read {p : ℕ} (T : Tensor p) (q : P) :
      jread T q = reads p q (T q) := by
    apply PiLp.ext
    intro a
    simp [jread,reads,CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value] <;> rfl
  have physical_add (p k : ℕ) (x y : X p k) (U V : Tensor p)
      (hU : Phys p k x U) (hV : Phys p k y V) : Phys p k (x+y) (U+V) := by
    change jread U =ᵐ[μ] (fun q => (1 : ℝ) • x.val.ofLp 0 q) at hU
    change jread V =ᵐ[μ] (fun q => (1 : ℝ) • y.val.ofLp 0 q) at hV
    change jread (U+V) =ᵐ[μ] (fun q => (1 : ℝ) • (x.val.ofLp 0 + y.val.ofLp 0) q)
    filter_upwards [hU,hV,Lp.coeFn_add (x.val.ofLp 0) (y.val.ofLp 0)] with q hUq hVq hxy
    simp only [cfc_read] at hUq hVq ⊢
    change (reads p q) (U q + V q) = _
    rw [map_add,hUq,hVq,hxy]
    change _ = (1 : ℝ) • (x.val.ofLp 0 q + y.val.ofLp 0 q)
    exact (smul_add _ _ _).symm
  have brSwap (q : P) (u v : W q) :
      originalAdjointCommutator (E.Fiber q) u v = -originalAdjointCommutator (E.Fiber q) v u := by
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ u).comp (ASDAdjoint.AdjointFiber.toEnd _ v) -
      (ASDAdjoint.AdjointFiber.toEnd _ v).comp (ASDAdjoint.AdjointFiber.toEnd _ u) = -(_ - _)
    rw [neg_sub]
  have to_unit (a : Ah) (b : Tensor 1) (ha : WPhys 1 s a b) :
      Phys 1 s (M a) b := by
    change jread b =ᵐ[μ] (fun q => S.weight q • a.val.ofLp 0 q) at ha
    change jread b =ᵐ[μ] (fun q => (1 : ℝ) • (M a).val.ofLp 0 q)
    filter_upwards [ha,hM a] with q hq hm
    exact hq.trans (hm.symm.trans (one_smul ℝ _).symm)
  have strip (p n : ℕ) (x : X p n) (T : Tensor p) (hx : WPhys p n x T) :
      Phys p n x (fun q => (S.weight q)⁻¹ • T q) := by
    change jread T =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at hx
    change jread (fun q => (S.weight q)⁻¹ • T q) =ᵐ[μ] (fun q => (1 : ℝ) • x.val.ofLp 0 q)
    filter_upwards [hx] with q hq
    simp only [cfc_read,one_smul] at hq ⊢
    change reads p q ((S.weight q)⁻¹ • T q) = _
    rw [map_smul,hq,inv_smul_smul₀ (hw q)]
  let F : Tensor 1 := fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val cR hcSmooth q
  have hFR : ∃ BR : Ah →L[ℝ] Ah, ∀ (y : Ah) (b : Tensor 1), Phys 1 s y b →
      ∃ t : Tensor 1, Phys 1 s (BR y) t ∧ ∀ (q : P) (v : Tan q), t q ![v] =
          originalAdjointCommutator (E.Fiber q) (cR q 0) (b q ![v]) := by
    apply bounded_cartan_action_on_forms S hGeom q₀ hTan hAdj X hX s hs cR hcSmooth hcOrb hcNorm
    intro n hn B hB
    obtain ⟨t,ht,htv⟩ := hB (M aH) β (to_unit _ _ haH)
    have hf : Phys 1 n (down 1 n s hn.le (M τ)) F := by
      change jread F =ᵐ[μ] (fun q => (1 : ℝ) • (down 1 n s hn.le (M τ)).val.ofLp 0 q)
      rw [downZero]
      exact to_unit τ F hτ
    have he : F + t = (fun q : P =>
        AdjointFirstCovariantTensor.firstTensor E J g Dref.val cR hcSmooth q) := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      have hv : v = ![v 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      have hv0 : (fun i : Fin 0 => v i.succ) = 0 := Subsingleton.elim _ _
      have hv1 : (fun _ : Fin 1 => v 0) = ![v 0] :=
        funext fun i => by rw [Subsingleton.elim i 0]; rfl
      have ht' : t q v = originalAdjointCommutator (E.Fiber q) (cR q 0) (β q ![v 0]) :=
        (congrArg (t q) hv).trans (htv q (v 0))
      change F q v + t q v = _
      have hDA := first_connection S β DA cR hcSmooth q v
      change F q v = _ at hDA
      rw [hDA,hv1,hv0,ht',brSwap q (cR q 0) (β q ![v 0])]
      abel
    refine ⟨down 1 n s hn.le (M τ) + B (M aH),?_⟩
    rw [← he]
    exact physical_add 1 n _ _ _ _ hf ht
  refine Exists.elim hFR ?_
  intro BR hBR
  refine Exists.elim (
    OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet.the_same_original_unweighted_endpoint_bracket_has_its_core_and_physical_values
      S hGeom q₀ X hX 1 0 s (s+1) s le_rfl (Nat.lt_succ_self _) (by omega)) ?_
  intro T hT
  refine Exists.elim hT ?_
  intro block hBlock
  have hbl := hBlock.1
  have ht := hBlock.2.2
  refine Exists.elim (physicalAffineColumn T M BR) ?_
  intro B hB
  refine ⟨B,?_⟩
  intro z a x y hx hy
  let x' := fun q => (S.weight q)⁻¹ • (x - z.2 • cR) q
  let y' := fun q => (S.weight q)⁻¹ • y q
  have hu := ht (M a) z.1 y x' (to_unit a y hy) (strip 0 _ z.1 _ hx)
  obtain ⟨r,hr,hrv⟩ := hBR a y' (strip 1 s a y hy)
  let u := T (M a) z.1
  let t := BR a
  let b := -block y x' + z.2 • r
  rw [hB z a]
  refine ⟨fun q => S.weight q • b q, ?_, ?_⟩
  · change jread (block y x') =ᵐ[μ] (fun q => (1 : ℝ) • u.val.ofLp 0 q) at hu
    change jread r =ᵐ[μ] (fun q => (1 : ℝ) • t.val.ofLp 0 q) at hr
    change jread (fun q => S.weight q • b q) =ᵐ[μ] fun q =>
      S.weight q • ((-u.val.ofLp 0 + z.2 • t.val.ofLp 0) q)
    filter_upwards [hu,hr,Lp.coeFn_neg (u.val.ofLp 0),
      Lp.coeFn_smul z.2 (t.val.ofLp 0),Lp.coeFn_add (-u.val.ofLp 0) (z.2 • t.val.ofLp 0)]
      with q hu hr hn hs' ha
    simp only [cfc_read,one_smul] at hu hr ⊢
    change reads 1 q (S.weight q • (-block y x' q + z.2 • r q)) = _
    rw [map_smul,map_add,map_neg,map_smul,hu,hr,ha]
    exact congrArg (fun e : jv 1 0 => S.weight q • e)
      (congrArg₂ (fun v w : jv 1 0 => v + w) hn hs').symm
  · intro q v
    have hno : Fin.append (![v] : Fin 1 → Tan q) (0 : Fin 0 → Tan q) = ![v] := by
      funext i
      change Fin 1 at i
      rw [Subsingleton.elim i 0]
      rfl
    have hb := hbl y x' q ![v] 0
    rw [hno,brSwap] at hb
    change S.weight q • (-block y x' q ![v] + z.2 • r q ![v]) = _
    rw [hb,neg_neg,hrv]
    let k := originalAdjointCommutatorFamily (E.Fiber q)
    change S.weight q •
      (k ((S.weight q)⁻¹ • (x q 0 - z.2 • cR q 0)) (y q ![v]) +
        z.2 • k (cR q 0) ((S.weight q)⁻¹ • y q ![v])) =
          k (x q 0) (y q ![v])
    rw [smul_add,← smul_apply,← map_smul k,smul_inv_smul₀ (hw q),
      smul_comm (S.weight q) z.2,← map_smul (k (cR q 0)),
      smul_inv_smul₀ (hw q),map_sub k,sub_apply,map_smul k,smul_apply,sub_add_cancel]

end

section
open private profile_smoothOn_cover from KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
open private both_weight_oneform from
  KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
open private maps_core_closure from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
private theorem actual_literal_cartan_bracket :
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
    (fun _ => True) →
  (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    let Tensor := ASDAdjoint.CovariantTensor E;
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
        let Ah := X 1 s;
        ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
              (ASDAdjoint.addToConnection E Aref β))
          (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
          (∀ p : P, ‖j p 0‖ = 1) → ∀ aH : Ah, Phys 1 s aH β →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => χ true q • j q;
  ∀ (hcR : SmoothTensor ad cR) (τ : Ah), Phys 1 s τ
    (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val cR hcR q) →
    ∃ bracket : (X 0 (s+1) × ℝ) →L[ℝ] Ah →L[ℝ] Ah,
      ∀ (z : X 0 (s+1) × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
        Phys 0 (s+1) z.1 (x - z.2 • cR) → Phys 1 s a y →
        ∃ b : Tensor 1, Phys 1 s (bracket z a) b ∧
          ∀ (q : P) (v : Tan q), b q ![v] =
            originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v]) := by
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
  intro E J g Aref Dref μ ad Tan TanMap AdjMap cyl em off hGeom hRegular hWeight hTan hAdj
    Tensor Jet Native Core coreJet X hX enc Phys s Ah β DA j hj hOrb hj0 aH haH
    endMap height domain R χ cR hcR τ hτ
  letI := G.ambientSecondCountable
  refine Exists.elim (
    KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hGeom) ?_
  intro U hEndsU
  refine Exists.elim hEndsU ?_
  intro readTime hEndsTime
  refine Exists.elim hEndsTime ?_
  intro p₀ hEnds
  have hUR : U = R := funext hEnds.1
  rw [hUR] at hEnds
  have hd := hEnds.2.1
  have ho := hEnds.2.2.1
  have hreg := hEnds.2.2.2.1
  have ht := hEnds.2.2.2.2.1
  have hr := hEnds.2.2.2.2.2.2.1
  refine Exists.elim (
    KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column S hGeom R readTime ho hd hreg hr) ?_
  intro Λ hCutAll
  have hΛ := hCutAll.2.1
  have hcut := hCutAll.2.2.1
  have hχ (e : Bool) : χ e = fun p => Λ e 2 p.val := by
    funext p
    by_cases h : p ∈ R e
    · obtain ⟨z,hz,ha,rfl⟩ := (hreg e p).1 h
      have ez := (ht e _).symm.trans (hr e z hz ha)
      simp only [χ,if_pos h]
      rw [show height (ASDGeometry.endPoint G e z hz).val = z.2.val from ez]
      exact ((hΛ e 2 (by norm_num)).2.1 z).symm
    · simp only [χ, if_neg h]
      exact (image_eq_zero_of_notMem_tsupport (fun ht' => h ((hcut e 2 (by norm_num)).2.1 ht'))).symm
  have qinh : Nonempty P := by
    obtain ⟨p,hp⟩ := hCutAll.1
    exact ⟨ASDGeometry.endPoint G false (p,⟨2,by change (0 : ℝ) < 2; norm_num⟩) (hp _)⟩
  have hReg :=
    KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hRegular
  let e := true
  let w := Λ e 2
  let ψ : ℝ → ℝ := fun t => Real.smoothTransition (t - 2)
  have hdψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hwr : ∀ z : cyl, w (endMap e z) = ψ z.2.val := (hΛ e 2 (by norm_num)).2.1
  have hsw : tsupport w ⊆ endMap e '' domain := by
    intro x hx
    obtain ⟨z,hz,hx'⟩ := (hΛ e 2 (by norm_num)).2.2 hx
    exact ⟨z,lt_of_lt_of_le (by norm_num : (1:ℝ)<2) hz,hx'⟩
  have hLift : ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C
      ContDiffOn ℝ ∞ lift U ∧
        ∀ k : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν k) lift U := by
    intro s C U lift
    let F := ASDGeometry.uniformizingMap G ν C
    let O := U ∩ F ⁻¹' (endMap e '' domain)
    let time := actualCompletedHeight disk ∘ F
    have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
    have hF : ContinuousOn F U :=
      C.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hx => hx)
    obtain ⟨_,_,_,_,_,_,he⟩ := hReg.2.2.2 s
    have ho : IsOpen O := (he e).1
    have ht : ContDiffOn ℝ ∞ time O := (he e).2.1
    constructor
    · apply profile_smoothOn_cover hU hF ho ht hdψ
      · intro x hx
        obtain ⟨p,_,hp⟩ := hx.2
        change w (F x) = ψ (actualCompletedHeight disk (F x))
        rw [← hp,hwr,actualCompletedHeight_openEnd]
      · exact fun _ hx hw' => ⟨hx,hsw hw'⟩
    · intro k x hx
      exact congrArg w ((S.atlas.charts s).deck_base k x hx)
  have hscalar : ASDDomains.OrbifoldScalar E S.atlas (χ true) := by
    intro r
    exact ⟨w ∘ ASDGeometry.uniformizingMap G ν (S.atlas.charts r).chart,(hLift r).1,
      (fun z => (congrFun (hχ true) (ASDAdjoint.coverPoint ν (S.atlas.charts r).chart z)).symm),
      (hLift r).2⟩
  have hco : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR :=
    original_orbifold_scalar_mul_tensor E S.atlas _ hscalar 0 _ hOrb
  have hnorm (q : P) : ‖cR q 0‖ ≤ 1 := by
    change ‖χ true q • j q 0‖ ≤ 1
    rw [norm_smul,hj0,mul_one,Real.norm_eq_abs]
    unfold χ
    split
    · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · simp
  obtain ⟨q₀⟩ := qinh
  refine Exists.elim (both_weight_oneform S hGeom s s le_rfl hWeight hTan R ho hreg hRegular) ?_
  intro M hM
  let M' : Ah →L[ℝ] Ah := (M.domRestrict (X 1 s)).codRestrict (X 1 s)
    (maps_core_closure M (coreJet 1 s) (coreJet 1 s) (hX 1 s) (hX 1 s)
      (fun a => ⟨(hM.1 a).choose,(hM.1 a).choose_spec.1⟩))
  exact actual_weighted_affine_bracket S hGeom q₀ hTan hAdj X hX
    (fun q => (hWeight q).1.ne') β DA aH haH cR hcR hco hnorm τ hτ M' (hM.2 _ (hX 1 s))
end

section
open private affineGenerator affineGenerator_apply affineExponential
  affineExponential_smooth affineExponential_zero affineExponential_strict_derivative
  affineExponential_localCoulombRetraction from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

private theorem invariant_local_ret
    {A X Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (bracket : X →L[ℝ] A →L[ℝ] A) (dA : X →L[ℝ] A)
    (gauge : A →L[ℝ] Y) (Eh : X ≃L[ℝ] Y)
    (hEh : gauge.comp dA = Eh.toContinuousLinearMap) :
    ∃ H : X →L[ℝ] ((A × ℝ) →L[ℝ] (A × ℝ)),
      (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) ∧
      let act := fun p : A × X => (NormedSpace.exp (H p.2) (p.1,1)).1;
      ∃ (U : Set A) (V : Set X) (σ : A → X),
        let ret := fun a => act (a,σ a);
        IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ 0 ∈ V ∧ σ 0 = 0 ∧
        MapsTo σ U V ∧ ContDiffOn ℝ ∞ σ U ∧
        HasFDerivAt σ (Eh.symm.toContinuousLinearMap.comp gauge) 0 ∧
        (∀ a ∈ U, ∀ ξ ∈ V, gauge (act (a,ξ)) = 0 ↔ ξ = σ a) ∧
        ContDiffOn ℝ ∞ ret U ∧ MapsTo ret U U ∧
        (∀ a ∈ U, gauge (ret a) = 0 ∧ (ret a = a ↔ gauge a = 0) ∧ ret (ret a) = ret a) ∧
        HasFDerivAt ret (ContinuousLinearMap.id ℝ A -
          dA.comp (Eh.symm.toContinuousLinearMap.comp gauge)) 0 := by
  obtain ⟨W,V,σ,hW,hV,hW0,hV0,hσ0,hσV,hσ,hD,hgraph,hfix⟩ :=
    affineExponential_localCoulombRetraction bracket dA gauge Eh hEh univ isOpen_univ (mem_univ _)
  let F := affineExponential bracket dA
  let r := fun a => F (a,σ a)
  have hr : ContDiffOn ℝ ∞ r W :=
    (affineExponential_smooth bracket dA).comp_contDiffOn (contDiffOn_id.prodMk hσ)
  let U := W ∩ r ⁻¹' W
  have hU : IsOpen U := hr.continuousOn.isOpen_inter_preimage hW hW
  have h0 : r 0 = 0 := by
    change affineExponential bracket dA (0,σ 0) = 0
    rw [hσ0,affineExponential_zero]
  have hidem (a : A) (ha : a ∈ U) : r (r a) = r a :=
    (hfix (r a) ha.2).2.mpr (hfix a ha.1).1
  refine ⟨affineGenerator bracket dA,affineGenerator_apply bracket dA,U,V,σ,hU,hV,
    ⟨hW0,show r 0 ∈ W by rw [h0]; exact hW0⟩,hV0,hσ0,fun _ ha => hσV ha.1,
    hσ.mono inter_subset_left,hD,fun a ha ξ hξ => (hgraph a ha.1 ξ hξ).2,
    hr.mono inter_subset_left,?_,fun a ha => ⟨(hfix a ha.1).1,(hfix a ha.1).2,hidem a ha⟩,?_⟩
  · intro a ha
    exact ⟨ha.2,show r (r a) ∈ W by rw [hidem a ha]; exact ha.2⟩
  · have hF := (affineExponential_strict_derivative bracket dA).hasFDerivAt
    rw [← hσ0] at hF
    exact hF.comp 0 ((hasFDerivAt_id (0 : A)).prodMk hD)

end

private theorem nativeOneSlotInner
    {V : Fin 1 → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)]
    (x y : PiLp 2 V) :
    inner ℝ x y = inner ℝ (x.ofLp 0) (y.ofLp 0) := by
  let f : Fin 1 → ℝ := fun i => inner ℝ (x.ofLp i) (y.ofLp i)
  rw [PiLp.inner_apply]
  exact (Fintype.sum_unique f).trans (congrArg f (Subsingleton.elim (default : Fin 1) 0))

local instance (priority := high) actualBothEndOperatorTopology153
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] :
    IsTopologicalRing ((A × ℝ) →L[ℝ] (A × ℝ)) := inferInstance

theorem the_same_two_actual_reducible_ends_supply_the_high_coulomb_gauge_and_its_invariant_ret :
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
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let k := S.order+1;
  let h := S.order-1;
  let CoreAll := fun n => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 n;
  let jetAll := fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 n;
  ∀ (Xall : (p n : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p n))
    (hXall : ∀ p n, (Xall p n : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n),
  let Xs := Xall 0;
  let X := Xs 2;
  let Y := Xs 0;
  let Ah := Xall 1 S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (a : Ah) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    ⟨a.val,by
      change a.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 S.order
      rw [← hXall 1 S.order]
      exact a.property⟩;
  let Phys := fun (a : Ah) (t : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ (enc a) t;
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  ∀ j : T,
    CovariantSobolev.SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) →
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  let cR : Tensor 0 := fun p => χ true p • j p;
  let firstA := fun (p : ℕ) (v : Tensor p) (hv : SmoothTensor ad v) =>
    fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q;
  let U := Xs k;
  let V := Xs h;
  ∃ (loY : V →L[ℝ] Y) (yJ : Y) (Lk : U →L[ℝ] V) (dplus : V),
    (∀ f : V, zeroY (loY f) = f.val.ofLp 0) ∧ Function.Injective loY ∧
    (∀ᵐ q : P ∂μ, zeroY yJ q = φ q • coef j q) ∧ yJ ≠ 0 ∧
    (∀ (u : CoreAll k) (x : U), x.val = jetAll k u →
      ∀ᵐ q : P ∂μ, (Lk x).val.ofLp 0 q = (φ q)⁻¹ • coef (Δ (fun p => φ p • u.val.val p)) q) ∧
    (∀ᵐ q : P ∂μ, dplus.val.ofLp 0 q = (φ q)⁻¹ • coef (Δ cR) q) ∧
    let Λ : V →L[ℝ] ℝ := (innerSL ℝ yJ).comp loY;
    (∃ fJ : V, fJ.val = jetAll h c₀ ∧ loY fJ = yJ ∧ 0 < Λ fJ) ∧
    ∃ (Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
      (dA : (U × ℝ) →L[ℝ] Ah) (gauge : Ah →L[ℝ] ↥Λ.ker),
      (∀ z : U × ℝ, (Ehigh z).val = Lk z.1 + z.2 • dplus) ∧
      (∃ hc : SmoothTensor ad cR, Phys (dA (0,1)) (firstA 0 cR hc)) ∧
      (∀ (u : CoreAll k) (x : U), x.val = jetAll k u →
        ∀ c : ℝ, let v := (fun p => φ p • u.val.val p) + c • cR;
          ∀ hv : SmoothTensor ad v, Phys (dA (x,c)) (firstA 0 v hv)) ∧
      (∀ (a : Ah) (T' : Tensor 1) (hT : SmoothTensor ad T'),
        Phys a T' →
        (fun q : P => (gauge a).val.val.ofLp 0 q) =ᵐ[μ]
          weightedJet ad g Dref.val b (fun _ => 1)
            (fun q => (φ q)⁻¹ • originalScalarMetricTrace E g (firstA 1 T' hT) q) 0) ∧
      gauge.comp dA = Ehigh.toContinuousLinearMap ∧
      ∃ bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah,
      (∀ (z : U × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
        let v : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k :=
          ⟨z.1.val,by
            change z.1.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k
            rw [← hXall 0 k]
            exact z.1.property⟩;
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 k φ v (x - z.2 • cR) →
        Phys a y → ∃ b' : Tensor 1, Phys (bracket z a) b' ∧
          ∀ (q : P) (v' : Tan q), b' q ![v'] =
            originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v'])) ∧
      ∃ H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ)),
        (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) ∧
        let act := fun p : Ah × (U × ℝ) => (NormedSpace.exp (H p.2) (p.1,1)).1;
        ∃ (Ua : Set Ah) (Vξ : Set (U × ℝ)) (σ : Ah → (U × ℝ)),
          let ret := fun a => act (a,σ a);
          IsOpen Ua ∧ IsOpen Vξ ∧ 0 ∈ Ua ∧ 0 ∈ Vξ ∧ σ 0 = 0 ∧
          MapsTo σ Ua Vξ ∧ ContDiffOn ℝ ∞ σ Ua ∧
          HasFDerivAt σ (Ehigh.symm.toContinuousLinearMap.comp gauge) 0 ∧
          (∀ a ∈ Ua, ∀ ξ ∈ Vξ, gauge (act (a,ξ)) = 0 ↔ ξ = σ a) ∧
          ContDiffOn ℝ ∞ ret Ua ∧ MapsTo ret Ua Ua ∧
          (∀ a ∈ Ua, gauge (ret a) = 0 ∧ (ret a = a ↔ gauge a = 0) ∧ ret (ret a) = ret a) ∧
          HasFDerivAt ret (ContinuousLinearMap.id ℝ Ah -
            dA.comp (Ehigh.symm.toContinuousLinearMap.comp gauge)) 0 := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he hω hu hflat₀ hcollar
  refine Exists.elim (OriginalBothActualScalarEndsHaveTheirBoundedHighInverse.the_same_high_scalar_operator_has_the_actual_weighted_defect_and_bounded_reduced_inverse
    S₀ ell z₀ hν he hω hu hflat₀ hcollar) ?_
  intro C hCP
  refine Exists.elim hCP ?_
  intro M hBoth
  refine ⟨C,M,hBoth.1,hBoth.2.1,?_⟩
  intro S hs hgap hsmall G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref b ad hS Adj Tan AdjMap TanMap hAdj hTan μ Z
  letI : BorelSpace P := ⟨rfl⟩
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight k h CoreAll jetAll Xall hXall
    Xs X Y Ah Tensor enc Phys zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ c₀ hc₀ L hL cR firstA U V
  have hXs : ∀ n, (Xs n : Set (Jet n)) = Native n := hXall 0
  have hh := hBoth.2.2 S hs hgap hsmall hS hAdj hTan hWeight Xs hXs
  refine Exists.elim hh ?_
  intro hk hh'
  refine Exists.elim hh' ?_
  intro loX hh''
  refine Exists.elim hh'' ?_
  intro loY hdown
  have hYread := hdown.2.2.1
  refine Exists.elim (hdown.2.2.2.2.2 β DA aH hAWeighted j hj hOrb hj0 hCom c₀ hc₀ L hL) ?_
  intro col hcols
  refine Exists.elim hcols ?_
  intro yJ hupp
  have htop1 := hupp.2
  have htop2 := htop1.2
  have htop3 := htop2.2
  have htop4 := htop3.2
  have htop5 := htop4.2
  have htop6 := htop5.2
  have htop7 := htop6.2
  have htop8 := htop7.2
  have htop9 := htop8.2
  have htop10 := htop9.2
  have htop11 := htop10.2
  have htop12 := htop11.2
  have htop13 := htop12.2
  have htop14 := htop13.2
  refine Exists.elim htop14 ?_
  intro c hxc
  refine Exists.elim hxc ?_
  intro x₀ hxc₀
  refine Exists.elim hxc₀.2.2.2.2 ?_
  intro e hep
  refine Exists.elim hep.2.2.2.2 ?_
  intro cₖ h₁
  refine Exists.elim h₁ ?_
  intro dCore h₂
  refine Exists.elim h₂ ?_
  intro xₖ h₃
  refine Exists.elim h₃ ?_
  intro d hp
  refine Exists.elim hp.2.2.2.2.2 ?_
  intro fJ hJC
  refine Exists.elim hJC ?_
  intro Lk hHF
  have htop := hHF.2.2.2.2
  refine Exists.elim htop.2.2.2.2.2 ?_
  intro Ehigh hE
  have hd : ∀ᵐ q : P ∂μ, (d true).val.ofLp 0 q = (φ q)⁻¹ • coef (Δ cR) q := by
    rw [← hYread, (hp.2.2.2.2.1 true).2.2.1]
    exact hupp.1 true
  have hy := hupp.2.1
  have hkCore := hHF.2.2.2.1
  refine ⟨loY,yJ,Lk,d true,hYread,hdown.2.2.2.1,hy,hupp.2.2.2.1,hkCore,hd,?_⟩
  intro Λ
  refine ⟨⟨fJ,hHF.1,hHF.2.1,htop.2.1⟩,?_⟩
  have hw :=
    (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight).2.2.1
  let aNative : Ah := ⟨aH.val,by
    change aH.val ∈ (Xall 1 S.order : Set _)
    rw [hXall]
    exact aH.property⟩
  have hβ : Phys aNative β := hAWeighted
  have rows := KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse.the_same_two_reducible_ends_have_their_actual_physical_rows_and_cartan_cutoff_column
    S hS hAdj hTan hWeight Xall hXall β DA aH hAWeighted j hj hOrb hj0 hCom
  refine Exists.elim rows.2 ?_
  intro hcR hT
  refine Exists.elim hT ?_
  intro tau hTauRow
  refine Exists.elim hTauRow ?_
  intro dA hR
  refine Exists.elim hR ?_
  intro raw hm
  have hMaps := hm.2
  have htau := hm.1
  have hpar := rows.1
  have hAn := actual_parallel_column_annihilates_gauge S hS hWeight hw hTan hAdj Xall hXall
    β DA j (zeroY yJ) hj hj0 hpar hy raw hMaps.2.2
  have hMem (x : Ah) : raw x ∈ Λ.ker := by
    have h0 : inner ℝ yJ.val (loY (raw x)).val =
        inner ℝ (zeroY yJ) (zeroY (loY (raw x))) :=
      nativeOneSlotInner yJ.val (loY (raw x)).val
    have h1 : inner ℝ (zeroY yJ) (zeroY (loY (raw x))) =
        inner ℝ (zeroY yJ) ((raw x).val.ofLp 0) :=
      congrArg (fun f => inner ℝ (zeroY yJ) f) (hYread (raw x))
    exact h0.trans (h1.trans (hAn x))
  let gauge : Ah →L[ℝ] ↥Λ.ker := raw.codRestrict Λ.ker hMem
  have hExact := actual_native_scalar_composite S hS hWeight hw Xall hXall
    β DA cR hcR tau htau dA raw hMaps.1 hMaps.2.1 hMaps.2.2 Lk (d true) hkCore hd
  have hcol : Phys (dA (0,1)) (firstA 0 cR hcR) := by rw [hMaps.1]; exact htau
  have hcomp : gauge.comp dA = Ehigh.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    exact Subtype.ext ((hExact z).trans (hE.1 z).symm)
  refine ⟨Ehigh,dA,gauge,hE.1,⟨hcR,hcol⟩,hMaps.2.1,hMaps.2.2,hcomp,?_⟩
  refine Exists.elim (actual_literal_cartan_bracket S hS hWeight hw hTan hAdj Xall hXall
    β DA j hj hOrb hj0 aNative hβ hcR tau htau) ?_
  intro bracket hBracket
  refine ⟨bracket,hBracket,?_⟩
  have cA : IsClosed (Xall 1 S.order : Set (ASDDomains.JetSpace μ 1 S.order)) := by
    rw [hXall]
    exact isClosed_closure
  have cU : IsClosed (Xs k : Set (Jet k)) := by rw [hXs]; exact isClosed_closure
  have cV : IsClosed (Xs h : Set (Jet h)) := by rw [hXs]; exact isClosed_closure
  letI : CompleteSpace Ah := cA.completeSpace_coe
  letI : CompleteSpace U := cU.completeSpace_coe
  letI : CompleteSpace V := cV.completeSpace_coe
  letI : CompleteSpace ↥Λ.ker := Λ.isClosed_ker.completeSpace_coe
  exact invariant_local_ret bracket dA gauge Ehigh hcomp

end KnotHolonomy.ProofExecution20261113.OriginalCoulombOnBothEndsUsesItsSameActualHighInverse

end

attribute [local instance high] actualBothScalarGaugeBorel153
attribute [local instance high] KnotHolonomy.ProofExecution20261113.OriginalCoulombOnBothEndsUsesItsSameActualHighInverse.actualBothEndOperatorTopology153
