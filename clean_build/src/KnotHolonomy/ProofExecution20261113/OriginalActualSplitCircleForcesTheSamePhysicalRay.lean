import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombEndsGiveTheirPhysicalQuotientRay
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeArrowsExhaustTheActualSplitCircle
import KnotHolonomy.ProofExecution20261113.OriginalSplitCircleForcesItsActualChargeTwoKernel
import KnotHolonomy.ProofExecution20261113.OriginalPositiveCoulombStabilizationSuppliesItsWeightTwoDisk
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.AdjointFirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalSobolev

noncomputable section
open Set Filter TopologicalSpace Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualBothSplitBorel167
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalActualSplitCircleForcesTheSamePhysicalRay
universe u

local instance (priority := high) actualSplitActionTopology167
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] :
    IsTopologicalRing ((A × ℝ) →L[ℝ] (A × ℝ)) := inferInstance

open private undoPhysicalExponential physicalRayOnTheSameSmallerDisk from KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombEndsGiveTheirPhysicalQuotientRay
open private smooth_smul_fun first_connection from KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private pointTensorOfReadout readout_pointTensor from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

private theorem actualClosedScalarRow
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun _ => True)) :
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
  let m := S.order
  let φ := S.weight
  let Adj := ASDAdjoint.Fiber E
  let Tan := TangentSpace (𝓡 4) (M := P)
  let μ := S.measure
  let Tensor := ASDAdjoint.CovariantTensor E
  ∀ (Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m))
    (V : Submodule ℝ (ASDDomains.JetSpace μ 0 (m-1))),
  (V : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 (m-1) →
  ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref β)),
  let firstA := fun (p : ℕ) (v : Tensor p) (hv : SmoothTensor ad v) =>
    fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q
  ∀ (Γ : Ah →L[ℝ] V),
  (∀ (x : Ah) (W : Tensor 1) (hW : SmoothTensor ad W),
    CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) W =ᵐ[μ] (fun q => φ q • x.val.ofLp 0 q) →
    (fun q : P => (Γ x).val.ofLp 0 q) =ᵐ[μ]
      weightedJet ad g Dref.val b (fun _ => 1)
        (fun q => (φ q)⁻¹ • originalScalarMetricTrace E g (firstA 1 W hW) q) 0) →
  ∀ (B : Submodule ℝ (ASDLinearization.TargetSpace μ m)) (D₀ D : Ah →L[ℝ] B),
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref m φ β Ah B D₀ →
    (∀ x, (WithLp.ofLp (D x).val).1 = (WithLp.ofLp (D₀ x).val).1) →
    ∀ x : Ah, (WithLp.ofLp (D x).val).1 = -(Γ x).val := by
  classical
  intro G P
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
  intro E J g Aref Dref b ad m φ Adj Tan μ Tensor Ah V hV β DA firstA Γ hΓ B D₀ D hr hsame
  letI : CompleteSpace Ah := hr.2.2.1.completeSpace_coe
  let XT := ASDLinearization.SourceSpace μ m
  let YT := ASDLinearization.TargetSpace μ m
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref
  let Sob := ASDDomains.Sobolev E J S.atlas g μ Aref Dref
  let scalar : YT →L[ℝ] ASDDomains.JetSpace μ 0 (m-1) := WithLp.fstL 2 ℝ _ _
  let out₀ := (PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin (m-1+1))).comp scalar
  let p₀ := (PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin (m-1+1))).comp V.subtypeL
  let src := (p₀.comp (-Γ)).comp Ah.orthogonalProjectionOnto
  let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q b
  have hφsm := hW.1.1
  have hφ (q : P) : 0 < φ q := (hW.1.2.1 q).1
  let firstRef (p : ℕ) (T : Tensor p) (hT : SmoothTensor ad T) : Tensor (p+1) :=
    fun q => AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q
  let tr (T : Tensor 1) (hT : SmoothTensor ad T) (q : P) :=
    ∑ i : Fin 4, firstA 1 T hT q ![metricFrame g q i, metricFrame g q i]
  have action_trace (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T)
      (q : P) (s : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (tr T hT q) s =
        ASDLinearization.negativeCodifferentialAction E J g S.reference Dref β T q s := by
    let t := CovariantSobolev.tangentFrame (n := 4) q
    let d := CovariantSobolev.metricFrame g q
    let c := (CovariantSobolev.metricGram g q)⁻¹
    let Z := AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q
    have hz := actual_metric_frame_trace g q Z.toMultilinearMap
    change (∑ i : Fin 4, Z ![d i,d i]) = ∑ i : Fin 4, ∑ j : Fin 4, c i j • Z ![t i,t j] at hz
    let ev : Adj q →ₗ[ℝ] E.Fiber q :=
      { toFun := fun x => ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) x s
        map_add' := by intros; rw [map_add]; rfl
        map_smul' := by intros; rw [map_smul]; rfl }
    change ev (∑ i : Fin 4, Z ![d i,d i]) =
      ∑ i : Fin 4, ∑ j : Fin 4, c i j • ASDLinearization.covariantAction E J g S.reference Dref β T q (t i) (t j) s
    rw [hz, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    apply congrArg (fun z : E.Fiber q => c i j • z)
    let xy : Fin 2 → Tan q := ![t i,t j]
    have ht : (fun l : Fin 1 => xy l.succ) = ![t j] := funext fun l => by
      rw [Subsingleton.elim l 0]
      rfl
    have hc : (fun _ : Fin 1 => xy 0) = ![t i] := funext fun l => by
      rw [Subsingleton.elim l 0]
      rfl
    have hconn : Z xy = firstRef 1 T hT q xy +
        originalAdjointCommutator (E.Fiber q) (β q (fun _ => xy 0)) (T q (fun l => xy l.succ)) :=
      first_connection S β DA T hT q xy
    rw [hc,ht] at hconn
    have hval : firstRef 1 T hT q xy = CovariantSobolev.jetAt ad g Dref.val T 1 q xy :=
      congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val T hT q) xy
    change ev (Z xy) = _
    rw [hconn,hval,map_add]
    exact (add_sub_assoc _ _ _).symm
  have hc : ASDLinearization.CoreGraph E J S.atlas g μ S.reference Dref m φ β ⊆
      {p : XT × YT | out₀ p.2 = src p.1} := by
    rintro ⟨x,z⟩ ⟨v,u₀,u₂,r₀,r₂,F,hx,hz,_,hr₀,_,_,hcod,_⟩
    let x' : Ah := ⟨x,by
      change x ∈ (Ah : Set XT)
      rw [hr.1]
      exact subset_closure ⟨v,hx.symm⟩⟩
    change out₀ z = p₀ (-(Γ (Ah.orthogonalProjectionOnto x'.val)))
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    let T : Tensor 1 := fun q => φ q • v.val.val q
    have hT : SmoothTensor ad T :=
      smooth_smul_fun E J φ hφsm v.val.val v.val.property.1
    let val₀ := originalScalarMetricTrace E g (firstA 1 T hT)
    have hTread : CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T =ᵐ[μ]
        (fun q => φ q • x'.val.ofLp 0 q) := by
      change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T =ᵐ[μ]
        (fun q => φ q • x.ofLp 0 q)
      rw [show x = coreJet 1 m v from hx]
      filter_upwards [(v.val.property.2 (0 : Fin (m+1))).coeFn_toLp] with q hq
      change (coreJet 1 m v).ofLp 0 q = weightedJet ad g Dref.val b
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
    rw [map_neg]
    apply Lp.ext
    filter_upwards [hΓ x' T hT hTread, hr₀, hcod, Lp.coeFn_neg (p₀ (Γ x'))] with q hq hrq hcol hn
    have he : -r₀ q = val₀ q := by
      apply ContinuousMultilinearMap.ext
      intro f
      change -(r₀ q f) = -(tr T hT q)
      apply congrArg Neg.neg
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro s
      change ASDAdjoint.AdjointFiber.toEnd _ (r₀ q f) s = ASDAdjoint.AdjointFiber.toEnd _ (tr T hT q) s
      rw [show f = (fun i => Fin.elim0 i) from Subsingleton.elim _ _]
      exact (hcol s).trans (action_trace T hT q s).symm
    have hrq' : Read q (r₀ q) = φ q • out₀ z q := by
      rw [show z = WithLp.toLp 2 (u₀.val,u₂.val) from hz]
      refine Eq.trans ?_ hrq
      apply WithLp.ofLp_injective 2
      funext i
      change metricFiberCoefficient ad b q (r₀ q (fun l => metricFrame g q (i.1 l))) i.2 =
        (1 : ℝ) * metricFiberCoefficient ad b q (r₀ q (fun l => metricFrame g q (i.1 l))) i.2
      rw [one_mul]
    have hΓq : p₀ (Γ x') q = Read q ((φ q)⁻¹ • val₀ q) := by
        refine hq.trans ?_
        apply WithLp.ofLp_injective 2
        funext i
        change (1:ℝ) * metricFiberCoefficient ad b q
          (((φ q)⁻¹ • val₀ q) (fun l => metricFrame g q (i.1 l))) i.2 =
          metricFiberCoefficient ad b q
            (((φ q)⁻¹ • val₀ q) (fun l => metricFrame g q (i.1 l))) i.2
        rw [one_mul]
    have hn' : (-(p₀ (Γ x'))) q = -(p₀ (Γ x') q) := hn
    rw [hn',hΓq,map_smul,← he,map_neg,hrq',smul_neg,inv_smul_smul₀ (hφ q).ne',neg_neg]
  have hclosed : IsClosed {p : XT × YT | out₀ p.2 = src p.1} :=
    isClosed_eq (out₀.continuous.comp continuous_snd) (src.continuous.comp continuous_fst)
  intro x
  have mem : (x.val,(D₀ x).val) ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref m φ β := by
    rw [← hr.2.2.2.2]; exact ⟨x,rfl⟩
  have he : out₀ (D₀ x).val = p₀ (-(Γ (Ah.orthogonalProjectionOnto x.val))) :=
    closure_minimal hc hclosed mem
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at he
  rw [hsame]
  have scalar_mem (y : B) :
      scalar y.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 (m-1) := by
    have hy : y.val ∈ (B : Set YT) := y.property
    rw [hr.2.1] at hy
    change y.val ∈ scalar ⁻¹' closure (Set.range (coreJet 0 (m-1)))
    refine closure_minimal ?_ (isClosed_closure.preimage scalar.continuous) hy
    rintro z ⟨v₀,v₂,G',rfl,_⟩
    exact subset_closure (mem_range_self v₀)
  have hv : (-(Γ x)).val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 (m-1) := by
    rw [← hV]; exact (-(Γ x)).property
  have hFinal : (⟨_,scalar_mem (D₀ x)⟩ : Sob 0 (m-1)) = ⟨_,hv⟩ :=
    AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 0 (m-1) hGeom.volume he
  exact congrArg (fun a : Sob 0 (m-1) => a.val) hFinal

theorem the_same_weak_arrows_and_coulomb_graph_give_the_split_weight_two_physical_ray :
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
  Measured S →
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
  let U := Xs k;
  let V := Xs h;
  let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1);
  S.OriginalDomainGaugeAdmissionOutput ∧ IsClosed (relation S) ∧
  ∃ incl : Ah → S.Configuration, Continuous incl ∧ Function.Injective incl ∧ read (incl 0) β ∧
    (∀ (a : Ah) (t : Tensor 1), Phys a t → read (incl a) (β+t)) ∧
  ∃ (Γ : Ah →L[ℝ] V) (H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
    let act := fun p : Ah × (U × ℝ) => (NormedSpace.exp (H p.2) (p.1,1)).1;
    (∀ (a : Ah) (ξ : U × ℝ), S.Equivalent (incl a) (incl (act (a,ξ)))) ∧
    ∃ (Ua : Set Ah) (σ : Ah → (U × ℝ)),
      let ret := fun a => act (a,σ a)
      let Coulomb := fun a => Γ a = 0
      IsOpen Ua ∧ 0 ∈ Ua ∧ σ 0 = 0 ∧ ContinuousOn ret Ua ∧ MapsTo ret Ua Ua ∧
      (∀ x ∈ Ua, Coulomb (ret x) ∧ (ret x = x ↔ Coulomb x) ∧ ret (ret x) = ret x) ∧
      ∀ (_hab : ∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator),
    ∀ (a : S.Solution) (Aₛ : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (Line : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        Aₛ.val.val (fun p => pr p.val (s p)) q v = pr q.val (Aₛ.val.val s q v)) →
      read a.val β → Aₛ.val.val = A →
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
      let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ S.order J S.reference Dref S.nativeEnd (fun _ => 1)
      let central := ASDWeightedGauge.IsCentral E S.endGeometry S.atlas g μ S.order S.reference S.nativeEnd
      ∃ (δ : ℂ → S.Gauge) (ρ : ℂ → Ah →L[ℝ] Ah),
        Continuous (fun p : Circle × Ah => ρ p.1 p.2) ∧
        (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) ∧
        (∀ w : ℂ, ‖w‖ = 1 →
          (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
            w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) ∧
          inter (δ w) a.val a.val ∧ (central (δ w) ↔ w = 1 ∨ w = -1) ∧
          (∀ x, inter (δ w) (incl x) (incl (ρ w x)))) ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (B : Submodule ℝ (ASDLinearization.TargetSpace μ S.order)) (D₀ D : Ah →L[ℝ] B),
          ASDLinearization.Realizes E J S.atlas g μ S.reference Dref S.order φ β Ah B D₀ →
          (∀ x, (WithLp.ofLp (D x).val).1 = (WithLp.ofLp (D₀ x).val).1) →
          (∀ x, (WithLp.ofLp (D x).val).1 = -(Γ x).val) ∧
          (∀ x y, ‖x‖ + ‖y‖ ≤ ε₀ → Coulomb x → Coulomb y →
             ∀ u : S.Gauge, inter u (incl x) (incl y) →
               ∃ w : ℂ, ‖w‖ = 1 ∧ u = δ w ∧ ρ w x = y) ∧
          ∀ (Zset : Set S.Configuration), (∀ x ∈ Zset, ∀ y, S.Equivalent x y → y ∈ Zset) →
          ∀ (ha : a.val ∈ Zset),
          let base : ↥Zset := ⟨a.val,ha⟩
          let RX := fun x y : ↥Zset => S.Equivalent x.val y.val
          let qx : ↥Zset → Quot RX := Quot.mk RX
          (∀ y : ℕ → ↥Zset, Tendsto y atTop (𝓝 base) →
            ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : ℕ → Ah, Tendsto v atTop (𝓝 0) ∧
              ∀ n, S.Equivalent (y (ψ n)).val (incl (v n))) →
          ∀ F : Ah → B, F 0 = 0 → ContDiffAt ℝ 1 F 0 → HasFDerivAt F D 0 →
          (∀ x, (WithLp.ofLp (F x).val).1 = (WithLp.ofLp (D x).val).1) →
          Module.finrank ℝ (↥B ⧸ D.range) = 1 → Module.finrank ℝ D.ker = 2 →
          (∀ (x : D.ker) (v : Tensor 1), Phys x.val v →
            (∀ᵐ q ∂μ, ∀ (t : Tan q) (w : E.Fiber q),
              ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (v q ![t]) w) =
              ASDAdjoint.AdjointFiber.toEnd _ (v q ![t]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) w)) →
            x = 0) →
          ∀ U₀ : Set Ah, IsOpen U₀ → (0 : Ah) ∈ U₀ →
          (∀ x ∈ U₀, F x = 0 ↔ (WithLp.ofLp (D x).val).1 = 0 ∧ incl x ∈ Zset) →
          ∃ (e : D.ker ≃L[ℝ] ℂ),
            (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
          ∃ (Λ₀ : B →L[ℝ] ℝ), D.range = Λ₀.ker ∧ (∀ x, Λ₀ (F x) = 0) ∧
          ∃ κ : Ah →L[ℝ] ℂ,
            (∀ z, κ (e.symm z).val = z) ∧
            (∀ w : ℂ, ‖w‖ = 1 → ∀ x, κ (ρ w x) = w^2 * κ x) ∧
          ∃ (V₀ : Set Ah) (ε : NNReal) (ξ : ℂ → Ah),
            IsOpen V₀ ∧ 0 ∈ V₀ ∧ V₀ ⊆ Ua ∩ U₀ ∩ Metric.ball (0 : Ah) (ε₀ / 2) ∧ 0 < ε ∧
            let Disk := {z : ℂ | ‖z‖₊ < ε}
            ContinuousOn ξ Disk ∧ ξ 0 = 0 ∧
            (∀ k ∈ Disk, ξ k ∈ V₀ ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
            (∀ x ∈ V₀, F x = 0 → κ x ∈ Disk ∧ ξ (κ x) = x) ∧
            (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ Disk, ρ w (ξ k) = ξ (w ^ 2 * k)) ∧
            let Ua' := V₀ ∩ ret ⁻¹' V₀
            IsOpen Ua' ∧ 0 ∈ Ua' ∧ MapsTo ret Ua' Ua' ∧
              ∃ ε' : NNReal, 0 < ε' ∧ ε' < ε ∧
                let U' := {a : Ah | a ∈ Ua' ∧ ‖κ (ret a)‖₊ < ε'}
                let Slice' := {a : Ah // a ∈ U' ∧ Coulomb a ∧ incl a ∈ Zset}
                let point : Slice' → ↥Zset := fun a => ⟨incl a.val,a.property.2.2⟩
                IsOpen U' ∧ (0 : Ah) ∈ U' ∧ ContinuousOn ret U' ∧ MapsTo ret U' U' ∧
                (∀ a ∈ U', incl a ∈ Zset → Coulomb (ret a) ∧ incl (ret a) ∈ Zset ∧
                  S.Equivalent (incl a) (incl (ret a)) ∧ (Coulomb a → ret a = a)) ∧
                (∀ a ∈ U', ∀ (ha : incl a ∈ Zset) (d : ℝ), 0 < d →
                  ∃ N : Set ↥Zset, IsOpen N ∧ (⟨incl a,ha⟩ : ↥Zset) ∈ N ∧
                    ∀ b ∈ N, ∃ c : Ah, c ∈ U' ∧ ‖c-a‖ < d ∧ incl c ∈ Zset ∧ S.Equivalent b.val (incl c)) ∧
                ∃ r : OpenPartialHomeomorph (Quot RX) NNReal,
                  qx base ∈ r.source ∧ r (qx base) = 0 ∧ r.target = Iio ε' ∧
                  r.source = Set.range (qx ∘ point) ∧
                  (∀ a : Slice', r (qx (point a)) = ‖κ a.val‖₊) ∧
                  (∀ t : NNReal, t < ε' → ∃ a : Slice',
                    a.val = ξ ((t : ℝ) : ℂ) ∧ r.symm t = qx (point a)) ∧
                  (∀ a b : Slice', qx (point a) = qx (point b) ↔ ‖κ a.val‖₊ = ‖κ b.val‖₊) ∧
                  (∀ a : Slice', S.Reducible (incl a.val) ↔ qx (point a) = qx base) ∧
                  (∀ (a : Slice') (w : ℂ), ‖w‖ = 1 → κ a.val ≠ 0 →
                    (inter (δ w) (incl a.val) (incl a.val) ↔ w = 1 ∨ w = -1)) ∧
                  (∀ y : ℕ → ↥Zset, Tendsto (qx ∘ y) atTop (nhds (qx base)) ↔
                    (∀ᶠ n in atTop, qx (y n) ∈ r.source) ∧
                    Tendsto (r ∘ qx ∘ y) atTop (nhds 0)) := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he hω hu hflat₀ hcollar
  refine Exists.elim (OriginalBothActualCoulombEndsGiveTheirPhysicalQuotientRay.the_same_actual_reducer_has_its_two_end_weighted_ray_from_one_base_lift
    S₀ ell z₀ hν he hω hu hflat₀ hcollar) ?_
  intro C₁ hC₁
  refine Exists.elim hC₁ ?_
  intro M₁ hBoth
  refine Exists.elim (OriginalWeakGaugeArrowsExhaustTheActualSplitCircle.the_same_original_weak_arrows_on_small_coulomb_data_are_exactly_split_circle_elements
    S₀ ell z₀ hν he hω hu hflat₀ hcollar) ?_
  intro C₂ hC₂
  refine Exists.elim hC₂ ?_
  intro M₂ hWeak
  refine ⟨max C₁ C₂,max M₁ M₂,lt_max_of_lt_left hBoth.1,lt_max_of_lt_left hBoth.2.1,?_⟩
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
  intro E J g Aref Dref b ad hS Adj Tan AdjMap TanMap hMeas μ Z
  letI : BorelSpace P := ⟨rfl⟩
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight k h CoreAll jetAll Xall hXall
    Xs X Y Ah Tensor enc Phys zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ c₀ hc₀ L hL U V read
  have gap (c : ℝ) (hc : 0 < c) (h : c ≤ max C₁ C₂) (e : Bool) : 8 * S.delta e * c < 1 := by
    rcases le_total (8 * S.delta e) 0 with he | he
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg he hc.le) zero_lt_one
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h he) (hgap e)
  have small (r : ℝ) (hr : 0 < r) (h : r ≤ max M₁ M₂) (e : Bool) :
      2 * S.delta e ^ 2 * r ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 2)
      (mul_nonneg (by norm_num) (sq_nonneg _))).trans (hsmall e)
  have hAll := hBoth.2.2 S hs (gap C₁ hBoth.1 (le_max_left _ _)) (small M₁ hBoth.2.1 (le_max_left _ _))
    hS hMeas hWeight Xall hXall β DA aH hAWeighted j hj hOrb hj0 hCom c₀ hc₀ L hL
  refine ⟨hAll.1,hAll.2.1,?_⟩
  refine Exists.elim hAll.2.2 ?_
  intro incl hi
  refine ⟨incl,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,?_⟩
  have hh := hi.2.2.2.2
  refine Exists.elim hh ?_
  intro loY h0
  refine Exists.elim h0 ?_
  intro yJ h1
  refine Exists.elim h1 ?_
  intro Lk h2
  refine Exists.elim h2 ?_
  intro dplus h3
  let Λ : V →L[ℝ] ℝ := (innerSL ℝ yJ).comp loY
  have h4 := h3.2.2.2.2.2.2
  refine Exists.elim h4.2 ?_
  intro Ehigh h5
  refine Exists.elim h5 ?_
  intro dA h6
  refine Exists.elim h6 ?_
  intro gauge hp
  let Γ : Ah →L[ℝ] V := Λ.ker.subtypeL.comp gauge
  refine Exists.elim hp.2.2.2.2.2 ?_
  intro bracket hbkt
  refine Exists.elim hbkt.2 ?_
  intro H hH
  refine ⟨Γ,H,?_⟩
  intro act
  have hGraph : ∀ (a : Ah) (ξ : U × ℝ), S.Equivalent (incl a) (incl (act (a,ξ))) := hH.2.1
  refine ⟨hGraph,?_⟩
  refine Exists.elim hH.2.2 ?_
  intro Ua hUa
  refine Exists.elim hUa ?_
  intro Vξ hVξ
  refine Exists.elim hVξ ?_
  intro σ hσ
  refine ⟨Ua,σ,?_⟩
  intro ret Coulomb
  have hσa := hσ.2.2.2.2.2
  have hr := hσa.2.2.2.2
  have hFix : ∀ x ∈ Ua, Coulomb (ret x) ∧ (ret x = x ↔ Coulomb x) ∧ ret (ret x) = ret x := by
    have hc (x : Ah) : Coulomb x ↔ gauge x = 0 := ⟨fun h => Subtype.ext h,
      fun h => congrArg (fun v : ↥Λ.ker => v.val) h⟩
    intro x hx
    rw [hc,hc]
    exact hr.2.2.2.1 x hx
  refine ⟨hσ.1,hσ.2.2.1,hσ.2.2.2.2.1,hr.2.1,hr.2.2.1,hFix,?_⟩
  intro hAb a Aₛ n Line e₀ pr hN hpar hrep hA hAct inter central
  let encAh : Ah ≃ₜ ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    { toFun := enc
      invFun := fun y => ⟨y.val,by
        change y.val ∈ (Xall 1 S.order : Set _)
        rw [hXall]; exact y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk (fun x : Ah => (enc x).property)
      continuous_invFun := continuous_subtype_val.subtype_mk (fun y : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order =>
        show y.val ∈ (Xall 1 S.order : Set _) from by
          rw [hXall]; exact y.property) }
  let One (q : P) := CFCMetricReadout.originalTensorReadout (p := 1) (V := Adj) ad g q b
  let readAh (a : Ah) : Tensor 1 := fun q => pointTensorOfReadout E J g q 1 (φ q • a.val.ofLp 0 q)
  have hRead (a : Ah) (q : P) : One q (readAh a q) = φ q • a.val.ofLp 0 q :=
    readout_pointTensor E J g q 1 _
  have hPhys (a : Ah) : Phys a (readAh a) := by
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (readAh a) =ᵐ[μ]
      (fun q => φ q • a.val.ofLp 0 q)
    refine ae_of_all _ fun q => Eq.trans ?_ (hRead a q)
    unfold One
    rw [CFCMetricReadout.originalTensorReadout_full_value]
    apply PiLp.ext
    intro t
    simp only [CovariantWeakSobolev.weightedTensor,one_mul] <;> rfl
  have hIncl (x : Ah) := hi.2.2.2.1 x (readAh x) (hPhys x)
  have hW : S.EndWeightConditions (fun _ => True) :=
    (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight).1
  refine Exists.elim (OriginalSplitCircleForcesItsActualChargeTwoKernel.the_same_original_split_circle_forces_its_actual_charge_two_kernel
    S hS (fun q => (hMeas.1 q).2.2.2) (fun q => (hMeas.1 q).1) hMeas.2 hAb hW a Aₛ n Line e₀ hN hpar
    β hrep hA j hAct Ah (hXall 1 S.order) encAh readAh incl (fun _ => rfl) hPhys hIncl) ?_
  intro δ hδ
  refine Exists.elim hδ ?_
  intro ρ hρ
  have hd := hρ.2.2.1
  refine ⟨δ,ρ,hρ.1,hρ.2.1,hd,?_⟩
  have hne : Nonempty P := by
    by_contra hn
    apply h3.2.2.2.1
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext i
    apply Lp.ext
    exact Eventually.of_forall fun q => (hn ⟨q⟩).elim
  refine Exists.elim (hWeak.2.2 S hs (gap C₂ hWeak.1 (le_max_right _ _))
    (small M₂ hWeak.2.1 (le_max_right _ _)) hS hMeas hWeight X Y (hXall 0 2) (hXall 0 0)
    β DA aH hAWeighted j hj hOrb hj0 hCom c₀ hc₀ L hL a.val hrep Ah (hXall 1 S.order)
    encAh readAh incl (fun _ => rfl) hPhys hIncl δ (fun w hw => (hd w hw).1) (Classical.choice hne)) ?_
  intro ε₀ hε
  refine ⟨ε₀,hε.1,?_⟩
  intro B D₀ D hreal hsame
  have hrow := actualClosedScalarRow S hS hW Ah V (hXall 0 h) β DA Γ hp.2.2.2.1 B D₀ D hreal hsame
  have row (x : Ah) : (WithLp.ofLp (D x).val).1 = 0 ↔ Coulomb x := by
    rw [hrow,neg_eq_zero]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg (fun y : V => y.val) h⟩
  have sliced (x : Ah) (hx : Coulomb x) :
      ∃ w ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref S.order φ β,
        (WithLp.ofLp w.2).1.ofLp 0 = 0 ∧ ∀ᵐ q ∂μ, One q (readAh x q) = φ q • w.1.ofLp 0 q := by
    refine ⟨(x.val,(D₀ x).val),?_,?_,ae_of_all _ (hRead x)⟩
    · rw [← hreal.2.2.2.2]; exact ⟨x,rfl⟩
    · have hz := (hsame x).symm.trans ((row x).mpr hx)
      change (WithLp.ofLp (D₀ x).val).1.ofLp 0 = 0
      rw [hz]; rfl
  have full (x y : Ah) (hxy : ‖x‖ + ‖y‖ ≤ ε₀) (hx : Coulomb x) (hy : Coulomb y)
      (u : S.Gauge) (hu : inter u (incl x) (incl y)) :
      ∃ w : ℂ, ‖w‖ = 1 ∧ u = δ w ∧ ρ w x = y := by
    obtain ⟨w,hw,huw⟩ := hε.2 x y hxy (sliced x hx) (sliced y hy) u hu
    refine ⟨w,hw,huw,hi.2.1 ?_⟩
    rw [huw] at hu
    exact (hAll.1.gauge_action hS.order_admissible (δ w) (incl x)).unique ((hd w hw).2.2.2 x) hu
  refine ⟨hrow,full,?_⟩
  intro Zset hsat ha base RX qx hsub F hF0 hF hDer hfirst hcok hdim hCartan U₀ ho hz hsol
  have hbase : incl 0 = base.val := (hr.2.2.2.2.2.2.2 Zset hsat base hrep).2.1
  letI : CompleteSpace Ah := hreal.2.2.1.completeSpace_coe
  let YT := ASDLinearization.TargetSpace μ S.order
  let put : YT → YT := fun p => WithLp.toLp 2 (jetAll h c₀,(WithLp.ofLp p).2)
  have hput : Continuous put :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Jet h) (ASDDomains.JetSpace μ 2 h)).symm.continuous.comp
      (continuous_const.prodMk (WithLp.sndL 2 ℝ (Jet h) (ASDDomains.JetSpace μ 2 h)).continuous)
  have putC : put 0 ∈ (B : Set YT) := by
    have hz' : (0 : YT) ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref S.order := by
      rw [← hreal.2.1]
      exact B.zero_mem
    change (0 : YT) ∈ put ⁻¹' (B : Set YT)
    refine closure_minimal ?_ (hreal.2.2.2.1.preimage hput) hz'
    rintro z ⟨v₀,v₂,T',rfl,hT⟩
    rw [Set.mem_preimage]
    rw [hreal.2.1]
    exact subset_closure ⟨c₀,v₂,T',rfl,hT⟩
  let c : B := ⟨_,putC⟩
  have h0 := hρ.2.2.2 B D₀ D hreal hsame
  have hCart := h0.2 Zset hsat c₀ c hj0 hc₀ rfl (ae_of_all μ hCom)
    F hF0 hF hDer hfirst hcok hdim
    (fun x hx => hCartan x (readAh x.val) (hPhys x.val) hx) U₀ ho hz hsol
  refine Exists.elim hCart.2 ?_
  intro e he'
  refine ⟨e,he',?_⟩
  let W := Ua ∩ U₀ ∩ Metric.ball (0 : Ah) (ε₀ / 2)
  have hop : IsOpen W := (hσ.1.inter ho).inter Metric.isOpen_ball
  have hm : (0:Ah) ∈ W := ⟨⟨hσ.2.2.1,hz⟩,Metric.mem_ball_self (half_pos hε.1)⟩
  refine Exists.elim
    (OriginalPositiveCoulombStabilizationSuppliesItsWeightTwoDisk.the_same_positive_stabilized_coulomb_operator_supplies_its_original_weight_two_disk
      S hS Zset hsat Ah B hreal.1 hreal.2.1 j c₀ c hj0 (fun q => (hW.1.2.1 q).1) hc₀ rfl
      F D hF0 hF hDer hfirst (fun _ x _ => hCart.1 x) hcok e ρ δ hρ.1 hρ.2.1 he'
      incl W hop hm (fun x hx => hsol x hx.1.2)
      (fun w hw x _ h _ => ⟨(h0.1 w hw x).mpr h,(hd w hw).2.2.2 x⟩)) ?_
  intro Λ₀ hAxisScalar167
  have hker := hAxisScalar167.2.2.2.2.2
  refine ⟨Λ₀,hker.2.1,hker.1,?_⟩
  refine Exists.elim hker.2.2.2.2 ?_
  intro κ hκ
  refine ⟨κ,hκ.1,hκ.2.1,?_⟩
  refine Exists.elim hκ.2.2.2 ?_
  intro V₀ hV
  refine Exists.elim hV ?_
  intro ε heps
  refine Exists.elim heps ?_
  intro ξ hξ
  have hξ' := hξ.2.2.2.2
  refine ⟨V₀,ε,ξ,hξ.1,hξ.2.1,hξ.2.2.1,hξ.2.2.2.1,?_⟩
  intro Disk
  refine ⟨hξ'.1,hξ'.2.1,hξ'.2.2.1,hξ'.2.2.2.1,hξ'.2.2.2.2,?_⟩
  intro Ua'
  have hv : V₀ ⊆ W := hξ.2.2.1
  have hUa' : Ua' ⊆ Ua := fun _ h => (hv h.1).1.1
  have hopen : IsOpen Ua' :=
    (hr.2.1.mono (show V₀ ⊆ Ua from fun _ h => (hv h).1.1)).isOpen_inter_preimage hξ.1 hξ.1
  have hr0 : ret 0 = 0 := (hFix 0 hσ.2.2.1).2.1.mpr (map_zero Γ)
  have hzero : (0 : Ah) ∈ Ua' := ⟨hξ.2.1,show ret 0 ∈ V₀ by rw [hr0]; exact hξ.2.1⟩
  have hmaps : MapsTo ret Ua' Ua' := by
    intro x hx
    refine ⟨hx.2,show ret (ret x) ∈ V₀ from ?_⟩
    rw [(hFix x (hUa' hx)).2.2]
    exact hx.2
  refine ⟨hopen,hzero,hmaps,?_⟩
  have back (a : Ah) : ∃ f : Ah → Ah, Continuous f ∧ f (ret a) = a ∧
      ∀ b, S.Equivalent (incl b) (incl (f b)) := by
    have hlast (z : U × ℝ) (p : Ah × ℝ) : (H z p).2 = 0 := by rw [hH.1]
    have hundo := undoPhysicalExponential H hlast (σ a) a
    exact ⟨fun b => act (b,-σ a),hundo.1,hundo.2,fun b => hGraph b (-σ a)⟩
  have hpoint (k : ℂ) (hk : k ∈ Disk) : ξ k ∈ Ua' ∧ Coulomb (ξ k) ∧ incl (ξ k) ∈ Zset := by
    have hk' := hξ'.2.2.1 k hk
    have hm' := hv hk'.1
    have hs' := (hsol (ξ k) hm'.1.2).mp hk'.2.1
    have hc := (row _).mp hs'.1
    refine ⟨⟨hk'.1,show ret (ξ k) ∈ V₀ from ?_⟩,hc,hs'.2⟩
    rw [(hFix _ hm'.1.1).2.1.mpr hc]
    exact hk'.1
  have bound {u : Ah} (hu : u ∈ Ua') : ‖u‖ < ε₀ / 2 := by
    simpa only [Metric.mem_ball,dist_zero_right] using (hv hu.1).2
  exact physicalRayOnTheSameSmallerDisk S hS hAll.1.gauge_action hAll.1.original_orbits
    hAll.2.1 Zset hsat base incl Coulomb Ua' ret hi.1 hbase hopen hzero (hr.2.1.mono hUa') hmaps hr0
    (fun x hx => ⟨(hFix x (hUa' hx)).1,(hFix x (hUa' hx)).2.1.mpr,(hFix x (hUa' hx)).2.2⟩)
    (fun x => hGraph x (σ x)) back hsub ε hξ.2.2.2.1 κ ξ (fun w x => ρ w x) δ
    hξ'.1 hξ'.2.1 hpoint (fun k hk => (hξ'.2.2.1 k hk).2.2)
    (fun x => hξ'.2.2.2.1 x.val x.property.1.1
      ((hsol x.val (hv x.property.1.1).1.2).mpr ⟨(row x.val).mpr x.property.2.1,x.property.2.2⟩))
    hξ'.2.2.2.2 (fun w hw x => (hd w hw).2.2.2 x.val)
    (fun x y g' => full x.val y.val (by linarith only [bound x.property.1,bound y.property.1])
      x.property.2.1 y.property.2.1 g') (fun w hw => (hd w hw).2.2.1)

end KnotHolonomy.ProofExecution20261113.OriginalActualSplitCircleForcesTheSamePhysicalRay
attribute [local instance high] KnotHolonomy.ProofExecution20261113.OriginalActualSplitCircleForcesTheSamePhysicalRay.actualSplitActionTopology167
