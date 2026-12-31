import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalActualSplitCircleForcesTheSamePhysicalRay

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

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
open KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

open private actualClosedScalarRow from
  KnotHolonomy.ProofExecution20261113.OriginalActualSplitCircleForcesTheSamePhysicalRay

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalHighActionSuppliesItsGradientAndEveryCompatibleScalarKernel

universe u

private theorem transportScalarKernel.{v₁,v₂}
    {W : Type v₁} {V : Type v₂} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (K K' : Submodule ℝ V)
    (h : K = K') (e : W ≃L[ℝ] K) :
    ∃ e' : W ≃L[ℝ] K', ∀ w, (e' w).val = (e w).val := by
  subst K'
  exact ⟨e, fun _ => rfl⟩

theorem the_physical_high_action_supplies_its_gradient_and_every_compatible_scalar_kernel :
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
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let k := S.order+1;
  let h := S.order-1;
  ∀ (Xall : (p n : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p n))
    (hXall : ∀ p n, (Xall p n : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n),
  let Xs := Xall 0;
  let X := Xs 2;
  let Y := Xs 0;
  let Ah := Xall 1 S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (a : Ah) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    ⟨a.val,by
      rw [← hXall 1 S.order]
      exact a.property⟩;
  let PhysOne := fun (x : Ah) (v : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order (fun _ => 1) (enc x) v;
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
  let U := Xs k;
  let V := Xs h;
  let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1);
  let CoreAll := fun n => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 n;
  let jetAll := fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 n;
  let firstA := fun (p : ℕ) (v : Tensor p) (hv : SmoothTensor ad v) =>
    fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q;
  ∀ incl : Ah → S.Configuration, Continuous incl → Function.Injective incl →
    (∀ (x : Ah) (v : Tensor 1), PhysOne x v → read (incl x) (fun q => β q + φ q • v q)) →
  (∀ q : P, 0 < φ q) ∧
  (∀ (x : Ah) (t : Tensor 1), Phys x t → read (incl x) (β+t)) ∧
  SmoothTensor ad cR ∧
  ∃ (dA : (U × ℝ) →L[ℝ] Ah) (bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
      (∀ (u : CoreAll k) (x : U), x.val = jetAll k u →
        ∀ c : ℝ, let v := (fun p => φ p • u.val.val p) + c • cR;
          ∀ hv : SmoothTensor ad v, Phys (dA (x,c)) (firstA 0 v hv)) ∧
      (∀ (z : U × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
        let v : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k :=
          ⟨z.1.val,by
            rw [← hXall 0 k]
            exact z.1.property⟩;
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 k φ v (x - z.2 • cR) →
        Phys a y → ∃ b' : Tensor 1, Phys (bracket z a) b' ∧
          ∀ (q : P) (v' : Tan q), b' q ![v'] =
            originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v'])) ∧
      (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) ∧
      ∀ (Yh : Submodule ℝ (ASDLinearization.TargetSpace μ S.order))
          (T₀ T₁ : Ah →L[ℝ] Yh),
        ASDLinearization.Realizes E J S.atlas g μ S.reference Dref S.order φ β Ah Yh T₀ →
        (∀ x, (WithLp.ofLp (T₁ x).val).1 = (WithLp.ofLp (T₀ x).val).1) →
        ∀ q : Yh →L[ℝ] V, (∀ y : Yh, (q y).val = (WithLp.ofLp y.val).1) →
        ∀ Λext : V →L[ℝ] ℝ,
          (∀ v : V, Λext v = 0 ↔ ∃ x, q (T₁ x) = v) →
          ∃ E₀ : (U × ℝ) ≃L[ℝ] ↥Λext.ker, ∀ w, q (T₁ (dA w)) = -(E₀ w).val := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he hω hu hflat₀ hcollar
  refine Exists.elim (OriginalBothHighGaugeActionsHaveTheirPhysicalArrows.the_same_two_reducible_ends_lift_every_high_exponential_to_its_original_gauge_arrow
    S₀ ell z₀ hν he hω hu hflat₀ hcollar) ?_
  intro C hCP
  refine Exists.elim hCP ?_
  intro M hBoth
  refine ⟨C,M,hBoth.1,hBoth.2.1,?_⟩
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
  intro E J g Aref Dref b ad hS Adj Tan hMeas μ Z
    endMap height domain R χ T coef φ Core coreJet hWeight k h Xall hXall
    Xs X Y Ah Tensor enc PhysOne Phys zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ c₀ hc₀ L hL cR U V read
    CoreAll jetAll firstA incl hcont hinj hread
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight
  have hpos : ∀ q : P, 0 < φ q := fun q => (hReg.2.2.1 q).1
  refine ⟨hpos, ?_, ?_⟩
  · intro x t ht
    let v : Tensor 1 := fun q => (φ q)⁻¹ • t q
    have hv : PhysOne x v := by
      unfold Phys ASDDomains.PhysicalRealization at ht
      unfold PhysOne ASDDomains.PhysicalRealization
      filter_upwards [ht] with q hq
      let row := CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q b
      have hx : row (t q) = φ q • (enc x).val 0 q := by
        simpa only [row, CFCMetricReadout.originalTensorReadout_full_value,
          CovariantWeakSobolev.weightedTensor, ASDDomains.zeroJet, one_mul] using hq
      have hw : row (v q) = (enc x).val 0 q := by
        dsimp only [v]
        rw [map_smul, hx, inv_smul_smul₀ (hpos q).ne']
      simpa only [row, CFCMetricReadout.originalTensorReadout_full_value,
        CovariantWeakSobolev.weightedTensor, ASDDomains.zeroJet, one_mul, one_smul] using hw
    have heq : (fun q => β q + φ q • v q) = β + t := by
      funext q
      exact congrArg (β q + ·) (smul_inv_smul₀ (hpos q).ne' (t q))
    rw [← heq]
    exact hread x v hv
  have hPhysical := hBoth.2.2 S hs hgap hsmall hS hMeas hWeight Xall hXall
    β DA aH hAWeighted j hj hOrb hj0 hCom c₀ hc₀ L hL
  refine Exists.elim hPhysical.2.2 ?_
  intro _incl₀ hi
  refine Exists.elim hi.2.2.2.2 ?_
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
  have hcomp : gauge.comp dA = Ehigh.toContinuousLinearMap := hp.2.2.2.2.1
  refine Exists.elim hp.2.2.2.2.2 ?_
  intro bracket hbkt
  refine Exists.elim hbkt.2 ?_
  intro H hH
  refine ⟨hp.2.1.choose, dA, bracket, H, hp.2.2.1, hbkt.1, hH.1, ?_⟩
  intro Yh T₀ T₁ hreal hsame q hq Λext hext
  let Γ : Ah →L[ℝ] V := Λ.ker.subtypeL.comp gauge
  have hEnds : S.EndWeightConditions (fun _ => True) := hReg.1
  have hrow := actualClosedScalarRow S hS hEnds Ah V (hXall 0 h) β DA Γ
    hp.2.2.2.1 Yh T₀ T₁ hreal hsame
  have hsign (x : Ah) : q (T₁ x) = -(gauge x).val := by
    apply Subtype.ext
    exact (hq (T₁ x)).trans (hrow x)
  have hkill (x : Ah) : Λ (q (T₁ x)) = 0 := by
    have hz : Λ (gauge x).val = 0 := (gauge x).property
    rw [hsign, map_neg, hz, neg_zero]
  have hsweep (w : U × ℝ) : q (T₁ (dA w)) = -(Ehigh w).val := by
    have hw : gauge (dA w) = Ehigh w :=
      congrArg (fun F : (U × ℝ) →L[ℝ] ↥Λ.ker => F w) hcomp
    rw [hsign, hw]
  have hrange (v : V) : Λ v = 0 ↔ ∃ x, q (T₁ x) = v := by
    constructor
    · intro hv
      let z : ↥Λ.ker := ⟨-v, show Λ (-v) = 0 by rw [map_neg, hv, neg_zero]⟩
      refine ⟨dA (Ehigh.symm z), ?_⟩
      rw [hsweep, Ehigh.apply_symm_apply]
      exact neg_neg v
    · rintro ⟨x, rfl⟩
      exact hkill x
  have hker : Λ.ker = Λext.ker := by
    apply SetLike.ext
    intro v
    exact (hrange v).trans (hext v).symm
  obtain ⟨E₀, hE₀⟩ := transportScalarKernel Λ.ker Λext.ker hker Ehigh
  refine ⟨E₀, ?_⟩
  intro w
  rw [hE₀ w]
  exact hsweep w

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
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let k := S.order+1;
  let h := S.order-1;
  ∀ (Xall : (p n : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p n))
    (hXall : ∀ p n, (Xall p n : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n),
  let Xs := Xall 0;
  let X := Xs 2;
  let Y := Xs 0;
  let Ah := Xall 1 S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (a : Ah) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    ⟨a.val,by
      rw [← hXall 1 S.order]
      exact a.property⟩;
  let PhysOne := fun (x : Ah) (v : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order (fun _ => 1) (enc x) v;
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
  let U := Xs k;
  let V := Xs h;
  let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1);
  let CoreAll := fun n => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 n;
  let jetAll := fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 n;
  let firstA := fun (p : ℕ) (v : Tensor p) (hv : SmoothTensor ad v) =>
    fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q;
  ∀ incl : Ah → S.Configuration, Continuous incl → Function.Injective incl →
    (∀ (x : Ah) (v : Tensor 1), PhysOne x v → read (incl x) (fun q => β q + φ q • v q)) →
  (∀ q : P, 0 < φ q) ∧
  (∀ (x : Ah) (t : Tensor 1), Phys x t → read (incl x) (β+t)) ∧
  SmoothTensor ad cR ∧
  ∃ (dA : (U × ℝ) →L[ℝ] Ah) (bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
      (∀ (u : CoreAll k) (x : U), x.val = jetAll k u →
        ∀ c : ℝ, let v := (fun p => φ p • u.val.val p) + c • cR;
          ∀ hv : SmoothTensor ad v, Phys (dA (x,c)) (firstA 0 v hv)) ∧
      (∀ (z : U × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
        let v : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k :=
          ⟨z.1.val,by
            rw [← hXall 0 k]
            exact z.1.property⟩;
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 k φ v (x - z.2 • cR) →
        Phys a y → ∃ b' : Tensor 1, Phys (bracket z a) b' ∧
          ∀ (q : P) (v' : Tan q), b' q ![v'] =
            originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v'])) ∧
      (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) ∧
      ∀ (Yh : Submodule ℝ (ASDLinearization.TargetSpace μ S.order))
          (T₀ T₁ : Ah →L[ℝ] Yh),
        ASDLinearization.Realizes E J S.atlas g μ S.reference Dref S.order φ β Ah Yh T₀ →
        (∀ x, (WithLp.ofLp (T₁ x).val).1 = (WithLp.ofLp (T₀ x).val).1) →
        ∀ q : Yh →L[ℝ] V, (∀ y : Yh, (q y).val = (WithLp.ofLp y.val).1) →
        ∀ Λext : V →L[ℝ] ℝ,
          (∀ v : V, Λext v = 0 ↔ ∃ x, q (T₁ x) = v) →
          ∃ E₀ : (U × ℝ) ≃L[ℝ] ↥Λext.ker, ∀ w, q (T₁ (dA w)) = -(E₀ w).val := the_physical_high_action_supplies_its_gradient_and_every_compatible_scalar_kernel.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalHighActionSuppliesItsGradientAndEveryCompatibleScalarKernel
