import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighCoulombCoreChartAndOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRepresentativeIdentifiesItsActualFirstNativeJet
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightDriftAndCartanColumnWithMetricTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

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





namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualHighCoulombInputsFromScalarInverse
universe u

private def expectedType : Prop :=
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
            ∀ Rhigh : Xh ≃L[ℝ] Yh,
              (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
                ∀ c : ℝ,
                  (fun q : P => (Rhigh (WithLp.toLp 2 (x,c))).val.ofLp 0 q) =ᵐ[μ]
                    coeff (invScale (ΔA (scalar u.val.val) + ΔA (c • cR)))) →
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
                (∀ d : Xh, CovariantWeakSobolev.WeakCovariantDerivative ad g DA.val
                  ASDDomains.coefficientBasis (readDh d) (readAh (dA d))) ∧
                (∀ (d : Xh) (a : Ah), ∀ᵐ q ∂μ, ∀ v : Tan q,
                  readAh (bracket d a) q ![v] =
                    originalAdjointCommutator (E.Fiber q) (readDh d q 0) (readAh a q ![v])) ∧
                gauge.comp dA = Rhigh.toContinuousLinearMap ∧
                (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
                  ∀ c : ℝ,
                    let f := scalar u.val.val + c • cR;
                    ∀ hf : CovariantSobolev.SmoothTensor ad f,
                      Phys 1 s (dA (WithLp.toLp 2 (x,c))) (firstA 0 f hf)) ∧
                ∀ (b : Ah) (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T),
                  Phys 1 s b T →
                  (fun q : P => (gauge b).val.ofLp 0 q) =ᵐ[μ]
                    coeff (invScale (originalScalarMetricTrace E g (firstA 1 T hT)))

open private originalCompactChart_aeFromMetricVolume originalCompactChart_coefficientL2Bound
  originalAdjointWeakCoefficient_boundedByItsCFC from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private originalWeakFirstJet_isClosedOnItsActualChartReads from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations

private theorem dense_core {A C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (X : Submodule ℝ A) (f : C → A) (hX : (X : Set A) = closure (range f)) :
    DenseRange (fun c : C => (⟨f c, (by change f c ∈ (X : Set A); rw [hX]; exact subset_closure (mem_range_self c))⟩ : X)) := by
  intro x
  apply closure_subtype.mpr
  have hImage :
      ((Subtype.val : X → A) '' range (fun c : C =>
        (⟨f c, (by change f c ∈ (X : Set A); rw [hX]; exact subset_closure (mem_range_self c))⟩ : X))) = range f := by
    ext a
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨⟨f c, (by change f c ∈ (X : Set A); rw [hX]; exact subset_closure (mem_range_self c))⟩, ⟨c,rfl⟩, rfl⟩
  rw [hImage, ← hX]
  exact x.property

open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped MeasureTheory

open private adjoint_nativeConnection_localFrame_formula adjoint_nativeConnection_frameSection_eq_localFrame from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private originalChartStrongReadLimit originalActualAdjointChartConnectionCoefficient_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
open private smooth_add smooth_smul jetAt_add from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

private theorem smooth_smul_fun
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (weightFn : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ) ∞ weightFn →
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (fun q => weightFn q • T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro weightFn hφ p T hT
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
  intro U hU Y hY q hq
  have hTloc := ((AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J T).mp hT)
    U hU Y hY q hq
  have hAt := hTloc.contMDiffAt (hU.mem_nhds hq)
  exact ((hφ q).smul_section hAt).contMDiffWithinAt

section SmoothNativeGeometry
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {angle : ℝ}
  (S : ASDSetup.Raw.{u} disk ν angle)

private theorem smoothFirst_weak :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let F := ASDAdjoint.AdjointModel;
  let g := S.metricData.metric;
  let b := ASDDomains.coefficientBasis;
  ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
    (T : ASDAdjoint.CovariantTensor E 0) (hT : CovariantSobolev.SmoothTensor F T),
    CovariantWeakSobolev.WeakCovariantDerivative F g D.val b T
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT 1) := by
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
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let b := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  intro A D T hT
  let V := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT 1
  let σ : ASDAdjoint.Section E := fun q => T q 0
  have hσ : ASDAdjoint.SmoothSection E J σ := by
    have h := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT Set.univ isOpen_univ
      (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
    apply contMDiffOn_univ.mp
    apply h.congr
    intro q _
    exact congrArg (fun v => (⟨q,T q v⟩ : TotalSpace F W)) (Subsingleton.elim _ _)
  have hEvaluate (q : P) (v : TangentSpace (𝓡 4) q) : V q (fun _ => v) = D.val σ q v := by
    obtain ⟨X,hX,hXq⟩ := original_global_smooth_vector_field_with_value q v
    let Y : Fin 1 → CovariantSobolev.VectorField (n := 4) (M := P) := fun _ => X
    have hY (i : Fin 1) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x,Y i x⟩ : TangentBundle (𝓡 4) P)) q := (hX q).mdifferentiableAt (by simp)
    have h0 (Z : Fin 0 → CovariantSobolev.VectorField (n := 4) (M := P)) :
        (fun x => T x (fun j => Z j x)) = σ := by
      funext x
      exact congrArg (T x) (Subsingleton.elim _ _)
    have he := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val T hT q Y hY
    have hv : (fun j => Y j q) = fun _ : Fin 1 => v := funext fun _ => hXq
    rw [hv] at he
    have hCoe : V q = AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q := by
      dsimp only [V]
      rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
      rfl
    calc
      V q (fun _ => v) = AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q (fun _ => v) :=
        congrArg (fun L => L (fun _ => v)) hCoe
      _ = CovariantSobolev.covariantStep F g D.val 0
          (fun Z x => T x (fun j => Z j x)) Y q := he.symm
      _ = D.val σ q v := by
        simp only [CovariantSobolev.covariantStep,h0,
          Finset.univ_eq_empty,Finset.sum_empty,sub_zero,Y,hXq]
  have hLocal {p : ℕ} (U : ASDAdjoint.CovariantTensor E p) (hU : CovariantSobolev.SmoothTensor F U)
      (a : P) (d : Fin p → Fin 4) (l : Fin r) :
      ContDiffOn ℝ ∞ (CovariantWeakSobolev.tensorCoefficient F b U a d l)
        (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a) :=
    (b.coord l).toContinuousLinearMap.contDiff.comp_contDiffOn (hU a d)
  have hWeakL2 {p : ℕ} (U : ASDAdjoint.CovariantTensor E p) (hU : CovariantSobolev.SmoothTensor F U)
      (a : P) (d : Fin p → Fin 4) (l : Fin r) :
      CovariantWeakSobolev.LocallyL2 (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a)
        (CovariantWeakSobolev.tensorCoefficient F b U a d l) := by
    intro C hC hSub
    exact PositiveWeakJetLimits.continuousOn_compact_memLp C hC _
      ((hLocal U hU a d l).continuousOn.mono hSub)
  have hV := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT 1
  refine ⟨hWeakL2 T hT,hWeakL2 V hV,?_⟩
  intro a i d l test ht hCompact hSub
  let e := extChartAt (𝓡 4) a
  let τ := trivializationAt F W a
  let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a
  have hO : IsOpen O := (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) τ.open_baseSet
  let f (j : Fin r) (x : P) := τ.localFrameCoeff (𝓡 4) b j x (σ x)
  let c (j : Fin r) := CovariantWeakSobolev.tensorCoefficient F b T a d j
  have hC (z : Model 4) (hz : z ∈ O) (j : Fin r) : f j (e.symm z) = c j z := by
    have he := τ.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b) (s := σ) hz.2 (i := j)
    change f j (e.symm z) = _ at he
    refine he.trans ?_
    unfold c CovariantWeakSobolev.tensorCoefficient
    exact congrArg (fun v => (b.repr (τ (⟨e.symm z,T (e.symm z) v⟩ : TotalSpace F W)).2) j)
      (Subsingleton.elim _ _)
  have hPoint (z : Model 4) (hz : z ∈ O) :
      CovariantWeakSobolev.weakPartialCoefficient F g D.val b T V a i d l z =
      fderiv ℝ (c l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    let q := e.symm z
    let w := EuclideanSpace.basisFun (Fin 4) ℝ i
    let v := nativeChartCoordinateField (𝓡 4) a w q
    have hv : v = chartFrame a z i := by
      simpa only [v,w,q,e,chartFrame] using
        nativeChartCoordinateField_inverseChart (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i) hz.1
    have hD := adjoint_nativeConnection_localFrame_formula E J A D a q b hz.2 σ
      (hσ.mdifferentiableAt (by simp)) v l
    have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ) (f l) q :=
      mdifferentiableAt_localFrameCoeff b hz.2 (hσ.mdifferentiableAt (by simp)) l
    have hCoordD := EndTensorChartWeakGreen.scalarCoordinate_chain (G := G) a (f l) z hz.1 hf w
    have hEv : (f l ∘ e.symm) =ᶠ[𝓝 z] c l := by
      filter_upwards [hO.mem_nhds hz] with z' hz'
      exact hC z' hz' l
    rw [hEv.fderiv_eq] at hCoordD
    have hSec (j : Fin r) : τ.localFrameCoeff (𝓡 4) b l q (D.val (τ.localFrame b j) q v) =
        CovariantWeakSobolev.connectionCoefficient F D.val b a i l j z := by
      rw [← adjoint_nativeConnection_frameSection_eq_localFrame E J A D a q b j hz.2]
      have he := τ.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b) (s := fun y =>
        D.val (CovariantWeakSobolev.frameSection F b a j) y
          (nativeChartCoordinateField (𝓡 4) a w y)) hz.2 (i := l)
      simpa only [CovariantWeakSobolev.connectionCoefficient,q,e,τ,v,hv] using he
    have hVcoef : CovariantWeakSobolev.tensorCoefficient F b V a (Fin.cases i d) l z =
        τ.localFrameCoeff (𝓡 4) b l q (D.val σ q v) := by
      have he := τ.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b) (s := fun y =>
        D.val σ y (nativeChartCoordinateField (𝓡 4) a w y)) hz.2 (i := l)
      rw [he]
      have hArg : (fun j : Fin 1 => chartFrame a z (Fin.cases i d j)) = fun _ => v := by
        funext j
        rw [Subsingleton.elim j 0]
        exact hv.symm
      change (b.repr (τ (⟨q,V q (fun j => chartFrame a z (Fin.cases i d j))⟩ : TotalSpace F W)).2) l =
        (b.repr (τ (⟨q,D.val σ q v⟩ : TotalSpace F W)).2) l
      exact congrArg (fun y : W q => (b.repr (τ (⟨q,y⟩ : TotalSpace F W)).2) l)
        ((congrArg (V q) hArg).trans (hEvaluate q v))
    have hP : CovariantWeakSobolev.weakPartialCoefficient F g D.val b T V a i d l z =
        CovariantWeakSobolev.tensorCoefficient F b V a (Fin.cases i d) l z -
          ∑ j : Fin r, CovariantWeakSobolev.connectionCoefficient F D.val b a i l j z * c j z := by
      simp only [CovariantWeakSobolev.weakPartialCoefficient,Finset.univ_eq_empty,Finset.sum_empty,add_zero,c]
      rfl
    let C (j : Fin r) := CovariantWeakSobolev.connectionCoefficient F D.val b a i l j z
    have hDer : mvfderiv (𝓡 4) (f l) q v = fderiv ℝ (c l) z w := hCoordD
    have hSum : (∑ j : Fin r, τ.localFrameCoeff (𝓡 4) b l q (D.val (τ.localFrame b j) q v) * f j q) =
        ∑ j : Fin r, C j * c j z := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg₂ (· * ·) (hSec j) (hC z hz j)
    have hD' : τ.localFrameCoeff (𝓡 4) b l q (D.val σ q v) =
        fderiv ℝ (c l) z w + ∑ j : Fin r, C j * c j z :=
      hD.trans (congrArg₂ (· + ·) hDer hSum)
    calc
      _ = _ := hP
      _ = (fderiv ℝ (c l) z w + ∑ j : Fin r, C j * c j z) - ∑ j : Fin r, C j * c j z :=
        congrArg (fun y : ℝ => y - ∑ j : Fin r, C j * c j z) (hVcoef.trans hD')
      _ = fderiv ℝ (c l) z w := add_sub_cancel_right _ _
  have hI : (∫ z, CovariantWeakSobolev.weakPartialCoefficient F g D.val b T V a i d l z * test z) =
      ∫ z, fderiv ℝ (c l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) * test z := by
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : z ∈ tsupport test
    · rw [hPoint z (hSub hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [hI]
  exact EndTensorChartWeakGreen.scalar_local_compact_ibp O (c l) test
    (EuclideanSpace.basisFun (Fin 4) ℝ i) hO (hLocal T hT a d l) ht hCompact hSub

private theorem chart_strong_of_metric_differences :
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
  let ad := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  let g := S.metricData.metric;
  let μ := S.measure;
  let b := ASDDomains.coefficientBasis;
  S.GeometryConditions →
  ∀ {p : ℕ} (V : ℕ → ASDAdjoint.CovariantTensor E p) (V0 : ASDAdjoint.CovariantTensor E p),
    let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0;
    ∀ (f : ℕ → Lp Z 2 μ) (f0 : Lp Z 2 μ), Tendsto f atTop (𝓝 f0) →
      (∀ n, CovariantSobolev.SmoothTensor ad (V n)) →
      (∀ n, ∀ᵐ q ∂μ, CFCMetricReadout.originalTensorReadout (V := W) ad g q b
        (V n q - V0 q) = f n q - f0 q) →
      originalChartStrongReadLimit b V V0 := by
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
  let ad := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let μ := S.measure
  let b := ASDDomains.coefficientBasis
  intro hGeom p V V0 f f0 hf hSmooth hDiff
  intro a d l C hC hSub
  let e := extChartAt (𝓡 4) a
  let τ := trivializationAt ad W a
  let m : Measure (Model 4) := volume.restrict C
  let coeff (T : ASDAdjoint.CovariantTensor E p) :=
    CovariantWeakSobolev.tensorCoefficient ad b T a d l
  have hCt : C ⊆ e.target := fun z hz => (hSub hz).1
  obtain ⟨M,hM,hB⟩ := originalAdjointWeakCoefficient_boundedByItsCFC S a d l C hC hSub
  obtain ⟨k,hk,hL2⟩ := originalCompactChart_coefficientL2Bound G g μ hGeom.volume a C hC hCt
  have hSubtract (U T : ASDAdjoint.CovariantTensor E p) (z : Model 4) (hz : z ∈ C) :
      coeff (U-T) z = coeff U z - coeff T z := by
    let q := e.symm z
    let args : Fin p → TangentSpace (𝓡 4) q := fun i => chartFrame a z (d i)
    let Q := b.coord l
    have hc (T : ASDAdjoint.CovariantTensor E p) :
        coeff T z = Q (τ.continuousLinearMapAt ℝ q (T q args)) := by
      rw [τ.continuousLinearMapAt_apply_of_mem ℝ (hSub hz).2]
      rfl
    rw [hc,hc,hc]
    change Q (τ.continuousLinearMapAt ℝ q (U q args - T q args)) = _
    rw [map_sub,map_sub]
  have hMem (n : ℕ) : MemLp (coeff (V n)) 2 m :=
    PositiveWeakJetLimits.continuousOn_compact_memLp C hC _
      (((b.coord l).toContinuousLinearMap.contDiff.comp_contDiffOn (hSmooth n a d)).continuousOn.mono hSub)
  obtain ⟨ss,hss,hAe⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hTogether : ∀ᵐ q ∂μ,
      (∀ n, CFCMetricReadout.originalTensorReadout (V := W) ad g q b (V n q-V0 q) = f n q-f0 q) ∧
      Tendsto (fun n => f (ss n) q) atTop (𝓝 (f0 q)) := by
    filter_upwards [ae_all_iff.mpr hDiff,hAe] with q h1 h2
    exact ⟨h1,h2⟩
  have hConv : ∀ᵐ z ∂m, Tendsto (fun n => coeff (V (ss n)) z) atTop (𝓝 (coeff V0 z)) := by
    filter_upwards [originalCompactChart_aeFromMetricVolume G g μ hGeom.volume a C hC hCt
      _ hTogether,ae_restrict_mem hC.measurableSet] with z hz hzC
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hControl (n : ℕ) :
        ‖coeff (V (ss n)) z - coeff V0 z‖ ≤ M * ‖f (ss n) (e.symm z)-f0 (e.symm z)‖ := by
      have h := hB (V (ss n)-V0) z hzC
      change |coeff (V (ss n)-V0) z| ≤ M *
        ‖CFCMetricReadout.originalTensorReadout (V := W) ad g (e.symm z) b
          (V (ss n) (e.symm z)-V0 (e.symm z))‖ at h
      rw [hSubtract _ _ _ hzC,hz.1 (ss n)] at h
      simpa only [Real.norm_eq_abs] using h
    have hRight : Tendsto (fun n => M * ‖f (ss n) (e.symm z)-f0 (e.symm z)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hz.2).const_mul M
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRight
      (fun _ => norm_nonneg _) hControl
  have hAEM : AEStronglyMeasurable (coeff V0) m :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hMem (ss n)).aestronglyMeasurable) hConv
  have hBound (n : ℕ) : eLpNorm (fun z => coeff (V n) z - coeff V0 z) 2 m ≤
      (k * ENNReal.ofReal M) * edist (f n) f0 := by
    rw [Lp.edist_def]
    apply hL2 _ _ _ ((hMem n).aestronglyMeasurable.sub hAEM)
    filter_upwards [ae_restrict_of_ae (hDiff n),
      PositiveWeakJetLimits.chartPhysical_ae_source_and_mem g μ hGeom.volume a C hC hCt]
      with q hq hdom
    have h := hB (V n-V0) (e q) hdom.2
    change |coeff (V n-V0) (e q)| ≤ M *
      ‖CFCMetricReadout.originalTensorReadout (V := W) ad g (e.symm (e q)) b
        (V n (e.symm (e q))-V0 (e.symm (e q)))‖ at h
    change CFCMetricReadout.originalTensorReadout (V := W) ad g q b (V n q-V0 q) = f n q-f0 q at hq
    rw [hSubtract _ _ _ hdom.2,e.left_inv hdom.1,hq] at h
    change ‖coeff (V n) (e q) - coeff V0 (e q)‖ ≤ M * ‖f n q - f0 q‖
    simpa only [Real.norm_eq_abs] using h
  have hFin : k * ENNReal.ofReal M ≠ ⊤ := ENNReal.mul_ne_top hk ENNReal.ofReal_ne_top
  have hD0 : MemLp (fun z => coeff (V 0) z - coeff V0 z) 2 m :=
    (hBound 0).trans_lt (ENNReal.mul_lt_top hFin.lt_top (edist_ne_top _ _).lt_top)
  refine ⟨?_,?_⟩
  · convert (hMem 0).sub hD0 using 1
    funext z
    change _ = coeff (V 0) z - (coeff (V 0) z - coeff V0 z)
    ring
  · have hDist := hf.edist (tendsto_const_nhds : Tendsto (fun _ : ℕ => f0) atTop (𝓝 f0))
    have hMul : Tendsto (fun n => (k * ENNReal.ofReal M) * edist (f n) f0) atTop (𝓝 0) := by
      simpa only [edist_self,mul_zero,Function.comp_def] using
        ((ENNReal.continuous_const_mul hFin).tendsto (edist f0 f0)).comp hDist
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMul (fun _ => bot_le) hBound

end SmoothNativeGeometry

theorem the_same_actual_high_scalar_inverse_supplies_the_original_coulomb_operators_and_chart :
    expectedType.{u} := by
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
    coeff Rhigh hRhigh
  obtain ⟨encAh,encXh,readAh,readDh,cartan,incl,dA,gauge,B,hEncAh,hEncXh,hEncXhVal,hCart,
    hcR,hcRO,hReadAh,hReadDh,hReadDhCont,hReadAhAdd,hReadDhAdd,hInclCont,hInclInj,hInclZero,
    hInclPhys,bracketPhysical,hReadDhCore,gradient_core,gauge_physical⟩ :=
    OriginalASDActualHighCoulombCoreChartAndOperators.the_same_original_high_chart_has_its_literal_gradient_codifferential_and_bracket
      S hGeom hReg hWeight hTan hAdj region readTime hOpen hDis hRegion hTime ζ hζ hζPar X hX
      q₀ A aRef aH hRef haH haRef DA
  let W := ASDAdjoint.Fiber E
  let b := ASDDomains.coefficientBasis
  let jv (p j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j
  let jread {p : ℕ} (T : Tensor p) := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T
  let coreRep (p k : ℕ) (u : Core p k) : X p k :=
    ⟨coreJet p k u, by
      change coreJet p k u ∈ (X p k : Set (Jet p k))
      rw [hX p k]
      exact subset_closure (mem_range_self u)⟩
  have coreDense (p k : ℕ) : DenseRange (coreRep p k) :=
    dense_core (X p k) (coreJet p k) (hX p k)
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
  let reads (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := W) (p := p) ad g q b
  have cfc_read {p : ℕ} (T : Tensor p) (q : P) :
      jread T q = reads p q (T q) := by
    apply PiLp.ext
    intro a
    simp [jread,reads,CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value] <;> rfl
  have phiCartan_smooth (u : Core 0 (s+1)) (c : ℝ) :
      CovariantSobolev.SmoothTensor ad (scale u.val.val + c • cR) :=
    smooth_add E J _ _ (smooth_smul_fun E J S.weight hw u.val.val u.val.property.1)
      (smooth_smul E J cR hcR c)
  -- Compare the two continuous operators on the dense native scalar core at fixed Cartan value.
  have comp_exact : gauge.comp dA = Rhigh.toContinuousLinearMap := by
    have dense_comp (u : Core 0 (s+1)) (c : ℝ) :
        gauge (dA (WithLp.toLp 2 (coreRep 0 (s+1) u,c))) =
        Rhigh (WithLp.toLp 2 (coreRep 0 (s+1) u,c)) := by
      let a := coreRep 0 (s+1) u
      let d : Xh := WithLp.toLp 2 (a,c)
      let f := scale u.val.val+c • cR
      have hf : CovariantSobolev.SmoothTensor ad f := phiCartan_smooth u c
      let T := firstA 0 f hf
      have hT : CovariantSobolev.SmoothTensor ad T :=
        AdjointFirstTensorSmooth.firstTensor_smooth E J g DA.val f hf
          (AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J Ac DA)
      have hGT := gauge_physical (dA d) T hT (gradient_core u a rfl c hf)
      have hRT := hRhigh u a rfl c
      have hDelta : originalScalarMetricTrace E g (firstA 1 T hT) = ΔA f := by
        rw [show ΔA f = scalarNativeDeltaCore E J g Ac DA f from rfl,
          original_scalar_native_delta_core_eq_metric_trace E J g Ac DA f hf,
          AdjointHigherCovariantJets.smoothJetTensor_succ]
        rfl
      have hDeltaAdd : ΔA f = ΔA (scale u.val.val) + ΔA (c • cR) := by
        have hp : CovariantSobolev.SmoothTensor ad (scale u.val.val) :=
          smooth_smul_fun E J S.weight hw _ u.val.property.1
        have hc : CovariantSobolev.SmoothTensor ad (c • cR) := smooth_smul E J cR hcR c
        funext q
        apply ContinuousMultilinearMap.ext
        intro v
        simp only [ΔA, f, scalarNativeDeltaCore, ContinuousMultilinearMap.constOfIsEmpty_apply,
          Pi.add_apply,add_apply]
        simp only [jetAt_add E J g Ac DA _ _ hp hc,smul_add,Finset.sum_add_distrib,neg_add]
      have hZero : (gauge (dA d)).val.ofLp 0 = (Rhigh d).val.ofLp 0 := by
        apply Lp.ext
        rw [hDelta,hDeltaAdd] at hGT
        exact hGT.trans hRT.symm
      have hEnc : enc 0 (s-1) (gauge (dA d)) = enc 0 (s-1) (Rhigh d) :=
        AdjointZeroJetFaithfulness.zeroJet_injective
          E J S.atlas g μ Aref Dref 0 (s-1) hGeom.volume hZero
      exact Subtype.ext (congrArg (fun z : Sob 0 (s-1) => z.val) hEnc)
    apply ContinuousLinearMap.ext
    intro d
    let c := (WithLp.ofLp d).2
    let T (x : X 0 (s+1)) : Xh := WithLp.toLp 2 (x,c)
    have hT : Continuous T := by
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ (X 0 (s+1)) ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have h := (coreDense 0 (s+1)).induction_on
      (p := fun x => gauge (dA (T x)) = Rhigh (T x)) (WithLp.ofLp d).1
      (isClosed_eq (gauge.continuous.comp (dA.continuous.comp hT)) (Rhigh.continuous.comp hT))
      (fun u => dense_comp u c)
    exact h
  -- Use the same fixed Cartan value in the approximating sequence, so its contribution cancels.
  have weak_gradient (d : Xh) :
      CovariantWeakSobolev.WeakCovariantDerivative ad g DA.val b (readDh d) (readAh (dA d)) := by
    let x := (WithLp.ofLp d).1
    let c := (WithLp.ofLp d).2
    let lift : X 0 (s+1) → Xh := fun u => WithLp.toLp 2 (u,c)
    have hLift : Continuous lift :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (X 0 (s+1)) ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    obtain ⟨xn,hxn,hLim⟩ := mem_closure_iff_seq_limit.mp (coreDense 0 (s+1) x)
    choose un hun using hxn
    let dn (n : ℕ) := lift (xn n)
    let f (n : ℕ) := scale (un n).val.val+c • cR
    have hf (n : ℕ) : CovariantSobolev.SmoothTensor ad (f n) := phiCartan_smooth (un n) c
    let v (n : ℕ) := firstA 0 (f n) (hf n)
    have hv (n : ℕ) : CovariantSobolev.SmoothTensor ad (v n) :=
      AdjointFirstTensorSmooth.firstTensor_smooth E J g DA.val _ (hf n)
        (AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J Ac DA)
    have hD : Tendsto dn atTop (𝓝 d) := (hLift.tendsto x).comp hLim
    have hcn (n : ℕ) : (WithLp.ofLp (dn n)).2 = c := rfl
    have hfn (n : ℕ) : readDh (dn n) = f n := by
      have hr : (xn n).val = coreJet 0 (s+1) (un n) := (congrArg Subtype.val (hun n)).symm
      exact hReadDhCore (un n) (xn n) hr c
    have hGradient (n : ℕ) : Phys 1 s (dA (dn n)) (v n) := by
      have hr : (xn n).val = coreJet 0 (s+1) (un n) := (congrArg Subtype.val (hun n)).symm
      exact gradient_core (un n) (xn n) hr c (hf n)
    have hSmoothWeak (n : ℕ) : CovariantWeakSobolev.WeakCovariantDerivative ad g DA.val b (f n) (v n) :=
      smoothFirst_weak S Ac DA (f n) (hf n)
    let Z0 := Lp (jv 0 0) 2 μ
    let Z1 := Lp (jv 1 0) 2 μ
    have hWb (q : P) : ‖S.weight q‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hWeight q).1.le]
      exact (hWeight q).2
    obtain ⟨L0,_,hL0⟩ := bounded_real_scalar_L2_multiplier μ (F := jv 0 0)
      S.weight hw.continuous.measurable 1 zero_le_one hWb
    obtain ⟨L1,_,hL1⟩ := bounded_real_scalar_L2_multiplier μ (F := jv 1 0)
      S.weight hw.continuous.measurable 1 zero_le_one hWb
    let P0 : X 0 (s+1) →L[ℝ] Z0 :=
      (PiLp.proj 2 (fun i : Fin (s+1+1) => Lp (jv 0 i.val) 2 μ) 0).comp (X 0 (s+1)).subtypeL
    let P1 : Ah →L[ℝ] Z1 :=
      (PiLp.proj 2 (fun i : Fin (s+1) => Lp (jv 1 i.val) 2 μ) 0).comp (X 1 s).subtypeL
    let F0 (n : ℕ) := L0 (P0 (xn n))
    let F1 (n : ℕ) := L1 (P1 (dA (dn n)))
    let F00 := L0 (P0 x)
    let F10 := L1 (P1 (dA d))
    have hLim0 : Tendsto F0 atTop (𝓝 F00) :=
      (L0.continuous.tendsto _).comp ((P0.continuous.tendsto _).comp hLim)
    have hLim1 : Tendsto F1 atTop (𝓝 F10) :=
      (L1.continuous.tendsto _).comp ((P1.continuous.tendsto _).comp ((dA.continuous.tendsto _).comp hD))
    have hZeroMeasured (e : Xh) :
        (fun q => L0 (P0 (WithLp.ofLp e).1) q) =ᵐ[μ]
          jread (readDh e - (WithLp.ofLp e).2 • cR) := by
      have hh := scalarReadPhys e
      change jread (readDh e - (WithLp.ofLp e).2 • cR) =ᵐ[μ]
        (fun q => S.weight q • P0 (WithLp.ofLp e).1 q) at hh
      exact (hL0 _).trans hh.symm
    have hOneMeasured (y : Ah) (T : Tensor 1) (hT : Phys 1 s y T) :
        (fun q => L1 (P1 y) q) =ᵐ[μ] jread T := by
      change jread T =ᵐ[μ] (fun q => S.weight q • P1 y q) at hT
      exact (hL1 _).trans hT.symm
    have hZeroDiff (n : ℕ) : ∀ᵐ q ∂μ,
        reads 0 q (f n q-readDh d q) = F0 n q - F00 q := by
      filter_upwards [hZeroMeasured (dn n),hZeroMeasured d] with q hu h0
      change F0 n q = jread (readDh (dn n) - (WithLp.ofLp (dn n)).2 • cR) q at hu
      change F00 q = jread (readDh d - c • cR) q at h0
      rw [hfn n,hcn n,cfc_read] at hu
      rw [cfc_read] at h0
      change F0 n q = reads 0 q (f n q - c • cR q) at hu
      change F00 q = reads 0 q (readDh d q - c • cR q) at h0
      rw [hu,h0]
      have he : f n q - readDh d q =
          (f n q - c • cR q) - (readDh d q - c • cR q) := by abel
      calc
        _ = reads 0 q ((f n q - c • cR q) - (readDh d q - c • cR q)) :=
          congrArg (reads 0 q) he
        _ = _ := (reads 0 q).map_sub _ _
    have hOneDiff (n : ℕ) : ∀ᵐ q ∂μ,
        reads 1 q (v n q-readAh (dA d) q) = F1 n q - F10 q := by
      filter_upwards [hOneMeasured (dA (dn n)) (v n) (hGradient n),
        hOneMeasured (dA d) (readAh (dA d)) (readPhys (dA d))] with q hu h0
      change F1 n q = jread (v n) q at hu
      change F10 q = jread (readAh (dA d)) q at h0
      rw [cfc_read] at hu h0
      change F1 n q = reads 1 q (v n q) at hu
      change F10 q = reads 1 q (readAh (dA d) q) at h0
      rw [hu,h0,map_sub]
    have hStrong0 := chart_strong_of_metric_differences S hGeom f (readDh d)
      F0 F00 hLim0 hf hZeroDiff
    have hStrong1 := chart_strong_of_metric_differences S hGeom v (readAh (dA d))
      F1 F10 hLim1 hv hOneDiff
    exact originalWeakFirstJet_isClosedOnItsActualChartReads b g DA.val f v
      (readDh d) (readAh (dA d)) hSmoothWeak
      (fun q i l j => (originalActualAdjointChartConnectionCoefficient_smooth S Ac DA q i l j).continuousOn)
      hStrong0 hStrong1
  refine ⟨encAh,encXh,readAh,readDh,cartan,incl,dA,gauge,B,hEncAh,hEncXh,hEncXhVal,hCart,
    hcR,hcRO,hReadAh,hReadDh,hReadDhCont,hReadAhAdd,hReadDhAdd,hInclCont,hInclInj,hInclZero,
    hInclPhys,weak_gradient,bracketPhysical,comp_exact,gradient_core,gauge_physical⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDActualHighCoulombInputsFromScalarInverse
