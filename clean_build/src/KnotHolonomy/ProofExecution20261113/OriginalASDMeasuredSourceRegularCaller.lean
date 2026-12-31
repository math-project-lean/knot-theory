import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import KnotHolonomy.ContractRevision20261020.PositiveWeights
import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly
import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization
import KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Constructions
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeJets
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeSourceH1Read
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeHigherLocalRellich

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSourceRegularCaller

universe u v
open KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
open EndpointIndexContracts


def LowAfterWeight {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (A : S.Solution)
    (hGeom : S.GeometryConditions) (isR : Bool → Prop) : Prop :=
  letI : ∀ e : Bool, Decidable (isR e) := fun _ => Classical.propDecidable _;
  ∀ (hν : 0 < (ν : ℝ)) (zEnd : Bool → Circle) (ηEnd : Bool → ℝ),
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let EndH := fun e : Bool => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ);
  let EndT := fun e : Bool =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK e) hν (zEnd e) (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2;
  let σEnd := ASDGeometry.endTimeSign;
  let shiftEnd := fun e : Bool => if isR e then -(σEnd e) * S.delta e else 0;
  (∀ e : Bool,
    (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
    (∀ u : (EndT e).domain,
      (∀ z : (EndT e).domain, EndT e z = 0 → inner ℝ (u : EndH e) (z : EndH e) = 0) →
      ηEnd e * ‖(u : EndH e)‖ ≤ ‖EndT e u‖) ∧
    (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0) ∧
    (isR e → S.delta e < ηEnd e / 2)) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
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
  let μ := S.measure;
  let g := S.metricData.metric;
  let E := S.bundle;
  let D := S.nativeAdjoint;
  let J := S.adjoint;
  let φ := S.weight;
  let m := S.order;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  let lowX (x : XT m) : XT 1 :=
    WithLp.toLp 2 (fun j : Fin (1 + 1) =>
      x (Fin.castLE (by
        have h := hGeom.order_admissible
        change 1 + 1 ≤ S.order + 1
        omega : 1 + 1 ≤ m + 1) j));
  let lowY (y : YT m) : YT 1 :=
    WithLp.toLp 2
      (WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
        (WithLp.ofLp y).1 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)),
       WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
        (WithLp.ofLp y).2 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)));
  ∀ (a : ASDAdjoint.CovariantTensor E 1),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 (m-1) (fun _ => 1) A.val a →
  ∀ (aHigher : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 m φ aHigher a →
  ∀ (X Xm Ym : Type v)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Xm] [InnerProductSpace ℝ Xm] [CompleteSpace Xm]
    [NormedAddCommGroup Ym] [InnerProductSpace ℝ Ym] [CompleteSpace Ym],
  let F := EuclideanSpace ℝ (Fin 12);
  let N := EuclideanSpace ℝ (Fin 12);
  let H := Lp F 2 μ;
  let Y := Lp N 2 μ;
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  ∀ (D0 : Measure ℝ) (Kbody Kinput : Set P) (move : ℕ → ℝ → P → P)
    (b : ℕ → ℝ → P → F →L[ℝ] N) (Zlin : H →L[ℝ] Y)
    (Hzm HΩm : XT m →L[ℝ] YT m),
    MeasurableSet Kbody → MeasurableSet Kinput →
    IsCompact (closure ((fun p : P => p.val) '' Kbody)) →
    IsCompact (closure ((fun p : P => p.val) '' Kinput)) → IsFiniteMeasure D0 →
    ∀ (wmin wmax : ℝ) (moveBound matrixBound : ℕ → ℝ),
    0 < wmin → 0 < wmax →
    (∀ p ∈ Kbody, wmin ≤ φ p) → (∀ p ∈ Kinput, φ p ≤ wmax) →
    (∀ j, 0 ≤ moveBound j ∧ 0 ≤ matrixBound j) →
    Summable (fun j : ℕ => moveBound j * matrixBound j) →
    (∀ j, Measurable (fun y : ℝ × P => move j y.1 y.2)) →
    (∀ j, AEStronglyMeasurable (fun y : ℝ × P => b j y.1 y.2) (D0.prod μ)) →
    (∀ j t, Measure.map (move j t) (μ.restrict Kbody) ≤
      ENNReal.ofReal ((moveBound j)^2) • μ.restrict Kinput) →
    (∀ j t p, p ∈ Kbody → move j t p ∈ Kinput ∧ ‖b j t p‖ ≤ matrixBound j) →
    ∀ (signedR : P → ℝ) (tailNorm : ℝ → ℝ), Measurable signedR →
    Tendsto tailNorm atTop (𝓝 0) →
    (∀ R : ℝ, 0 < R → ∀ u : H,
      (∀ᵐ p ∂μ, |signedR p| ≤ R → u p = 0) →
      ‖Zlin u‖ ≤ tailNorm R * ‖u‖) →
    (∀ p, 0 < φ p) →
  ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (endRegion e)) →
    (∀ e, ∀ p ∈ endRegion e, signedR p = ASDGeometry.endTimeSign e * r e p) → Disjoint (endRegion false) (endRegion true) →
    (∀ e p, p ∈ endRegion e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
    (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
  ∀ (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
    (SXm : Submodule ℝ (XT m)) (TYm : Submodule ℝ (YT m))
    (IX : X ≃L[ℝ] SX₁) (IY : Y ≃L[ℝ] TY₁)
    (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm)
    (value : X →L[ℝ] H)
    (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    (SXm : Set (XT m)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D m →
    (TYm : Set (YT m)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    Function.Injective value →
    (∀ x : X, (fun p : P => value x p) =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT 1) 0 p) (sourceIndex.symm j)) : F)) →
    (∀ f : Y, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
    let body (j : ℕ) (u : H) (p : P) : N := by
      classical
      exact if p ∈ Kbody then
        ∫ t : ℝ, if move j t p ∈ Kinput then
          (φ (move j t p) / φ p) • b j t p (u (move j t p)) else 0 ∂D0 else 0;
    let restrictX₁ (k : ℕ) (hk : 1 ≤ k) (z : XT k) : XT 1 :=
      WithLp.toLp 2 (fun j : Fin (1 + 1) =>
        z (Fin.castLE (Nat.succ_le_succ hk) j));
    let restrictY₁ (k : ℕ) (y : YT k) : YT 1 :=
      WithLp.toLp 2
        (WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
          (WithLp.ofLp y).1 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (k - 1))) j)),
         WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
          (WithLp.ofLp y).2 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (k - 1))) j)));
    (∀ (k : ℕ) (hk : 1 ≤ k), k < m →
      ∃ SXk : Submodule ℝ (XT k),
        (SXk : Set (XT k)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D k ∧
        ∃ (Zk Ωk : SXk →L[ℝ] YT (k + 1)),
          (∀ z : SXk,
            Zk z ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference D (k + 1) ∧
            Ωk z ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference D (k + 1)) ∧
          (∀ (z : SXk) (u : X), restrictX₁ k hk (z : XT k) = (IX u : XT 1) →
            restrictY₁ (k + 1) (Zk z) = (IY (Zlin (value u)) : YT 1) ∧
            ∃ f : Y, restrictY₁ (k + 1) (Ωk z) = (IY f : YT 1) ∧
              (fun p : P => f p) =ᵐ[μ] fun p => ∑' j : ℕ, body j (value u) p)) →
    (∀ x : Xm, (Hzm + HΩm) (IXm x : XT m) ∈ TYm) →
    (∀ (x : Xm) (u : X), lowX (IXm x : XT m) = (IX u : XT 1) →
      lowY (Hzm (IXm x : XT m)) = (IY (Zlin (value u)) : YT 1) ∧
      ∃ f : Y, lowY (HΩm (IXm x : XT m)) = (IY f : YT 1) ∧
        (fun p : P => f p) =ᵐ[μ] fun p => ∑' j : ℕ, body j (value u) p) →
    ∃ (T : ℝ) (freeze : P → ℝ),
      0 ≤ T ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze ∧
      (∀ p, 0 ≤ freeze p ∧ freeze p ≤ 1) ∧
      (∀ p, p ∉ endRegion false ∪ endRegion true → freeze p = 1) ∧
      (∀ e, ∀ p ∈ endRegion e, r e p ≤ T → freeze p = 1) ∧
      (∀ e, ∀ p ∈ endRegion e, T+1 ≤ r e p → freeze p = 0) ∧
    let a₀ : ASDAdjoint.CovariantTensor E 1 := fun p => freeze p • a p;
    ∃ (P₀ Pa : X →L[ℝ] Y) (Pam : Xm →L[ℝ] Ym),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a₀ SX₁ TY₁
        (IY.toContinuousLinearMap.comp (P₀.comp IX.symm.toContinuousLinearMap)) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX₁ TY₁
        (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ a SXm TYm
        (IYm.toContinuousLinearMap.comp (Pam.comp IXm.symm.toContinuousLinearMap)) ∧
      ∃ (core : Set X) (corem : Set Xm),
        Dense core ∧ Dense corem ∧
        (∀ x : X, x ∈ core ↔ ∃ f : Y,
          ((IX x : XT 1), (IY f : YT 1)) ∈
            ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ a₀) ∧
        (∀ x : Xm, x ∈ corem ↔ ∃ f : Ym,
          ((IXm x : XT m), (IYm f : YT m)) ∈
            ASDLinearization.CoreGraph E J S.atlas g μ S.reference D m φ a) ∧
      ∃ (Dfreeze : X →L[ℝ] Y) (Omega : ℕ → X →L[ℝ] Y),
        Pa - P₀ = Dfreeze ∧
        (∀ (j : ℕ) (x : X), (fun p : P => Omega j x p) =ᵐ[μ] body j (value x)) ∧
        Summable (fun j : ℕ => ‖Omega j‖) ∧
      let C : X →L[ℝ] Y := Dfreeze + Zlin.comp value + ∑' j : ℕ, Omega j;
      let Q : X →L[ℝ] Y := Pa + Zlin.comp value + ∑' j : ℕ, Omega j;
      Q - P₀ = C ∧ IsCompactOperator (C : X → Y) ∧
      ∃ (Tmh : Xm →L[ℝ] Ym),
        (∀ x : Xm, (IYm (Tmh x) : YT m) =
          (Hzm + HΩm) (IXm x : XT m)) ∧
      let Qm := Pam + Tmh;
      ∃ (q : ℕ) (V : Fin q → Set P)
        (χ : (Fin q ⊕ Bool) → P → ℝ),
      let I := Fin q ⊕ Bool;
        (∀ j : Fin q, IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
        (∀ p : P, (∃ j : Fin q, p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
        (∀ i : I, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧ ∀ p : P, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
        (∀ p : P, ∑ i : I, χ i p ^ 2 = 1) ∧
        (∀ j : Fin q, tsupport (χ (.inl j)) ⊆ V j) ∧
        (∀ e : Bool, tsupport (χ (.inr e)) ⊆ endRegion e) ∧
        (∀ e : Bool, ∀ p ∈ endRegion e, T+2 ≤ r e p →
          χ (.inr e) p = 1 ∧ ∀ i : I, i ≠ .inr e → χ i p = 0) ∧
      let chart : I → Set P := Sum.elim V endRegion;
      ∃ (νloc : ∀ i, Measure (↥(chart i))),
        (∀ i, νloc i = Measure.comap (fun p : ↥(chart i) => p.val) μ) ∧
        (∀ i, MeasurePreserving (fun p : ↥(chart i) => p.val) (νloc i) (μ.restrict (chart i))) ∧
      ∃ (XL YL : I → Type v)
        (gxl : ∀ i, NormedAddCommGroup (XL i)) (gyl : ∀ i, NormedAddCommGroup (YL i)),
      letI : ∀ i, NormedAddCommGroup (XL i) := gxl;
      letI : ∀ i, NormedAddCommGroup (YL i) := gyl;
      ∃ (sxl : ∀ i, NormedSpace ℝ (XL i)) (syl : ∀ i, NormedSpace ℝ (YL i)),
      letI : ∀ i, NormedSpace ℝ (XL i) := sxl;
      letI : ∀ i, NormedSpace ℝ (YL i) := syl;
      ∃ (coreL : ∀ i, Set (XL i))
        (Pᵢ : ∀ i, XL i →L[ℝ] YL i)
        (sIn : ∀ i, X →L[ℝ] XL i) (sOut : ∀ i, XL i →L[ℝ] X)
        (tIn : ∀ i, Y →L[ℝ] YL i) (tOut : ∀ i, YL i →L[ℝ] Y)
        (Aᵢ Bᵢ : ∀ i, YL i →L[ℝ] XL i)
        (readL : ∀ i, XL i →L[ℝ] H) (readN : ∀ i, YL i →L[ℝ] Y)
        (Kcut : I → Set P)
        (Jg : ∀ i, X →L[ℝ] H) (Jh : ∀ i, XL i →L[ℝ] H)
        (Dg : ∀ i, H →L[ℝ] YL i) (Dh : ∀ i, H →L[ℝ] Y),
        (∀ i, Dense (coreL i)) ∧
        (∀ i, MeasurableSet (Kcut i) ∧ IsCompact (closure ((fun p : P => p.val) '' Kcut i))) ∧
        (∀ i x, (fun p : P => Jg i x p) =ᵐ[μ] (Kcut i).indicator (fun p => value x p)) ∧
        (∀ i x, (fun p : P => Jh i x p) =ᵐ[μ] (Kcut i).indicator (fun p => readL i x p)) ∧
        (∀ i x, (fun p : P => readL i (sIn i x) p) =ᵐ[μ] (fun p => χ i p • value x p)) ∧
        (∀ i x, (fun p : P => value (sOut i x) p) =ᵐ[μ] (fun p => χ i p • readL i x p)) ∧
        (∀ i f, (fun p : P => readN i (tIn i f) p) =ᵐ[μ] (fun p => χ i p • f p)) ∧
        (∀ i f, (fun p : P => tOut i f p) =ᵐ[μ] (fun p => χ i p • readN i f p)) ∧
        (∀ i x, x ∈ core → (fun p => value (sOut i (sIn i x)) p) =ᵐ[μ]
          fun p => χ i p ^ 2 • value x p) ∧
        (∀ i f, (fun p => tOut i (tIn i f) p) =ᵐ[μ] fun p => χ i p ^ 2 • f p) ∧
        (∀ i x, x ∈ core → tIn i (P₀ x) = Pᵢ i (sIn i x) - Dg i (Jg i x)) ∧
        (∀ i x, x ∈ coreL i → P₀ (sOut i x) = tOut i (Pᵢ i x) + Dh i (Jh i x)) ∧
        (∀ i, IsCompactOperator (Jg i : X → H) ∧ IsCompactOperator (Jh i : XL i → H)) ∧
        (∀ i, (tIn i).comp P₀ = (Pᵢ i).comp (sIn i) - (Dg i).comp (Jg i) ∧
          P₀.comp (sOut i) = (tOut i).comp (Pᵢ i) + (Dh i).comp (Jh i)) ∧
        (∀ x, ∑ i : I, sOut i (sIn i x) = x) ∧
        (∀ f, ∑ i : I, tOut i (tIn i f) = f) ∧
      let EX := fun i => ContinuousLinearMap.id ℝ (XL i) - (Aᵢ i).comp (Pᵢ i);
      let EY := fun i => ContinuousLinearMap.id ℝ (YL i) - (Pᵢ i).comp (Bᵢ i);
        (∀ j : Fin q, IsCompactOperator (EX (.inl j) : XL (.inl j) → XL (.inl j)) ∧
          IsCompactOperator (EY (.inl j) : YL (.inl j) → YL (.inl j))) ∧
        (∀ e : Bool,
          let LE := KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2 (EndH e);
          ∃ XE : ClosedSubmodule ℝ (LE × LE × LE),
            (∀ v : LE × LE × LE, v ∈ XE.toSubmodule ↔
              KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity.WeakTimeDerivative
                (EndH e) v.1 v.2.1 ∧
              (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (v.1 t, v.2.2 t) ∈ (EndT e).graph)) ∧
            ∃ (ix : XE ≃L[ℝ] XL (.inr e)) (iy : LE ≃L[ℝ] YL (.inr e)),
              ∀ x : XE, let j := (x : LE × LE × LE);
                iy.symm (Pᵢ (.inr e) (ix x)) = σEnd e • j.2.1 + j.2.2 + shiftEnd e • j.1) ∧
        (∀ e : Bool, Aᵢ (.inr e) = Bᵢ (.inr e) ∧
          (Aᵢ (.inr e)).comp (Pᵢ (.inr e)) = ContinuousLinearMap.id ℝ (XL (.inr e)) ∧
          (Pᵢ (.inr e)).comp (Bᵢ (.inr e)) = ContinuousLinearMap.id ℝ (YL (.inr e))) ∧
      let L := ∑ i : I, (sOut i).comp ((Aᵢ i).comp (tIn i));
      let R := ∑ i : I, (sOut i).comp ((Bᵢ i).comp (tIn i));
      let DL := ContinuousLinearMap.id ℝ X - L.comp Q;
      let DR := ContinuousLinearMap.id ℝ Y - Q.comp R;
        DL = (∑ i : I, ((sOut i).comp ((EX i).comp (sIn i)) +
          (sOut i).comp ((Aᵢ i).comp ((Dg i).comp (Jg i))))) - L.comp C ∧
        DR = (∑ i : I, ((tOut i).comp ((EY i).comp (tIn i)) -
          ((Dh i).comp (Jh i)).comp ((Bᵢ i).comp (tIn i)))) - C.comp R ∧
        IsCompactOperator (DL : X → X) ∧ IsCompactOperator (DR : Y → Y) ∧ Q.IsFredholm ∧
      ∃ (Xw Yw : Type v) (gxw : NormedAddCommGroup Xw) (gyw : NormedAddCommGroup Yw),
      letI : NormedAddCommGroup Xw := gxw;
      letI : NormedAddCommGroup Yw := gyw;
      ∃ (sxw : NormedSpace ℝ Xw) (syw : NormedSpace ℝ Yw),
      letI : NormedSpace ℝ Xw := sxw;
      letI : NormedSpace ℝ Yw := syw;
      ∃ (SX : X ≃L[ℝ] Xw) (TY : Y ≃L[ℝ] Yw)
        (readSource : Xw →L[ℝ] H) (readTarget : Yw →L[ℝ] Y),
        (∀ x : X, (fun p => readSource (SX x) p) =ᵐ[μ] fun p => φ p • value x p) ∧
        (∀ f : Y, (fun p => readTarget (TY f) p) =ᵐ[μ] fun p => φ p • f p) ∧
      let Qw := TY.toContinuousLinearMap.comp (Q.comp SX.symm.toContinuousLinearMap);
      let Lw := SX.toContinuousLinearMap.comp (L.comp TY.symm.toContinuousLinearMap);
      let Rw := SX.toContinuousLinearMap.comp (R.comp TY.symm.toContinuousLinearMap);
        ContinuousLinearMap.id ℝ Xw - Lw.comp Qw =
          SX.toContinuousLinearMap.comp (DL.comp SX.symm.toContinuousLinearMap) ∧
        ContinuousLinearMap.id ℝ Yw - Qw.comp Rw =
          TY.toContinuousLinearMap.comp (DR.comp TY.symm.toContinuousLinearMap) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ Xw - Lw.comp Qw : Xw →L[ℝ] Xw) : Xw → Xw) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ Yw - Qw.comp Rw : Yw →L[ℝ] Yw) : Yw → Yw) ∧
        Qw.IsFredholm ∧ Q.index = Qw.index ∧
      ∃ (iX : Xm →L[ℝ] X) (iY : Ym →L[ℝ] Y),
        (∀ x : Xm, (IX (iX x) : XT 1) = lowX (IXm x : XT m)) ∧
        (∀ y : Ym, (IY (iY y) : YT 1) = lowY (IYm y : YT m)) ∧
        Function.Injective iX ∧ Function.Injective iY ∧ DenseRange iY ∧
        iY.comp Qm = Q.comp iX ∧
        (∀ (x : X) (f : Ym), Q x = iY f → ∃ u : Xm, iX u = x)

def LowOnMeasuredFrame : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    ActualSourceFrameReads S → ∀ (A : S.Solution) (hGeom : S.GeometryConditions),
      S.BoundaryIsFlat →
      ∀ (isR : Bool → Prop), isR false → KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
        LowAfterWeight.{u,v} S A hGeom isR

def HighAfterWeight {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (A : S.Solution)
    (hGeom : S.GeometryConditions) (isR : Bool → Prop) : Prop :=
  letI : ∀ e : Bool, Decidable (isR e) := fun _ => Classical.propDecidable _;
  ∀ (hν : 0 < (ν : ℝ)) (zEnd : Bool → Circle) (ηEnd : Bool → ℝ),
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let EndH := fun e : Bool => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ);
  let EndT := fun e : Bool =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK e) hν (zEnd e) (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2;
  let σEnd := ASDGeometry.endTimeSign;
  let shiftEnd := fun e : Bool => if isR e then -(σEnd e) * S.delta e else 0;
  (∀ e : Bool,
    (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
    (∀ u : (EndT e).domain,
      (∀ z : (EndT e).domain, EndT e z = 0 → inner ℝ (u : EndH e) (z : EndH e) = 0) →
      ηEnd e * ‖(u : EndH e)‖ ≤ ‖EndT e u‖) ∧
    (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0) ∧
    (isR e → S.delta e < ηEnd e / 2)) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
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
  let μ := S.measure;
  let g := S.metricData.metric;
  let E := S.bundle;
  let D := S.nativeAdjoint;
  let J := S.adjoint;
  let φ := S.weight;
  let m := S.order;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  let lowX (x : XT m) : XT 1 :=
    WithLp.toLp 2 (fun j : Fin (1 + 1) =>
      x (Fin.castLE (by
        have h := hGeom.order_admissible
        change 1 + 1 ≤ S.order + 1
        omega : 1 + 1 ≤ m + 1) j));
  let lowY (y : YT m) : YT 1 :=
    WithLp.toLp 2
      (WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
        (WithLp.ofLp y).1 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)),
       WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
        (WithLp.ofLp y).2 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)));
  ∀ (a : ASDAdjoint.CovariantTensor E 1),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 (m-1) (fun _ => 1) A.val a →
  ∀ (aHigher : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 m φ aHigher a →
  ∀ (X Xm Ym : Type v)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Xm] [InnerProductSpace ℝ Xm] [CompleteSpace Xm]
    [NormedAddCommGroup Ym] [InnerProductSpace ℝ Ym] [CompleteSpace Ym],
  let F := EuclideanSpace ℝ (Fin 12);
  let N := EuclideanSpace ℝ (Fin 12);
  let H := Lp F 2 μ;
  let Y := Lp N 2 μ;
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  ∀ (D0 : Measure ℝ) (Kbody Kinput : Set P) (move : ℕ → ℝ → P → P)
    (b : ℕ → ℝ → P → F →L[ℝ] N) (Zlin : H →L[ℝ] Y)
    (Hzm HΩm : XT m →L[ℝ] YT m),
    MeasurableSet Kbody → MeasurableSet Kinput →
    IsCompact (closure ((fun p : P => p.val) '' Kbody)) →
    IsCompact (closure ((fun p : P => p.val) '' Kinput)) → IsFiniteMeasure D0 →
    ∀ (wmin wmax : ℝ) (moveBound matrixBound : ℕ → ℝ),
    0 < wmin → 0 < wmax →
    (∀ p ∈ Kbody, wmin ≤ φ p) → (∀ p ∈ Kinput, φ p ≤ wmax) →
    (∀ j, 0 ≤ moveBound j ∧ 0 ≤ matrixBound j) →
    Summable (fun j : ℕ => moveBound j * matrixBound j) →
    (∀ j, Measurable (fun y : ℝ × P => move j y.1 y.2)) →
    (∀ j, AEStronglyMeasurable (fun y : ℝ × P => b j y.1 y.2) (D0.prod μ)) →
    (∀ j t, Measure.map (move j t) (μ.restrict Kbody) ≤
      ENNReal.ofReal ((moveBound j)^2) • μ.restrict Kinput) →
    (∀ j t p, p ∈ Kbody → move j t p ∈ Kinput ∧ ‖b j t p‖ ≤ matrixBound j) →
    ∀ (signedR : P → ℝ) (tailNorm : ℝ → ℝ), Measurable signedR →
    Tendsto tailNorm atTop (𝓝 0) →
    (∀ R : ℝ, 0 < R → ∀ u : H,
      (∀ᵐ p ∂μ, |signedR p| ≤ R → u p = 0) →
      ‖Zlin u‖ ≤ tailNorm R * ‖u‖) →
    (∀ p, 0 < φ p) →
  ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (endRegion e)) →
    (∀ e, ∀ p ∈ endRegion e, signedR p = ASDGeometry.endTimeSign e * r e p) → Disjoint (endRegion false) (endRegion true) →
    (∀ e p, p ∈ endRegion e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
    (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
  ∀ (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
    (SXm : Submodule ℝ (XT m)) (TYm : Submodule ℝ (YT m))
    (IX : X ≃L[ℝ] SX₁) (IY : Y ≃L[ℝ] TY₁)
    (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm)
    (value : X →L[ℝ] H)
    (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    (SXm : Set (XT m)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D m →
    (TYm : Set (YT m)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    Function.Injective value →
    (∀ x : X, (fun p : P => value x p) =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT 1) 0 p) (sourceIndex.symm j)) : F)) →
    (∀ f : Y, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
    let body (j : ℕ) (u : H) (p : P) : N := by
      classical
      exact if p ∈ Kbody then
        ∫ t : ℝ, if move j t p ∈ Kinput then
          (φ (move j t p) / φ p) • b j t p (u (move j t p)) else 0 ∂D0 else 0;
    let restrictX₁ (k : ℕ) (hk : 1 ≤ k) (z : XT k) : XT 1 :=
      WithLp.toLp 2 (fun j : Fin (1 + 1) =>
        z (Fin.castLE (Nat.succ_le_succ hk) j));
    let restrictY₁ (k : ℕ) (y : YT k) : YT 1 :=
      WithLp.toLp 2
        (WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
          (WithLp.ofLp y).1 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (k - 1))) j)),
         WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
          (WithLp.ofLp y).2 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (k - 1))) j)));
    (∀ (k : ℕ) (hk : 1 ≤ k), k < m →
      ∃ SXk : Submodule ℝ (XT k),
        (SXk : Set (XT k)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D k ∧
        ∃ (Zk Ωk : SXk →L[ℝ] YT (k + 1)),
          (∀ z : SXk,
            Zk z ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference D (k + 1) ∧
            Ωk z ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference D (k + 1)) ∧
          (∀ (z : SXk) (u : X), restrictX₁ k hk (z : XT k) = (IX u : XT 1) →
            restrictY₁ (k + 1) (Zk z) = (IY (Zlin (value u)) : YT 1) ∧
            ∃ f : Y, restrictY₁ (k + 1) (Ωk z) = (IY f : YT 1) ∧
              (fun p : P => f p) =ᵐ[μ] fun p => ∑' j : ℕ, body j (value u) p)) →
    (∀ x : Xm, (Hzm + HΩm) (IXm x : XT m) ∈ TYm) →
    (∀ (x : Xm) (u : X), lowX (IXm x : XT m) = (IX u : XT 1) →
      lowY (Hzm (IXm x : XT m)) = (IY (Zlin (value u)) : YT 1) ∧
      ∃ f : Y, lowY (HΩm (IXm x : XT m)) = (IY f : YT 1) ∧
        (fun p : P => f p) =ᵐ[μ] fun p => ∑' j : ℕ, body j (value u) p) →
    ∃ (T : ℝ) (freeze : P → ℝ),
      0 ≤ T ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze ∧
      (∀ p, 0 ≤ freeze p ∧ freeze p ≤ 1) ∧
      (∀ p, p ∉ endRegion false ∪ endRegion true → freeze p = 1) ∧
      (∀ e, ∀ p ∈ endRegion e, r e p ≤ T → freeze p = 1) ∧
      (∀ e, ∀ p ∈ endRegion e, T+1 ≤ r e p → freeze p = 0) ∧
    let a₀ : ASDAdjoint.CovariantTensor E 1 := fun p => freeze p • a p;
    ∃ (P₀ Pa : X →L[ℝ] Y) (Pam : Xm →L[ℝ] Ym),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a₀ SX₁ TY₁
        (IY.toContinuousLinearMap.comp (P₀.comp IX.symm.toContinuousLinearMap)) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX₁ TY₁
        (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ a SXm TYm
        (IYm.toContinuousLinearMap.comp (Pam.comp IXm.symm.toContinuousLinearMap)) ∧
      ∃ (core : Set X) (corem : Set Xm),
        Dense core ∧ Dense corem ∧
        (∀ x : X, x ∈ core ↔ ∃ f : Y,
          ((IX x : XT 1), (IY f : YT 1)) ∈
            ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ a₀) ∧
        (∀ x : Xm, x ∈ corem ↔ ∃ f : Ym,
          ((IXm x : XT m), (IYm f : YT m)) ∈
            ASDLinearization.CoreGraph E J S.atlas g μ S.reference D m φ a) ∧
      ∃ (Dfreeze : X →L[ℝ] Y) (Omega : ℕ → X →L[ℝ] Y),
        Pa - P₀ = Dfreeze ∧
        (∀ (j : ℕ) (x : X), (fun p : P => Omega j x p) =ᵐ[μ] body j (value x)) ∧
        Summable (fun j : ℕ => ‖Omega j‖) ∧
      let C : X →L[ℝ] Y := Dfreeze + Zlin.comp value + ∑' j : ℕ, Omega j;
      let Q : X →L[ℝ] Y := Pa + Zlin.comp value + ∑' j : ℕ, Omega j;
      Q - P₀ = C ∧ IsCompactOperator (C : X → Y) ∧
      ∃ (Tmh : Xm →L[ℝ] Ym),
        (∀ x : Xm, (IYm (Tmh x) : YT m) =
          (Hzm + HΩm) (IXm x : XT m)) ∧
      let Qm := Pam + Tmh;
      ∃ (q : ℕ) (V : Fin q → Set P)
        (χ : (Fin q ⊕ Bool) → P → ℝ),
      let I := Fin q ⊕ Bool;
        (∀ j : Fin q, IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
        (∀ p : P, (∃ j : Fin q, p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
        (∀ i : I, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧ ∀ p : P, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
        (∀ p : P, ∑ i : I, χ i p ^ 2 = 1) ∧
        (∀ j : Fin q, tsupport (χ (.inl j)) ⊆ V j) ∧
        (∀ e : Bool, tsupport (χ (.inr e)) ⊆ endRegion e) ∧
        (∀ e : Bool, ∀ p ∈ endRegion e, T+2 ≤ r e p →
          χ (.inr e) p = 1 ∧ ∀ i : I, i ≠ .inr e → χ i p = 0) ∧
      let chart : I → Set P := Sum.elim V endRegion;
      ∃ (νloc : ∀ i, Measure (↥(chart i))),
        (∀ i, νloc i = Measure.comap (fun p : ↥(chart i) => p.val) μ) ∧
        (∀ i, MeasurePreserving (fun p : ↥(chart i) => p.val) (νloc i) (μ.restrict (chart i))) ∧
      ∃ (XL YL : I → Type v)
        (gxl : ∀ i, NormedAddCommGroup (XL i)) (gyl : ∀ i, NormedAddCommGroup (YL i)),
      letI : ∀ i, NormedAddCommGroup (XL i) := gxl;
      letI : ∀ i, NormedAddCommGroup (YL i) := gyl;
      ∃ (sxl : ∀ i, NormedSpace ℝ (XL i)) (syl : ∀ i, NormedSpace ℝ (YL i)),
      letI : ∀ i, NormedSpace ℝ (XL i) := sxl;
      letI : ∀ i, NormedSpace ℝ (YL i) := syl;
      ∃ (coreL : ∀ i, Set (XL i))
        (Pᵢ : ∀ i, XL i →L[ℝ] YL i)
        (sIn : ∀ i, X →L[ℝ] XL i) (sOut : ∀ i, XL i →L[ℝ] X)
        (tIn : ∀ i, Y →L[ℝ] YL i) (tOut : ∀ i, YL i →L[ℝ] Y)
        (Aᵢ Bᵢ : ∀ i, YL i →L[ℝ] XL i)
        (readL : ∀ i, XL i →L[ℝ] H) (readN : ∀ i, YL i →L[ℝ] Y)
        (Kcut : I → Set P)
        (Jg : ∀ i, X →L[ℝ] H) (Jh : ∀ i, XL i →L[ℝ] H)
        (Dg : ∀ i, H →L[ℝ] YL i) (Dh : ∀ i, H →L[ℝ] Y),
        (∀ i, Dense (coreL i)) ∧
        (∀ i, MeasurableSet (Kcut i) ∧ IsCompact (closure ((fun p : P => p.val) '' Kcut i))) ∧
        (∀ i x, (fun p : P => Jg i x p) =ᵐ[μ] (Kcut i).indicator (fun p => value x p)) ∧
        (∀ i x, (fun p : P => Jh i x p) =ᵐ[μ] (Kcut i).indicator (fun p => readL i x p)) ∧
        (∀ i x, (fun p : P => readL i (sIn i x) p) =ᵐ[μ] (fun p => χ i p • value x p)) ∧
        (∀ i x, (fun p : P => value (sOut i x) p) =ᵐ[μ] (fun p => χ i p • readL i x p)) ∧
        (∀ i f, (fun p : P => readN i (tIn i f) p) =ᵐ[μ] (fun p => χ i p • f p)) ∧
        (∀ i f, (fun p : P => tOut i f p) =ᵐ[μ] (fun p => χ i p • readN i f p)) ∧
        (∀ i x, x ∈ core → (fun p => value (sOut i (sIn i x)) p) =ᵐ[μ]
          fun p => χ i p ^ 2 • value x p) ∧
        (∀ i f, (fun p => tOut i (tIn i f) p) =ᵐ[μ] fun p => χ i p ^ 2 • f p) ∧
        (∀ i x, x ∈ core → tIn i (P₀ x) = Pᵢ i (sIn i x) - Dg i (Jg i x)) ∧
        (∀ i x, x ∈ coreL i → P₀ (sOut i x) = tOut i (Pᵢ i x) + Dh i (Jh i x)) ∧
        (∀ i, IsCompactOperator (Jg i : X → H) ∧ IsCompactOperator (Jh i : XL i → H)) ∧
        (∀ i, (tIn i).comp P₀ = (Pᵢ i).comp (sIn i) - (Dg i).comp (Jg i) ∧
          P₀.comp (sOut i) = (tOut i).comp (Pᵢ i) + (Dh i).comp (Jh i)) ∧
        (∀ x, ∑ i : I, sOut i (sIn i x) = x) ∧
        (∀ f, ∑ i : I, tOut i (tIn i f) = f) ∧
      let EX := fun i => ContinuousLinearMap.id ℝ (XL i) - (Aᵢ i).comp (Pᵢ i);
      let EY := fun i => ContinuousLinearMap.id ℝ (YL i) - (Pᵢ i).comp (Bᵢ i);
        (∀ j : Fin q, IsCompactOperator (EX (.inl j) : XL (.inl j) → XL (.inl j)) ∧
          IsCompactOperator (EY (.inl j) : YL (.inl j) → YL (.inl j))) ∧
        (∀ e : Bool,
          let LE := KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2 (EndH e);
          ∃ XE : ClosedSubmodule ℝ (LE × LE × LE),
            (∀ v : LE × LE × LE, v ∈ XE.toSubmodule ↔
              KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity.WeakTimeDerivative
                (EndH e) v.1 v.2.1 ∧
              (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (v.1 t, v.2.2 t) ∈ (EndT e).graph)) ∧
            ∃ (ix : XE ≃L[ℝ] XL (.inr e)) (iy : LE ≃L[ℝ] YL (.inr e)),
              ∀ x : XE, let j := (x : LE × LE × LE);
                iy.symm (Pᵢ (.inr e) (ix x)) = σEnd e • j.2.1 + j.2.2 + shiftEnd e • j.1) ∧
        (∀ e : Bool, Aᵢ (.inr e) = Bᵢ (.inr e) ∧
          (Aᵢ (.inr e)).comp (Pᵢ (.inr e)) = ContinuousLinearMap.id ℝ (XL (.inr e)) ∧
          (Pᵢ (.inr e)).comp (Bᵢ (.inr e)) = ContinuousLinearMap.id ℝ (YL (.inr e))) ∧
      let L := ∑ i : I, (sOut i).comp ((Aᵢ i).comp (tIn i));
      let R := ∑ i : I, (sOut i).comp ((Bᵢ i).comp (tIn i));
      let DL := ContinuousLinearMap.id ℝ X - L.comp Q;
      let DR := ContinuousLinearMap.id ℝ Y - Q.comp R;
        DL = (∑ i : I, ((sOut i).comp ((EX i).comp (sIn i)) +
          (sOut i).comp ((Aᵢ i).comp ((Dg i).comp (Jg i))))) - L.comp C ∧
        DR = (∑ i : I, ((tOut i).comp ((EY i).comp (tIn i)) -
          ((Dh i).comp (Jh i)).comp ((Bᵢ i).comp (tIn i)))) - C.comp R ∧
        IsCompactOperator (DL : X → X) ∧ IsCompactOperator (DR : Y → Y) ∧ Q.IsFredholm ∧
      ∃ (Xw Yw : Type v) (gxw : NormedAddCommGroup Xw) (gyw : NormedAddCommGroup Yw),
      letI : NormedAddCommGroup Xw := gxw;
      letI : NormedAddCommGroup Yw := gyw;
      ∃ (sxw : NormedSpace ℝ Xw) (syw : NormedSpace ℝ Yw),
      letI : NormedSpace ℝ Xw := sxw;
      letI : NormedSpace ℝ Yw := syw;
      ∃ (SX : X ≃L[ℝ] Xw) (TY : Y ≃L[ℝ] Yw)
        (readSource : Xw →L[ℝ] H) (readTarget : Yw →L[ℝ] Y),
        (∀ x : X, (fun p => readSource (SX x) p) =ᵐ[μ] fun p => φ p • value x p) ∧
        (∀ f : Y, (fun p => readTarget (TY f) p) =ᵐ[μ] fun p => φ p • f p) ∧
      let Qw := TY.toContinuousLinearMap.comp (Q.comp SX.symm.toContinuousLinearMap);
      let Lw := SX.toContinuousLinearMap.comp (L.comp TY.symm.toContinuousLinearMap);
      let Rw := SX.toContinuousLinearMap.comp (R.comp TY.symm.toContinuousLinearMap);
        ContinuousLinearMap.id ℝ Xw - Lw.comp Qw =
          SX.toContinuousLinearMap.comp (DL.comp SX.symm.toContinuousLinearMap) ∧
        ContinuousLinearMap.id ℝ Yw - Qw.comp Rw =
          TY.toContinuousLinearMap.comp (DR.comp TY.symm.toContinuousLinearMap) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ Xw - Lw.comp Qw : Xw →L[ℝ] Xw) : Xw → Xw) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ Yw - Qw.comp Rw : Yw →L[ℝ] Yw) : Yw → Yw) ∧
        Qw.IsFredholm ∧ Q.index = Qw.index ∧
      ∃ (iX : Xm →L[ℝ] X) (iY : Ym →L[ℝ] Y),
        (∀ x : Xm, (IX (iX x) : XT 1) = lowX (IXm x : XT m)) ∧
        (∀ y : Ym, (IY (iY y) : YT 1) = lowY (IYm y : YT m)) ∧
        Function.Injective iX ∧ Function.Injective iY ∧ DenseRange iY ∧
        iY.comp Qm = Q.comp iX ∧
        (∀ (x : X) (f : Ym), Q x = iY f → ∃ u : Xm, iX u = x) ∧
        (Qm.ker.map iX.toLinearMap = Q.ker) ∧
        (Qm.range = Q.range.comap iY.toLinearMap) ∧
        Qm.IsFredholm ∧ Qm.index = Q.index ∧
        ∃ Jker : Qm.ker ≃L[ℝ] Q.ker, ∀ a : Qm.ker, (Jker a : X) = iX (a : Xm)

def HighOnMeasuredFrame : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    ActualSourceFrameReads S → ∀ (A : S.Solution) (hGeom : S.GeometryConditions),
      S.BoundaryIsFlat →
      ∀ (isR : Bool → Prop), isR false → KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
        HighAfterWeight.{u,v} S A hGeom isR

theorem actual_v003_call_uses_the_selected_weighted_source
    (hLow : LowOnMeasuredFrame.{u,v}) (hHigh : HighOnMeasuredFrame.{u,v})
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (R : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads R)
    (δ : Bool → ℝ) (φ : ASDGeometry.Complement R.completion → ℝ) :
    let T := withWeight R δ φ
    ∀ (hGeometry : T.GeometryConditions), T.BoundaryIsFlat →
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions T (fun _ => True) →
      ∀ A : T.Solution, LowAfterWeight.{u,v} T A hGeometry (fun _ => True) ∧
        HighAfterWeight.{u,v} T A hGeometry (fun _ => True) := by
  intro T hGeometry hFlat hRegular A
  have hT : ActualSourceFrameReads T := hFrame
  exact ⟨hLow T hT A hGeometry hFlat (fun _ => True) True.intro hRegular,
    hHigh T hT A hGeometry hFlat (fun _ => True) True.intro hRegular⟩

#print axioms actual_v003_call_uses_the_selected_weighted_source


theorem the_selected_source_calls_both_regular_v003_outputs
    (hLow : LowOnMeasuredFrame.{u,v}) (hHigh : HighOnMeasuredFrame.{u,v}) :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S →
      AbelianBoundary S →
      ∃ R : ASDSetup.Raw.{u} disk ν omega,
        R.GeometryConditions ∧ ASDNormalConventions.PositiveNormalConvention R ∧
        R.boundary = S.boundary ∧ R.order = S.order ∧ R.measure = S.measure ∧
        R.completion.ambientCharts.atlas = S.completion.ambientCharts.atlas ∧
        AbelianBoundary R ∧ ActualSourceFrameReads R ∧
        ∀ (δ : Bool → ℝ) (φ : ASDGeometry.Complement R.completion → ℝ),
          let T := withWeight R δ φ
          KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
            T (fun _ => True) →
          ∃ hTGeometry : T.GeometryConditions,
            T.BoundaryIsFlat ∧ ActualSourceFrameReads T ∧
            ∀ A : T.Solution,
              LowAfterWeight.{u,v} T A hTGeometry (fun _ => True) ∧
              HighAfterWeight.{u,v} T A hTGeometry (fun _ => True) := by
  intro K disk ν omega S hGeometry hNormal hAbelian
  obtain ⟨R, hFiber, hNeighborhood, hAdjoint, hGeometryR, hNormalR, hBoundary, hOrder,
    hWeightOriginal, hDeltaOriginal, hMeasure, hCutoff, hAtlas, hSurface, hOrientation,
    hAmbientOrientation, hNormalCharts, hSurfaceMetrics, hNormalConnections, hProjection,
    hAmbientReference, hReference, hAngular, hMetric, hLocalLift, hFrames, hFlat, hReweight⟩ :=
    the_selected_original_source_uses_its_actual_borel_frames S hGeometry hNormal
  have hAbelianR : AbelianBoundary R := by
    unfold AbelianBoundary at hAbelian ⊢
    rw [hBoundary]
    exact hAbelian
  refine ⟨R, hGeometryR, hNormalR, hBoundary, hOrder, hMeasure, hAtlas, hAbelianR, hFrames, ?_⟩
  intro δ φ T hRegular
  obtain ⟨hFramesT, _, _, hGeometryT, hFlatT, _⟩ := hReweight δ φ
  have hTGeometry : T.GeometryConditions := hGeometryT.mpr hGeometryR
  have hTFlat : T.BoundaryIsFlat := hFlatT.mpr (hFlat (fun side => (hAbelian side).1))
  exact ⟨hTGeometry, hTFlat, hFramesT,
    actual_v003_call_uses_the_selected_weighted_source hLow hHigh R hFrames δ φ hTGeometry
      hTFlat hRegular⟩

#print axioms the_selected_source_calls_both_regular_v003_outputs

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSourceRegularCaller
