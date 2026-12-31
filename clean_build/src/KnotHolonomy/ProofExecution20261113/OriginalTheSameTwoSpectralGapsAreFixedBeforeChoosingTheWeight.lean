import KnotHolonomy.ProofExecution20261113.OriginalTheSplitDirectionAndTheScalarRowReadExactlyThisAxis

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

open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDSelectedSourceUsesItsActualFrames
open scoped Bundle

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameTwoSpectralGapsAreFixedBeforeChoosingTheWeight

universe u

private theorem smaller_coefficient {δ c C : ℝ} (hc : 0 < c)
    (hle : c ≤ C) (h : 8 * δ * C < 1) : 8 * δ * c < 1 := by
  rcases le_or_gt δ 0 with hd | hd
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hd) hc.le) zero_lt_one
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by positivity)) h

private theorem half_gap {δ η C : ℝ} (hη : 0 < η)
    (hle : η⁻¹ ≤ C) (h : 8 * δ * C < 1) : δ < η / 2 := by
  have hsmall := smaller_coefficient (inv_pos.mpr hη) hle h
  have hbound := (mul_inv_lt_iff₀ hη).mp hsmall
  linarith

theorem the_same_two_spectral_gaps_are_fixed_before_choosing_the_weight :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  ∀ hν : 0 < (ν : ℝ), (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  let isR : Bool → Prop := fun _ => True;
  ∀ (zEnd : Bool → Circle) (ηEnd : Bool → ℝ),
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let EndH := fun e : Bool => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ);
  let EndT := fun e : Bool =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK e) hν (zEnd e) (S₀.boundary e).val (S₀.boundary e).property.1 (S₀.boundary e).property.2;
  (∀ e : Bool,
    (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
    (∀ u : (EndT e).domain,
      (∀ z : (EndT e).domain, EndT e z = 0 → inner ℝ (u : EndH e) (z : EndH e) = 0) →
      ηEnd e * ‖(u : EndH e)‖ ≤ ‖EndT e u‖) ∧
    (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0)) →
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
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  Measured S →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let k := S.order+1;
  let h := S.order-1;
  let Xall : (p n : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p n) :=
    originalNativeSobolevSubmodule S;
  let hXall : ∀ p n, (Xall p n : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S;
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
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  ActualSourceFrameReads S →
  ∀ a : S.Solution,
  ASDLinearization.RepresentsBackground E J S.atlas g μ S.reference Dref S.order a.val β →
  ∀ TYm : Submodule ℝ (ASDLinearization.TargetSpace μ S.order),
    (TYm : Set (ASDLinearization.TargetSpace μ S.order)) =
      ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref S.order →
    (∀ side : Bool, ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    ∀ (U : ASDConfiguration.SmoothSU2Connection E)
      (Line : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
      (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    U.val.val = ASDAdjoint.addToConnection E S.reference.val.val β →
    ∀ (j₀ : ∀ q : P, ASDAdjoint.Fiber E q) (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j₀ q) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    (∀ q (X : Tan q), β q ![X] = α q X • j₀ q) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  let D := S.nativeAdjoint;
  let m := S.order;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  let lowX (x : XT m) : XT 1 :=
    WithLp.toLp 2 (fun j : Fin (1 + 1) =>
      x (Fin.castLE (by
        have h := hGeom.order_admissible
        change 1 + 1 ≤ S.order + 1
        omega : 1 + 1 ≤ m + 1) j));
  let F := EuclideanSpace ℝ (Fin 12);
  let N := EuclideanSpace ℝ (Fin 12);
  let H := Lp F 2 μ;
  let Yread := Lp N 2 μ;
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  ∀ (signedR : P → ℝ), Measurable signedR →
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
  let SXm := originalNativeSobolevSubmodule S 1 m;
  ∀ (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
    (IY : Yread ≃L[ℝ] TY₁)
    (value : SX₁ →L[ℝ] H)
    (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    Function.Injective value →
    (∀ x : SX₁, (fun p : P => value x p) =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (fun j : Fin 12 => ((x : XT 1) 0 p) (sourceIndex.symm j)) : F)) →
    (∀ f : Yread, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
  ∀ (_q₀ : P) (Pref : SX₁ →L[ℝ] TY₁),
    ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ 0 SX₁ TY₁ Pref →
  ∀ Yplus : Submodule ℝ (YT (m+1)),
    (Yplus : Set (YT (m+1))) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D (m+1) →
    (let H := S.endGeometry
     letI := H.fiberBundle
     letI := H.vectorBundle
     let F := ASDWeightedGauge.EndModel
     let VE := ASDWeightedGauge.EndFiber E
     ∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
       (fun q => ((trivializationAt F VE q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt F VE a).symmL ℝ q))) →
  (∀ᵐ q ∂μ,
    ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 (S.order-1) a.val q =
      φ q • ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH q) ∧
  ∃ j : T,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) ∧
    (∀ q, j q 0 = j₀ q) ∧ CovariantSobolev.SmoothTensor ad j ∧
    (∀ᵐ q ∂μ, ∀ v : Tan q, Dref.val (fun p => j p 0) q v = 0) ∧
    (∀ᵐ q ∂μ, ‖j q 0‖ = 1) ∧
    (∀ q (v : Fin 1 → Tan q), β q v = α q (v 0) • j q 0) ∧
  ∃ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) ∧
  let U := Xs k;
  let V := Xs h;
  let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1);
  (∀ q : P, 0 < φ q) ∧
  ∃ incl : Ah → S.Configuration, Continuous incl ∧ Function.Injective incl ∧ read (incl 0) β ∧
    (∀ (x : Ah) (v : Tensor 1), PhysOne x v → read (incl x) (fun q => β q + φ q • v q)) ∧
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint S.reference D S.nativeEnd (fun _ => 1)
    let central := ASDWeightedGauge.IsCentral E S.endGeometry S.atlas g μ m S.reference S.nativeEnd
    ∃ (Pa : SX₁ →L[ℝ] TY₁) (T : SXm →L[ℝ] TYm)
      (Aall : TYm →L[ℝ] Yread) (B : SXm →L[ℝ] SXm →L[ℝ] TYm),
      (ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ β SX₁ TY₁ Pa ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ β SXm TYm T ∧
      (∀ y : TYm, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) ∧
          (∀ (p z : SXm) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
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
                F ![x,w] = φ q • (u - v)) ∧
          Function.Injective Aall ∧
          (∀ x z, B x z = B z x) ∧
      let Q₀ := IY.symm.toContinuousLinearMap.comp Pa;
      Q₀.IsFredholm ∧ T.range = Q₀.range.comap Aall.toLinearMap ∧
      T.IsFredholm ∧ T.index = Q₀.index ∧
      S.IndexRelation a.val Q₀.index ∧
      (∀ u : S.Configuration, S.IndexRelation u 1 → Q₀.index = 1 ∧ T.index = 1) ∧
      (∀ y : TYm, y ∈ T.range ↔
        ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (πTest : Yread →L[ℝ] W),
          (∀ x, πTest (Q₀ x) = 0) → πTest (Aall y) = 0) ∧
      ∃ iX : SXm →L[ℝ] SX₁,
        (∀ x : SXm, (iX x : XT 1) = lowX (x : XT m)) ∧
        Function.Injective iX ∧ T.ker.map iX.toLinearMap = Q₀.ker ∧
        DenseRange Aall ∧ Aall.comp T = Q₀.comp iX) ∧
    ∃ (δ : ℂ → S.Gauge) (ρ : ℂ → SXm →L[ℝ] SXm),
      Continuous (fun p : Circle × SXm => ρ p.1 p.2) ∧
      (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) ∧
      (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) ∧
      inter (δ w) a.val a.val ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ x, inter (δ w) (incl x) (incl (ρ w x)))) ∧
      let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
      ‖w₀‖ = 1 ∧
      let R₁ := ρ w₀
      (∀ x, S.Equivalent (incl x) (incl (R₁ x))) ∧
      (∀ (x : SXm) (D D' : ASDAdjoint.CovariantTensor E 1), PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v : Tan q,
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          let x := D q ![v]
          let z := D' q ![v]
          ∀ t : S.bundle.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (j q 0) t)) +
              (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))) ∧
      let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ SXm - R₁.comp R₁)
      let J₁ := R₁.comp P₁
      (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
      (∀ x, R₁ (R₁ x) = x → R₁ x = x) ∧
      (∀ x, P₁ (P₁ x) = P₁ x) ∧
      (∀ x, P₁ (J₁ x) = J₁ x) ∧
      (∀ x, J₁ (P₁ x) = J₁ x) ∧
      (∀ x, J₁ (J₁ x) = -P₁ x) ∧
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
        ρ w x = x - P₁ x + (w*w).re • P₁ x + (w*w).im • J₁ x) ∧
      (∀ (x : SXm) (T : ASDAdjoint.CovariantTensor E 1), PhysOne x T →
        (P₁ x = 0 ↔ ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (j q 0)
            (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
          ASDAdjoint.AdjointFiber.toEnd _ (T q ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s))) ∧
      (∀ x, P₁ x = 0 ↔ ∀ w : ℂ, ‖w‖ = 1 → ρ w x = x) ∧
      (∀ x, P₁ x = 0 → T x = 0 → x = 0) ∧
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
        (WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 0) ad g q ASDDomains.coefficientBasis (a q),
           CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 2) ad g q ASDDomains.coefficientBasis
            ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
              NativePointRows)
      let read := fun (y : TYm) (q : P) => targetFrame q ((Aall y) q)
      let test := fun x : SXm => ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
        (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
        read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
        rot q (a q 0) (a' q 0) ∧
        ∀ v w, rot q (F ![v,w]) (F' ![v,w]);
      (∀ x, test x) ∧
      ∃ (Λ : V →L[ℝ] ℝ) (fJ : V), 0 < Λ fJ ∧
      ∃ (Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
        (dA : (U × ℝ) →L[ℝ] Ah) (gauge : Ah →L[ℝ] ↥Λ.ker),
        gauge.comp dA = Ehigh.toContinuousLinearMap ∧
      ∃ f : TYm, f.val = WithLp.toLp 2 (fJ.val, 0) ∧
        (∀ᵐ q ∂μ, ∃ (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
          read f q = pair q a F ∧ rot q (a q 0) (a q 0) ∧
          ∀ v w, rot q (F ![v,w]) (F ![v,w])) ∧
          ∀ q : TYm →L[ℝ] V, (∀ y : TYm, (q y).val = (WithLp.ofLp y.val).1) →
          let ell := Λ.toLinearMap.comp q.toLinearMap;
          (∀ x, ell (T x) = 0) ∧ 0 < ell f ∧
          (∀ w, q (T (dA w)) = -(Ehigh w).val) ∧
          ∀ v : V, Λ v = 0 ↔ ∃ x, q (T x) = v := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he hω hu hflat₀ hcollar
    isR zEnd ηEnd EndK EndH EndT hFixed
  refine Exists.elim (OriginalTheSplitDirectionAndTheScalarRowReadExactlyThisAxis.the_split_direction_and_the_scalar_row_read_exactly_this_axis.{u}
    S₀ ell z₀ hν he hω hu hflat₀ hcollar) ?_
  intro C₀ hCP
  refine Exists.elim hCP ?_
  intro M hBoth
  let C := max C₀ (max (ηEnd true)⁻¹ (ηEnd false)⁻¹)
  have hle : C₀ ≤ C := le_max_left _ _
  have hinv : ∀ side, (ηEnd side)⁻¹ ≤ C := by
    intro side
    cases side with
    | false => exact (le_max_right _ _).trans (le_max_right _ _)
    | true => exact (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C,M,hBoth.1.trans_le hle,hBoth.2.1,?_⟩
  intro S hs hgap hsmall G P
  have hgap₀ : ∀ side, 8 * S.delta side * C₀ < 1 :=
    fun side => smaller_coefficient hBoth.1 hle (hgap side)
  let operatorAt := fun (B : ASDReference.BoundaryConnections (K := K)) (side : Bool) =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK side) hν (zEnd side) (B side).val (B side).property.1 (B side).property.2
  let packet := fun (B : ASDReference.BoundaryConnections (K := K)) =>
    let T := operatorAt B
    ∀ side : Bool, (T side).adjoint = T side ∧ 0 < ηEnd side ∧
      (∀ u : (T side).domain,
        (∀ z : (T side).domain, T side z = 0 → inner ℝ (u : EndH side) (z : EndH side) = 0) →
        ηEnd side * ‖(u : EndH side)‖ ≤ ‖T side u‖) ∧
      (isR side ↔ ∃ z : (T side).domain, T side z = 0 ∧ (z : EndH side) ≠ 0)
  have hsame : packet S.boundary := by
    rw [hs]
    exact hFixed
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
    T coef φ Core coreJet hWeight k h Xall hXall
    Xs X Y Ah Tensor enc PhysOne zeroY β A DA aH hAWeighted
    hFrame a hRep TYm hTYm hAb U Line e pr hN hpar hA j₀ α hj₀ hβ Δ L hL
  refine hBoth.2.2 S hs hgap₀ hsmall hS hMeas hWeight
    β DA aH hAWeighted hFrame a hRep TYm hTYm hAb U Line e hN hpar hA j₀ α hj₀ hβ L hL
    zEnd ηEnd ?_
  intro side
  have hside := hsame side
  exact ⟨hside.1, hside.2.1, hside.2.2.1, hside.2.2.2,
    fun _ => half_gap hside.2.1 (hinv side) (hgap side)⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  ∀ hν : 0 < (ν : ℝ), (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  let isR : Bool → Prop := fun _ => True;
  ∀ (zEnd : Bool → Circle) (ηEnd : Bool → ℝ),
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let EndH := fun e : Bool => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ);
  let EndT := fun e : Bool =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK e) hν (zEnd e) (S₀.boundary e).val (S₀.boundary e).property.1 (S₀.boundary e).property.2;
  (∀ e : Bool,
    (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
    (∀ u : (EndT e).domain,
      (∀ z : (EndT e).domain, EndT e z = 0 → inner ℝ (u : EndH e) (z : EndH e) = 0) →
      ηEnd e * ‖(u : EndH e)‖ ≤ ‖EndT e u‖) ∧
    (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0)) →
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
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  Measured S →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let k := S.order+1;
  let h := S.order-1;
  let Xall : (p n : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p n) :=
    originalNativeSobolevSubmodule S;
  let hXall : ∀ p n, (Xall p n : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S;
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
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  ActualSourceFrameReads S →
  ∀ a : S.Solution,
  ASDLinearization.RepresentsBackground E J S.atlas g μ S.reference Dref S.order a.val β →
  ∀ TYm : Submodule ℝ (ASDLinearization.TargetSpace μ S.order),
    (TYm : Set (ASDLinearization.TargetSpace μ S.order)) =
      ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref S.order →
    (∀ side : Bool, ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    ∀ (U : ASDConfiguration.SmoothSU2Connection E)
      (Line : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
      (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    U.val.val = ASDAdjoint.addToConnection E S.reference.val.val β →
    ∀ (j₀ : ∀ q : P, ASDAdjoint.Fiber E q) (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j₀ q) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    (∀ q (X : Tan q), β q ![X] = α q X • j₀ q) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  let D := S.nativeAdjoint;
  let m := S.order;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  let lowX (x : XT m) : XT 1 :=
    WithLp.toLp 2 (fun j : Fin (1 + 1) =>
      x (Fin.castLE (by
        have h := hGeom.order_admissible
        change 1 + 1 ≤ S.order + 1
        omega : 1 + 1 ≤ m + 1) j));
  let F := EuclideanSpace ℝ (Fin 12);
  let N := EuclideanSpace ℝ (Fin 12);
  let H := Lp F 2 μ;
  let Yread := Lp N 2 μ;
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  ∀ (signedR : P → ℝ), Measurable signedR →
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
  let SXm := originalNativeSobolevSubmodule S 1 m;
  ∀ (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
    (IY : Yread ≃L[ℝ] TY₁)
    (value : SX₁ →L[ℝ] H)
    (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    Function.Injective value →
    (∀ x : SX₁, (fun p : P => value x p) =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (fun j : Fin 12 => ((x : XT 1) 0 p) (sourceIndex.symm j)) : F)) →
    (∀ f : Yread, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
  ∀ (_q₀ : P) (Pref : SX₁ →L[ℝ] TY₁),
    ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ 0 SX₁ TY₁ Pref →
  ∀ Yplus : Submodule ℝ (YT (m+1)),
    (Yplus : Set (YT (m+1))) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D (m+1) →
    (let H := S.endGeometry
     letI := H.fiberBundle
     letI := H.vectorBundle
     let F := ASDWeightedGauge.EndModel
     let VE := ASDWeightedGauge.EndFiber E
     ∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
       (fun q => ((trivializationAt F VE q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt F VE a).symmL ℝ q))) →
  (∀ᵐ q ∂μ,
    ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 (S.order-1) a.val q =
      φ q • ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH q) ∧
  ∃ j : T,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) ∧
    (∀ q, j q 0 = j₀ q) ∧ CovariantSobolev.SmoothTensor ad j ∧
    (∀ᵐ q ∂μ, ∀ v : Tan q, Dref.val (fun p => j p 0) q v = 0) ∧
    (∀ᵐ q ∂μ, ‖j q 0‖ = 1) ∧
    (∀ q (v : Fin 1 → Tan q), β q v = α q (v 0) • j q 0) ∧
  ∃ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) ∧
  let U := Xs k;
  let V := Xs h;
  let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1);
  (∀ q : P, 0 < φ q) ∧
  ∃ incl : Ah → S.Configuration, Continuous incl ∧ Function.Injective incl ∧ read (incl 0) β ∧
    (∀ (x : Ah) (v : Tensor 1), PhysOne x v → read (incl x) (fun q => β q + φ q • v q)) ∧
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint S.reference D S.nativeEnd (fun _ => 1)
    let central := ASDWeightedGauge.IsCentral E S.endGeometry S.atlas g μ m S.reference S.nativeEnd
    ∃ (Pa : SX₁ →L[ℝ] TY₁) (T : SXm →L[ℝ] TYm)
      (Aall : TYm →L[ℝ] Yread) (B : SXm →L[ℝ] SXm →L[ℝ] TYm),
      (ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ β SX₁ TY₁ Pa ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ β SXm TYm T ∧
      (∀ y : TYm, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) ∧
          (∀ (p z : SXm) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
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
                F ![x,w] = φ q • (u - v)) ∧
          Function.Injective Aall ∧
          (∀ x z, B x z = B z x) ∧
      let Q₀ := IY.symm.toContinuousLinearMap.comp Pa;
      Q₀.IsFredholm ∧ T.range = Q₀.range.comap Aall.toLinearMap ∧
      T.IsFredholm ∧ T.index = Q₀.index ∧
      S.IndexRelation a.val Q₀.index ∧
      (∀ u : S.Configuration, S.IndexRelation u 1 → Q₀.index = 1 ∧ T.index = 1) ∧
      (∀ y : TYm, y ∈ T.range ↔
        ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (πTest : Yread →L[ℝ] W),
          (∀ x, πTest (Q₀ x) = 0) → πTest (Aall y) = 0) ∧
      ∃ iX : SXm →L[ℝ] SX₁,
        (∀ x : SXm, (iX x : XT 1) = lowX (x : XT m)) ∧
        Function.Injective iX ∧ T.ker.map iX.toLinearMap = Q₀.ker ∧
        DenseRange Aall ∧ Aall.comp T = Q₀.comp iX) ∧
    ∃ (δ : ℂ → S.Gauge) (ρ : ℂ → SXm →L[ℝ] SXm),
      Continuous (fun p : Circle × SXm => ρ p.1 p.2) ∧
      (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) ∧
      (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) ∧
      inter (δ w) a.val a.val ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ x, inter (δ w) (incl x) (incl (ρ w x)))) ∧
      let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
      ‖w₀‖ = 1 ∧
      let R₁ := ρ w₀
      (∀ x, S.Equivalent (incl x) (incl (R₁ x))) ∧
      (∀ (x : SXm) (D D' : ASDAdjoint.CovariantTensor E 1), PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v : Tan q,
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          let x := D q ![v]
          let z := D' q ![v]
          ∀ t : S.bundle.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (j q 0) t)) +
              (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))) ∧
      let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ SXm - R₁.comp R₁)
      let J₁ := R₁.comp P₁
      (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
      (∀ x, R₁ (R₁ x) = x → R₁ x = x) ∧
      (∀ x, P₁ (P₁ x) = P₁ x) ∧
      (∀ x, P₁ (J₁ x) = J₁ x) ∧
      (∀ x, J₁ (P₁ x) = J₁ x) ∧
      (∀ x, J₁ (J₁ x) = -P₁ x) ∧
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
        ρ w x = x - P₁ x + (w*w).re • P₁ x + (w*w).im • J₁ x) ∧
      (∀ (x : SXm) (T : ASDAdjoint.CovariantTensor E 1), PhysOne x T →
        (P₁ x = 0 ↔ ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (j q 0)
            (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
          ASDAdjoint.AdjointFiber.toEnd _ (T q ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s))) ∧
      (∀ x, P₁ x = 0 ↔ ∀ w : ℂ, ‖w‖ = 1 → ρ w x = x) ∧
      (∀ x, P₁ x = 0 → T x = 0 → x = 0) ∧
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
        (WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 0) ad g q ASDDomains.coefficientBasis (a q),
           CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 2) ad g q ASDDomains.coefficientBasis
            ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
              NativePointRows)
      let read := fun (y : TYm) (q : P) => targetFrame q ((Aall y) q)
      let test := fun x : SXm => ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
        (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
        read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
        rot q (a q 0) (a' q 0) ∧
        ∀ v w, rot q (F ![v,w]) (F' ![v,w]);
      (∀ x, test x) ∧
      ∃ (Λ : V →L[ℝ] ℝ) (fJ : V), 0 < Λ fJ ∧
      ∃ (Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
        (dA : (U × ℝ) →L[ℝ] Ah) (gauge : Ah →L[ℝ] ↥Λ.ker),
        gauge.comp dA = Ehigh.toContinuousLinearMap ∧
      ∃ f : TYm, f.val = WithLp.toLp 2 (fJ.val, 0) ∧
        (∀ᵐ q ∂μ, ∃ (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
          read f q = pair q a F ∧ rot q (a q 0) (a q 0) ∧
          ∀ v w, rot q (F ![v,w]) (F ![v,w])) ∧
          ∀ q : TYm →L[ℝ] V, (∀ y : TYm, (q y).val = (WithLp.ofLp y.val).1) →
          let ell := Λ.toLinearMap.comp q.toLinearMap;
          (∀ x, ell (T x) = 0) ∧ 0 < ell f ∧
          (∀ w, q (T (dA w)) = -(Ehigh w).val) ∧
          ∀ v : V, Λ v = 0 ↔ ∃ x, q (T x) = v := the_same_two_spectral_gaps_are_fixed_before_choosing_the_weight.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameTwoSpectralGapsAreFixedBeforeChoosingTheWeight
