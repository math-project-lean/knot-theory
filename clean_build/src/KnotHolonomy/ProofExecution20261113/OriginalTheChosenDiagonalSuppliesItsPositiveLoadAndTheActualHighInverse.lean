import KnotHolonomy.ProofExecution20261113.OriginalTheHighScalarInverseAlreadyProvidesTheFixedPositiveLoad
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSplitAxisIsParallelForTheVerySameDiagonalConnection
import KnotHolonomy.ProofExecution20261113.OriginalTheChosenFredholmOperatorAndItsWholeCircleHaveOnePhysicalReading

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenDiagonalSuppliesItsPositiveLoadAndTheActualHighInverse

universe u

theorem the_chosen_diagonal_supplies_its_positive_load_and_the_actual_high_inverse :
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
  let Phys := fun (a : Ah) (t : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ (enc a) t;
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
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  (∀ᵐ q ∂μ,
    ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 (S.order-1) a.val q =
      φ q • ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH q) ∧
  ∃ j : T,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) ∧
  ∃ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) ∧
  let cR : Tensor 0 := fun p => χ true p • j p;
  let U := Xs k;
  let V := Xs h;
  let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1);
  (∀ q : P, 0 < φ q) ∧
  ∃ incl : Ah → S.Configuration, Continuous incl ∧ Function.Injective incl ∧ read (incl 0) β ∧
    (∀ (x : Ah) (v : Tensor 1), PhysOne x v → read (incl x) (fun q => β q + φ q • v q)) ∧
    ∃ (Λ : V →L[ℝ] ℝ) (fJ : V),
      fJ.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 h c₀ ∧ 0 < Λ fJ ∧
    ∃ (Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
      (dA : (U × ℝ) →L[ℝ] Ah) (gauge : Ah →L[ℝ] ↥Λ.ker),
      gauge.comp dA = Ehigh.toContinuousLinearMap ∧
      (∀ Yh : Submodule ℝ (ASDLinearization.TargetSpace μ S.order),
        (Yh : Set (ASDLinearization.TargetSpace μ S.order)) =
          ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref S.order →
        ∀ (Aall : Yh →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
          (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
          (∀ y : Yh, ∀ᵐ p ∂μ, targetFrame p (Aall y p) =
            WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
        ∃ f : Yh, f.val = WithLp.toLp 2 (fJ.val, 0) ∧
        let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
          ∀ t : E.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (j q 0) t)) +
              (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
        let read := fun (y : Yh) (q : P) => targetFrame q ((Aall y) q)
        let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
            (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
          (WithLp.toLp 2
            (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
              (p := 0) ad g q ASDDomains.coefficientBasis (a q),
             CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
              (p := 2) ad g q ASDDomains.coefficientBasis
              ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
                NativePointRows)
        (∀ q : P, ∀ v : E.Fiber q,
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
          op (j q 0) (op (j q 0) v) = -v) ∧
        (∀ q : P, ∀ b' : ASDAdjoint.Fiber E q,
          rot q b' b' ↔ ∀ v : E.Fiber q,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
            op (j q 0) (op b' v) = op b' (op (j q 0) v)) ∧
        (∀ᵐ q ∂μ, ∃ (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
          read f q = pair q a F ∧ rot q (a q 0) (a q 0) ∧
          ∀ v w, rot q (F ![v,w]) (F ![v,w])) ∧
        ∀ T₁ : Ah →L[ℝ] Yh,
          ASDLinearization.Realizes E J S.atlas g μ S.reference Dref S.order φ β Ah Yh T₁ →
          ∀ q : Yh →L[ℝ] V, (∀ y : Yh, (q y).val = (WithLp.ofLp y.val).1) →
          let ell := Λ.toLinearMap.comp q.toLinearMap;
          (∀ x, ell (T₁ x) = 0) ∧ 0 < ell f ∧
          (∀ w, q (T₁ (dA w)) = -(Ehigh w).val) ∧
          ∀ v : V, Λ v = 0 ↔ ∃ x, q (T₁ x) = v) ∧
      ∃ bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah,
      (∀ (z : U × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
        let v : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k :=
          ⟨z.1.val,by
            rw [← hXall 0 k]
            exact z.1.property⟩;
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 k φ v (x - z.2 • cR) →
        Phys a y → ∃ b' : Tensor 1, Phys (bracket z a) b' ∧
          ∀ (q : P) (v' : Tan q), b' q ![v'] =
            originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v'])) ∧
      ∃ H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ)),
        (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) ∧
      let act := fun p : Ah × (U × ℝ) =>
        letI : IsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))))
        (NormedSpace.exp (H p.2) (p.1, 1)).1
      ∀ (a : Ah) (ξ : U × ℝ), S.Equivalent (incl a) (incl (act (a,ξ))) := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he hω hu hflat₀ hcollar
  refine Exists.elim (OriginalTheHighScalarInverseAlreadyProvidesTheFixedPositiveLoad.the_high_scalar_inverse_already_provides_the_fixed_positive_load.{u}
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
    Xs X Y Ah Tensor enc PhysOne Phys zeroY β A DA aH hAWeighted
    hFrame a hRep TYm hTYm hAb U Line e pr hN hpar hA Δ L hL
  have hFlat : S.BoundaryIsFlat := by
    intro side
    rw [hs]
    exact hflat₀ side
  have hOriginal : S.EndWeightConditions (fun _ => True) :=
    ⟨hWeight.1,
      KnotHolonomy.ContractRevision20261020.ASDDomains.positiveOrbifoldScalar_to_original
        S.bundle S.atlas hWeight.2⟩
  obtain ⟨j, c₀, _c, hAct, hj, hOrb, hj0, _, _, hc₀, _, hCom⟩ :=
    OriginalCartanAxisHasItsActualScalarTarget.the_original_parallel_cartan_axis_enters_its_same_scalar_target.{u}
      S hS (fun q => (hFrame q).2.2.2) (fun q => (hFrame q).1)
      (fun side => ⟨hFlat side, hAb side⟩) hOriginal a U (fun _ => 0) Line e
      hN hpar TYm hTYm β hRep hA
  refine ⟨?_, j, hAct, c₀, hc₀, ?_⟩
  · have hLow :
        (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
          (fun _ => 1) β q) =ᵐ[μ] fun q => (1 : ℝ) •
            ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 (S.order-1) a.val q :=
      hRep
    have hHigh :
        (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
          (fun _ => 1) β q) =ᵐ[μ] fun q => φ q •
            ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH q :=
      hAWeighted
    filter_upwards [hLow.symm.trans hHigh] with q hq
    exact (one_smul ℝ _).symm.trans hq
  · exact hBoth.2.2 S hs hgap hsmall hS hMeas hWeight
      β DA aH hAWeighted j hj hOrb hj0 hCom c₀ hc₀ L hL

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
  let Phys := fun (a : Ah) (t : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ (enc a) t;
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
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  (∀ᵐ q ∂μ,
    ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 (S.order-1) a.val q =
      φ q • ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH q) ∧
  ∃ j : T,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) ∧
  ∃ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) ∧
  let cR : Tensor 0 := fun p => χ true p • j p;
  let U := Xs k;
  let V := Xs h;
  let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1);
  (∀ q : P, 0 < φ q) ∧
  ∃ incl : Ah → S.Configuration, Continuous incl ∧ Function.Injective incl ∧ read (incl 0) β ∧
    (∀ (x : Ah) (v : Tensor 1), PhysOne x v → read (incl x) (fun q => β q + φ q • v q)) ∧
    ∃ (Λ : V →L[ℝ] ℝ) (fJ : V),
      fJ.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 h c₀ ∧ 0 < Λ fJ ∧
    ∃ (Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
      (dA : (U × ℝ) →L[ℝ] Ah) (gauge : Ah →L[ℝ] ↥Λ.ker),
      gauge.comp dA = Ehigh.toContinuousLinearMap ∧
      (∀ Yh : Submodule ℝ (ASDLinearization.TargetSpace μ S.order),
        (Yh : Set (ASDLinearization.TargetSpace μ S.order)) =
          ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref S.order →
        ∀ (Aall : Yh →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
          (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
          (∀ y : Yh, ∀ᵐ p ∂μ, targetFrame p (Aall y p) =
            WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
        ∃ f : Yh, f.val = WithLp.toLp 2 (fJ.val, 0) ∧
        let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
          ∀ t : E.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (j q 0) t)) +
              (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
        let read := fun (y : Yh) (q : P) => targetFrame q ((Aall y) q)
        let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
            (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
          (WithLp.toLp 2
            (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
              (p := 0) ad g q ASDDomains.coefficientBasis (a q),
             CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
              (p := 2) ad g q ASDDomains.coefficientBasis
              ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
                NativePointRows)
        (∀ q : P, ∀ v : E.Fiber q,
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
          op (j q 0) (op (j q 0) v) = -v) ∧
        (∀ q : P, ∀ b' : ASDAdjoint.Fiber E q,
          rot q b' b' ↔ ∀ v : E.Fiber q,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
            op (j q 0) (op b' v) = op b' (op (j q 0) v)) ∧
        (∀ᵐ q ∂μ, ∃ (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
          read f q = pair q a F ∧ rot q (a q 0) (a q 0) ∧
          ∀ v w, rot q (F ![v,w]) (F ![v,w])) ∧
        ∀ T₁ : Ah →L[ℝ] Yh,
          ASDLinearization.Realizes E J S.atlas g μ S.reference Dref S.order φ β Ah Yh T₁ →
          ∀ q : Yh →L[ℝ] V, (∀ y : Yh, (q y).val = (WithLp.ofLp y.val).1) →
          let ell := Λ.toLinearMap.comp q.toLinearMap;
          (∀ x, ell (T₁ x) = 0) ∧ 0 < ell f ∧
          (∀ w, q (T₁ (dA w)) = -(Ehigh w).val) ∧
          ∀ v : V, Λ v = 0 ↔ ∃ x, q (T₁ x) = v) ∧
      ∃ bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah,
      (∀ (z : U × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
        let v : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k :=
          ⟨z.1.val,by
            rw [← hXall 0 k]
            exact z.1.property⟩;
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 k φ v (x - z.2 • cR) →
        Phys a y → ∃ b' : Tensor 1, Phys (bracket z a) b' ∧
          ∀ (q : P) (v' : Tan q), b' q ![v'] =
            originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v'])) ∧
      ∃ H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ)),
        (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) ∧
      let act := fun p : Ah × (U × ℝ) =>
        letI : IsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))))
        (NormedSpace.exp (H p.2) (p.1, 1)).1
      ∀ (a : Ah) (ξ : U × ℝ), S.Equivalent (incl a) (incl (act (a,ξ))) := the_chosen_diagonal_supplies_its_positive_load_and_the_actual_high_inverse.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenDiagonalSuppliesItsPositiveLoadAndTheActualHighInverse
