import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows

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
open KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

attribute [local instance high] actualBothScalarGaugeBorel158
attribute [local instance high] KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows.actualBothEndOperatorTopology158
open private actualGaugeMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private affineGenerator affineGenerator_apply affineExponential originalIntertwinesOfPhysicalFirstJet from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private originalGaugeIntertwining_extendsItsActualMetricDirections from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
open private originalTensorReadout_bijective readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private maps_core_closure from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
open private smooth_add smooth_smul orbifold_add orbifold_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private first_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private both_weight_oneform from
  KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
open private profile_smoothOn_cover from
  KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest

open private actual_smooth_exponential_of_reference_gradient actual_realized_affine_exponential_in_each_metric_direction from
  KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows

namespace KnotHolonomy.ProofExecution20261113.OriginalASingleSmoothHighExponentialActsSimultaneouslyAtEveryOriginalPoint

universe u

theorem a_single_smooth_high_exponential_acts_simultaneously_at_every_original_point :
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
  let _TanMap := Model 4 →L[ℝ] Model 4;
  let _AdjMap := ad →L[ℝ] ad;
  S.GeometryConditions →
  Measured S →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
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
  ∀ (hcR : SmoothTensor ad cR)
    (dA : (X 0 (s+1) × ℝ) →L[ℝ] Ah)
    (bracket : (X 0 (s+1) × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (X 0 (s+1) × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
    (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, Phys 1 s (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : X 0 (s+1) × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
      Phys 0 (s+1) z.1 (x - z.2 • cR) → Phys 1 s a y →
      ∃ b : Tensor 1, Phys 1 s (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1);
    ∀ incl : Ah → S.Configuration,
      (∀ (a : Ah) (t : Tensor 1), Phys 1 s a t → read (incl a) (β+t)) →
      let act := fun (ξ : X 0 (s+1) × ℝ) (a : Ah) => (NormedSpace.exp (H ξ) (a,1)).1;
      (∃ Mφ : Ah →L[ℝ] Ah, ∀ a : Ah, (fun q => (Mφ a).val.ofLp 0 q) =ᵐ[μ] fun q => S.weight q • a.val.ofLp 0 q) ∧
      ∃ D : Set (X 0 (s+1) × ℝ), Dense D ∧
        ∀ ξ ∈ D, ∃ u : S.Gauge, ∀ a : Ah, weakArrow S u (incl a) (incl (act ξ a)) := by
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
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ ad Tan TanMap AdjMap hGeom hM hRegular
    Tensor Jet Native Core coreJet X hX enc Phys s Ah β DA j hj hOrb hj0 aH haH
    endMap height domain R χ cR hcR dA bracket H hGrad hBracket hH read incl hIncl act
  let cyl := UnitS3 × Completion.PositiveTime
  have hTan := fun a => (hM.1 a).2.2.2
  have hAdj := fun a => (hM.1 a).1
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
      simp only [χ,ite_eq_left h]
      rw [show height (ASDGeometry.endPoint G e z hz).val = z.2.val from ez]
      exact ((hΛ e 2 (by norm_num)).2.1 z).symm
    · simp only [χ, ite_eq_right h]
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

  have hWeight := hReg.2.2.1
  have hw := hReg.2.1
  have hOrbW : ASDDomains.OrbifoldScalar E S.atlas S.weight := by
    intro r
    obtain ⟨v,hv,hr,hd,_⟩ := hReg.2.2.2 r
    exact ⟨v,hv,hr,hd⟩
  have hs : 4 ≤ s := hGeom.order_admissible
  refine Exists.elim (both_weight_oneform S hGeom s s le_rfl hWeight hTan R ho hreg hRegular) ?_
  intro M₀ hM₀
  let M : Ah →L[ℝ] Ah := (M₀.domRestrict (X 1 s)).codRestrict (X 1 s)
    (maps_core_closure M₀ (coreJet 1 s) (coreJet 1 s) (hX 1 s) (hX 1 s)
      (fun a => ⟨(hM₀.1 a).choose,(hM₀.1 a).choose_spec.1⟩))
  have hm (a : Ah) : (fun q => (M a).val.ofLp 0 q) =ᵐ[μ] fun q => S.weight q • a.val.ofLp 0 q :=
    hM₀.2 _ (hX 1 s) a
  let b := ASDDomains.coefficientBasis
  let V := ASDAdjoint.Fiber E
  let jread {p : ℕ} (t : Tensor p) :=
    CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) t
  let reads (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := V) (p := p) ad g q b
  have cfc_read {p : ℕ} (T : Tensor p) (q : P) :
      jread T q = reads p q (T q) := by
    apply PiLp.ext
    intro a
    simp [jread,reads,CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value]
    rfl
  have j0_read {p : ℕ} (T : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0 q = jread T q := by
    apply PiLp.ext
    intro a
    simp only [jread,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    change CovariantSobolev.metricFiberCoefficient ad b q
      (T q (fun j => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (a.1 j)) q)) a.2 =
      CovariantSobolev.metricFiberCoefficient ad b q
      (T q (fun j => CovariantSobolev.metricFrame g q (a.1 j))) a.2
    simp only [FiberBundle.extend_apply_self]
  have hjRead (p k : ℕ) (a : Core p k) (j : Fin (k+1)) :
      (fun q => coreJet p k a j q) =ᵐ[μ] weightedJet ad g Dref.val b (fun _ => 1) a.val.val j.val :=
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
  have hTransferOne (m : ℕ) (T : Ah →L[ℝ] X 1 m)
      (hT : ∀ a : Ah, (fun q => (T a).val.ofLp 0 q) =ᵐ[μ] fun q => S.weight q • a.val.ofLp 0 q)
      (a : Ah) (t : Tensor 1) (hat : Phys 1 s a t) :
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m (fun _ => 1) (enc 1 m (T a)) t := by
    change jread t =ᵐ[μ] (fun q => S.weight q • a.val.ofLp 0 q) at hat
    change jread t =ᵐ[μ] (fun q => (1 : ℝ) • (T a).val.ofLp 0 q)
    filter_upwards [hat,hT a] with q hq hr
    rw [one_smul,hq,hr]
  let readAh (a : Ah) : Tensor 1 := realizingTensor E J S.atlas g μ Aref Dref 1 s S.weight (enc 1 s a)
  have hPhys (a : Ah) : Phys 1 s a (readAh a) := by
    change jread (readAh a) =ᵐ[μ] (fun q => S.weight q • a.val.ofLp 0 q)
    exact ae_of_all _ fun q => (cfc_read (readAh a) q).trans (readout_pointTensor E J g q 1 _)
  have hUnique (a : Ah) (t : Tensor 1) (h : Phys 1 s a t) : ∀ᵐ q : P ∂μ, readAh a q = t q := by
    have ha := hPhys a
    change jread (readAh a) =ᵐ[μ] (fun q => S.weight q • a.val.ofLp 0 q) at ha
    change jread t =ᵐ[μ] (fun q => S.weight q • a.val.ofLp 0 q) at h
    filter_upwards [ha.trans h.symm] with q hq
    have heq : jread (readAh a) q = jread t q := hq
    exact (originalTensorReadout_bijective E J g q 1).1
      ((cfc_read (readAh a) q).symm.trans (heq.trans (cfc_read t q)))
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
  let R₀ : Ah →L[ℝ] Lp Z 2 μ :=
    ((PiLp.proj 2 (fun i : Fin (s+1) => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 i.val) 2 μ) 0).domRestrict (X 1 s)).comp M
  have hR₀ (a : Ah) : (fun q => R₀ a q) =ᵐ[μ] jread (readAh a) := by
    have hx := hPhys a
    change jread (readAh a) =ᵐ[μ] (fun q => S.weight q • a.val.ofLp 0 q) at hx
    exact (hm a).trans hx.symm
  let _ : CompleteSpace Ah := (closedX 1 s).completeSpace_coe
  have hgen : H = affineGenerator bracket dA := by
    apply ContinuousLinearMap.ext
    intro z
    apply ContinuousLinearMap.ext
    intro p
    rw [hH, affineGenerator_apply]
  let coreParam := Prod.map (inCore 0 (s+1)) (id : ℝ → ℝ)
  have hdense : DenseRange coreParam := (dense 0 (s+1)).prodMap denseRange_id
  refine ⟨⟨M, hm⟩, range coreParam, hdense, ?_⟩
  rintro _ ⟨⟨u,c⟩,rfl⟩
  let x := inCore 0 (s+1) u
  let ξ := (x,c)
  let v : Tensor 0 := (fun p => S.weight p • u.val.val p) + c • cR
  have hv : SmoothTensor ad v := smooth_add E J _ _
    (original_smooth_scalar_mul_tensor E J _ hw 0 _ u.val.property.1) (smooth_smul E J cR hcR c)
  have hvo : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v := orbifold_add E S.atlas 0 _ _
    (original_orbifold_scalar_mul_tensor E S.atlas _ hOrbW 0 _ u.property) (orbifold_smul E S.atlas 0 cR hco c)
  have hvphys : Phys 0 (s+1) x (v - c • cR) := by
    unfold v
    rw [add_sub_cancel_right]
    exact physical_from_core 0 (s+1) u x rfl

  have hNorm (T : Tensor 0) (q : P) : ‖weightedJet ad g Dref.val b (fun _ => 1) T 0 q‖ = ‖T q 0‖ := by
    rw [j0_read,cfc_read]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let e := CFCMetricReadout.originalMetricONB g q
    have h := CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber E) ad g q b e (T q)
    refine h.trans ?_
    let _ : Unique (Fin 0 → Fin 4) := ⟨⟨Fin.elim0⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → Tan q => ‖T q v‖ ^ 2) (Subsingleton.elim _ _)
  have hv0 : MemLp (weightedJet ad g Dref.val b (fun _ => 1) v 0) ∞ μ := by
    let Z₀ := JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let _ : MeasurableSpace Z₀ := borel _
    let _ : BorelSpace Z₀ := ⟨rfl⟩
    have hMeas : Measurable (weightedJet ad g Dref.val b (fun _ => 1) v 0) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 v hv (fun _ => 1) measurable_const 0
    obtain ⟨_,_,bound⟩ :=
      OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty.the_actual_native_sobolev_slot_with_four_remaining_derivatives_has_a_bounded_Linfty_read
        S hGeom q₀ 0 0
    obtain ⟨I,_,hI⟩ := bound (s+1) (by omega) (X 0 (s+1)) (hX 0 (s+1))
    have hI' : (fun q => I x q) =ᵐ[μ] weightedJet ad g Dref.val b (fun _ => 1) u.val.val 0 :=
      (hI x).trans (hjRead 0 (s+1) u 0)
    apply ((Lp.memLp (I x)).norm.add (memLp_top_const ‖c‖)).mono' hMeas.aestronglyMeasurable
    filter_upwards [hI'] with q hq
    rw [hNorm]
    change ‖S.weight q • u.val.val q 0 + c • cR q 0‖ ≤ ‖I x q‖ + ‖c‖
    rw [hq,hNorm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_of_nonneg (hWeight q).1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (hWeight q).2
    · rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hnorm q)
  let F : Tensor 1 := fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q
  let first : Tensor 1 := fun q => AdjointFirstCovariantTensor.firstTensor E J g Dref.val v hv q
  have hF : Phys 1 s (dA ξ) F := hGrad u x rfl c hv
  have hconnection (q : P) (w : Tan q) : F q (fun _ => w) = first q (fun _ => w) +
      originalAdjointCommutator (E.Fiber q) (β q (fun _ => w)) (v q 0) := by
    have hh := first_connection S β DA v hv q (fun _ => w)
    change F q (fun _ => w) = first q (fun _ => w) + originalAdjointCommutator (E.Fiber q)
      (β q (fun _ => w)) (v q (fun _ : Fin 0 => w)) at hh
    rw [show (fun _ : Fin 0 => w) = 0 from Subsingleton.elim _ _] at hh
    exact hh
  have brSwap (q : P) (u v : V q) :
      originalAdjointCommutator (E.Fiber q) u v = -originalAdjointCommutator (E.Fiber q) v u := by
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ u).comp (ASDAdjoint.AdjointFiber.toEnd _ v) -
      (ASDAdjoint.AdjointFiber.toEnd _ v).comp (ASDAdjoint.AdjointFiber.toEnd _ u) = -(_ - _)
    rw [neg_sub]
  obtain ⟨t,ht,htv⟩ := hBracket ξ aH v β hvphys haH
  have he : F + t = first := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro z
    have hz : z = ![z 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have hz₁ : (fun _ : Fin 1 => z 0) = ![z 0] :=
      funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have hA := hconnection q (z 0)
    rw [hz₁] at hA
    change F q z + t q z = _
    rw [hz,hA,htv,brSwap q (v q 0) (β q ![z 0])]
    abel
  let y := M (dA ξ + bracket ξ aH)
  have hy : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s (fun _ => 1) (enc 1 s y) first :=
    hTransferOne s M hm (dA ξ + bracket ξ aH) first
      (Eq.mp (congrArg (Phys 1 s (dA ξ + bracket ξ aH)) he)
        (physical_add 1 s (dA ξ) (bracket ξ aH) F t hF ht))
  let _ := S.endGeometry.fiberBundle
  let _ := S.endGeometry.vectorBundle
  let _ := S.endGeometry.smoothBundle
  obtain ⟨uG,jets,hWeak,hExp,hChain⟩ :=
    actual_smooth_exponential_of_reference_gradient S hGeom q₀ hM X hX v hv hvo hv0 y hy
  have hh : 0 < S.order := lt_of_lt_of_le (by decide : 0 < 4) hs
  let i : Fin (S.order+1) := ⟨1,by omega⟩
  refine ⟨uG,?_⟩
  intro a
  let a' := affineExponential bracket dA (a,ξ)
  have hact : act (coreParam (u,c)) a = a' := by
    change (NormedSpace.exp (H ξ) (a,1)).1 =
      (NormedSpace.exp (affineGenerator bracket dA ξ) (a,1)).1
    rw [hgen]
  rw [hact]
  apply originalIntertwinesOfPhysicalFirstJet S uG (incl a) (incl a') (β+readAh a)
    (β+readAh a') jets (hIncl a _ (hPhys a)) (hIncl a' _ (hPhys a')) hWeak hh
  apply originalGaugeIntertwining_extendsItsActualMetricDirections S (β+readAh a)
    (β+readAh a') (jets i) (actualGaugeMap S uG)
  refine actual_realized_affine_exponential_in_each_metric_direction S β Ah (X 0 (s+1) × ℝ)
    R₀ readAh bracket dA ξ v first (actualGaugeMap S uG) (jets i) hR₀ ?_ ?_ hExp (hChain hh) a
  · intro p
    obtain ⟨t',ht',hh'⟩ := hBracket ξ p v (readAh p) hvphys (hPhys p)
    filter_upwards [hUnique _ _ ht'] with q hq
    intro w
    rw [hq,show (fun _ : Fin 1 => w) = ![w] from
      funext fun j => by rw [Subsingleton.elim j 0]; rfl]
    exact hh' q w
  · filter_upwards [hUnique _ _ hF] with q hq
    intro w
    rewrite [hq,hconnection]
    rfl

private theorem checkedExpected :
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
  let _TanMap := Model 4 →L[ℝ] Model 4;
  let _AdjMap := ad →L[ℝ] ad;
  S.GeometryConditions →
  Measured S →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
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
  ∀ (hcR : SmoothTensor ad cR)
    (dA : (X 0 (s+1) × ℝ) →L[ℝ] Ah)
    (bracket : (X 0 (s+1) × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (X 0 (s+1) × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
    (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, Phys 1 s (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : X 0 (s+1) × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
      Phys 0 (s+1) z.1 (x - z.2 • cR) → Phys 1 s a y →
      ∃ b : Tensor 1, Phys 1 s (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1);
    ∀ incl : Ah → S.Configuration,
      (∀ (a : Ah) (t : Tensor 1), Phys 1 s a t → read (incl a) (β+t)) →
      let act := fun (ξ : X 0 (s+1) × ℝ) (a : Ah) => (NormedSpace.exp (H ξ) (a,1)).1;
      (∃ Mφ : Ah →L[ℝ] Ah, ∀ a : Ah, (fun q => (Mφ a).val.ofLp 0 q) =ᵐ[μ] fun q => S.weight q • a.val.ofLp 0 q) ∧
      ∃ D : Set (X 0 (s+1) × ℝ), Dense D ∧
        ∀ ξ ∈ D, ∃ u : S.Gauge, ∀ a : Ah, weakArrow S u (incl a) (incl (act ξ a)) := a_single_smooth_high_exponential_acts_simultaneously_at_every_original_point.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASingleSmoothHighExponentialActsSimultaneouslyAtEveryOriginalPoint
