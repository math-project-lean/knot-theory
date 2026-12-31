import KnotHolonomy.ProofExecution20261113.OriginalTheThreeNativeLiftsHaveTheirLiteralHodgeReturn
import KnotHolonomy.ProofExecution20261113.OriginalTheObservedLowFredholmMapBoundsTheThreeJetTower
import KnotHolonomy.ProofExecution20261113.OriginalTheWeightedPairControlsTheActualProjectedRows
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalOneReferenceEquationBoundsTheNextActualNativeJet
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedPhysicalRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open OriginalASDRegularSourcePRO002RealizationConnectionRows
open OriginalASDRegularSourcePRO002HigherCompletedLowRows
open scoped _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 450000
set_option linter.style.haveILetI false
open OriginalASDSelectedSourceUsesItsActualFrames
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open OriginalASDRegularSourcePRO002LowRealizations
open OriginalOneReferenceEquationBoundsTheNextActualNativeJet
open private maps_core_closure from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
open private both_weight_oneform both_native_drift_maps from
  KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOnePhysicalProjectionControlsBothThreeJetReadings

universe u

private theorem same_first_row_of_gauge
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let X := originalNativeSobolevSubmodule S
    let V := X 0 3
    ∀ (W : Submodule ℝ (ASDLinearization.TargetSpace S.measure 4))
      (T : X 1 4 →L[ℝ] W) (q : W →L[ℝ] V) (σ : V →L[ℝ] W) (Γ : X 1 4 →L[ℝ] V),
    (∀ w : W, (q w).val = (WithLp.ofLp w.val).1) →
    (∀ t : V, (σ t).val = WithLp.toLp 2 (t.val,0)) →
    ∀ x y : X 1 4, q (T x) = -Γ x → T y = σ (-Γ y) → Γ y = Γ x →
      (T y).val = WithLp.toLp 2 ((WithLp.ofLp (T x).val).1,0) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro X V W T q σ Γ hq hσ x y hx hy hΓ
  rw [hy, hΓ, ← hx, hσ, hq]

theorem physical_projected_estimate :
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
  ActualSourceFrameReads S →
  0 < ν → S.GeometryConditions → P →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
  let X := originalNativeSobolevSubmodule S;
  let Y := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  let φ := S.weight;
  let V := EuclideanSpace ℝ (Fin 12);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (x : X 1 4) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 4 := ⟨x.val,x.property⟩;
  ∀ (TY : Submodule ℝ (Y 1)) (W : Submodule ℝ (Y 4))
    (IY : Lp V 2 μ ≃L[ℝ] TY) (targetFrame : P → V →ₗᵢ[ℝ] NativePointRows),
    (∀ f : Lp V 2 μ,
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : Y 1)).1 0 q,(WithLp.ofLp (IY f : Y 1)).2 0 q))
        =ᵐ[μ] fun q => targetFrame q (f q)) →
  ∀ (β : Tensor 1) (aH : X 1 4),
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 4 φ (enc aH) β →
  ∀ (Q : X 1 1 →L[ℝ] Lp V 2 μ) (T : X 1 4 →L[ℝ] W) (ι : X 1 4 →L[ℝ] X 1 3),
    Q.IsFredholm →
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref 1 φ β (X 1 1) TY
      (IY.toContinuousLinearMap.comp Q) →
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref 4 φ β (X 1 4) W T →
    (∀ x : X 1 4, ∀ᵐ q ∂μ, (ι x).val 0 q = φ q • x.val 0 q) →
  ∃ C : ℝ, 0 < C ∧
    ∀ x y : X 1 4, (T y).val = WithLp.toLp 2 ((WithLp.ofLp (T x).val).1,0) →
      ‖ι y‖ ≤ C * (‖ι x‖ + ‖(ι y).val 0‖) := by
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
  intro E J g Aref Dref μ ad Tan hFrame hν hGeom q₀ hReg TanMap AdjMap hTan hAdj
    region r hOpen hRegion hTime X Y φ V Tensor enc TY W IY targetFrame hRead β aH hβ
    Q T ι hQ hPa hT hι
  let Pa := IY.toContinuousLinearMap.comp Q
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 k
  let jet := fun k => ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 k
  have hX (p k : ℕ) :
      (X p k : Set (ASDDomains.JetSpace μ p k)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  have hLift :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hReg
  have hWeight : ∀ q, 0 < φ q ∧ φ q ≤ 1 := hLift.2.2.1
  have hp (q : P) := (hWeight q).1
  have weight (l : ℕ) (hl : l ≤ 4) :
      ∃ M : X 1 4 →L[ℝ] X 1 l,
        (∀ (a : Core 4) (x : X 1 4), x.val = jet 4 a →
          ∃ b : Core l, (M x).val = jet l b ∧ b.val.val = fun q => φ q • a.val.val q) ∧
        ∀ x : X 1 4, ∀ᵐ q ∂μ, (M x).val 0 q = φ q • x.val 0 q := by
    obtain ⟨U,hU,hU₀⟩ :=
      both_weight_oneform S hGeom 4 l hl hWeight hTan region hOpen hRegion hReg
    let M : X 1 4 →L[ℝ] X 1 l := (U.domRestrict (X 1 4)).codRestrict (X 1 l)
      (maps_core_closure U (jet 4) (jet l) (hX 1 4) (hX 1 l)
        (fun a => ⟨(hU a).choose,(hU a).choose_spec.1⟩))
    refine ⟨M,?_,hU₀ _ (hX 1 4)⟩
    intro a x hx
    change ∃ b : Core l, U x.val = _ ∧ _
    rw [hx]
    exact hU a
  obtain ⟨M₄,_,hm4⟩ := weight 4 le_rfl
  obtain ⟨M₃,hc3,hm3⟩ := weight 3 (by decide)
  have he : ι = M₃ := by
    apply ContinuousLinearMap.ext
    intro x
    let e (y : X 1 3) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 3 :=
      ⟨y.val,y.property⟩
    have hh : e (ι x) = e (M₃ x) :=
      AdjointZeroJetFaithfulness.zeroJetFaithfulGoal E J S.atlas g μ Aref Dref 1 3
        hGeom.volume (Lp.ext (by
          filter_upwards [hι x, hm3 x] with q hiq hmq
          exact hiq.trans hmq.symm))
    exact Subtype.ext (congrArg Subtype.val hh)
  have hc : ∀ (a : Core 4) (x : X 1 4), x.val = jet 4 a →
      ∃ b : Core 3, (ι x).val = jet 3 b ∧ b.val.val = fun q => φ q • a.val.val q := by
    rw [he]
    exact hc3
  have hb : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 4
      (fun _ => 1) (enc (M₄ aH)) β := by
    let t := CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
      (fun _ => 1) β
    change t =ᵐ[μ] fun q => φ q • aH.val 0 q at hβ
    change t =ᵐ[μ] fun q => (1:ℝ) • (M₄ aH).val 0 q
    simp only [one_smul]
    filter_upwards [hβ, hm4 aH] with q hbq hmq
    exact hbq.trans hmq.symm
  let val := fun (a : Tensor 1) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
      ASDDomains.coefficientBasis (a q)
  have val₀ (q : P) : val 0 q = 0 :=
    map_zero (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
      ad g q ASDDomains.coefficientBasis)
  have h0 : MemLp (val 0) 4 μ := by
    rw [show val 0 = 0 from funext val₀]
    exact MemLp.zero
  have hSX := hPa.1
  have hTY := hPa.2.1
  obtain ⟨Q₀,hRef,_⟩ :=
    regular_source_constructs_the_same_low_realization_and_exact_dense_core S hGeom
      (fun _ => True) hReg region hOpen hRegion (X 1 1) TY hSX hTY (X 1 1)
      (ContinuousLinearEquiv.refl ℝ (X 1 1)) IY targetFrame hRead 0 h0
  let Pref := IY.toContinuousLinearMap.comp Q₀
  let d : ∀ q : P, Tan q →L[ℝ] ℝ := fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q
  let s := preferredOrientationSign G
  let R := fun q => nativeFirstRows (s q)
  let L := fun q => actualOriginalCutoffRows (s q) (fun i => d q (CovariantSobolev.metricFrame g q i))
  let B := fun q => actualOriginalBracketRows (s q) (val β q)
  let read := fun (t : Y 1) (q : P) => WithLp.toLp 2
    ((WithLp.ofLp t).1 0 q,(WithLp.ofLp t).2 0 q)
  have reads := same_original_realized_low_solution_has_its_actual_native_three_term_rows
    S hGeom (fun _ => True) hReg region hOpen hRegion (X 1 1) TY hTY IY targetFrame hRead
  have hβread := reads β Pa hPa
  have hrefread (z : X 1 1) :
      read (Pref z).val =ᵐ[μ] fun q => R q (z.val 1 q) + L q (z.val 0 q) := by
    filter_upwards [reads 0 Pref hRef z] with q hq
    change read (Pref z).val q = R q (z.val 1 q) + L q (z.val 0 q) +
      actualOriginalBracketRows (s q) (val 0 q) (z.val 0 q) at hq
    simp only [val₀,map_zero,_root_.zero_apply,add_zero] at hq
    exact hq
  obtain ⟨M,_,hM⟩ :=
    both_native_drift_maps S hGeom hReg hWeight hTan hAdj region hOpen hRegion X hX
  have hu := actual_one_step_bound S hFrame hν hGeom (fun _ => True) hReg region r
    hOpen hRegion hTime (X 1 1) TY hSX hTY Pref hRef
  have hRows :=
    OriginalTheThreeNativeLiftsHaveTheirLiteralHodgeReturn.three_lifts_and_return
      S hGeom q₀ hp β (M₄ aH) hb M hM TY hTY IY targetFrame hRead
  obtain ⟨c,hcpos,H⟩ :=
    OriginalTheObservedLowFredholmMapBoundsTheThreeJetTower.observed_native_tower
      S hGeom L B TY IY Q hQ (TY.subtypeL.comp Pref) hβread hrefread
      (by
        intro k hk
        obtain ⟨c,hcpos,H⟩ := hu k hk
        exact ⟨c,hcpos,fun y z a b e f => (H y z a b e f).2⟩) hRows
  exact ⟨c,hcpos,
    OriginalTheWeightedPairControlsTheActualProjectedRows.weighted_projected_pair
      S hGeom hLift.2.1 hp β TY W Pa T B ι hPa hT hβread hc hι c H⟩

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
  ActualSourceFrameReads S →
  0 < ν → S.GeometryConditions → P →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
  let X := originalNativeSobolevSubmodule S;
  let Y := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  let φ := S.weight;
  let V := EuclideanSpace ℝ (Fin 12);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (x : X 1 4) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 4 := ⟨x.val,x.property⟩;
  ∀ (TY : Submodule ℝ (Y 1)) (W : Submodule ℝ (Y 4))
    (IY : Lp V 2 μ ≃L[ℝ] TY) (targetFrame : P → V →ₗᵢ[ℝ] NativePointRows),
    (∀ f : Lp V 2 μ,
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : Y 1)).1 0 q,(WithLp.ofLp (IY f : Y 1)).2 0 q))
        =ᵐ[μ] fun q => targetFrame q (f q)) →
  ∀ (β : Tensor 1) (aH : X 1 4),
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 4 φ (enc aH) β →
  ∀ (Q : X 1 1 →L[ℝ] Lp V 2 μ) (T : X 1 4 →L[ℝ] W) (ι : X 1 4 →L[ℝ] X 1 3),
    Q.IsFredholm →
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref 1 φ β (X 1 1) TY
      (IY.toContinuousLinearMap.comp Q) →
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref 4 φ β (X 1 4) W T →
    (∀ x : X 1 4, ∀ᵐ q ∂μ, (ι x).val 0 q = φ q • x.val 0 q) →
  ∃ C : ℝ, 0 < C ∧
    ∀ x y : X 1 4, (T y).val = WithLp.toLp 2 ((WithLp.ofLp (T x).val).1,0) →
      ‖ι y‖ ≤ C * (‖ι x‖ + ‖(ι y).val 0‖) := physical_projected_estimate.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOnePhysicalProjectionControlsBothThreeJetReadings
