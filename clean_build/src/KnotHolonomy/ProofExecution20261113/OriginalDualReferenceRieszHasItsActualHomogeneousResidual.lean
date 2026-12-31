import KnotHolonomy.ProofExecution20261113.OriginalActualDualHasItsGlobalReferenceNegativeNormBound
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) originalRieszComplementOpenBorel52
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalDualReferenceRieszHasItsActualHomogeneousResidual

universe u
private abbrev JVal (r p k : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p k

theorem the_same_actual_dual_is_a_first_jet_riesz_value_plus_an_ambient_homogeneous_residual :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  let M := Completion.Ambient disk;
  let Δ₀ := scalarNativeDeltaCore E J g Aref Dref;
  let H := KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule
    E J S.atlas g μ Aref Dref 0 1;
  let Core₁ := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 1;
  let jet₁ := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 1;
  let resolvent := fun (W : T) (p : P) => coef (Δ₀ W + W) p;
  let test := fun (z : Y) (W : T) (p : P) => inner ℝ (zeroY z p) (resolvent W p);
  ∀ y : Y, y ∈ L.rangeᗮ →
    ∃ (h : H) (cut v : Y), zeroY cut = h.val.ofLp 0 ∧ v = y - cut ∧
      ∀ (W : T) (Kc : Set M), IsCompact Kc → (∀ p : P, p.val ∉ Kc → W p = 0) →
        CovariantSobolev.SmoothTensor ad W → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 W →
        ∃ (w : Core₁) (x : H), w.val.val = W ∧ x.val = jet₁ w ∧
          Integrable (test y W) μ ∧ (∫ p : P, test y W p ∂μ) = inner ℝ h x ∧
          Integrable (test v W) μ ∧ (∫ p : P, test v W p ∂μ) = 0 := by
  classical
  intro K disk ν omega S G P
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
  intro T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted Δ L hL M Δ₀ H Core₁ jet₁ resolvent test y hy
  letI : BorelSpace P := ⟨rfl⟩
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor E k
  let r := ASDDomains.coefficientDimension
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  let Jt (p k : ℕ) (T : Tensor p) : P → JVal r p k :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T k
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hPos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hNe (q : P) : φ q ≠ 0 := (hPos q).ne'
  have hφBound (q : P) : ‖φ q‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (hPos q)]
    exact (hW.1.2.1 q).2
  let dφ (q : P) (i : Fin 4) := mvfderiv (𝓡 4) φ q (CovariantSobolev.metricFrame g q i)
  let dlog (q : P) (i : Fin 4) := (φ q)⁻¹ * dφ q i
  let zeroth (q : P) := (φ q)⁻¹ * originalRealScalarLaplacian g φ hφ q
  obtain ⟨region,readTime,p₀,_,hDisj,hopen,hread,htEq,hTimeM,_,hp₀,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hS
  obtain ⟨B, hB, hbound⟩ : ∃ B : ℝ, 0 < B ∧
      originalScalarMetricUnitCoefficientBound g φ Set.univ B := by
    obtain ⟨B,hB,hBody⟩ := same_original_positive_full_axis_scalar_has_native_body_coefficients S hS
      φ hφ hPos (fun s => by
        obtain ⟨F,hFs,hf,_,hp,_⟩ := hReg.2.2.2 s
        exact ⟨F,hFs,hf,hp⟩) 3
    let δ := S.delta
    have htail (e : Bool) (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)) :
        S.weight (ASDGeometry.endPoint S.completion e z hz) = Real.exp (-δ e*z.2.val) := by
      have hh := hW.1.2.2.2 e z ht hz
      rw [if_pos trivial] at hh
      exact hh
    let M := max |δ false| |δ true|
    have hδ (e : Bool) : |δ e| ≤ M := by
      cases e
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hM : 0 ≤ M := (abs_nonneg (δ false)).trans (hδ false)
    refine ⟨B+M,add_pos_of_pos_of_nonneg hB hM,?_⟩
    intro q hq
    by_cases hqBody : q.val ∈ originalCompletionCompactBody disk 3
    · have hb := hBody q hqBody
      exact ⟨fun v hv => (hb.1 v hv).trans (le_add_of_nonneg_right hM),
        fun X Y hX hY hXX hYY => (hb.2 X Y hX hY hXX hYY).trans (le_add_of_nonneg_right hM)⟩
    · obtain ⟨e,z,htz,he⟩ := original_completion_outside_compact_body_on_original_open_end S.completion 3 (by norm_num) q hqBody
      have hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) := by
        rw [he]
        exact q.property
      have hpoint : ASDGeometry.endPoint S.completion e z hz = q := Subtype.ext he
      have ht1 : 1 < z.2.val := lt_trans (by norm_num) htz
      have hfirst := original_actual_exponential_end_has_unit_native_differential_bound S.completion ν S.metricData hS.metric
        S.weight hW.1.1 e (δ e) (htail e) z ht1 hz
      have hsecond := original_actual_exponential_end_native_hessian_bound_from_body S.completion ν S.metricData hS.metric
        e (region e) (hopen e) (hread e) S.weight hW.1.1 (δ e) (htail e) B hBody z ht1 hz
      rw [hpoint] at hfirst hsecond
      constructor
      · intro v hv
        exact (hfirst v hv).trans ((hδ e).trans (le_add_of_nonneg_left hB.le))
      · intro X Y hX hY hXX hYY
        exact (hsecond X Y hX hY hXX hYY).trans (le_add_of_nonneg_right hM)
  obtain ⟨hdφ, hdlog, hzeroth, hdφBound, hdlogBound, hzerothBound⟩ :=
    original_actual_normalized_weight_coefficients_measurable_bounded g hTan φ hφ hW.1.2.1 B hB.le hbound
  have hH : (H : Set (Jet 1)) = Native 1 :=
    KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule_carrier
      E J S.atlas g μ Aref Dref 0 1
  let F : H →L[ℝ] Jet 1 := H.subtypeL
  let Z0 : H →L[ℝ] Lp (JVal r 0 0) 2 μ := originalJetComponent μ F (0 : Fin 2)
  let Z1 : H →L[ℝ] Lp (JVal r 0 1) 2 μ := originalJetComponent μ F (1 : Fin 2)
  have hJet (x : H) (a : Core₁) (hx : x.val = jet₁ a) (i : Fin 2) :
      (fun q : P => originalJetComponent μ F i x q) =ᵐ[μ] Jt 0 i.val a.val.val := by
    rw [originalJetComponent_value]
    change (fun q : P => x.val.ofLp i q) =ᵐ[μ] _
    rw [hx]
    exact (show MemLp (Jt 0 i.val a.val.val) 2 μ from a.val.property.2 i).coeFn_toLp
  have hZero (V : T) (p : P) : Jt 0 0 V p = coef V p := by
    change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0 p = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref V]
    apply PiLp.ext
    intro i
    exact one_mul _
  have hScale (s : P → ℝ) (V : T) (p : P) :
      coef (fun q => s q • V q) p = s p • coef V p := by
    apply PiLp.ext
    intro i
    simp only [coef, CFCMetricReadout.originalTensorReadout_full_value,
      ContinuousMultilinearMap.smul_apply, PiLp.smul_apply]
    let Bp := CFCMetricReadout.originalFiberIsometry (V := Adj) ad p b
    let w := V p (fun j => CovariantSobolev.metricFrame g p (i.1 j))
    change (Bp (s p • w)) i.2 = s p • (Bp w) i.2
    rw [Bp.map_smul] <;> rfl
  have hPlus (W : T) (p : P) : resolvent W p = coef (Δ₀ W) p + coef W p := by
    apply PiLp.ext
    intro i
    simp only [resolvent, coef, Pi.add_apply, CFCMetricReadout.originalTensorReadout_full_value,
      ContinuousMultilinearMap.add_apply, PiLp.add_apply]
    let Bp := CFCMetricReadout.originalFiberIsometry (V := Adj) ad p b
    let s := Δ₀ W p (fun j => CovariantSobolev.metricFrame g p (i.1 j))
    let t := W p (fun j => CovariantSobolev.metricFrame g p (i.1 j))
    change (Bp (s + t)) i.2 = Bp s i.2 + Bp t i.2
    rw [Bp.map_add] <;> rfl
  obtain ⟨D,_,hF⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalActualDualHasItsGlobalReferenceNegativeNormBound.the_same_actual_scalar_dual_has_a_bounded_reference_functional_on_the_original_first_jet_space
      S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted L hL
  obtain ⟨Fy,hFy,hFyW⟩ := hF y hy
  obtain ⟨M₀,_,hm₀⟩ :=
    bounded_real_scalar_L2_multiplier μ (F := Z) φ hφ.continuous.measurable 1 zero_le_one hφBound
  obtain ⟨M₁,_,hm₁⟩ :=
    bounded_real_scalar_L2_multiplier μ (F := JVal r 0 1) φ hφ.continuous.measurable 1 zero_le_one hφBound
  obtain ⟨N₁,_,hn₁⟩ := actual_bounded_first_jet_lower_L2_operator μ r dφ hdφ B hB.le hdφBound
  obtain ⟨R,_,hr⟩ :=
    actual_bounded_first_jet_metric_contraction_L2_operator μ r dlog hdlog B hB.le hdlogBound
  obtain ⟨C,_,hC⟩ := bounded_real_scalar_L2_multiplier μ (F := Z) zeroth hzeroth
    (4*B) (by positivity) hzerothBound
  let Q : H →L[ℝ] Lp Z 2 μ := Z0 - R.comp Z1 - C.comp Z0
  let m₀ := M₀.comp Z0
  let m₁ := M₁.comp Z1 + N₁.comp Z0
  let m : (i : Fin 2) → H →L[ℝ] Lp (JVal r 0 i.val) 2 μ :=
    Fin.cases (motive := fun i : Fin 2 => H →L[ℝ] Lp (JVal r 0 i.val) 2 μ) m₀
      (Fin.cases (motive := fun j : Fin 1 => H →L[ℝ] Lp (JVal r 0 j.succ.val) 2 μ) m₁
        (fun i => i.elim0))
  let Mj : H →L[ℝ] Jet 1 :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 2 => m i x)
      map_add' := by
        intro x z
        apply PiLp.ext
        intro i
        exact map_add (m i) x z
      map_smul' := by
        intro a x
        apply PiLp.ext
        intro i
        exact map_smul (m i) a x
      cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (m i).continuous) }
  have hcl : IsClosed (H : Set (Jet 1)) := by
    rw [hH]
    exact isClosed_closure
  letI : CompleteSpace H := hcl.completeSpace_coe
  let liftH := H.orthogonalProjectionOnto.comp Mj
  let Rz : H →L[ℝ] Lp Z 2 μ := Q - D.comp liftH
  let h : H := Rz.adjoint (zeroY y)
  obtain ⟨lower,_,_,_,hZlower,_⟩ :=
    original_scalar_sobolev_restriction E J S.atlas g μ Aref Dref hS.volume 0 1 (by decide)
  let hlow := lower (Homeomorph.setCongr hH h)
  let cut : Y := ⟨hlow.val, by
    change hlow.val ∈ (Y : Set (Jet 0))
    rw [hY]
    exact hlow.property⟩
  have hcut : zeroY cut = h.val.ofLp 0 := hZlower (Homeomorph.setCongr hH h)
  let v := y - cut
  refine ⟨h,cut,v,hcut,rfl,?_⟩
  intro W Kc hK hs hm ho
  have hCore :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hS hAdj hTan
  obtain ⟨c,hc⟩ := hCore W Kc hK hs hm ho
  let w : Core₁ := ⟨⟨c.val.val,c.val.property.1,
    fun i => c.val.property.2 ⟨i.val, by omega⟩⟩,c.property⟩
  let x : H := ⟨jet₁ w,by
    change jet₁ w ∈ (H : Set (Jet 1))
    rw [hH]
    exact subset_closure ⟨w,rfl⟩⟩
  have hw : w.val.val = W := hc
  have hz0 : (fun p => Z0 x p) =ᵐ[μ] Jt 0 0 W := by
    rw [← hw]
    exact hJet x w rfl 0
  have hz1 : (fun p => Z1 x p) =ᵐ[μ] Jt 0 1 W := by
    rw [← hw]
    exact hJet x w rfl 1
  let U : T := fun p => φ p • W p
  have hU : CovariantSobolev.SmoothTensor ad U := original_smooth_scalar_mul_tensor E J φ hφ 0 W hm
  have hUL : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 U := by
    intro s
    let Cₛ := S.atlas.charts s
    obtain ⟨η,hη,hηRead,hηDeck⟩ := ho s
    obtain ⟨f,hf,hfRead,hfDeck,_⟩ := hReg.2.2.2 s
    refine ⟨fun z => f z • η z, hf.smul hη, ?_, ?_⟩
    · intro z t
      let q := ASDAdjoint.coverPoint ν Cₛ.chart z
      change f z.val • η z.val t = Cₛ.fiberIsometry z
        (φ q • W q (fun i => ASDAdjoint.coverTangent ν Cₛ.chart z (t i)))
      rw [map_smul, hηRead z t, hfRead z]
    · intro j z hz t
      change f (ASDAdjoint.deckCoordinates ν j z) •
        η (ASDAdjoint.deckCoordinates ν j z)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (t i)) =
        Cₛ.isotropy j (f z • η z t)
      rw [map_smul, hfDeck j z hz, hηDeck j z hz t]
  have hsU (p : P) (hp : p.val ∉ Kc) : U p = 0 := by
    change φ p • W p = 0
    rw [hs p hp]
    apply ContinuousMultilinearMap.ext
    intro t
    change φ p • (0 : ASDAdjoint.Fiber S.bundle p) = 0
    simp
  obtain ⟨wu,xu,hwu,hxu,hi,hiEq,_⟩ := hFyW U Kc hK hsU hU hUL
  have hZj (i : Fin 2) :
      (fun q : P => originalJetComponent μ F i xu q) =ᵐ[μ] Jt 0 i.val U := by
    rw [← hwu]
    exact hJet xu wu hxu i
  have hLift : liftH x = xu := by
    have he : Mj x = xu.val := by
      apply PiLp.ext
      intro i
      fin_cases i
      · change M₀ (Z0 x) = Z0 xu
        apply Lp.ext
        filter_upwards [hm₀ (Z0 x), hz0, hZj 0] with p hp hx hu
        change M₀ (Z0 x) p = φ p • Z0 x p at hp
        change Z0 x p = Jt 0 0 W p at hx
        change Z0 xu p = Jt 0 0 U p at hu
        rw [hp,hx,hu,hZero,hZero,hScale φ W]
      · change M₁ (Z1 x) + N₁ (Z0 x) = Z1 xu
        apply Lp.ext
        filter_upwards [Lp.coeFn_add (M₁ (Z1 x)) (N₁ (Z0 x)),hm₁ (Z1 x),hn₁ (Z0 x),
          hz0,hz1,hZj 1] with p ha hp hn hx ht hu
        change (M₁ (Z1 x) + N₁ (Z0 x)) p = M₁ (Z1 x) p + N₁ (Z0 x) p at ha
        change M₁ (Z1 x) p = φ p • Z1 x p at hp
        change N₁ (Z0 x) p = scalarFirstJetProductLower r (dφ p) (Z0 x p) at hn
        change Z0 x p = Jt 0 0 W p at hx
        change Z1 x p = Jt 0 1 W p at ht
        change Z1 xu p = Jt 0 1 U p at hu
        rw [ha,hp,hn,hx,ht,hu]
        exact (actual_scalar_weight_first_jet_coefficient_identity E J g Aref Dref φ hφ W hm p).symm
    change H.orthogonalProjectionOnto (Mj x) = xu
    rw [he,H.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hTrace (p : P) : scalarSecondJetTrace r (Jt 0 2 W p) = coef (Δ₀ W) p := by
    refine (original_scalar_delta_core_trace_readout E J g Aref Dref W hm p).trans ?_
    apply PiLp.ext
    intro i
    exact one_mul _
  let valueU : P → Z := fun q => (φ q)⁻¹ • coef (Δ₀ U) q
  have hQ : ∀ᵐ p : P ∂μ, resolvent W p = valueU p + Q x p := by
    unfold valueU
    filter_upwards [hz0,hz1,hr (Z1 x),hC (Z0 x),Lp.coeFn_sub (Z0 x) (R (Z1 x)),
      Lp.coeFn_sub (Z0 x - R (Z1 x)) (C (Z0 x))] with p hx ht hrp hcp ha hb
    change Z0 x p = Jt 0 0 W p at hx
    change Z1 x p = Jt 0 1 W p at ht
    change R (Z1 x) p = scalarFirstJetMetricContraction r (dlog p) (Z1 x p) at hrp
    change C (Z0 x) p = zeroth p • Z0 x p at hcp
    change (Z0 x - R (Z1 x)) p = Z0 x p - R (Z1 x) p at ha
    change Q x p = (Z0 x - R (Z1 x)) p - C (Z0 x) p at hb
    have hDelta : Jt 0 0 (fun q => (φ q)⁻¹ • Δ₀ U q) p =
        scalarSecondJetTrace r (Jt 0 2 W p) +
        scalarFirstJetMetricContraction r (dlog p) (Jt 0 1 W p) +
        zeroth p • Jt 0 0 W p :=
      original_weight_conjugated_delta_coefficient_identity E J g Aref Dref φ hφ hNe W hm p
    rw [hZero, hScale (fun q => (φ q)⁻¹) (Δ₀ U), hTrace] at hDelta
    rw [hPlus,hb,ha,hrp,hcp,hx,ht,hDelta,hZero W]
    have cancel (a b c d : Z) : a + b = a + c + d + (b - c - d) := by abel
    exact cancel (coef (Δ₀ W) p) (coef W p)
      (scalarFirstJetMetricContraction r (dlog p) (Jt 0 1 W p)) (zeroth p • coef W p)
  let Iu (p : P) := inner ℝ ((φ p)⁻¹ • zeroY y p) (coef (Δ₀ U) p)
  let Iq (p : P) := inner ℝ (zeroY y p) (Q x p)
  have hIu : Integrable Iu μ := hi
  have hIq : Integrable Iq μ := L2.integrable_inner (𝕜 := ℝ) (zeroY y) (Q x)
  have he : test y W =ᵐ[μ] Iu + Iq := by
    filter_upwards [hQ] with p hp
    change inner ℝ (zeroY y p) (resolvent W p) =
      inner ℝ ((φ p)⁻¹ • zeroY y p) (coef (Δ₀ U) p) + inner ℝ (zeroY y p) (Q x p)
    rw [hp,inner_add_right]
    unfold valueU
    rw [real_inner_smul_left,real_inner_smul_right]
  have hiy : Integrable (test y W) μ := (hIu.add hIq).congr he.symm
  have hey : (∫ p : P, test y W p ∂μ) = inner ℝ h x := by
    rw [integral_congr_ae he]
    change (∫ p : P, Iu p + Iq p ∂μ) = inner ℝ (Rz.adjoint (zeroY y)) x
    rw [integral_add hIu hIq,show (∫ p, Iu p ∂μ) = Fy xu from hiEq,hFy,
      ContinuousLinearMap.adjoint_inner_left]
    change -inner ℝ (zeroY y) (D xu) + inner ℝ (zeroY y) (Q x) = inner ℝ (zeroY y) (Q x - D (liftH x))
    rw [hLift, inner_sub_right]
    ring
  refine ⟨w,x,hw,rfl,hiy,hey,?_⟩
  have h₂ : MemLp (Jt 0 2 W) 2 μ := by
    rw [← hc]
    exact c.val.property.2 (2 : Fin 3)
  have hΔ : MemLp (coef (Δ₀ W)) 2 μ :=
    ((scalarSecondJetTrace r).comp_memLp' h₂).ae_eq (Eventually.of_forall hTrace)
  let zΔ : Lp (JVal r 0 0) 2 μ := hΔ.toLp (coef (Δ₀ W))
  have hIres : (fun p : P => (zΔ + Z0 x) p) =ᵐ[μ] resolvent W := by
    filter_upwards [Lp.coeFn_add zΔ (Z0 x), hΔ.coeFn_toLp, hz0] with p hp hq hx
    change (zΔ + Z0 x) p = zΔ p + Z0 x p at hp
    change zΔ p = coef (Δ₀ W) p at hq
    change Z0 x p = Jt 0 0 W p at hx
    change (zΔ + Z0 x) p = resolvent W p
    rw [hp,hq,hx,hZero,hPlus]
  have hPair (z : Y) : Integrable (test z W) μ ∧
      (∫ p : P, test z W p ∂μ) = inner ℝ (zeroY z) (zΔ + Z0 x) := by
    have heq : test z W =ᵐ[μ] fun p => inner ℝ (zeroY z p) ((zΔ + Z0 x) p) := by
      filter_upwards [hIres] with p hp
      exact congrArg (inner ℝ (zeroY z p)) hp.symm
    exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr heq.symm,integral_congr_ae heq⟩
  have hstr :=
    (OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
      S hS).1
  have hdense :=
    OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets.the_actual_scalar_domain_has_dense_ambient_compact_cores_with_every_physical_jet_bounded
      S hS hAdj hTan region readTime (fun _ => True) hopen hDisj hread htEq
      (fun e => (hTimeM e).1) (fun e => ⟨p₀ e,(hp₀ e).1⟩) hstr hWeight 1 H hH
  have hGreen : inner ℝ (Z0 h) zΔ = inner ℝ (Z1 h) (Z1 x) := by
    have hclosed : IsClosed {z : H | inner ℝ (Z0 z) zΔ = inner ℝ (Z1 z) (Z1 x)} :=
      isClosed_eq (Z0.continuous.inner continuous_const) (Z1.continuous.inner continuous_const)
    refine closure_minimal ?_ hclosed (hdense h)
    rintro z ⟨a,t,hz,hKz,_⟩
    change inner ℝ (Z0 z) zΔ = inner ℝ (Z1 z) (Z1 x)
    let ambient (p : P) := (p.val : M)
    let S₀ := closure (ambient '' {p : P | a.val.val p 0 ≠ 0})
    have hS₀ : IsCompact S₀ := by
      have hb := original_completion_compact_body_isCompact disk t
      refine hb.of_isClosed_subset isClosed_closure (closure_minimal ?_ hb.isClosed)
      rintro _ ⟨p,hp,rfl⟩
      by_contra hnot
      exact hp (by rw [hKz p hnot]; rfl)
    let iso := originalScalarGradientCoefficientIsometry r
    have hZeroΔ : MemLp (Jt 0 0 (Δ₀ W)) 2 μ :=
      hΔ.ae_eq (Eventually.of_forall fun p => (hZero (Δ₀ W) p).symm)
    have hg : MemLp (fun p : P => iso (Jt 0 1 W p)) 2 μ :=
      iso.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
        (show MemLp (Jt 0 1 W) 2 μ by rw [← hw];exact w.val.property.2 (1 : Fin 2))
    have hflux :=
      OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff.the_same_original_compact_orbifold_test_has_green_pairing_and_the_exact_cutoff_flux
        S hTan hS S.reference Dref W a hm hS₀ (hZeroΔ.restrict _) (hg.restrict _)
    conv_lhs => rw [real_inner_comm,L2.inner_def]
    conv_rhs => rw [real_inner_comm,L2.inner_def]
    refine Eq.trans ?_ (hflux.2.2.1.trans ?_)
    · apply integral_congr_ae
      filter_upwards [hΔ.coeFn_toLp,hJet z a hz 0] with p hq ha
      change zΔ p = coef (Δ₀ W) p at hq
      change Z0 z p = Jt 0 0 a.val.val p at ha
      change inner ℝ (zΔ p) (Z0 z p) = inner ℝ (Δ₀ W p 0) (a.val.val p 0)
      rw [hq,ha,← hZero (Δ₀ W)]
      change inner ℝ (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) (Δ₀ W) 0 p)
        (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a.val.val 0 p) = _
      rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref,
        original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref]
      exact scalarPhysicalCoefficient_inner (V := Adj) (F := ad) g b (Δ₀ W) a.val.val p
    · apply integral_congr_ae
      filter_upwards [hz1,hJet z a hz 1] with p hx ha
      change Z1 x p = Jt 0 1 W p at hx
      change Z1 z p = Jt 0 1 a.val.val p at ha
      change inner ℝ (iso (Jt 0 1 W p)) (iso (Jt 0 1 a.val.val p)) =
        inner ℝ (Z1 x p) (Z1 z p)
      rw [hx,ha,iso.inner_map_map]
  have hhx : inner ℝ h x = inner ℝ (Z0 h) (Z0 x) + inner ℝ (Z1 h) (Z1 x) := by
    change inner ℝ (F h) (F x) = _
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    rfl
  refine ⟨(hPair v).1,?_⟩
  rw [(hPair v).2]
  have hv : zeroY v = zeroY y - zeroY cut := by rfl
  have hv0 : zeroY cut = Z0 h := hcut
  rw [hv,hv0,inner_sub_left,← (hPair y).2,hey,hhx,inner_add_right,hGreen]
  ring

end KnotHolonomy.ProofExecution20261113.OriginalDualReferenceRieszHasItsActualHomogeneousResidual
