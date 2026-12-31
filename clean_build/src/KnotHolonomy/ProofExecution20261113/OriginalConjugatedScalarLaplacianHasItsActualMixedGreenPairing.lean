import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualConjugateGreenOpenBorel
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalConjugatedScalarLaplacianHasItsActualMixedGreenPairing

universe u
private abbrev JVal (r p k : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p k

theorem the_same_actual_weighted_scalar_laplacian_pairing_is_its_conjugate_gradient_pairing :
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
  let H := KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule
    E J S.atlas g μ Aref Dref 0 1;
  let Core₁ := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 1;
  let jet₁ := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 1;
  let GradF := EuclideanSpace ℝ (Fin (4 * ASDDomains.coefficientDimension));
  let grad := fun (V : T) (p : P) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 1 p);
  let reads := fun (Dp Dm : H →L[ℝ] Lp GradF 2 μ) =>
    ∀ (a : Core₁) (v : H), v.val = jet₁ a → ∀ᵐ p : P ∂μ,
      Dp v p = (φ p)⁻¹ • grad (fun q => φ q • a.val.val q) p ∧
      Dm v p = φ p • grad (fun q => (φ q)⁻¹ • a.val.val q) p;
  ∃ (lower : X →L[ℝ] H) (Dp Dm : H →L[ℝ] Lp GradF 2 μ),
    (∀ x : X, (lower x).val = scalarJetRestrict μ (show 1 ≤ 2 by decide) x.val) ∧
    DenseRange lower ∧ reads Dp Dm ∧
    ∀ (x : X) (h : H), inner ℝ (zeroY (L x)) (h.val.ofLp 0) = inner ℝ (Dp (lower x)) (Dm h)
:= by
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
  intro T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted Δ L hL
  intro M H Core₁ jet₁ GradF grad reads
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
  obtain ⟨_, hdlog, _, _, hdlogBound, _⟩ :=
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
  let aRef := β
  let model := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification
  have hSmoothA : CovariantSobolev.SmoothTensor ad aRef :=
    original_actual_adjoint_connection_difference_oneform_is_native_smooth E J model Aref Dref aRef DA
  let readA (q : P) : JVal r 1 0 :=
    CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b (aRef q)
  have hA0Bound : MemLp readA ∞ μ := by
    obtain ⟨C,hC,hCb⟩ :=
      same_original_raw_actual_zeroJet_has_uniform_Linfty_jet_norm_bound S hS 1 S.order hS.order_admissible
    have hz : MemLp (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH) ∞ μ := by
      rw [memLp_iff]
      exact (hCb aH).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top))
    have hw : MemLp φ ∞ μ := memLp_top_of_bound hφ.continuous.aestronglyMeasurable 1
      (Eventually.of_forall hφBound)
    have he : readA =ᵐ[μ] fun q => φ q •
        (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH) q := by
      filter_upwards [hAWeighted] with q hq
      have hRead : CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) aRef q = readA q := by
        simp [CovariantWeakSobolev.weightedTensor,readA,CFCMetricReadout.originalTensorReadout] <;> rfl
      exact hRead.symm.trans hq
    exact (memLp_congr_ae he).2 (hw.smul hz)
  obtain ⟨Aactual,hAc,_⟩ :=
    OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection.the_actual_smooth_adjoint_one_form_gives_the_original_su2_and_native_adjoint_connections
      S β hSmoothA
  let smoothA : E.SmoothConnection := ⟨A, by
    have hAeq : Aactual.val.val = A := hAc
    rw [← hAeq]
    exact Aactual.val.property⟩
  have hSmoothConnection : Aactual.val = smoothA := Subtype.ext hAc
  let Aphys : ASDConfiguration.SmoothSU2Connection E :=
    ⟨smoothA, hSmoothConnection ▸ Aactual.property⟩
  have hφInv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (φ q)⁻¹) := hφ.inv₀ hNe
  let pos (V : T) : T := fun q => φ q • V q
  let neg (V : T) : T := fun q => (φ q)⁻¹ • V q
  have hposneg (V : T) : (fun q => φ q • neg V q) = V := by
    funext q
    change φ q • ((φ q)⁻¹ • V q) = _
    rw [smul_smul,mul_inv_cancel₀ (hNe q),one_smul]
  have hSmoothInv (a : Core₁) : CovariantSobolev.SmoothTensor ad (neg a.val.val) :=
    original_smooth_scalar_mul_tensor E J _ hφInv 0 a.val.val a.val.property.1
  have hOrbInv (a : Core₁) : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (neg a.val.val) := by
    intro s
    let Cₛ := S.atlas.charts s
    obtain ⟨η,hη,hηRead,hηDeck⟩ := a.property s
    obtain ⟨f,hf,hfRead,hfDeck,hpos,_⟩ := hReg.2.2.2 s
    refine ⟨fun z => (f z)⁻¹ • η z, (hf.inv (fun z hz => (hpos z hz).ne')).smul hη, ?_, ?_⟩
    · intro z t
      let q := ASDAdjoint.coverPoint ν Cₛ.chart z
      change (f z.val)⁻¹ • η z.val t = Cₛ.fiberIsometry z
        ((φ q)⁻¹ • a.val.val q (fun i => ASDAdjoint.coverTangent ν Cₛ.chart z (t i)))
      rw [map_smul,hηRead z t,hfRead z]
    · intro j z hz t
      change (f (ASDAdjoint.deckCoordinates ν j z))⁻¹ •
        η (ASDAdjoint.deckCoordinates ν j z)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (t i)) =
        Cₛ.isotropy j ((f z)⁻¹ • η z t)
      rw [map_smul,hfDeck j z hz,hηDeck j z hz t]
  let encX : X ≃ₜ ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 2 := Homeomorph.setCongr hX
  let liftCore (c : Core) := encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 c)
  let down (c : Core) : Core₁ := ⟨⟨c.val.val,c.val.property.1,
    fun i => c.val.property.2 ⟨i.val, by omega⟩⟩,c.property⟩
  let R : X →L[ℝ] Jet 1 := (scalarJetRestrictCLM μ (show 1 ≤ 2 by decide)).comp X.subtypeL
  obtain ⟨res,_,_,hres,_,_⟩ :=
    original_scalar_sobolev_restriction E J S.atlas g μ Aref Dref hS.volume 1 2 (by decide)
  have hRange (x : X) : R x ∈ H := by
    change R x ∈ (H : Set (Jet 1))
    rw [hH]
    change scalarJetRestrict μ (show 1 ≤ 2 by decide) (encX x).val ∈ Native 1
    rw [← hres]
    exact (res (encX x)).property
  let lower := R.codRestrict H hRange
  have hdown (c : Core) : (lower (liftCore c)).val = jet₁ (down c) := rfl
  have hstr :=
    (OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
      S hS).1
  have hdense :=
    OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets.the_actual_scalar_domain_has_dense_ambient_compact_cores_with_every_physical_jet_bounded
      S hS hAdj hTan region readTime (fun _ => True) hopen hDisj hread htEq
      (fun e => (hTimeM e).1) (fun e => ⟨p₀ e,(hp₀ e).1⟩) hstr hWeight 1 H hH
  have enter :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hS hAdj hTan
  have hDense : DenseRange lower := by
    intro v
    refine closure_mono ?_ (hdense v)
    rintro z ⟨a,t,hz,hKz,_⟩
    obtain ⟨c,hc⟩ := enter a.val.val _ (original_completion_compact_body_isCompact disk t)
      hKz a.val.property.1 a.property
    refine ⟨liftCore c,Subtype.ext ?_⟩
    have he : down c = a := Subtype.ext (Subtype.ext hc)
    rw [hdown,he,hz]
  let iso := originalScalarGradientCoefficientIsometry r
  let Q := iso.toContinuousLinearEquiv.toContinuousLinearMap
  let jet (V : T) := CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 1
  let zero (V : T) := CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 0
  have hZeroCFC (v : T) (q : P) : zero v q = coef v q := by
    change CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) v 0 q = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g A DA v]
    apply PiLp.ext
    intro idx
    exact one_mul _
  let C := originalCFCOneFormCommutatorBilinear r b
  have hChange (V : T) (hs : CovariantSobolev.SmoothTensor ad V) (q : P) :
      jet V q = Jt 0 1 V q + C (readA q) (coef V q) := by
    have hh : jet V q - Jt 0 1 V q = C (readA q) (coef V q) :=
      (congrArg₂ (fun X Y => X-Y)
        (original_unweighted_native_smooth_jet_is_original_CFC_readout E J g A DA 0 V hs 1 q)
        (original_unweighted_native_smooth_jet_is_original_CFC_readout E J g Aref Dref 0 V hs 1 q)).trans
      (original_actual_scalar_first_CFC_jet_difference_is_same_fixed_bilinear_value
        E J g Aref Dref β DA V hs q)
    exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)
  obtain ⟨GradLow,_,hlow⟩ := actual_bounded_first_jet_lower_L2_operator μ r dlog hdlog B hB.le hdlogBound
  obtain ⟨Mult,hMult⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier μ C readA hA0Bound
  let raw := Z1 + Mult.comp Z0
  let drift := GradLow.comp Z0
  let Dp := (Q.compLpL 2 μ).comp (raw + drift)
  let Dm := (Q.compLpL 2 μ).comp (raw - drift)
  have hRaw (a : Core₁) (v : H) (hv : v.val = jet₁ a) :
      (fun q : P => raw v q) =ᵐ[μ] jet a.val.val := by
    filter_upwards [hJet v a hv 0,hJet v a hv 1,hMult (Z0 v),Lp.coeFn_add (Z1 v) (Mult (Z0 v))]
      with q h0 h1 hm ha
    change Z0 v q = Jt 0 0 a.val.val q at h0
    change Z1 v q = Jt 0 1 a.val.val q at h1
    change Mult (Z0 v) q = C (readA q) (Z0 v q) at hm
    change raw v q = Z1 v q + Mult (Z0 v) q at ha
    change raw v q = jet a.val.val q
    rw [ha,hm,h0,h1,hZero,hChange _ a.val.property.1]
  have hLow (a : Core₁) (v : H) (hv : v.val = jet₁ a) :
      ∀ᵐ q : P ∂μ, drift v q = (φ q)⁻¹ • scalarFirstJetProductLower r (dφ q) (zero a.val.val q) := by
    filter_upwards [hlow (Z0 v),hJet v a hv 0] with q hl h0
    change drift v q = scalarFirstJetProductLower r (dlog q) (Z0 v q) at hl
    change Z0 v q = Jt 0 0 a.val.val q at h0
    rw [hl,h0,hZero,hZeroCFC]
    apply PiLp.ext
    intro idx
    change ((φ q)⁻¹ * dφ q (idx.1 (0 : Fin 1))) * _ = (φ q)⁻¹ * (dφ q (idx.1 (0 : Fin 1)) * _)
    exact mul_assoc _ _ _
  have hReads : reads Dp Dm := by
    intro a v hv
    filter_upwards [hRaw a v hv,hLow a v hv,Lp.coeFn_add (raw v) (drift v),
      Lp.coeFn_sub (raw v) (drift v),Q.coeFn_compLpL (raw v + drift v),
      Q.coeFn_compLpL (raw v - drift v)] with q hr hd hsum hdiff hp hm
    change raw v q = jet a.val.val q at hr
    change (raw v + drift v) q = raw v q + drift v q at hsum
    change (raw v - drift v) q = raw v q - drift v q at hdiff
    change Dp v q = Q ((raw v + drift v) q) at hp
    change Dm v q = Q ((raw v - drift v) q) at hm
    have hp0 : jet (pos a.val.val) q =
        φ q • jet a.val.val q + scalarFirstJetProductLower r (dφ q) (zero a.val.val q) :=
      actual_scalar_weight_first_jet_coefficient_identity E J g A DA φ hφ a.val.val a.val.property.1 q
    have hm0 : jet a.val.val q = φ q • jet (neg a.val.val) q +
        scalarFirstJetProductLower r (dφ q) (zero (neg a.val.val) q) := by
      have ht := actual_scalar_weight_first_jet_coefficient_identity E J g A DA φ hφ
        (neg a.val.val) (hSmoothInv a) q
      rw [hposneg] at ht
      exact ht
    have hn0 : zero (neg a.val.val) q = (φ q)⁻¹ • zero a.val.val q := by
      rw [hZeroCFC,hZeroCFC]
      exact map_smul (CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b) (φ q)⁻¹ (a.val.val q)
    constructor
    · change Dp v q = (φ q)⁻¹ • Q (jet (pos a.val.val) q)
      rw [hp,hsum,hr,hd,← map_smul Q,hp0,smul_add,smul_smul,inv_mul_cancel₀ (hNe q),one_smul]
    · change Dm v q = φ q • Q (jet (neg a.val.val) q)
      rw [hm,hdiff,hr,hd,hm0,hn0,map_smul,add_sub_cancel_right,map_smul]
  refine ⟨lower,Dp,Dm,fun _ => rfl,hDense,hReads,?_⟩
  have hCoreDense : DenseRange liftCore :=
    original_core_dense_in_carrier E J S.atlas g μ Aref Dref 0 2 X encX
  have hYcont : Continuous zeroY := (originalJetComponent μ Y.subtypeL (0 : Fin 1)).continuous
  have hWtop : MemLp φ ∞ μ := memLp_top_of_bound hφ.continuous.aestronglyMeasurable 1
    (Eventually.of_forall hφBound)
  have hZeroInner (F G : T) (q : P) :
      inner ℝ (coef F q) (coef G q) = inner ℝ (F q 0) (G q 0) := by
    rw [← hZero F,← hZero G]
    change inner ℝ (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) F 0 q)
      (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) G 0 q) = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref,
      original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref]
    exact scalarPhysicalCoefficient_inner (V := Adj) (F := ad) g b F G q
  intro x h
  have hclosed : IsClosed {x : X | inner ℝ (zeroY (L x)) (Z0 h) = inner ℝ (Dp (lower x)) (Dm h)} :=
    isClosed_eq ((hYcont.comp L.continuous).inner continuous_const)
      ((Dp.continuous.comp lower.continuous).inner continuous_const)
  refine closure_minimal ?_ hclosed (hCoreDense x)
  rintro _ ⟨c,rfl⟩
  let x₀ := liftCore c
  let V := pos c.val.val
  have hsV : CovariantSobolev.SmoothTensor ad V :=
    original_smooth_scalar_mul_tensor E J φ hφ 0 c.val.val c.val.property.1
  have hΔV : ∀ᵐ q : P ∂μ, zeroY (L x₀) q = (φ q)⁻¹ • coef (Δ V) q :=
    hL c x₀ rfl
  have hGradV : ∀ᵐ q : P ∂μ, Dp (lower x₀) q = (φ q)⁻¹ • grad V q :=
    (hReads (down c) (lower x₀) (hdown c)).mono fun _ hq => hq.1
  have hΔm : MemLp (zero (Δ V)) 2 μ := by
    refine (memLp_congr_ae ?_).mp (hWtop.smul (Lp.memLp (zeroY (L x₀))))
    filter_upwards [hΔV] with q hq
    change φ q • zeroY (L x₀) q = zero (Δ V) q
    rw [hq,smul_smul,mul_inv_cancel₀ (hNe q),one_smul,hZeroCFC]
  have hGm : MemLp (grad V) 2 μ := by
    refine (memLp_congr_ae ?_).mp (hWtop.smul (Lp.memLp (Dp (lower x₀))))
    filter_upwards [hGradV] with q hq
    change φ q • Dp (lower x₀) q = grad V q
    rw [hq,smul_smul,mul_inv_cancel₀ (hNe q),one_smul]
  have hclosed' : IsClosed {z : H | inner ℝ (zeroY (L x₀)) (Z0 z) = inner ℝ (Dp (lower x₀)) (Dm z)} :=
    isClosed_eq (continuous_const.inner Z0.continuous) (continuous_const.inner Dm.continuous)
  refine closure_minimal ?_ hclosed' (hdense h)
  rintro z ⟨a,t,hz,hKz,_⟩
  let U := neg a.val.val
  let Kc := originalCompletionCompactBody disk t
  have hKc : IsCompact Kc := original_completion_compact_body_isCompact disk t
  have hKU (q : P) (hq : q.val ∉ Kc) : U q = 0 := by
    change (φ q)⁻¹ • a.val.val q = 0
    rw [hKz q hq,smul_zero]
  have hSmU : CovariantSobolev.SmoothTensor ad U := hSmoothInv a
  have hOrbU : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 U := hOrbInv a
  obtain ⟨d,hd⟩ := enter U Kc hKc hKU hSmU hOrbU
  have hU₀ : MemLp (zero U) 2 μ := by
    rw [← hd]
    exact (memLp_congr_ae (Eventually.of_forall fun q =>
      (hZero d.val.val q).trans (hZeroCFC d.val.val q).symm)).mp
      (show MemLp (Jt 0 0 d.val.val) 2 μ from d.val.property.2 (0 : Fin 3))
  have hU₁ : MemLp (jet U) 2 μ := by
    rw [← hd]
    exact (memLp_congr_ae (hRaw (down d) _ (hdown d))).mp (Lp.memLp _)
  let test : ASDDomains.OrbifoldCore E J S.atlas g μ A DA 0 1 :=
    ⟨⟨U,hSmU,by
      intro i
      fin_cases i
      · exact hU₀
      · exact hU₁⟩,hOrbU⟩
  let ambient (p : P) := (p.val : M)
  have hK₀ : IsCompact (closure (ambient '' {p : P | U p 0 ≠ 0})) := by
    refine hKc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hKc.isClosed)
    rintro _ ⟨p,hp,rfl⟩
    by_contra hnot
    exact hp (by rw [hKU p hnot];rfl)
  have hflux :=
    OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff.the_same_original_compact_orbifold_test_has_green_pairing_and_the_exact_cutoff_flux
      S hTan hS Aphys DA V test hsV hK₀ (hΔm.restrict _) (hGm.restrict _)
  change inner ℝ (zeroY (L x₀)) (Z0 z) = inner ℝ (Dp (lower x₀)) (Dm z)
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ (hflux.2.2.1.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hΔV,hJet z a hz 0] with p hp ha
    change Z0 z p = Jt 0 0 a.val.val p at ha
    change inner ℝ (zeroY (L x₀) p) (Z0 z p) = inner ℝ (Δ V p 0) (U p 0)
    rw [hp,ha,hZero,real_inner_smul_left,hZeroInner]
    change _ = inner ℝ (Δ V p 0) ((φ p)⁻¹ • a.val.val p 0)
    rw [real_inner_smul_right]
  · apply integral_congr_ae
    filter_upwards [hGradV,hReads a z hz] with p hp hu
    change inner ℝ (grad V p) (grad U p) = inner ℝ (Dp (lower x₀) p) (Dm z p)
    have hu' : Dm z p = φ p • grad U p := hu.2
    rw [hp,hu',real_inner_smul_left,real_inner_smul_right,← mul_assoc,inv_mul_cancel₀ (hNe p),one_mul]

end KnotHolonomy.ProofExecution20261113.OriginalConjugatedScalarLaplacianHasItsActualMixedGreenPairing
