import KnotHolonomy.ProofExecution20261113.OriginalConjugatedScalarLaplacianHasItsActualMixedGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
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

local instance (priority := high) actualMultiplierTestOpenBorel
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalReciprocalScalarEquationHasItsActualMultiplierTest

universe u
private abbrev JVal (r p k : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p k

theorem the_same_conjugate_green_gradients_test_the_actual_full_axis_reciprocal_multiplier :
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
  let good := fun (w : P → ℝ) =>
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ w ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      ∃ f : Model 4 → ℝ, ContDiffOn ℝ ∞ f U ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          f z.val = w (ASDAdjoint.coverPoint ν C.chart z)) ∧
        ∀ j : ℤ, ∀ z ∈ U, f (ASDAdjoint.deckCoordinates ν j z) = f z;
  let α := fun (w : P → ℝ) (p : P) => (φ p * φ p) * w p;
  let «ω» := fun (w : P → ℝ) (p : P) (i : Fin 4) =>
    ((φ p)⁻¹ * (φ p)⁻¹) * mvfderiv (𝓡 4) (α w) p (CovariantSobolev.metricFrame g p i);
  let drop := fun (w : P → ℝ) (z : H) (p : P) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (scalarFirstJetProductLower ASDDomains.coefficientDimension («ω» w p) (z.val.ofLp 0 p));
  ∃ (lower : X →L[ℝ] H) (Dp Dm : H →L[ℝ] Lp GradF 2 μ),
    (∀ x : X, (lower x).val = scalarJetRestrict μ (show 1 ≤ 2 by decide) x.val) ∧
    DenseRange lower ∧ reads Dp Dm ∧
    (∀ (x : X) (h : H), inner ℝ (zeroY (L x)) (h.val.ofLp 0) = inner ℝ (Dp (lower x)) (Dm h)) ∧
    ∀ (h : H), (∀ v : H, inner ℝ (Dp v) (Dm h) = 0) →
    ∀ (w : P → ℝ), good w → (∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖w p‖ ≤ B ∧ ‖«ω» w p‖ ≤ B) →
    ∀ z : H,
      Integrable (fun p => w p * inner ℝ (Dm z p) (Dm h p)) μ ∧
      Integrable (fun p => inner ℝ (drop w z p) (Dm h p)) μ ∧
      (∫ p, inner ℝ (w p • Dm z p + drop w z p) (Dm h p) ∂μ) = 0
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
  intro M H Core₁ jet₁ GradF grad reads good α «ω» drop
  obtain ⟨lower,Dp,Dm,hLower,hd,hr,hg⟩ :=
    OriginalConjugatedScalarLaplacianHasItsActualMixedGreenPairing.the_same_actual_weighted_scalar_laplacian_pairing_is_its_conjugate_gradient_pairing
      S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted L hL
  refine ⟨lower,Dp,Dm,hLower,hd,hr,hg,?_⟩
  intro h hWeak w hw hBnd
  obtain ⟨B,hB,hBw⟩ := hBnd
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
  obtain ⟨region,readTime,p₀,_,hDisj,hopen,hread,htEq,hTimeM,_,hp₀,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hS
  have hH : (H : Set (Jet 1)) = Native 1 :=
    KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule_carrier
      E J S.atlas g μ Aref Dref 0 1
  let F : H →L[ℝ] Jet 1 := H.subtypeL
  let Z0 : H →L[ℝ] Lp (JVal r 0 0) 2 μ := originalJetComponent μ F (0 : Fin 2)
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
  have hφInv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (φ q)⁻¹) := hφ.inv₀ hNe
  let neg (V : T) : T := fun q => (φ q)⁻¹ • V q
  have hSmoothInv (a : Core₁) : CovariantSobolev.SmoothTensor ad (neg a.val.val) :=
    original_smooth_scalar_mul_tensor E J _ hφInv 0 a.val.val a.val.property.1
  have hOrbW (a : Core₁) : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (fun q => w q • a.val.val q) := by
    intro s
    let Cₛ := S.atlas.charts s
    obtain ⟨η,hη,hηRead,hηDeck⟩ := a.property s
    obtain ⟨f,hf,hfRead,hfDeck⟩ := hw.2 s
    refine ⟨fun z => (f z) • η z, hf.smul hη, ?_, ?_⟩
    · intro z t
      let q := ASDAdjoint.coverPoint ν Cₛ.chart z
      change (f z.val) • η z.val t = Cₛ.fiberIsometry z
        ((w q) • a.val.val q (fun i => ASDAdjoint.coverTangent ν Cₛ.chart z (t i)))
      rw [map_smul,hηRead z t,hfRead z]
    · intro j z hz t
      change (f (ASDAdjoint.deckCoordinates ν j z)) •
        η (ASDAdjoint.deckCoordinates ν j z)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (t i)) =
        Cₛ.isotropy j ((f z) • η z t)
      rw [map_smul,hfDeck j z hz,hηDeck j z hz t]
  let encX : X ≃ₜ ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 2 := Homeomorph.setCongr hX
  let liftCore (c : Core) := encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 c)
  let down (c : Core) : Core₁ := ⟨⟨c.val.val,c.val.property.1,
    fun i => c.val.property.2 ⟨i.val, by omega⟩⟩,c.property⟩
  have hdown (c : Core) : (lower (liftCore c)).val = jet₁ (down c) := hLower _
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
  let dα (p : P) (i : Fin 4) := mvfderiv (𝓡 4) (α w) p (CovariantSobolev.metricFrame g p i)
  have hα : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (α w) := (hφ.mul hφ).mul hw.1
  have hdα := original_actual_preferred_scalar_differential_coefficients_measurable g hTan (α w) hα
  have hmω : Measurable («ω» w) := by
    apply measurable_pi_lambda
    intro i
    exact (hφ.continuous.measurable.inv.mul hφ.continuous.measurable.inv).mul hdα.eval
  have hwTop : MemLp w ∞ μ := memLp_top_of_bound hw.1.continuous.aestronglyMeasurable B
    (Eventually.of_forall fun p => (hBw p).1)
  let scl : ℝ →L[ℝ] GradF →L[ℝ] GradF :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ GradF)
  obtain ⟨Mw,hMw⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier μ scl w hwTop
  obtain ⟨Tω,_,hTω⟩ := actual_bounded_first_jet_lower_L2_operator μ r («ω» w) hmω B hB
    (fun p => (hBw p).2)
  let Wz := Mw.comp Dm
  let Dz := ((Q.compLpL 2 μ).comp Tω).comp Z0
  have hWz (z : H) : ∀ᵐ p : P ∂μ, Wz z p = w p • Dm z p :=
    hMw (Dm z)
  have hDz (z : H) : ∀ᵐ p : P ∂μ, Dz z p = drop w z p := by
    filter_upwards [hTω (Z0 z),Q.coeFn_compLpL (Tω (Z0 z))] with p ht hq
    change Tω (Z0 z) p = scalarFirstJetProductLower r («ω» w p) (Z0 z p) at ht
    change Dz z p = Q (Tω (Z0 z) p) at hq
    change Dz z p = Q (scalarFirstJetProductLower r («ω» w p) (Z0 z p))
    rw [hq,ht]
  intro z
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (Wz z) (Dm h)).congr ?_,
    (L2.integrable_inner (𝕜 := ℝ) (Dz z) (Dm h)).congr ?_,?_⟩
  · filter_upwards [hWz z] with p hp
    change inner ℝ (Wz z p) (Dm h p) = _
    rw [hp,real_inner_smul_left]
  · filter_upwards [hDz z] with p hp
    change inner ℝ (Dz z p) (Dm h p) = _
    rw [hp]
  suffices inner ℝ ((Wz + Dz) z) (Dm h) = 0 by
    rw [L2.inner_def] at this
    refine Eq.trans ?_ this
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (Wz z) (Dz z),hWz z,hDz z] with p hp hw' hd'
    change (Wz z + Dz z) p = Wz z p + Dz z p at hp
    change _ = inner ℝ ((Wz z + Dz z) p) (Dm h p)
    rw [hp,hw',hd']
  have hclosed : IsClosed {z : H | inner ℝ ((Wz + Dz) z) (Dm h) = 0} :=
    isClosed_eq ((Wz + Dz).continuous.inner continuous_const) continuous_const
  refine closure_minimal ?_ hclosed (hdense z)
  rintro z ⟨a,t,hz,hKz,_⟩
  let V : T := fun p => w p • a.val.val p
  let U := neg a.val.val
  have hSmV : CovariantSobolev.SmoothTensor ad V :=
    original_smooth_scalar_mul_tensor E J w hw.1 0 a.val.val a.val.property.1
  obtain ⟨c,hc⟩ := enter V _ (original_completion_compact_body_isCompact disk t)
    (fun p hp => by change w p • a.val.val p = 0; rw [hKz p hp,smul_zero]) hSmV (hOrbW a)
  have hpV : (fun p => φ p • (down c).val.val p) = (fun p => α w p • U p) := by
    funext p
    change φ p • c.val.val p = ((φ p * φ p) * w p) • ((φ p)⁻¹ • a.val.val p)
    rw [hc]
    change φ p • (w p • a.val.val p) = _
    rw [smul_smul,smul_smul]
    congr 1
    field_simp [hNe p] <;> ring
  have hReplace : (Wz + Dz) z = Dp (lower (liftCore c)) := by
    apply Lp.ext
    filter_upwards [hr (down c) _ (hdown c),hr a z hz,hJet z a hz 0,
      Lp.coeFn_add (Wz z) (Dz z),hWz z,hDz z] with p hp hm h0 ha hw' hd'
    have hp' : Dp (lower (liftCore c)) p = (φ p)⁻¹ • grad (fun q => φ q • (down c).val.val q) p := hp.1
    have hm' : Dm z p = φ p • Q (jet U p) := hm.2
    change Z0 z p = Jt 0 0 a.val.val p at h0
    change Dz z p = Q (scalarFirstJetProductLower r («ω» w p) (Z0 z p)) at hd'
    change (Wz z + Dz z) p = Wz z p + Dz z p at ha
    rw [hpV] at hp'
    have step : jet (fun q => α w q • U q) p =
        α w p • jet U p + scalarFirstJetProductLower r (dα p) (zero U p) :=
      actual_scalar_weight_first_jet_coefficient_identity E J g A DA (α w) hα U (hSmoothInv a) p
    have hU : zero U p = (φ p)⁻¹ • coef a.val.val p := by
      rw [hZeroCFC]
      exact map_smul (CFCMetricReadout.originalTensorReadout (V := Adj) ad g p b) (φ p)⁻¹ (a.val.val p)
    have hscalar : (φ p)⁻¹ * α w p = w p * φ p := by
      change (φ p)⁻¹ * (φ p * φ p * w p) = _
      field_simp [hNe p] <;> ring
    have hpr : scalarFirstJetProductLower r («ω» w p) (Z0 z p) =
        (φ p)⁻¹ • scalarFirstJetProductLower r (dα p) (zero U p) := by
      rw [h0,hZero,hU,map_smul,smul_smul]
      apply PiLp.ext
      intro idx
      change ((φ p)⁻¹ * (φ p)⁻¹ * dα p (idx.1 (0 : Fin 1))) * _ =
        ((φ p)⁻¹ * (φ p)⁻¹) * (dα p (idx.1 (0 : Fin 1)) * _)
      exact mul_assoc _ _ _
    change (Wz z + Dz z) p = Dp (lower (liftCore c)) p
    rw [ha,hw',hd',hm',hp']
    change _ = (φ p)⁻¹ • Q (jet (fun q => α w q • U q) p)
    rw [step,map_add Q,map_smul Q,smul_add,smul_smul (φ p)⁻¹ (α w p),hscalar,hpr,
      map_smul Q,smul_smul (w p) (φ p)]
  change inner ℝ ((Wz + Dz) z) (Dm h) = 0
  rw [hReplace,hWeak]

end KnotHolonomy.ProofExecution20261113.OriginalReciprocalScalarEquationHasItsActualMultiplierTest
