import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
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
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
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

local instance (priority := high) actualCartanFluxBorel68Main
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalCartanTransitionsHaveTheirActualGreenFlux

universe u
private abbrev JVal (r p k : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p k

theorem the_same_actual_cartan_transitions_pair_with_every_negative_gradient_readout :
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
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A) (j : T),
    CovariantSobolev.SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let Δ := scalarNativeDeltaCore E J g A DA;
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
  ∀ (Dp Dm : H →L[ℝ] Lp GradF 2 μ), reads Dp Dm →
  ∀ col : Bool → ℝ →L[ℝ] Y,
    (∀ e, ∀ᵐ q : P ∂μ, zeroY (col e 1) q =
      (φ q)⁻¹ • coef (Δ (fun p => χ e p • j p)) q) →
    ∃ Gc : Bool → Lp GradF 2 μ,
      (∀ e, ∀ᵐ q : P ∂μ, Gc e q = (φ q)⁻¹ • grad (fun p => χ e p • j p) q) ∧
      (∀ e, ∀ᵐ q : P ∂μ, (q ∉ R e ∨ height q.val ∉ Set.Icc (2 : ℝ) 3) → Gc e q = 0) ∧
      ∀ e (v : H), inner ℝ (Gc e) (Dm v) = inner ℝ (zeroY (col e 1)) (v.val.ofLp 0)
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
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA j hj hOrb hj0 hCom Δ
  intro M H Core₁ jet₁ GradF grad reads Dp Dm hReads col hcol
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
  let aRef := β
  let model := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification
  have hSmoothA : CovariantSobolev.SmoothTensor ad aRef :=
    original_actual_adjoint_connection_difference_oneform_is_native_smooth E J model Aref Dref aRef DA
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
  let down (c : Core) : Core₁ := ⟨⟨c.val.val,c.val.property.1,
    fun i => c.val.property.2 ⟨i.val, by omega⟩⟩,c.property⟩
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
  obtain ⟨_,hpar,profile,_⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile.the_same_original_axis_supplies_every_dual_cartan_time_profile
      S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom
  obtain ⟨U,readTime,p₀,hU,hd,ho,hreg,ht,hm,hr,hp,cyl,hc,htc,hvol,hbox,Kb,hKb,hband⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hS
  have hUR : U = R := funext hU
  subst U
  obtain ⟨Λ,_,hΛ,hcut,_⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column S hS R readTime ho hd hreg hr
  have hχ (e : Bool) : χ e = fun p => Λ e 2 p.val := by
    funext p
    by_cases h : p ∈ R e
    · obtain ⟨z,hz,ha,rfl⟩ := (hreg e p).1 h
      have ez := (ht e _).symm.trans (hr e z hz ha)
      simp only [χ,if_pos h]
      rw [show height (ASDGeometry.endPoint G e z hz).val = z.2.val from ez]
      exact ((hΛ e 2 (by norm_num)).2.1 z).symm
    · simp only [χ, if_neg h]
      exact (image_eq_zero_of_notMem_tsupport (fun ht' => h ((hcut e 2 (by norm_num)).2.1 ht'))).symm
  have hstr :=
    (OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
      S hS).1
  have hdense :=
    OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets.the_actual_scalar_domain_has_dense_ambient_compact_cores_with_every_physical_jet_bounded
      S hS hAdj hTan R readTime (fun _ => True) ho hd hreg ht
      (fun e => (hm e).1) (fun e => ⟨p₀ e,(hp e).1⟩) hstr hWeight 1 H hH
  have enter :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hS hAdj hTan
  have hLift (W : T) (Kc : Set M) (hK : IsCompact Kc)
      (hk : ∀ p : P, p.val ∉ Kc → W p = 0)
      (hs : CovariantSobolev.SmoothTensor ad W)
      (hor : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 W) :
      ∃ z : H, ∀ᵐ p : P ∂μ, Dp z p = (φ p)⁻¹ • grad (fun q => φ q • W q) p := by
    obtain ⟨c,hc⟩ := enter W Kc hK hk hs hor
    let a := down c
    have hh : jet₁ a ∈ H := by
      change jet₁ a ∈ (H : Set (Jet 1))
      rw [hH]
      exact subset_closure (mem_range_self a)
    let z : H := ⟨jet₁ a,hh⟩
    refine ⟨z,?_⟩
    have ha : a.val.val = W := hc
    filter_upwards [hReads a z rfl] with p hp
    rw [← ha]
    exact hp.1
  have hj1 (p : P) : jet j p = 0 := by
    change CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) j 1 p = 0
    rw [original_unweighted_native_smooth_jet_is_original_CFC_readout E J g A DA 0 j hj 1 p]
    have he : AdjointHigherCovariantJets.smoothJetTensor E J g A DA j hj 1 p = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      refine (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A DA j hj 1 p) v).trans ?_
      rw [actual_scalar_first_jet_is_native_derivative E J g A DA j p v,hpar]
      rfl
    rw [he,map_zero]
  have gr (f : P → ℝ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (p : P) :
      grad (fun q => f q • j q) p = iso (scalarFirstJetProductLower r
        (fun i => mvfderiv (𝓡 4) f p (CovariantSobolev.metricFrame g p i)) (zero j p)) := by
    have hh : jet (fun q => f q • j q) p = f p • jet j p + scalarFirstJetProductLower r
        (fun i => mvfderiv (𝓡 4) f p (CovariantSobolev.metricFrame g p i)) (zero j p) :=
      actual_scalar_weight_first_jet_coefficient_identity E J g A DA f hf j hj p
    rw [hj1,smul_zero,zero_add] at hh
    exact congrArg iso hh
  have hχsmooth (e : Bool) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ e) := by
    rw [hχ e]
    exact (hcut e 2 (by norm_num)).1
  let band (e : Bool) : Set P := {q | q ∈ R e ∧ height q.val ∈ Set.Icc (2 : ℝ) 3}
  have hBand (e : Bool) : MeasurableSet (band e) := by
    have he : band e = R e ∩ (readTime e ⁻¹' Set.Icc (2 : ℝ) 3) := by
      ext p
      simp only [band,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,ht e,height]
    rw [he]
    exact (ho e).measurableSet.inter ((hm e).2 measurableSet_Icc)
  have hflat (e : Bool) (q : P) (hq : q ∉ band e) : ∃ c : ℝ, χ e =ᶠ[𝓝 q] fun _ => c := by
    rw [hχ e]
    have hc := hcut e 2 (by norm_num)
    by_cases hu : q ∈ R e
    · have htq : readTime e q ∉ Set.Icc (2 : ℝ) 3 := by
        rw [ht e q]
        exact fun h => hq ⟨hu,h⟩
      rcases lt_or_ge (readTime e q) 2 with hl|hl
      · refine ⟨0,?_⟩
        filter_upwards [(ho e).mem_nhds hu, (hm e).1.continuousAt.eventually (gt_mem_nhds hl)] with p hp hp'
        exact hc.2.2.2.1 p hp (le_of_lt hp')
      · have ht' : 2 + 1 < readTime e q := by
          rw [show (2 : ℝ) + 1 = 3 by norm_num]
          exact lt_of_not_ge fun h => htq ⟨hl,h⟩
        refine ⟨1,?_⟩
        filter_upwards [(ho e).mem_nhds hu, (hm e).1.continuousAt.eventually (lt_mem_nhds ht')] with p hp hp'
        exact hc.2.2.2.2.1 p hp (le_of_lt hp')
    · refine ⟨0,?_⟩
      have hn : q ∉ tsupport (fun p : P => Λ e 2 p.val) := fun h => hu (hc.2.1 h)
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with p hp
      exact image_eq_zero_of_notMem_tsupport (f := fun x : P => Λ e 2 x.val) hp
  let Vt (e : Bool) : T := fun q => χ e q • j q
  let raw (e : Bool) (q : P) := (φ q)⁻¹ • grad (Vt e) q
  have off (e : Bool) (q : P) (hq : q ∉ band e) : raw e q = 0 := by
    obtain ⟨c,hc⟩ := hflat e q hq
    have d0 : mvfderiv (𝓡 4) (χ e) q = 0 := by
      have he := hc.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
      ext v
      simpa [mvfderiv] using DFunLike.congr_fun he v
    dsimp only [raw,Vt]
    rw [gr _ (hχsmooth e),d0]
    suffices hh : scalarFirstJetProductLower r
        (fun i => (0 : Tan q →L[ℝ] ℝ) (CovariantSobolev.metricFrame g q i)) (zero j q) = 0 by
      rw [hh,map_zero,smul_zero]
    apply PiLp.ext
    intro i
    simp [scalarFirstJetProductLower]
  have hraw (e : Bool) : MemLp (raw e) 2 μ := by
    let η : ℝ → ℝ := fun t => Real.smoothTransition (t - 2) * (1 - Real.smoothTransition (t - 4))
    have hη : ContDiff ℝ ∞ η :=
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
    have hs : tsupport η ⊆ Set.Icc 2 5 := by
      refine closure_minimal ?_ isClosed_Icc
      intro t h
      constructor
      · by_contra! hlt
        exact h (by simp [η,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hlt.le)])
      · by_contra! hgt
        exact h (by simp [η,Real.smoothTransition.one_of_one_le (by linarith only [hgt] : 1 ≤ t - 4)])
    have hc : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
    have he : tsupport η ⊆ Set.Ioi 1 := fun _ h => lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hs h).1
    obtain ⟨f,hf,_,hfx,⟨Kc,hK,hk⟩,hfw,hfo⟩ := profile e η hη hc he
    let W : T := fun p => f p • j p
    obtain ⟨z,hz⟩ := hLift (neg W) Kc hK hk hfw hfo
    refine (memLp_congr_ae ?_).mp ((Lp.memLp (Dp z)).indicator (hBand e))
    filter_upwards [hz] with q hq
    by_cases hq' : q ∈ band e
    · have hq4 : readTime e q < 4 := by
        rw [ht e q]
        exact lt_of_le_of_lt hq'.2.2 (by norm_num)
      have hnear : f =ᶠ[𝓝 q] χ e := by
        filter_upwards [(ho e).mem_nhds hq'.1, (hm e).1.continuousAt.eventually (gt_mem_nhds hq4)] with p hp hp'
        have hp4 : readTime e p < 4 := hp'
        rw [ht e p] at hp4
        rw [hfx p hp]
        simp only [χ,height,if_pos hp,η,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hp4.le),
          sub_zero,mul_one]
      have heq : mvfderiv (𝓡 4) f q = mvfderiv (𝓡 4) (χ e) q := by
        have he' := hnear.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
        ext v
        exact DFunLike.congr_fun he' v
      rw [Set.indicator_of_mem hq',hq,hposneg]
      dsimp only [raw,Vt,W]
      rw [gr _ hf,gr _ (hχsmooth e),heq]
    · rw [Set.indicator_of_notMem hq',off e q hq']
  let Gc (e : Bool) := (hraw e).toLp (raw e)
  have hGc (e : Bool) : (fun q => Gc e q) =ᵐ[μ] raw e := (hraw e).coeFn_toLp
  refine ⟨Gc,hGc,?_,?_⟩
  · intro e
    filter_upwards [hGc e] with q hq
    intro hn
    rw [hq]
    exact off e q (fun h => hn.elim (fun h₁ => h₁ h.1) (fun h₂ => h₂ h.2))
  intro e h
  let V := Vt e
  have hsV : CovariantSobolev.SmoothTensor ad V :=
    original_smooth_scalar_mul_tensor E J _ (hχsmooth e) 0 j hj
  have hΔV : ∀ᵐ q : P ∂μ, zeroY (col e 1) q = (φ q)⁻¹ • coef (Δ V) q := hcol e
  have hGradV : ∀ᵐ q : P ∂μ, Gc e q = (φ q)⁻¹ • grad V q := hGc e
  have hΔm : MemLp (zero (Δ V)) 2 μ := by
    refine (memLp_congr_ae ?_).mp (hWtop.smul (Lp.memLp (zeroY (col e 1))))
    filter_upwards [hΔV] with q hq
    change φ q • zeroY (col e 1) q = zero (Δ V) q
    rw [hq,smul_smul,mul_inv_cancel₀ (hNe q),one_smul,hZeroCFC]
  have hGm : MemLp (grad V) 2 μ := by
    refine (memLp_congr_ae ?_).mp (hWtop.smul (Lp.memLp (Gc e)))
    filter_upwards [hGradV] with q hq
    change φ q • Gc e q = grad V q
    rw [hq,smul_smul,mul_inv_cancel₀ (hNe q),one_smul]
  symm
  have hclosed' : IsClosed {z : H | inner ℝ (zeroY (col e 1)) (Z0 z) = inner ℝ (Gc e) (Dm z)} :=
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
    let c := down d
    have hcd : c.val.val = U := hd
    have hkinv (q : P) (hq : q.val ∉ Kc) : neg c.val.val q = 0 := by
      change (φ q)⁻¹ • c.val.val q = 0
      rw [hcd,hKU q hq,smul_zero]
    obtain ⟨z',hz'⟩ := hLift (neg c.val.val) Kc hKc hkinv (hSmoothInv c) (hOrbInv c)
    have hm : MemLp (grad U) 2 μ := by
      refine (memLp_congr_ae ?_).mp (hWtop.smul (Lp.memLp (Dp z')))
      filter_upwards [hz'] with p hp
      change φ p • Dp z' p = grad U p
      rw [hp,hposneg,hcd,smul_smul,mul_inv_cancel₀ (hNe p),one_smul]
    let Rinv := iso.symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine (memLp_congr_ae ?_).mp (Lp.memLp (Rinv.compLpL 2 μ (hm.toLp (grad U))))
    filter_upwards [Rinv.coeFn_compLpL (hm.toLp (grad U)),hm.coeFn_toLp] with p hp hq
    rw [hp,hq]
    exact iso.symm_apply_apply _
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
  change inner ℝ (zeroY (col e 1)) (Z0 z) = inner ℝ (Gc e) (Dm z)
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ (hflux.2.2.1.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hΔV,hJet z a hz 0] with p hp ha
    change Z0 z p = Jt 0 0 a.val.val p at ha
    change inner ℝ (zeroY (col e 1) p) (Z0 z p) = inner ℝ (Δ V p 0) (U p 0)
    rw [hp,ha,hZero,real_inner_smul_left,hZeroInner]
    change _ = inner ℝ (Δ V p 0) ((φ p)⁻¹ • a.val.val p 0)
    rw [real_inner_smul_right]
  · apply integral_congr_ae
    filter_upwards [hGradV,hReads a z hz] with p hp hu
    change inner ℝ (grad V p) (grad U p) = inner ℝ (Gc e p) (Dm z p)
    have hu' : Dm z p = φ p • grad U p := hu.2
    rw [hp,hu',real_inner_smul_left,real_inner_smul_right,← mul_assoc,inv_mul_cancel₀ (hNe p),one_mul]

end KnotHolonomy.ProofExecution20261113.OriginalCartanTransitionsHaveTheirActualGreenFlux
