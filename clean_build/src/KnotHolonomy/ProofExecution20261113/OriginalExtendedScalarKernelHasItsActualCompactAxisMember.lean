import KnotHolonomy.ProofExecution20261113.OriginalDualScalarPairingReadsBothActualCartanSlopes
import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAmbientTimeCutoffsHaveCompactSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmAtlasFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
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

local instance (priority := high) actualCompactAxisBorel107
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalExtendedScalarKernelHasItsActualCompactAxisMember
universe u
open private parallelTrace from KnotHolonomy.ProofExecution20261113.OriginalDualScalarPairingReadsBothActualCartanSlopes
open private constant_open_scalar_jets from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets
open private profile_smoothOn_cover from KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
open private jetAt_add smooth_add from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

theorem the_same_two_end_scalar_extension_has_its_actual_compact_axis_member :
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
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  ∃ (c : Core) (x₀ : X),
    c.val.val = (fun q => (φ q)⁻¹ • ((1 - χ false q - χ true q) • j q)) ∧
    (∃ Kc : Set (Completion.Ambient disk), IsCompact Kc ∧ ∀ q : P, q.val ∉ Kc → c.val.val q = 0) ∧
    x₀.val = coreJet c ∧
    ∀ col : Bool → ℝ →L[ℝ] Y,
    (∀ e, ∀ᵐ q : P ∂μ, zeroY (col e 1) q =
      (φ q)⁻¹ • coef (Δ (fun p => χ e p • j p)) q) →
    L x₀ + col false 1 + col true 1 = 0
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
  intro L hL
  letI : BorelSpace P := ⟨rfl⟩
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hPos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hNe (q : P) : φ q ≠ 0 := (hPos q).ne'
  have hφInv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (φ q)⁻¹) := hφ.inv₀ hNe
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
  have enter :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hS hAdj hTan
  have hχsmooth (e : Bool) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ e) := by
    rw [hχ e]
    exact (hcut e 2 (by norm_num)).1
  obtain ⟨_,hAmbient,hCompact,_,_⟩ :=
    OriginalASDSameAmbientTimeCutoffsHaveCompactSupport.the_same_two_original_ambient_time_profiles_give_a_smooth_compact_cutoff
      disk G 2 (by norm_num) (fun e => Λ e 2) (fun e => hΛ e 2 (by norm_num))
  let σ : Completion.Ambient disk → ℝ := fun x => 1 - Λ false 2 x - Λ true 2 x
  let V : T := fun q => σ q.val • j q
  let W : T := fun q => (φ q)⁻¹ • V q
  let Ue : Bool → T := fun e q => χ e q • j q
  have hσ (q : P) : σ q.val = 1 - χ false q - χ true q := by
    simp only [σ,hχ]
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => σ p.val) :=
    hAmbient.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hV : CovariantSobolev.SmoothTensor ad V :=
    original_smooth_scalar_mul_tensor E J _ hs 0 j hj
  have hW' : CovariantSobolev.SmoothTensor ad W :=
    original_smooth_scalar_mul_tensor E J _ hφInv 0 V hV
  have hUe (e : Bool) : CovariantSobolev.SmoothTensor ad (Ue e) :=
    original_smooth_scalar_mul_tensor E J _ (hχsmooth e) 0 j hj
  have hOrbW : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 W := by
    intro s
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let F := ASDGeometry.uniformizingMap G ν C.chart
    obtain ⟨η,hη,hηRead,hηDeck⟩ := hOrb s
    obtain ⟨f,hf,hfr,hfd,hfp,_,he⟩ := hReg.2.2.2 s
    have hLift (e : Bool) : ContDiffOn ℝ ∞ (Λ e 2 ∘ F) U := by
      let O := U ∩ F ⁻¹' (endMap e '' domain)
      let t := actualCompletedHeight disk ∘ F
      have hU : IsOpen U := C.uniformizing_open
      have hF : ContinuousOn F U :=
        C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
          (fun _ hx => hx)
      have hO : IsOpen O := (he e).1
      have ht' : ContDiffOn ℝ ∞ t O := (he e).2.1
      have hc : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (x - 2)) :=
        Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
      apply profile_smoothOn_cover hU hF hO ht' hc
      · intro x hx
        obtain ⟨z,_,hz⟩ := hx.2
        change Λ e 2 (F x) = Real.smoothTransition (actualCompletedHeight disk (F x) - 2)
        rw [← hz,actualCompletedHeight_openEnd]
        exact (hΛ e 2 (by norm_num)).2.1 z
      · intro x hx hw
        obtain ⟨z,hz,hEq⟩ := (hΛ e 2 (by norm_num)).2.2 hw
        exact ⟨hx,⟨z,lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hz,hEq⟩⟩
    have hcov : ContDiffOn ℝ ∞ (σ ∘ F) U :=
      (contDiffOn_const.sub (hLift false)).sub (hLift true)
    refine ⟨fun z => (f z)⁻¹ • (σ (F z) • η z),
      (hf.inv (fun z hz => (hfp z hz).ne')).smul (hcov.smul hη),?_,?_⟩
    · intro z t
      let q := ASDAdjoint.coverPoint ν C.chart z
      change (f z.val)⁻¹ • (σ q.val • η z.val t) = C.fiberIsometry z
        ((φ q)⁻¹ • (σ q.val • j q (fun i => ASDAdjoint.coverTangent ν C.chart z (t i))))
      rw [map_smul,map_smul,hηRead z t,hfr z]
    · intro k z hz t
      change (f (ASDAdjoint.deckCoordinates ν k z))⁻¹ •
        (σ (F (ASDAdjoint.deckCoordinates ν k z)) • η (ASDAdjoint.deckCoordinates ν k z)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (t i))) =
        C.isotropy k ((f z)⁻¹ • (σ (F z) • η z t))
      have hd' : F (ASDAdjoint.deckCoordinates ν k z) = F z := C.deck_base k z hz
      rw [map_smul,map_smul,hfd k z hz,hd',hηDeck k z hz t]
  have hvan : ∀ q : P, q.val ∉ tsupport σ → W q = 0 := by
    intro q hq
    change (φ q)⁻¹ • (σ q.val • j q) = 0
    have hv : (φ q)⁻¹ * σ q.val = 0 := by
      rw [image_eq_zero_of_notMem_tsupport hq,mul_zero]
    exact (smul_smul (φ q)⁻¹ (σ q.val) (j q)).trans
      ((congrArg (fun r : ℝ => r • j q) hv).trans (zero_smul ℝ (j q)))
  obtain ⟨c,hc⟩ := enter W (tsupport σ) hCompact hvan hW' hOrbW
  have hmem : coreJet c ∈ (X : Set (Jet 2)) := by
    rw [hX]
    exact subset_closure (mem_range_self c)
  let x₀ : X := ⟨coreJet c,hmem⟩
  refine ⟨c,x₀,?_,⟨tsupport σ,hCompact,?_⟩,rfl,?_⟩
  · rw [hc]
    funext q
    change (φ q)⁻¹ • (σ q.val • j q) = _
    rw [hσ]
  · rw [hc]
    exact hvan
  have hun : (fun p => φ p • c.val.val p) = V := by
    funext q
    rw [hc]
    exact smul_inv_smul₀ (hNe q) (V q)
  have hl := hL c x₀ rfl
  rw [hun] at hl
  have hDj (q : P) : Δ j q = 0 := by
    let f : P → ℝ := fun _ => 1
    have hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f := contMDiff_const
    have h0 := fun x z =>
      (constant_open_scalar_jets g f hf Set.univ isOpen_univ 1 (fun _ _ => rfl)
        q (Set.mem_univ _) x z).2
    have hz : originalRealScalarLaplacian g f hf q = 0 := by
      simp [originalRealScalarLaplacian,h0]
    have hh := parallelTrace S A DA j hj hpar f hf q
    rw [hz] at hh
    have hu : (fun p => f p • j p) = j := funext fun p => one_smul ℝ (j p)
    rw [hu] at hh
    exact hh.trans (zero_smul ℝ (j q))
  have hadd (F H : T) (hF : CovariantSobolev.SmoothTensor ad F)
      (hH : CovariantSobolev.SmoothTensor ad H) (q : P) :
      Δ (F + H) q = Δ F q + Δ H q := by
    apply ContinuousMultilinearMap.ext
    intro a
    rw [show a = 0 from Subsingleton.elim _ _]
    let e := CovariantSobolev.tangentFrame (n := 4) q
    let D := (CovariantSobolev.metricGram g q)⁻¹
    change -(∑ i : Fin 4, ∑ k : Fin 4, D i k •
      CovariantSobolev.jetAt ad g DA.val (F + H) 2 q ![e i,e k]) =
      -(∑ i : Fin 4, ∑ k : Fin 4, D i k •
        CovariantSobolev.jetAt ad g DA.val F 2 q ![e i,e k]) +
      -(∑ i : Fin 4, ∑ k : Fin 4, D i k •
        CovariantSobolev.jetAt ad g DA.val H 2 q ![e i,e k])
    rw [← neg_add]
    apply congrArg Neg.neg
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact (congrArg (fun v : Adj q => D i k • v)
      (jetAt_add E J g A DA F H hF hH 2 q ![e i,e k])).trans (smul_add _ _ _)
  have hsum : V + Ue false + Ue true = j := by
    funext q
    change σ q.val • j q + χ false q • j q + χ true q • j q = j q
    have hcoef : σ q.val + χ false q + χ true q = 1 := by rw [hσ]; ring
    exact (congrArg (fun v => v + χ true q • j q)
      (add_smul (σ q.val) (χ false q) (j q)).symm).trans
        ((add_smul (σ q.val + χ false q) (χ true q) (j q)).symm.trans
          ((congrArg (fun r : ℝ => r • j q) hcoef).trans (one_smul ℝ (j q))))
  have hz (q : P) : Δ V q + Δ (Ue false) q + Δ (Ue true) q = 0 := by
    rw [← hadd V _ hV (hUe false),← hadd _ _ (smooth_add E J V _ hV (hUe false)) (hUe true),hsum]
    exact hDj q
  intro col hcol
  apply Subtype.ext
  apply PiLp.ext
  intro i
  have hi : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
  subst i
  change zeroY (L x₀) + zeroY (col false 1) + zeroY (col true 1) = 0
  apply Lp.ext
  filter_upwards [hl,hcol false,hcol true,
    Lp.coeFn_add (zeroY (L x₀)) (zeroY (col false 1)),
    Lp.coeFn_add (zeroY (L x₀) + zeroY (col false 1)) (zeroY (col true 1)),
    Lp.coeFn_zero Z 2 μ] with q hq hf ht hab habc hzero
  rw [habc,Pi.add_apply,hab,Pi.add_apply,hzero,Pi.zero_apply,hq,hf,ht]
  let B := CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b
  change (φ q)⁻¹ • B (Δ V q) + (φ q)⁻¹ • B (Δ (Ue false) q) +
    (φ q)⁻¹ • B (Δ (Ue true) q) = 0
  rw [← smul_add,← smul_add,← map_add,← map_add,hz,map_zero,smul_zero]

end KnotHolonomy.ProofExecution20261113.OriginalExtendedScalarKernelHasItsActualCompactAxisMember

end

attribute [local instance high] actualCompactAxisBorel107
