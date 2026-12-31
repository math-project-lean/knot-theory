import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
open KnotHolonomy.ProofExecution20261113

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 560000

/- The codomain of the measure map also reduces to the exact underlying
   open subtype. Keep its measurable structure literally borel P there. -/
local instance (priority := high) originalDualComplementOpenBorel44
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

open private actual_cover_image_and_fibers cutoff_mul_is_smooth from KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore

namespace KnotHolonomy.ProofExecution20261113.OriginalLowScalarCokernelTestsEveryActualFullAxisField
universe u

theorem the_original_scalar_annihilator_is_weakly_harmonic_through_the_full_axis :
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
  ∀ DA : ASDAdjoint.NativeAdjointConnection E J A,
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  let dual := fun (y : Y) (p : P) => (φ p)⁻¹ • zeroY y p;
  let M := Completion.Ambient disk;
  ∀ y : Y,
    (∀ Kc : Set M, IsCompact Kc →
      MemLp (dual y) 2 (μ.restrict ((Subtype.val : P → M) ⁻¹' Kc))) ∧
    ∀ (W : T) (Kc : Set M), IsCompact Kc → (∀ q : P, q.val ∉ Kc → W q = 0) →
      CovariantSobolev.SmoothTensor ad W → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 W →
      let pair := fun p : P => inner ℝ (dual y p) (coef (Δ W) p);
      ∃ (a : Core) (x : X), a.val.val = (fun p : P => (φ p)⁻¹ • W p) ∧
        x.val = coreJet a ∧ Integrable pair μ ∧
        (∫ p : P, pair p ∂μ) = inner ℝ y (L x) ∧
        (y ∈ L.rangeᗮ → (∫ p : P, pair p ∂μ) = 0) := by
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
  intro E J g Aref Dref b ad hG Adj Tan AdjMap TanMap hAdj hTan μ Z
  intro T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA Δ L hL dual M y
  letI : BorelSpace P := ⟨rfl⟩
  obtain ⟨_,hφ,hPos,hLift⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hG (fun _ => True) hWeight
  have hNonzero (p : P) : φ p ≠ 0 := (hPos p).1.ne'
  have hInv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => (φ p)⁻¹) := hφ.inv₀ hNonzero
  constructor
  · intro Kc hK
    /- A neighborhood in the completed space, including at each missing axis
       point. On the chart use the same positive lift, not a lower bound on
       an arbitrary punctured compact. -/
    have localBound (x : M) : ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
        ∃ C : ℝ, ∀ p : P, p.val ∈ O → ‖(φ p)⁻¹‖ ≤ C := by
      by_cases hx : x ∈ Set.range (Completion.surfaceMap disk)
      · obtain ⟨s,rfl⟩ := hx
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let F := ASDGeometry.uniformizingMap G ν C.chart
        let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
        have hAxisData :=
          @KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
            K disk ν omega S s
        have hx₀ : x₀ ∈ U := hAxisData.1
        have hxCenter : F x₀ = Completion.surfaceMap disk s := hAxisData.2.2.1
        have hU : IsOpen U := C.uniformizing_open
        obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
        let Q := Metric.closedBall x₀ (R/2)
        let D := Metric.ball x₀ (R/2)
        have hQ : IsCompact Q := isCompact_closedBall _ _
        have hQU : Q ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRU
        have hDQ : D ⊆ Q := Metric.ball_subset_closedBall
        obtain ⟨hOpenImage,_⟩ := actual_cover_image_and_fibers G ν C.positive_order C.chart
        have hO : IsOpen (F '' D) := hOpenImage D Metric.isOpen_ball (hDQ.trans hQU)
        obtain ⟨w,hw,hr,_,hp,_,_⟩ := hLift s
        have hw' : ContinuousOn (fun z => ‖(w z)⁻¹‖) U :=
          (hw.inv (fun z hz => (hp z hz).ne')).continuousOn.norm
        obtain ⟨B,hB⟩ := hQ.bddAbove_image (hw'.mono hQU)
        refine ⟨F '' D,hO,⟨x₀,Metric.mem_ball_self (half_pos hR),hxCenter⟩,B,?_⟩
        intro p hp'
        obtain ⟨z,hz,hzp⟩ := hp'
        have hzOff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart := by
          refine ⟨hQU (hDQ hz),?_⟩
          change F z ∉ Set.range (Completion.surfaceMap disk)
          rw [hzp]
          exact p.property
        let liftPoint : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z,hzOff⟩
        have hpLift : ASDAdjoint.coverPoint ν C.chart liftPoint = p := Subtype.ext hzp
        have hwp : w z = φ p := (hr liftPoint).trans (congrArg φ hpLift)
        rw [← hwp]
        exact hB ⟨z,hDQ hz,rfl⟩
      · let p : P := ⟨x,hx⟩
        let C := ‖(φ p)⁻¹‖ + 1
        let W := (fun q : P => ‖(φ q)⁻¹‖) ⁻¹' Set.Iio C
        have hW : IsOpen W := isOpen_Iio.preimage hInv.continuous.norm
        have hp : p ∈ W := by
          change ‖(φ p)⁻¹‖ < ‖(φ p)⁻¹‖ + 1
          exact lt_add_one _
        refine ⟨Subtype.val '' W,G.complementOpen.isOpen.isOpenMap_subtype_val W hW,
          ⟨p,hp,rfl⟩,C,?_⟩
        intro q hq
        obtain ⟨r,hr,e⟩ := hq
        have e' : r = q := Subtype.ext e
        subst q
        exact le_of_lt (show ‖(φ r)⁻¹‖ < C from hr)
    choose O hO hxO B hB using localBound
    have cover : Kc ⊆ ⋃ x : M, O x := fun x _ => Set.mem_iUnion.mpr ⟨x,hxO x⟩
    obtain ⟨t,ht⟩ := hK.elim_finite_subcover O hO cover
    let C : ℝ := ∑ x ∈ t, |B x|
    let W := (Subtype.val : P → M) ⁻¹' Kc
    have hW : MeasurableSet W := by
      letI : BorelSpace ↥G.complementOpen := ⟨rfl⟩
      exact (hK.isClosed.preimage (continuous_subtype_val : Continuous (Subtype.val : P → M))).measurableSet
    have hLp : MemLp (zeroY y) 2 (μ.restrict W) :=
      (Lp.memLp (zeroY y)).mono_measure Measure.restrict_le_self
    refine (hLp.norm.const_mul C).mono' (hInv.continuous.aestronglyMeasurable.smul hLp.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hW] with p hp
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (ht hp)
    obtain ⟨hxt,hxp⟩ := Set.mem_iUnion.mp hx
    have hBC : |B x| ≤ C := Finset.single_le_sum (f := fun z => |B z|) (fun _ _ => abs_nonneg _) hxt
    change ‖(φ p)⁻¹ • zeroY y p‖ ≤ C * ‖zeroY y p‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hB x p hxp).trans ((le_abs_self _).trans hBC)) (norm_nonneg _)
  · intro W Kc hK hW hSmooth hOrb pair
    let v : T := fun p => (φ p)⁻¹ • W p
    have hS : CovariantSobolev.SmoothTensor ad v :=
      cutoff_mul_is_smooth S (fun p => (φ p)⁻¹) W hInv hSmooth
    have hO : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v := by
      intro s
      let C := S.atlas.charts s
      obtain ⟨θ,hθ,hθRead,hθDeck⟩ := hOrb s
      obtain ⟨w,hw,hr,hd,hp,_,_⟩ := hLift s
      refine ⟨(fun z => (w z)⁻¹ • θ z),(hw.inv (fun z hz => (hp z hz).ne')).smul hθ,?_,?_⟩
      · intro z u
        dsimp only [v]
        rw [ContinuousMultilinearMap.smul_apply,hr z,hθRead z u,ContinuousMultilinearMap.smul_apply,map_smul]
      · intro k z hz u
        rw [ContinuousMultilinearMap.smul_apply,hd k z hz,hθDeck k z hz u,ContinuousMultilinearMap.smul_apply,map_smul]
    have hCore :=
      KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
        S hG hAdj hTan
    have hz (q : P) (hq : q.val ∉ Kc) : v q = 0 := by
      dsimp only [v]
      rw [hW q hq]
      apply ContinuousMultilinearMap.ext
      intro u
      rw [ContinuousMultilinearMap.smul_apply,ContinuousMultilinearMap.zero_apply,smul_zero]
    obtain ⟨a,ha⟩ := hCore v Kc hK hz hS hO
    let x : X := ⟨coreJet a,by
      change coreJet a ∈ (X : Set (Jet 2))
      rw [hX]
      exact subset_closure ⟨a,rfl⟩⟩
    have hRead := hL a x rfl
    have e : (fun p => φ p • a.val.val p) = W := by
      rw [ha]
      funext p
      exact smul_inv_smul₀ (hNonzero p) (W p)
    rw [e] at hRead
    have eq : pair =ᵐ[μ] fun p => inner ℝ (zeroY y p) (zeroY (L x) p) := by
      filter_upwards [hRead] with p h
      dsimp only [pair,dual]
      rw [h,real_inner_smul_left,real_inner_smul_right]
    have hHilbertPair (y z : Y) :
        inner ℝ y z = ∫ p : P, inner ℝ (zeroY y p) (zeroY z p) ∂μ := by
      change inner ℝ y.val z.val = _
      rw [PiLp.inner_apply]
      rw [show (Finset.univ : Finset (Fin 1)) = {0} from by decide,Finset.sum_singleton]
      exact L2.inner_def (𝕜 := ℝ) (zeroY y) (zeroY z)
    have hPair := (integral_congr_ae eq).trans (hHilbertPair y (L x)).symm
    refine ⟨a,x,ha,rfl,(L2.integrable_inner (𝕜 := ℝ) (zeroY y) (zeroY (L x))).congr eq.symm,hPair,?_⟩
    intro hy
    exact hPair.trans ((L.range.mem_orthogonal' y).mp hy (L x) ⟨x,rfl⟩)

end KnotHolonomy.ProofExecution20261113.OriginalLowScalarCokernelTestsEveryActualFullAxisField
