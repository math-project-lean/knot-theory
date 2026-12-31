import KnotHolonomy.ProofExecution20261113.OriginalDualReferenceRieszHasItsActualHomogeneousResidual
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport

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

local instance (priority := high) originalRieszComplementOpenBorel58
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothRieszResidualVanishesAtTheTrueAxis

universe u

private theorem vanishByClipping {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (μ : Measure P) (s : P → ℝ) (χ : ℕ → P → ℝ)
    (G d : ℕ → P → F) (C : ℝ)
    (hm : Integrable (fun p => (s p)^2) μ)
    (hd : ∀ n p, ‖d n p‖ ≤ C * s p)
    (hlim : ∀ p, ∀ᶠ n in atTop, χ n p = 1 ∧ d n p = 0)
    (hg : ∀ n, let g := fun p =>
        (χ n p)^2 * (s p)^2 + ((χ n p)^2 * ‖G n p‖^2 + 2 * (χ n p * inner ℝ (G n p) (d n p)));
      Integrable g μ ∧ (∫ p, g p ∂μ) = 0) :
    (∫ p, (s p)^2 ∂μ) = 0 := by
  let g (n : ℕ) (p : P) :=
    (χ n p)^2 * (s p)^2 + ((χ n p)^2 * ‖G n p‖^2 + 2 * (χ n p * inner ℝ (G n p) (d n p)))
  let f (n : ℕ) (p : P) := min (g n p) ((s p)^2)
  have hi (n : ℕ) : Integrable (f n) μ := by
    have hh : Integrable (g n) μ := (hg n).1
    refine (((hh.add hm).sub (hh.sub hm).norm).const_mul (1/2 : ℝ)).congr ?_
    apply Eventually.of_forall
    intro p
    change (1/2 : ℝ) * (g n p + (s p)^2 - ‖g n p - (s p)^2‖) = min (g n p) ((s p)^2)
    rw [Real.norm_eq_abs]
    rcases le_total (g n p) ((s p)^2) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hb (n : ℕ) (p : P) : ‖f n p‖ ≤ (1+(C : ℝ) ^ 2)*(s p)^2 := by
    have he := sq_nonneg ‖χ n p • G n p + d n p‖
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left,
      mul_pow, sq_abs] at he
    have hc := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hd n p))).mpr (hd n p)
    rw [mul_pow] at hc
    rw [Real.norm_eq_abs, abs_le]
    change -( (1+(C : ℝ) ^ 2)*(s p)^2) ≤ min (g n p) ((s p)^2) ∧
      min (g n p) ((s p)^2) ≤ (1+(C : ℝ) ^ 2)*(s p)^2
    have hn : 0 ≤ (s p)^2 := sq_nonneg _
    have hx : 0 ≤ (C : ℝ) ^ 2*(s p)^2 := mul_nonneg (sq_nonneg _) hn
    constructor
    · apply le_min
      · unfold g
        linarith only [he,hc,hn,mul_nonneg (sq_nonneg (χ n p)) hn]
      · linarith only [hn,hx]
    · exact (min_le_right _ _).trans (by linarith only [hx])
  have hf (p : P) : Tendsto (fun n => f n p) atTop (𝓝 ((s p)^2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim p] with n h
    simp only [f,g,h.1,h.2,one_pow,one_mul,inner_zero_right,mul_zero,add_zero]
    exact (min_eq_right (le_add_of_nonneg_right (sq_nonneg _))).symm
  have ht : Tendsto (fun n => ∫ p, f n p ∂μ) atTop (𝓝 (∫ p, (s p)^2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun p => (1+(C : ℝ) ^ 2)*(s p)^2)
      (fun n => (hi n).aestronglyMeasurable) (hm.const_mul _)
      (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hf)
  refine le_antisymm (le_of_tendsto ht (Eventually.of_forall fun n => ?_)) (integral_nonneg fun _ => sq_nonneg _)
  exact (integral_mono (hi n) (hg n).1 (fun p => min_le_left _ _)).trans_eq (hg n).2

theorem the_actual_smooth_homogeneous_reference_residual_is_zero :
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
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
  let Jet := ASDDomains.JetSpace μ 0 0;
  ∀ Y : Submodule ℝ Jet, (Y : Set Jet) = Native →
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  let M := Completion.Ambient disk;
  let Δ₀ := scalarNativeDeltaCore E J g Aref Dref;
  let test := fun (z : Y) (W : T) (p : P) => inner ℝ (zeroY z p) (coef (Δ₀ W + W) p);
  ∀ v : Y,
    (∀ (a : Core) (Kc : Set M), IsCompact Kc → (∀ p : P, p.val ∉ Kc → a.val.val p = 0) →
      (∫ p : P, test v a.val.val p ∂μ) = 0) →
    (∃ w : T, CovariantSobolev.SmoothTensor ad w ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 w ∧
      (∀ᵐ p : P ∂μ, coef w p = zeroY v p)) → v = 0 := by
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
  intro T coef Core Native Jet Y hY zeroY M Δ₀ test v weak rep
  obtain ⟨w,hm,ho,hw⟩ := rep
  letI : BorelSpace P := ⟨rfl⟩
  let r := ASDDomains.coefficientDimension
  let Core₁ := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 1
  let jet := fun (V : T) (k : ℕ) => CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V k
  let zero := fun (V : T) => jet V 0
  let iso := originalScalarGradientCoefficientIsometry r
  let grad := fun (V : T) (p : P) => iso (jet V 1 p)
  have hz (V : T) (p : P) : zero V p = coef V p := by
    change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0 p = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref V]
    apply PiLp.ext
    intro i
    exact one_mul _
  have hcmp (V U : T) (p : P) : inner ℝ (coef V p) (coef U p) = inner ℝ (V p 0) (U p 0) := by
    rw [← hz V,← hz U]
    change inner ℝ (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0 p)
      (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) U 0 p) = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref,
      original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref]
    exact scalarPhysicalCoefficient_inner (V := Adj) (F := ad) g b V U p
  have hnorm (V : T) (p : P) : ‖coef V p‖ = ‖V p 0‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    exact hcmp V V p
  have hl : Integrable (fun p => ‖coef w p‖^2) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) (zeroY v) (zeroY v)).congr ?_
    filter_upwards [hw] with p hp
    rw [hp,real_inner_self_eq_norm_sq]
  obtain ⟨region,readTime,_,_,hDisj,hopen,hread,_,_,hTime,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hS
  obtain ⟨Λ,_,_,hcut,hχ,hevent,⟨B,hB,hbd⟩,hχA,_⟩ :=
    OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest.the_same_original_moving_two_end_cutoff_has_compact_full_cover_green_data
      S hTan hS region readTime hopen hDisj hread hTime
  let χA := fun (n : ℕ) (x : M) => 1 - Λ false (3+(n : ℝ)) x - Λ true (3+(n : ℝ)) x
  let χ := fun (n : ℕ) (p : P) => χA n p.val
  have hsm (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ n) := (hχ n).1
  have hr (n : ℕ) (p : P) : 0 ≤ χ n p ∧ χ n p ≤ 1 := (hχ n).2.1 p
  have hnext (n : ℕ) (p : P) (hp : χ (n+1) p ≠ 1) : χ n p = 0 := by
    have aux (e : Bool) (he : p ∈ region e) : χ n p = 0 := by
      apply (hχ n).2.2.2.1 e p he
      by_contra! ht
      apply hp
      apply (hχ (n+1)).2.2.1 e p he
      push_cast
      linarith only [ht]
    by_cases hf : p ∈ region false
    · exact aux false hf
    by_cases ht : p ∈ region true
    · exact aux true ht
    let a := 3+((n+1 : ℕ) : ℝ)
    have ha : 1 < a := by unfold a; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hzero (e : Bool) (hne : p ∉ region e) : Λ e a p.val = 0 := by
      by_contra hc
      exact hne ((hcut e a ha).2.1 (subset_closure (show p ∈ Function.support (fun q : P => Λ e a q.val) from hc)))
    exact (hp (by change 1 - Λ false a p.val - Λ true a p.val = 1; rw [hzero false hf,hzero true ht];ring)).elim
  let W (n : ℕ) : T := fun p => (χ n p)^2 • w p
  let Kc := fun n : ℕ => tsupport (χA n)
  have hK (n : ℕ) : IsCompact (Kc n) := (hχA n).2.1
  have hw0 (n : ℕ) (p : P) (he : χ n p = 0) : W n p = 0 := by
    apply ContinuousMultilinearMap.ext
    intro t
    change (χ n p)^2 • w p t = 0
    rw [he]
    simp
  have hs (n : ℕ) (p : P) (hp : p.val ∉ Kc n) : W n p = 0 := by
    refine hw0 n p ?_
    by_contra hc
    exact hp (subset_closure (show p.val ∈ Function.support (χA n) from hc))
  have hW (n : ℕ) : CovariantSobolev.SmoothTensor ad (W n) :=
    original_smooth_scalar_mul_tensor E J (fun q => (χ n q)^2) (by simp only [pow_two]; exact (hsm n).mul (hsm n)) 0 w hm
  have hOrb (n : ℕ) : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (W n) := by
    intro s
    let Cₛ := S.atlas.charts s
    let F := ASDGeometry.uniformizingMap G ν Cₛ.chart
    obtain ⟨η,hη,hηRead,hηDeck⟩ := ho s
    obtain ⟨hf,hfDeck⟩ := (hχA n).2.2.1 s
    refine ⟨fun z => (χA n (F z))^2 • η z,(by simp only [pow_two]; exact (hf.mul hf).smul hη),?_,?_⟩
    · intro z t
      let q := ASDAdjoint.coverPoint ν Cₛ.chart z
      change (χ n q)^2 • η z.val t = Cₛ.fiberIsometry z
        ((χ n q)^2 • w q (fun i => ASDAdjoint.coverTangent ν Cₛ.chart z (t i)))
      rw [map_smul,hηRead z t]
    · intro j z hz t
      change (χA n (F (ASDAdjoint.deckCoordinates ν j z)))^2 •
        η (ASDAdjoint.deckCoordinates ν j z)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (t i)) =
        Cₛ.isotropy j ((χA n (F z))^2 • η z t)
      have hd : χA n (F (ASDAdjoint.deckCoordinates ν j z)) = χA n (F z) := hfDeck j hz
      rw [map_smul,hd,hηDeck j z hz t]
  have hCore :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hS hAdj hTan
  choose a ha using fun n => hCore (W n) (Kc n) (hK n) (hs n) (hW n) (hOrb n)
  let small : ℕ → Core₁ := fun n =>
    ⟨⟨(a n).val.val,(a n).val.property.1,
      fun i => (a n).val.property.2 ⟨i.val, by omega⟩⟩,(a n).property⟩
  have ha1 (n : ℕ) : (small n).val.val = W n := ha n
  have hv (n : ℕ) (p : P) (hp : χ (n+1) p = 1) : W (n+1) p = w p := by
    apply ContinuousMultilinearMap.ext
    intro t
    change (χ (n+1) p)^2 • w p t = w p t
    rw [hp,one_pow,one_smul]
  have hWV (n : ℕ) : W n = fun p => (χ n p)^2 • W (n+1) p := by
    funext p
    by_cases hp : χ (n+1) p = 1
    · rw [hv n p hp]
    · rw [hw0 n p (hnext n p hp),hnext n p hp]
      apply ContinuousMultilinearMap.ext
      intro t
      change (0 : ASDAdjoint.Fiber E p) = (0 : ℝ)^2 • W (n+1) p t
      simp
  have hΔoff (n : ℕ) (p : P) (hp : χ (n+1) p ≠ 1) : Δ₀ (W n) p = 0 := by
    let A := {p : P | χ (n+1) p = 1}
    have hc : IsClosed A := isClosed_eq (hsm (n+1)).continuous continuous_const
    have stay := (OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport.same_normalized_native_scalar_operator_preserves_support_of_the_actual_closed_core_limit
      {S with weight := fun _ => 1} A hc).1 (a n) (by
        intro q hq
        rw [ha]
        exact hw0 n q (hnext n q hq)) p hp
    change (1 : ℝ)⁻¹ • Δ₀ (fun q => (1 : ℝ) • (a n).val.val q) p = 0 at stay
    simpa only [inv_one,one_smul,ha n] using stay
  let I := CovariantSobolev.JetIndex (n := 4) (r := r) 0 1
  let derivative (n : ℕ) (p : P) (i : I) :=
    mvfderiv (𝓡 4) (χ n) p (CovariantSobolev.metricFrame g p (i.1 ⟨0, by decide⟩))
  let d (n : ℕ) (p : P) := iso (WithLp.toLp 2
    (fun i : I => derivative n p i * zero (W (n+1)) p ((fun j => Fin.elim0 j),i.2)))
  let C := Real.sqrt (Fintype.card I : ℝ) * B
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hB.le
  have hDerivative (n : ℕ) (p : P) (i : I) : |derivative n p i| ≤ B := by
    let j := i.1 ⟨0, by decide⟩
    change |mvfderiv (𝓡 4) (χ n) p (CovariantSobolev.metricFrame g p j)| ≤ B
    exact hbd n p _ (original_preferred_metric_frame_has_native_unit_length g p j)
  have hBound (n : ℕ) (p : P) : ‖d n p‖ ≤ C * ‖coef w p‖ := by
    have hzer : ‖zero (W (n+1)) p‖ ≤ ‖coef w p‖ := by
      rw [hz,hnorm,hnorm]
      change ‖(χ (n+1) p)^2 • w p 0‖ ≤ ‖w p 0‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hr _ _).1 (hr _ _).2)
    have hc (i : I) : ‖derivative n p i * zero (W (n+1)) p ((fun j => Fin.elim0 j),i.2)‖ ≤
        B * ‖coef w p‖ := by
      rw [norm_mul, Real.norm_eq_abs (derivative n p i)]
      exact mul_le_mul (hDerivative n p i) ((PiLp.norm_apply_le (zero (W (n+1)) p) _).trans hzer)
        (norm_nonneg _) hB.le
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    change ‖iso (WithLp.toLp 2 _)‖ ^ 2 ≤ _
    rw [iso.norm_map, PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : I, (B * ‖coef w p‖)^2 :=
        Finset.sum_le_sum fun i _ =>
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB.le (norm_nonneg _))).mpr (hc i)
      _ = (C * ‖coef w p‖)^2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [C, mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have he (p : P) : ∀ᶠ n in atTop, χ n p = 1 ∧ d n p = 0 := by
    obtain ⟨m,hm'⟩ := exists_nat_gt (max (readTime false p) (readTime true p))
    filter_upwards [hevent p,eventually_ge_atTop m] with n he hn
    refine ⟨he.eq_of_nhds,?_⟩
    have hder : mvfderiv (𝓡 4) (χ n) p = 0 := by
      apply (hχ n).2.2.2.2 p
      intro e h
      have h1 : (m : ℝ) ≤ n := Nat.cast_le.mpr hn
      have h2 := h.2.1
      cases e
      · exact (not_lt.mpr (h1.trans ((le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3)).trans h2)))
          ((le_max_left _ _).trans_lt hm')
      · exact (not_lt.mpr (h1.trans ((le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3)).trans h2)))
          ((le_max_right _ _).trans_lt hm')
    unfold d
    refine (congrArg iso ?_).trans (map_zero iso)
    apply PiLp.ext
    intro i
    change derivative n p i * _ = 0
    simp only [derivative,hder,ContinuousLinearMap.zero_apply,zero_mul]
  let pair (m n : ℕ) (p : P) := inner ℝ (Δ₀ (W m) p 0) (W n p 0)
  let ambient (p : P) := (p.val : M)
  have hcompact (n : ℕ) : IsCompact (closure (ambient '' {p : P | (small n).val.val p 0 ≠ 0})) := by
    refine (hK n).of_isClosed_subset isClosed_closure (closure_minimal ?_ (hK n).isClosed)
    rintro _ ⟨p,hp,rfl⟩
    by_contra hnot
    exact hp (by rw [ha1 n,hs n p hnot]; rfl)
  have hdMem (n : ℕ) : MemLp (zero (Δ₀ (W n))) 2 μ := by
    have h₂ : MemLp (jet (W n) 2) 2 μ := by
      rw [← ha n]
      exact (a n).val.property.2 (2 : Fin 3)
    refine ((scalarSecondJetTrace r).comp_memLp' h₂).ae_eq (Eventually.of_forall ?_)
    intro p
    rw [hz]
    refine (original_scalar_delta_core_trace_readout E J g Aref Dref (W n) (hW n) p).trans ?_
    apply PiLp.ext
    intro i
    exact one_mul _
  have hgMem (n : ℕ) : MemLp (grad (W n)) 2 μ := by
    have hj : MemLp (jet (W n) 1) 2 μ := by
      rw [← ha n]
      exact (a n).val.property.2 (1 : Fin 3)
    exact iso.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hj
  let hGreen (m n : ℕ) :=
    OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff.the_same_original_compact_orbifold_test_has_green_pairing_and_the_exact_cutoff_flux
      S hTan hS S.reference Dref (W m) (small n) (hW m) (hcompact n)
      ((hdMem m).restrict _) ((hgMem m).restrict _)
  have green (m n : ℕ) : Integrable (pair m n) μ ∧
      (∫ p, pair m n p ∂μ) = ∫ p, inner ℝ (grad (W m) p) (grad (W n) p) ∂μ := by
    let R := hGreen m n
    have R' : Integrable (fun p => inner ℝ (Δ₀ (W m) p 0) ((small n).val.val p 0)) μ ∧
        (∫ p, inner ℝ (Δ₀ (W m) p 0) ((small n).val.val p 0) ∂μ) =
          ∫ p, inner ℝ (grad (W m) p) (grad (small n).val.val p) ∂μ := ⟨R.1,R.2.2.1⟩
    rw [ha1 n] at R'
    exact R'
  have hvan : (∫ p, ‖coef w p‖ ^ 2 ∂μ) = 0 := by
    refine vanishByClipping μ (fun p => ‖coef w p‖) χ (fun n => grad (W (n+1))) d C
      hl hBound he ?_
    intro n
    let m := fun p => (χ n p)^2 * ‖coef w p‖^2
    let e := fun p => (χ n p)^2 * ‖grad (W (n+1)) p‖^2
    let f := fun p => χ n p * inner ℝ (grad (W (n+1)) p) (d n p)
    have hmass : Integrable m μ := by
      have hm' : Measurable (χ n) := (hsm n).continuous.measurable
      apply hl.mono'
        (((show Measurable (fun q => (χ n q)^2) by simp only [pow_two]; exact hm'.mul hm').aestronglyMeasurable).mul hl.aestronglyMeasurable)
      refine Eventually.of_forall fun p => ?_
      change ‖(χ n p)^2 * ‖coef w p‖^2‖ ≤ ‖coef w p‖^2
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hr _ _).1 (hr _ _).2)
    have flux := (hGreen (n+1) n).2.2.2 (χ n) (hsm n) (hr n) ((ha1 n).trans (hWV n))
    have hfi : Integrable f μ := flux.2.1
    have hei : Integrable e μ := flux.1
    have heq : (∫ p, pair n (n+1) p ∂μ) = (∫ p, e p ∂μ) + 2 * ∫ p, f p ∂μ := by
      have hs := flux.2.2.1
      change (∫ p, inner ℝ (Δ₀ (W (n+1)) p 0) ((small n).val.val p 0) ∂μ) = _ at hs
      rw [ha1 n] at hs
      refine Eq.trans ?_ hs
      change (∫ p, pair n (n+1) p ∂μ) = ∫ p, pair (n+1) n p ∂μ
      rw [(green _ _).2,(green (n+1) n).2]
      exact integral_congr_ae (Eventually.of_forall fun p => real_inner_comm _ _)
    have hweak := weak (a n) (Kc n) (hK n) (by rw [ha]; exact hs n)
    rw [ha n] at hweak
    have hmatch : test v (W n) =ᵐ[μ] fun p => m p + pair n (n+1) p := by
      filter_upwards [hw] with p hp
      have ht : inner ℝ (w p 0) (Δ₀ (W n) p 0) = pair n (n+1) p := by
        unfold pair
        by_cases h : χ (n+1) p = 1
        · rw [hv n p h,real_inner_comm]
        · rw [hΔoff n p h]
          change inner ℝ (w p 0) (0 : Adj p) = inner ℝ (0 : Adj p) (W (n+1) p 0)
          rw [inner_zero_right,inner_zero_left]
      change inner ℝ (zeroY v p) (coef (Δ₀ (W n) + W n) p) = _
      rw [← hp,hcmp]
      change inner ℝ (w p 0) (Δ₀ (W n) p 0 + (χ n p)^2 • w p 0) = _
      rw [inner_add_right,ht,real_inner_smul_right,real_inner_self_eq_norm_sq,add_comm]
      unfold m
      rw [hnorm]
    rw [integral_congr_ae hmatch,integral_add hmass (green _ _).1,heq] at hweak
    change Integrable (fun p => m p + (e p + 2 * f p)) μ ∧
      (∫ p, m p + (e p + 2 * f p) ∂μ) = 0
    have hf2 := hfi.const_mul (2 : ℝ)
    refine ⟨hmass.add (hei.add hf2),?_⟩
    have hsums : Integrable (fun p => e p + 2 * f p) μ := hei.add hf2
    rw [integral_add hmass hsums,integral_add hei hf2,integral_const_mul]
    exact hweak
  have hzero : zeroY v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans hvan
    filter_upwards [hw] with p hp
    rw [hp,real_inner_self_eq_norm_sq]
  apply Subtype.ext
  apply PiLp.ext
  intro i
  have hi : i = 0 := by apply Fin.ext; change i.val = 0; omega
  rw [hi]
  exact hzero

end KnotHolonomy.ProofExecution20261113.OriginalSmoothRieszResidualVanishesAtTheTrueAxis
