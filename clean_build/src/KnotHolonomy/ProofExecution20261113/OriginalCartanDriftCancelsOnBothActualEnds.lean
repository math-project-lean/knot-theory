import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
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

local instance (priority := high) actualCartanDriftBorel73Main
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalCartanDriftCancelsOnBothActualEnds

universe u
private abbrev JVal (r p k : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p k

private theorem driftAlgebra (x w u v a b t y : ℝ) (hx : x ≠ 0) :
    x⁻¹ * (((x*x*w) * (u*b + v*a) + (u*v)*t)*y) -
      (x*x*w*v) * (x⁻¹ * (a*y)) =
      (v * (x⁻¹*x⁻¹*t) + w*b) * ((x*u)*y) := by
  field_simp
  <;> ring

private theorem nativeDriftTail {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} (f : X → F) (hm : AEStronglyMeasurable f μ)
    (B : Set X) (hB : MeasurableSet B) (hb : μ B < ⊤)
    (hBound : ∀ x ∈ B, ‖f x‖ ≤ 1)
    (s : ℕ → Set X) (hs : ∀ n, MeasurableSet (s n))
    (M : ℝ≥0∞) (hM : M < ⊤) (hsM : ∀ n, μ (s n) ≤ M)
    (δ : ℝ) (hδ : 0 < δ)
    (D : ℝ) (hD : 0 ≤ D) (hExp : ∀ n, ∀ x ∈ s n, ‖f x‖ ≤ D * Real.exp (-δ * n))
    (hCover : ∀ x ∉ B, f x ≠ 0 → ∃ n, x ∈ s n) : MemLp f 2 μ := by
  let g := fun x => ‖f x‖ ^ 2
  have hI {t : Set X} (ht : MeasurableSet t) (hμ : μ t < ⊤)
      {C : ℝ} (hC : ∀ x ∈ t, ‖f x‖ ≤ C) : IntegrableOn g t μ := by
    have hconst : IntegrableOn (fun _ => C ^ 2) t μ := integrableOn_const hμ.ne
    apply hconst.integrable.mono' (hm.norm.pow 2).restrict
    filter_upwards [ae_restrict_mem ht] with x hx
    change ‖‖f x‖ ^ 2‖ ≤ C ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x hx) _
  have hEnd : IntegrableOn g (⋃ n, s n) μ := by
    have hμ (n : ℕ) := (hsM n).trans_lt hM
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun n => hI (hs n) (hμ n) (hExp n)) ?_
    have hr : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ)
    have hr' : Real.exp (-δ) ^ 2 < 1 := by
      simpa only [one_pow] using pow_lt_pow_left₀ hr (Real.exp_pos _).le (by decide : (2 : ℕ) ≠ 0)
    have ha := (summable_geometric_of_lt_one (sq_nonneg _) hr').mul_left (D ^ 2 * M.toReal)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) ?_ ha
    intro n
    have hk : ∀ x ∈ s n, ‖‖g x‖‖ ≤ (D * Real.exp (-δ * n)) ^ 2 := by
      intro x hx
      change ‖‖‖f x‖ ^ 2‖‖ ≤ _
      rw [norm_norm, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hExp n x hx) _
    have hi := norm_setIntegral_le_of_norm_le_const (hμ n) hk
    rw [Real.norm_eq_abs] at hi
    refine ((le_abs_self _).trans hi).trans ?_
    have hμ' : μ.real (s n) ≤ M.toReal := ENNReal.toReal_mono hM.ne (hsM n)
    refine (mul_le_mul_of_nonneg_left hμ' (sq_nonneg _)).trans ?_
    rw [mul_comm (-δ) (n : ℝ), Real.exp_nat_mul, mul_pow, ← pow_mul,
      Nat.mul_comm n 2, pow_mul]
    exact le_of_eq (by ring)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply ((hI hB hb hBound).union hEnd).integrable_of_forall_notMem_eq_zero
  intro x hx
  have h0 : f x = 0 := by
    by_contra hn
    exact hx (Or.inr (mem_iUnion.mpr (hCover x (fun h => hx (Or.inl h)) hn)))
  simp [g,h0]

private theorem nativeDriftBound (r : ℕ) (c : Fin 4 → ℝ) (v : JVal r 0 0)
    (B : ℝ) (hb : 0 ≤ B) (hc : ∀ i, ‖c i‖ ≤ B) :
    ‖originalScalarGradientCoefficientIsometry r (scalarFirstJetProductLower r c v)‖ ≤
    (Real.sqrt (Fintype.card ((Fin (tensorRank 0 1) → Fin 4) × Fin r) : ℝ) * B) * ‖v‖ := by
  let I := (Fin (tensorRank 0 1) → Fin 4) × Fin r
  have h (i : I) : ‖scalarFirstJetProductLower r c v i‖ ≤ B * ‖v‖ := by
    change ‖c (i.1 (0 : Fin 1)) * v (Fin.elim0,i.2)‖ ≤ B * ‖v‖
    rw [norm_mul]
    exact mul_le_mul (hc (i.1 (0 : Fin 1)))
      (PiLp.norm_apply_le v ((fun j => Fin.elim0 j),i.2)) (norm_nonneg _) hb
  rw [LinearIsometryEquiv.norm_map]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hb) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _i : I, (B * ‖v‖)^2 := Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mpr (h i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [I, mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem nativeDriftLimit {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure X} (d : Lp F 2 μ) (A : ℕ → Lp F 2 μ)
    (b : X → ℝ) (hb : MemLp b 2 μ) (C : ℝ) (Z : X → F)
    (ha : ∀ n, inner ℝ (A n) d = 0)
    (hc : ∀ n, ∀ᵐ p ∂μ, ‖A n p‖ ≤ C * ‖b p‖)
    (he : ∀ᵐ p ∂μ, ∀ᶠ n in atTop, A n p = Z p) :
    Integrable (fun p => inner ℝ (Z p) (d p)) μ ∧
      (∫ p, inner ℝ (Z p) (d p) ∂μ) = 0 := by
  let U := fun n p => inner ℝ (A n p) (d p)
  let V := fun p => inner ℝ (Z p) (d p)
  have hU (n : ℕ) : AEStronglyMeasurable (U n) μ :=
    (Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _)
  have hD : Integrable (fun p => C * ‖b p‖ * ‖d p‖) μ := by
    simpa only [Pi.mul_apply,mul_assoc] using
      (hb.norm.integrable_mul (Lp.memLp d).norm).const_mul C
  have hB (n : ℕ) : ∀ᵐ p ∂μ, ‖U n p‖ ≤ C * ‖b p‖ * ‖d p‖ := by
    filter_upwards [hc n] with p hp
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have hV : ∀ᵐ p ∂μ, Tendsto (fun n => U n p) atTop (𝓝 (V p)) := by
    filter_upwards [he] with p hp
    exact tendsto_const_nhds.congr' (hp.mono fun n hn => by simp only [U,V,hn])
  refine ⟨hD.mono' (aestronglyMeasurable_of_tendsto_ae atTop hU hV) ?_,?_⟩
  · filter_upwards [he,ae_all_iff.mpr hB] with p hp hb'
    obtain ⟨n,hn⟩ := hp.exists
    simpa only [U,hn] using hb' n
  · have hL := tendsto_integral_of_dominated_convergence _ hU hD hB hV
    have hz (n : ℕ) : (∫ p, U n p ∂μ) = 0 := by
      simpa only [L2.inner_def,U] using ha n
    exact tendsto_nhds_unique hL (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hz n).symm))

theorem the_same_actual_cartan_axis_cancels_both_multiplier_drifts :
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
  let term := fun (w : P → ℝ) (e : Bool) (p : P) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (scalarFirstJetProductLower ASDDomains.coefficientDimension («ω» w p)
        ((φ p * χ e p) • coef j p));
  ∀ (Dp Dm : H →L[ℝ] Lp GradF 2 μ), reads Dp Dm →
  ∀ Gc : Bool → Lp GradF 2 μ,
      (∀ e, ∀ᵐ q : P ∂μ, Gc e q = (φ q)⁻¹ • grad (fun p => χ e p • j p) q) →
      (∀ e, ∀ᵐ q : P ∂μ, (q ∉ R e ∨ height q.val ∉ Set.Icc (2 : ℝ) 3) → Gc e q = 0) →
  ∀ h : H, (∀ v : H, inner ℝ (Dp v) (Dm h) = 0) →
    (∀ e, inner ℝ (Gc e) (Dm h) = 0) →
  ∀ w : P → ℝ, good w →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖w p‖ ≤ B ∧ ‖«ω» w p‖ ≤ B) →
    (∀ e, ∀ p ∈ R e, height p.val ∈ Set.Icc (2 : ℝ) 3 → α w p = 1) →
    ∀ e, Integrable (fun p => inner ℝ (term w e p) (Dm h p)) μ ∧
         (∫ p, inner ℝ (term w e p) (Dm h p) ∂μ) = 0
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
  intro M H Core₁ jet₁ GradF grad reads good α «ω» term Dp Dm hReads Gc hGc hBand h hweak horth w hw hbound hflat e
  letI : BorelSpace P := ⟨rfl⟩
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor E k
  let r := ASDDomains.coefficientDimension
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hPos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hNe (q : P) : φ q ≠ 0 := (hPos q).ne'
  have hφBound (q : P) : ‖φ q‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (hPos q)]
    exact (hW.1.2.1 q).2
  have hH : (H : Set (Jet 1)) = Native 1 :=
    KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule_carrier
      E J S.atlas g μ Aref Dref 0 1
  let down (c : Core) : Core₁ := ⟨⟨c.val.val,c.val.property.1,
    fun i => c.val.property.2 ⟨i.val, by omega⟩⟩,c.property⟩
  let iso := originalScalarGradientCoefficientIsometry r
  let jet (V : T) := CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 1
  let zero (V : T) := CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 0
  have hZeroCFC (v : T) (q : P) : zero v q = coef v q := by
    change CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) v 0 q = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g A DA v]
    apply PiLp.ext
    intro idx
    exact one_mul _
  obtain ⟨hunit,hpar,profile,_⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile.the_same_original_axis_supplies_every_dual_cartan_time_profile
      S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom
  obtain ⟨U,readTime,p₀,hU,hd,ho,hreg,ht,hm,hr,hp,cyl,hc,htc,hvol,hbox,Kb,hKb,hband⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hS
  have hUR : U = R := funext hU
  subst U
  obtain ⟨Λ,_,hΛ,hcut,hψ,hevent,⟨Bcut,hBcut,hbd⟩,_⟩ :=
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

  let Ψ (n : ℕ) (p : P) := 1 - Λ false (3+(n : ℝ)) p.val - Λ true (3+(n : ℝ)) p.val
  have hΨ (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (Ψ n) := (hψ n).1
  have hΨle (n : ℕ) (p : P) : ‖Ψ n p‖ ≤ 1 := by
    have hv : 0 ≤ Ψ n p ∧ Ψ n p ≤ 1 := (hψ n).2.1 p
    rw [Real.norm_of_nonneg hv.1]
    exact hv.2
  have hχle (p : P) : ‖χ e p‖ ≤ 1 := by
    rw [hχ e]
    have hv := (hcut e 2 (by norm_num)).2.2.1 p
    exact (Real.norm_of_nonneg hv.1).le.trans hv.2
  have hδ : 0 < S.delta e := hW.1.2.2.1 e trivial
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ)
  have hmem : MemLp (fun p => φ p * χ e p) 2 μ := by
    have hfinite : IsFiniteMeasure (baseVol e) := by
      have hb := hband e 0
      have eq := hbox e 3 4 (by norm_num) (by norm_num)
      norm_num [Real.volume_Icc] at hb eq
      exact ⟨lt_of_le_of_lt (eq ▸ hb) hKb⟩
    let band := {p | p ∈ R e ∧ readTime e p ∈ Set.Icc (2:ℝ) 3}
    let strips := fun n : ℕ => {p | p ∈ R e ∧ readTime e p ∈ Set.Icc (3+(n:ℝ)) (4+(n:ℝ))}
    have hfinite' : μ band < ⊤ := by
      apply lt_of_eq_of_lt (hbox e 2 3 (by norm_num) (by norm_num))
      exact ENNReal.mul_lt_top (measure_lt_top _ _) (isCompact_Icc.measure_lt_top)
    refine nativeDriftTail _ (hφ.continuous.mul (hχsmooth e).continuous).aestronglyMeasurable
      band ((ho e).measurableSet.inter ((hm e).2 measurableSet_Icc)) hfinite' ?_
      strips (fun n => (ho e).measurableSet.inter ((hm e).2 measurableSet_Icc)) Kb hKb (hband e)
      (S.delta e) hδ 1 zero_le_one ?_ ?_
    · intro p _
      rw [norm_mul]
      exact mul_le_one₀ (hφBound p) (norm_nonneg _) (hχle p)
    · intro n p hp'
      obtain ⟨z,hp,hs,hz⟩ := (hreg e p).mp hp'.1
      have htq : readTime e p = z.2.val := by rw [← hz,hr e z hp hs]
      have hn : (n : ℝ) ≤ z.2.val := by linarith only [htq,hp'.2.1]
      have hexp : φ p = Real.exp (-(S.delta e) * z.2.val) := by
        rw [← hz]
        exact (hW.1.2.2.2 e z hs hp).trans (if_pos trivial)
      rw [one_mul,norm_mul,Real.norm_of_nonneg (hPos p).le]
      refine (mul_le_of_le_one_right (hPos p).le (hχle p)).trans ?_
      rw [hexp]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hδ.le))
    · intro p hp' hn
      have hc : χ e p ≠ 0 := fun hz => hn (by rw [hz,mul_zero])
      rw [hχ e] at hc
      have hi : p ∈ R e := (hcut e 2 (by norm_num)).2.1
        (subset_closure (show p ∈ Function.support (fun q : P => Λ e 2 q.val) from hc))
      have ht2 : 2 < readTime e p := lt_of_not_ge fun ht' => hc ((hcut e 2 (by norm_num)).2.2.2.1 p hi ht')
      have ht3 : 3 ≤ readTime e p := le_of_not_gt fun hl => hp' ⟨hi,ht2.le,hl.le⟩
      let n := ⌊readTime e p - 3⌋₊
      have h1 : (n : ℝ) ≤ readTime e p - 3 := Nat.floor_le (sub_nonneg.mpr ht3)
      have h2 : readTime e p - 3 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      exact ⟨n,hi,by linarith only [h1],by linarith only [h2]⟩
  have hα : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (α w) := (hφ.mul hφ).mul hw.1
  have orb (V : T) (hV : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 V) :
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (fun p => α w p • V p) := by
    intro s
    let Cₛ := S.atlas.charts s
    obtain ⟨η,hη,hηRead,hηDeck⟩ := hV s
    obtain ⟨f,hf,hfRead,hfDeck,_⟩ := hReg.2.2.2 s
    obtain ⟨k,hk,hkRead,hkDeck⟩ := hw.2 s
    refine ⟨fun z => (f z * f z * k z) • η z, ((hf.mul hf).mul hk).smul hη, ?_, ?_⟩
    · intro z t
      let q := ASDAdjoint.coverPoint ν Cₛ.chart z
      change (f z.val * f z.val * k z.val) • η z.val t = Cₛ.fiberIsometry z
        (α w q • V q (fun i => ASDAdjoint.coverTangent ν Cₛ.chart z (t i)))
      rw [map_smul,hηRead z t,hfRead z,hkRead z] <;> rfl
    · intro l z hz t
      let y := ASDAdjoint.deckCoordinates ν l z
      change (f y * f y * k y) • η y
        (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν l) z (t i)) =
        Cₛ.isotropy l ((f z * f z * k z) • η z t)
      dsimp only [y]
      rw [map_smul,hfDeck l z hz,hkDeck l z hz,hηDeck l z hz t]
  let F (n : ℕ) : P → ℝ := α w * (χ e * Ψ n)
  have hF (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (F n) :=
    hα.mul ((hχsmooth e).mul (hΨ n))
  have make (n : ℕ) : ∃ z : H, ∀ᵐ p : P ∂μ,
      Dp z p = (φ p)⁻¹ • grad (fun q => F n q • j q) p := by
    let a : ℝ := 3 + n
    have ha : 1 < a := by dsimp only [a]; linarith only [Nat.cast_nonneg (α := ℝ) n]
    let η : ℝ → ℝ := fun t => Real.smoothTransition (t - 2) * (1 - Real.smoothTransition (t - a))
    have hη : ContDiff ℝ ∞ η :=
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
    have hs : tsupport η ⊆ Set.Icc 2 (a+1) := by
      refine closure_minimal ?_ isClosed_Icc
      intro t h
      constructor
      · by_contra! hlt
        exact h (by simp [η,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hlt.le)])
      · by_contra! hgt
        exact h (by simp [η,Real.smoothTransition.one_of_one_le (by linarith only [hgt] : 1 ≤ t - a)])
    have hcompact : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
    have he : tsupport η ⊆ Set.Ioi 1 := fun _ h => lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hs h).1
    obtain ⟨f,hf,hfs,hfx,⟨Kc,hK,hk⟩,hfw,hfo⟩ := profile e η hη hcompact he
    have hfEq (p : P) : f p = χ e p * Ψ n p := by
      by_cases hpe : p ∈ R e
      · have hn (s : Bool) (hs : p ∉ R s) : Λ s a p.val = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun p : P => Λ s a p.val)
            (fun hx => hs ((hcut s a ha).2.1 hx))
        have hr' : Λ e a p.val = Real.smoothTransition (height p.val - a) := by
          obtain ⟨z,hz,hz',rfl⟩ := (hreg e p).1 hpe
          have ez := (ht e _).symm.trans (hr e z hz hz')
          rw [show height (ASDGeometry.endPoint G e z hz).val = z.2.val from ez]
          exact (hΛ e a ha).2.1 z
        have hψ' : Ψ n p = 1 - Λ e a p.val := by
          change 1 - Λ false a p.val - Λ true a p.val = _
          cases e
          · rw [hn true (fun h => Set.disjoint_left.mp hd hpe h),sub_zero]
          · rw [hn false (fun h => Set.disjoint_left.mp hd h hpe),sub_zero]
        rw [hfx p hpe,hψ',hr']
        simp only [η,χ,height,if_pos hpe]
      · rw [image_eq_zero_of_notMem_tsupport (f := f) (fun hx => hpe (hfs hx))]
        simp only [χ,if_neg hpe,zero_mul]
    let V : T := fun p => (φ p)⁻¹ • (f p • j p)
    have ht' : ∀ p : P, p.val ∉ Kc → (α w p) • V p = 0 := fun p hp' => by
      have hv : V p = 0 := hk p hp'
      rw [hv]
      apply ContinuousMultilinearMap.ext
      intro x
      change α w p • (0 : ASDAdjoint.Fiber S.bundle p) = 0
      exact smul_zero _
    obtain ⟨z,hz⟩ := hLift (fun p => α w p • V p) Kc hK ht'
      (original_smooth_scalar_mul_tensor E J _ hα 0 V hfw) (orb V hfo)
    have hEq : (fun p => φ p • (α w p • V p)) = (fun p => F n p • j p) := by
      funext p
      dsimp only [V,F,Pi.mul_apply]
      rw [hfEq p,smul_comm (φ p) (α w p),smul_inv_smul₀ (hNe p),← mul_smul]
    exact ⟨z,by simpa only [hEq] using hz⟩
  choose z hz using make
  let d (f : P → ℝ) (p : P) (i : Fin 4) :=
    mvfderiv (𝓡 4) f p (CovariantSobolev.metricFrame g p i)
  let c (n : ℕ) (p : P) (i : Fin 4) := Ψ n p * «ω» w p i + w p * d (Ψ n) p i
  let Aₙ (n : ℕ) := Dp (z n) - Gc e
  have hEq (n : ℕ) : ∀ᵐ p : P ∂μ, Aₙ n p =
      iso (scalarFirstJetProductLower r (c n p) ((φ p * χ e p) • coef j p)) := by
    filter_upwards [hz n,hGc e,hBand e,Lp.coeFn_sub (Dp (z n)) (Gc e)] with p hz' hg hb hsub
    have hfactor : Gc e p = (α w p * Ψ n p) • ((φ p)⁻¹ • grad (fun q => χ e q • j q) p) := by
      rw [← hg]
      by_cases hp' : p ∈ R e ∧ height p.val ∈ Set.Icc (2:ℝ) 3
      · have hle : readTime e p ≤ 3 + (n:ℝ) := by
          rw [ht]
          exact hp'.2.2.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
        have hv : Ψ n p = 1 := (hψ n).2.2.1 e p hp'.1 hle
        rw [hflat e p hp'.1 hp'.2,hv,one_mul,one_smul]
      · rw [hb (not_and_or.mp hp'),smul_zero]
    have hdF (i : Fin 4) : d (F n) p i =
        α w p * (χ e p * d (Ψ n) p i + Ψ n p * d (χ e) p i) +
          (χ e p * Ψ n p) * d (α w) p i := by
      dsimp only [F,d]
      rw [mvfderiv_mul (hα.mdifferentiable (by simp) p)
        (((hχsmooth e).mul (hΨ n)).mdifferentiable (by simp) p)]
      rw [mvfderiv_mul ((hχsmooth e).mdifferentiable (by simp) p)
        ((hΨ n).mdifferentiable (by simp) p)]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,Pi.mul_apply,smul_eq_mul]
    change Aₙ n p = Dp (z n) p - Gc e p at hsub
    rw [hsub]
    rw [hz',hfactor,gr _ (hF n),gr _ (hχsmooth e),hZeroCFC]
    rw [← map_smul iso,← map_smul iso,← map_smul iso,← map_sub iso]
    apply congrArg iso
    apply PiLp.ext
    intro idx
    let i := idx.1 (0 : Fin 1)
    let y : ℝ := coef j p (fun l => Fin.elim0 l,idx.2)
    change (φ p)⁻¹ * (d (F n) p i * y) -
      (α w p * Ψ n p) * ((φ p)⁻¹ * (d (χ e) p i * y)) =
      c n p i * ((φ p * χ e p) * y)
    rw [hdF]
    change _ = (Ψ n p * (((φ p)⁻¹ * (φ p)⁻¹) * d (α w) p i) + w p * d (Ψ n) p i) * _
    exact driftAlgebra (φ p) (w p) (χ e p) (Ψ n p) (d (χ e) p i)
      (d (Ψ n) p i) (d (α w) p i) y (hNe p)
  obtain ⟨B,hB,hval⟩ := hbound
  let D := B + B * Bcut
  let C := Real.sqrt (Fintype.card ((Fin (tensorRank 0 1) → Fin 4) × Fin r) : ℝ) * D
  apply nativeDriftLimit (Dm h) Aₙ _ hmem C (term w e)
  · intro n
    dsimp only [Aₙ]
    rw [inner_sub_left,hweak,horth,sub_zero]
  · intro n
    filter_upwards [hEq n] with p hp'
    have hder (i : Fin 4) : ‖d (Ψ n) p i‖ ≤ Bcut := by
      rw [Real.norm_eq_abs]
      exact hbd n p _ (original_preferred_metric_frame_has_native_unit_length g p i)
    have hc' (i : Fin 4) : ‖c n p i‖ ≤ D := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hΨle n p)).trans
          ((norm_le_pi_norm («ω» w p) i).trans (hval p).2)
      · rw [norm_mul]
        exact mul_le_mul (hval p).1 (hder i) (norm_nonneg _) hB
    rw [hp']
    have hv := nativeDriftBound r (c n p) ((φ p * χ e p) • coef j p) D
      (add_nonneg hB (mul_nonneg hB hBcut.le)) hc'
    rw [norm_smul,hunit,mul_one] at hv
    exact hv
  · filter_upwards [ae_all_iff.mpr hEq] with p hp'
    filter_upwards [hevent p] with n hn
    have he : Ψ n =ᶠ[𝓝 p] (fun _ => (1:ℝ)) := hn
    have hzero : mvfderiv (𝓡 4) (Ψ n) p = 0 := by
      have hg := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
      ext v
      simpa [mvfderiv] using DFunLike.congr_fun hg v
    have heq : c n p = «ω» w p := by
      funext i
      simp only [c,he.eq_of_nhds,d,hzero,ContinuousLinearMap.zero_apply,
        one_mul,mul_zero,add_zero]
    rw [hp' n,heq] <;> rfl

end KnotHolonomy.ProofExecution20261113.OriginalCartanDriftCancelsOnBothActualEnds
