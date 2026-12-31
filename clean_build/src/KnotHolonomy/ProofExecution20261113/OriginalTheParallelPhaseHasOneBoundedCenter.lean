import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open CovariantSobolev
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheParallelPhaseHasOneBoundedCenter

universe u

private theorem multiplier.{v,w}
    {P : Type v} {A : Type w} [MeasurableSpace P] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (μ : Measure P) (φ : P → ℝ) (hφ : Measurable φ) (hB : ∀ q, 0 ≤ φ q ∧ φ q ≤ 1) :
    ∃ m : Lp A 2 μ →L[ℝ] Lp A 2 μ,
      ∀ x, ∀ᵐ q ∂μ, m x q = φ q • x q := by
  have hLp : MemLp φ ∞ μ := memLp_top_of_bound hφ.aestronglyMeasurable 1
    (Eventually.of_forall (fun q => by
      rw [Real.norm_of_nonneg (hB q).1]
      exact (hB q).2))
  let _ : ENNReal.HolderTriple (∞ : ℝ≥0∞) 2 2 := ⟨by simp⟩
  let M : ℝ →L[ℝ] A →L[ℝ] A := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨M.holderL μ ∞ 2 2 (hLp.toLp φ),?_⟩
  intro x
  filter_upwards [M.coeFn_holder (r := 2) (hLp.toLp φ) x,hLp.coeFn_toLp] with q hq hc
  change M.holder 2 (hLp.toLp φ) x q = _
  change M.holder 2 (hLp.toLp φ) x q = M (hLp.toLp φ q) (x q) at hq
  change hLp.toLp φ q = φ q at hc
  rw [hq,hc]
  rfl

private theorem dense_le.{v} {U : Type v} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (good : Set U) (hgood : Dense good)
    (f g : U → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ good, f x ≤ g x) : ∀ x, f x ≤ g x :=
  fun x => closure_minimal (show good ⊆ {y | f y ≤ g y} from fun y hy => h y hy)
    (isClosed_le hf hg) (hgood x)

private def mean.{v,w} {E : Type v} {Y : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (J : Y) (P : E →L[ℝ] Y) : E →L[ℝ] ℝ :=
  (‖J‖^2)⁻¹ • ((innerSL ℝ J).comp P)

private theorem mean_minimal.{v,w} {E : Type v} {Y : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (J : Y) (P : E →L[ℝ] Y) (x : E) (s : ℝ) :
    ‖P x - mean J P x • J‖^2 ≤ ‖P x - s • J‖^2 := by
  by_cases hJ : J = 0
  · simp [hJ]
  have hn : ‖J‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hJ)
  have hm : mean J P x * ‖J‖^2 = inner ℝ J (P x) := by
    change (‖J‖^2)⁻¹ * inner ℝ J (P x) * ‖J‖^2 = _
    rw [mul_comm _ (inner ℝ J (P x)),mul_assoc,inv_mul_cancel₀ hn,mul_one]
  let w := P x - mean J P x • J
  have hw : inner ℝ J w = 0 := by
    dsimp only [w]
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hm,sub_self]
  let v := (mean J P x - s) • J
  have hv : inner ℝ w v = 0 := by
    change inner ℝ w ((mean J P x - s) • J) = 0
    rw [real_inner_smul_right,real_inner_comm,hw,mul_zero]
  have he : w + v = P x - s • J := by
    dsimp only [w,v]
    rw [sub_smul]
    abel
  have h := norm_add_sq_real w v
  rw [he,hv,mul_zero] at h
  change ‖w‖^2 ≤ _
  linarith only [h,sq_nonneg ‖v‖]

private theorem centered_estimate.{v,w,t} {U : Type v} {H : Type w} {Y : Type t}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (good : Set U) (hgood : Dense good)
    (P : (U × ℝ) →L[ℝ] Y) (J : Y) (D : (U × ℝ) →L[ℝ] H) (A : ℝ)
    (h : ∀ u ∈ good, ∀ c : ℝ, ∃ s : ℝ, ‖P (u,c) - s • J‖^2 ≤ A * ‖D (u,c)‖^2) :
    let C := P - (mean J P).smulRight J;
    (∀ w, ‖C w‖^2 ≤ A * ‖D w‖^2) ∧
    (∀ w z, ‖C w - C z‖^2 ≤ A * ‖D w - D z‖^2) := by
  intro C
  have hc (w : U × ℝ) : ‖C w‖^2 ≤ A * ‖D w‖^2 := by
    let inc : U → U × ℝ := fun u => (u,w.2)
    have hi : Continuous inc := continuous_id.prodMk continuous_const
    refine dense_le good hgood (fun u => ‖C (inc u)‖^2)
      (fun u => A * ‖D (inc u)‖^2)
      ((C.continuous.comp hi).norm.pow 2)
      (continuous_const.mul ((D.continuous.comp hi).norm.pow 2)) ?_ w.1
    intro u hu
    obtain ⟨s,hs⟩ := h u hu w.2
    exact (mean_minimal J P (inc u) s).trans hs
  exact ⟨hc,fun w z => by rw [← map_sub,← map_sub]; exact hc _⟩

private theorem square_integral.{v,w} {P : Type v} {Y : Type w} [MeasurableSpace P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {μ : Measure P}
    (x : Lp Y 2 μ) : (∫ p, ‖x p‖^2 ∂μ) = ‖x‖^2 := by
  calc
    _ = ∫ p, inner ℝ (x p) (x p) ∂μ :=
      integral_congr_ae (ae_of_all μ fun _ => (real_inner_self_eq_norm_sq _).symm)
    _ = inner ℝ x x := (L2.inner_def (𝕜 := ℝ) x x).symm
    _ = _ := real_inner_self_eq_norm_sq _

theorem phase_center :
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
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let φ := S.weight;
  let b := ASDDomains.coefficientBasis;
  let Adj := ASDAdjoint.Fiber E;
  let coef := fun (v : Tensor 0) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q);
  let Z := JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let U := X 0 5;
  let Good := {x : U | ∃ (a : Core 0 5) (R : ℝ), x.val = jet 0 5 a ∧
    ∀ q : P, q.val ∉ originalCompletionCompactBody disk R → a.val.val q = 0};
  ∀ (j : Tensor 0) (χ : P → ℝ),
  let cR : Tensor 0 := fun q => χ q • j q;
  let V := fun (a : Core 0 5) (c : ℝ) => (fun q => φ q • a.val.val q) + c • cR;
  Measurable φ → (∀ q : P, 0 < φ q ∧ φ q ≤ 1) →
  Measurable χ → (∀ q : P, 0 ≤ χ q ∧ χ q ≤ 1) →
  (∃ (n : ℕ) (c₀ : Core 0 n), c₀.val.val = (fun q : P => φ q • j q)) →
  Dense Good →
  ∀ (Y : (U × ℝ) →L[ℝ] X 1 3) (H : ℝ), 0 ≤ H →
    (∀ (a : Core 0 5) (x : U), x.val = jet 0 5 a →
       ∀ R : ℝ, (∀ q : P, q.val ∉ originalCompletionCompactBody disk R → a.val.val q = 0) →
       ∀ c : ℝ, ∃ s : ℝ,
        (∫ q, φ q^2 * ‖coef (V a c) q - s • coef j q‖^2 ∂μ) ≤ H * ‖(Y (x,c)).val 0‖^2) →
  ∃ (m : (U × ℝ) →L[ℝ] ℝ) (C : (U × ℝ) →L[ℝ] Lp Z 2 μ) (K : ℝ),
    0 ≤ K ∧ (∀ z, ‖C z‖ ≤ K * ‖Y z‖) ∧
    ∀ (a : Core 0 5) (x : U), x.val = jet 0 5 a → ∀ c : ℝ,
      let u := V a c + (-m (x,c)) • j;
      ∀ᵐ q ∂μ, ‖C (x,c) q‖ = φ q * ‖u q 0‖ := by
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
  intro E J g Aref Dref μ ad _hGeom X Core jet Tensor
    φ b Adj coef Z U Good j χ cR V hφ hp hχ hc hc₀ hGood Y H hH hP
  obtain ⟨n,c₀,hc₀⟩ := hc₀
  let slot := JetValue (n := 4) (r := ASDDomains.coefficientDimension)
  let π₀ : U →L[ℝ] Lp Z 2 μ :=
    (PiLp.proj 2 (fun i : Fin 6 => Lp (slot 0 i.val) 2 μ) 0).domRestrict U
  let τ : X 1 3 →L[ℝ] Lp (slot 1 0) 2 μ :=
    (PiLp.proj 2 (fun i : Fin 4 => Lp (slot 1 i.val) 2 μ) 0).domRestrict (X 1 3)
  obtain ⟨M,hM⟩ := multiplier (A := Z) μ φ hφ (fun q => ⟨(hp q).1.le,(hp q).2⟩)
  obtain ⟨N,hN⟩ := multiplier (A := Z) μ χ hχ hc
  let J₀ : Lp Z 2 μ := jet 0 n c₀ 0
  let p : (U × ℝ) →L[ℝ] Lp Z 2 μ :=
    (M.comp (M.comp π₀)).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (N J₀))
  have hr {k : ℕ} (a : Core 0 k) : (fun q => jet 0 k a 0 q) =ᵐ[μ] coef a.val.val := by
    have ht : (fun q => jet 0 k a 0 q) =ᵐ[μ]
        weightedJet ad g Dref.val b (fun _ => 1) a.val.val 0 := (a.val.property.2 0).coeFn_toLp
    filter_upwards [ht] with q hq
    change jet 0 k a 0 q = weightedJet ad g Dref.val b (fun _ => 1) a.val.val 0 q at hq
    rw [hq,original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref a.val.val]
    apply PiLp.ext
    intro i
    exact one_mul _
  have hJ : ∀ᵐ q ∂μ, J₀ q = φ q • coef j q := by
    filter_upwards [hr c₀] with q hq
    change J₀ q = coef c₀.val.val q at hq
    rw [hq,hc₀]
    exact map_smul (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b) (φ q) (j q)
  have hpV (a : Core 0 5) (x : U) (hx : x.val = jet 0 5 a) (c : ℝ) :
      ∀ᵐ q ∂μ, p (x,c) q = φ q • coef (V a c) q := by
    have hx₀ : π₀ x = jet 0 5 a 0 := congrArg (fun z : ASDDomains.JetSpace μ 0 5 => z 0) hx
    filter_upwards [hr a,hJ,hM (π₀ x),hM (M (π₀ x)),hN J₀,
      Lp.coeFn_smul c (N J₀),Lp.coeFn_add (M (M (π₀ x))) (c • N J₀)]
      with q h1 h2 h3 h4 h5 h6 h7
    change (M (M (π₀ x)) + c • N J₀) q = _
    change jet 0 5 a 0 q = coef a.val.val q at h1
    rw [h7]
    change M (M (π₀ x)) q + (c • N J₀) q = _
    rw [h4,h3,h6]
    change φ q • φ q • π₀ x q + c • N J₀ q = _
    rw [h5,h2,hx₀,h1]
    let T := CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b
    change φ q • (φ q • T (a.val.val q)) + c • χ q • φ q • T (j q) =
      φ q • T (φ q • a.val.val q + c • χ q • j q)
    rw [map_add T,map_smul T,map_smul T,map_smul T,smul_add,smul_comm (χ q) (φ q),
      smul_comm c (φ q)]
  have hpS (a : Core 0 5) (x : U) (hx : x.val = jet 0 5 a) (c s : ℝ) :
      ∀ᵐ q ∂μ, (p (x,c) - s • J₀) q = φ q • (coef (V a c) q - s • coef j q) := by
    filter_upwards [hpV a x hx c,hJ,Lp.coeFn_smul s J₀,Lp.coeFn_sub (p (x,c)) (s • J₀)]
      with q h1 h2 h3 h4
    rw [h4]
    change p (x,c) q - (s • J₀) q = _
    change (s • J₀) q = s • J₀ q at h3
    rw [h2] at h3
    rw [h1,h3,smul_sub,smul_comm s (φ q)]
  let m := mean J₀ p
  let C := p - m.smulRight J₀
  have hgood (x : U) (hx : x ∈ Good) (c : ℝ) :
      ∃ s : ℝ, ‖p (x,c) - s • J₀‖^2 ≤ H * ‖τ (Y (x,c))‖^2 := by
    obtain ⟨a,R,hx,hR⟩ := hx
    obtain ⟨s,hs⟩ := hP a x hx R hR c
    refine ⟨s,?_⟩
    rw [← square_integral]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hs
    filter_upwards [hpS a x hx c s] with q hq
    rw [hq,norm_smul,Real.norm_of_nonneg (hp q).1.le,mul_pow]
  have hbound (z : U × ℝ) : ‖C z‖^2 ≤ H * ‖τ (Y z)‖^2 :=
    (centered_estimate Good hGood p J₀ (τ.comp Y) H hgood).1 z
  refine ⟨m,C,Real.sqrt H * ‖τ‖,by positivity,?_,?_⟩
  · intro z
    calc
      ‖C z‖ ≤ Real.sqrt H * ‖τ (Y z)‖ := by
        apply (sq_le_sq₀ (norm_nonneg (C z))
          (mul_nonneg (Real.sqrt_nonneg H) (norm_nonneg (τ (Y z))))).mp
        rw [mul_pow,Real.sq_sqrt hH]
        exact hbound z
      _ ≤ Real.sqrt H * (‖τ‖ * ‖Y z‖) :=
        mul_le_mul_of_nonneg_left (τ.le_opNorm _) (Real.sqrt_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  intro a x hx c u
  filter_upwards [hpS a x hx c (m (x,c))] with q hq
  change ‖(p (x,c) - m (x,c) • J₀) q‖ = _
  have hv : coef u q = coef (V a c) q - m (x,c) • coef j q := by
    let T := CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b
    change T (V a c q + (-m (x,c)) • j q) = T (V a c q) - m (x,c) • T (j q)
    rw [map_add,map_smul,neg_smul,sub_eq_add_neg]
  have hn : ‖coef u q‖ = ‖u q 0‖ :=
    original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E J g q (u q)
  rw [hq,norm_smul,Real.norm_of_nonneg (hp q).1.le,← hv,hn]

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
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let φ := S.weight;
  let b := ASDDomains.coefficientBasis;
  let Adj := ASDAdjoint.Fiber E;
  let coef := fun (v : Tensor 0) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q);
  let Z := JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let U := X 0 5;
  let Good := {x : U | ∃ (a : Core 0 5) (R : ℝ), x.val = jet 0 5 a ∧
    ∀ q : P, q.val ∉ originalCompletionCompactBody disk R → a.val.val q = 0};
  ∀ (j : Tensor 0) (χ : P → ℝ),
  let cR : Tensor 0 := fun q => χ q • j q;
  let V := fun (a : Core 0 5) (c : ℝ) => (fun q => φ q • a.val.val q) + c • cR;
  Measurable φ → (∀ q : P, 0 < φ q ∧ φ q ≤ 1) →
  Measurable χ → (∀ q : P, 0 ≤ χ q ∧ χ q ≤ 1) →
  (∃ (n : ℕ) (c₀ : Core 0 n), c₀.val.val = (fun q : P => φ q • j q)) →
  Dense Good →
  ∀ (Y : (U × ℝ) →L[ℝ] X 1 3) (H : ℝ), 0 ≤ H →
    (∀ (a : Core 0 5) (x : U), x.val = jet 0 5 a →
       ∀ R : ℝ, (∀ q : P, q.val ∉ originalCompletionCompactBody disk R → a.val.val q = 0) →
       ∀ c : ℝ, ∃ s : ℝ,
        (∫ q, φ q^2 * ‖coef (V a c) q - s • coef j q‖^2 ∂μ) ≤ H * ‖(Y (x,c)).val 0‖^2) →
  ∃ (m : (U × ℝ) →L[ℝ] ℝ) (C : (U × ℝ) →L[ℝ] Lp Z 2 μ) (K : ℝ),
    0 ≤ K ∧ (∀ z, ‖C z‖ ≤ K * ‖Y z‖) ∧
    ∀ (a : Core 0 5) (x : U), x.val = jet 0 5 a → ∀ c : ℝ,
      let u := V a c + (-m (x,c)) • j;
      ∀ᵐ q ∂μ, ‖C (x,c) q‖ = φ q * ‖u q 0‖ := phase_center.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheParallelPhaseHasOneBoundedCenter
