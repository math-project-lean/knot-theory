import KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereKeepsItsActualSmallCoulombChernSimons

noncomputable section
open Set Filter Function MeasureTheory Matrix Metric Manifold
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure)
open KnotHolonomy.ProofExecution20261113
open OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree
open OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
open OriginalSelectedAnnularSpheresHaveTheirActualSmallDegreeError
open B2812ActualWeakMixedSphereAlgebra
open scoped ContDiff Manifold ENNReal NNReal BigOperators Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

namespace KnotHolonomy.ProofExecution20261113.B2812NativeWeakCSAnalysis
local notation "μ" => (sphereSurfaceMeasure : Measure S3)
local notation "nativeX" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.X
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : CompactSpace S3 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)

open private StrongNativeConvergence strong_native_clm strong_native_bilin strong_infinity_of_uniform
  integral_native_L1 normPower_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree
open private StrongNativeConvergence.add StrongNativeConvergence.sub' StrongNativeConvergence.lower from
  KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree
open private connEval scaledFrameVec from
  KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
open private directional_continuousOn from
  KnotHolonomy.ProofExecution20261113.OriginalNativeSphereRealizesItsActualGaugeCSBoundaryDifference
open private matrix_trace_pair_norm_le matrix_trace_triple_norm_le norm_three_terms_le from
  KnotHolonomy.ProofExecution20261113.OriginalNativeSphereKeepsItsActualSmallCoulombChernSimons

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
private def tripleMiddle : ℝ≥0∞ := ((3:ℝ≥0∞)⁻¹ + (3:ℝ≥0∞)⁻¹)⁻¹
private theorem third_plus_third_plus_third : (3:ℝ≥0∞)⁻¹ + (3:ℝ≥0∞)⁻¹ + (3:ℝ≥0∞)⁻¹ = 1 := by
  let a : NNReal := 3
  change ((a:NNReal):ℝ≥0∞)⁻¹ + ((a:NNReal):ℝ≥0∞)⁻¹ + ((a:NNReal):ℝ≥0∞)⁻¹ = 1
  have ha : a ≠ 0 := by norm_num [a]
  have h : a⁻¹ + a⁻¹ + a⁻¹ = 1 := by norm_num [a]
  simpa only [ENNReal.coe_add,ENNReal.coe_inv ha,ENNReal.coe_one] using
    congrArg (fun x : NNReal => (x : ℝ≥0∞)) h
private theorem tripleMiddle_inv : tripleMiddle⁻¹ = (3:ℝ≥0∞)⁻¹ + (3:ℝ≥0∞)⁻¹ := inv_inv _
local instance : Fact (1 ≤ tripleMiddle) := ⟨by
  apply ENNReal.inv_le_inv.mp
  rw [tripleMiddle_inv,inv_one,← third_plus_third_plus_third]
  exact self_le_add_right _ _⟩
local instance : ENNReal.HolderTriple (3 : ℝ≥0∞) 3 tripleMiddle := ⟨tripleMiddle_inv.symm⟩
local instance : ENNReal.HolderTriple tripleMiddle 3 1 := ⟨by rw [tripleMiddle_inv,inv_one,third_plus_third_plus_third]⟩
local instance : ENNReal.HolderTriple (∞ : ℝ≥0∞) ∞ ∞ := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (∞ : ℝ≥0∞) 3 3 := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (3 : ℝ≥0∞) ∞ 3 := ⟨by norm_num⟩

section Strong
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

private def StrongBundle (p : ℝ≥0∞) (u : ℕ → S3 → E) (f : S3 → E) : Prop :=
  (∀ n, MemLp (u n) p μ) ∧ MemLp f p μ ∧ StrongNativeConvergence p u f

private theorem StrongBundle.const {p : ℝ≥0∞} (f : S3 → E) (hf : MemLp f p μ) :
    StrongBundle p (fun _ => f) f := by
  refine ⟨fun _ => hf,hf,?_⟩
  change Tendsto (fun _ : ℕ => eLpNorm (fun q => f q - f q) p μ) atTop (𝓝 0)
  simp only [sub_self]
  change Tendsto (fun _ : ℕ => eLpNorm (0 : S3 → E) p μ) atTop (𝓝 0)
  rw [eLpNorm_zero]
  exact tendsto_const_nhds

private theorem StrongBundle.map {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → S3 → E} {f : S3 → E} (h : StrongBundle p u f) (L : E →L[ℝ] F) :
    StrongBundle p (fun n a => L (u n a)) (fun a => L (f a)) :=
  strong_native_clm L h.1 h.2.1 h.2.2

private theorem StrongBundle.prod {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {u : ℕ → S3 → E} {v : ℕ → S3 → F} {f : S3 → E} {g : S3 → F}
    (h : StrongBundle p u f) (k : StrongBundle q v g) (L : E →L[ℝ] F →L[ℝ] G) :
    StrongBundle r (fun n a => L (u n a) (v n a)) (fun a => L (f a) (g a)) :=
  strong_native_bilin L h.1 k.1 h.2.1 k.2.1 h.2.2 k.2.2

private theorem StrongBundle.add {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u v : ℕ → S3 → E} {f g : S3 → E} (h : StrongBundle p u f) (k : StrongBundle p v g) :
    StrongBundle p (fun n a => u n a + v n a) (fun a => f a + g a) :=
  ⟨fun n => (h.1 n).add (k.1 n),h.2.1.add k.2.1,
    StrongNativeConvergence.add (Fact.out : 1 ≤ p) h.2.2 k.2.2⟩

private theorem StrongBundle.sub {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u v : ℕ → S3 → E} {f g : S3 → E} (h : StrongBundle p u f) (k : StrongBundle p v g) :
    StrongBundle p (fun n a => u n a - v n a) (fun a => f a - g a) :=
  ⟨fun n => (h.1 n).sub (k.1 n),h.2.1.sub k.2.1,
    StrongNativeConvergence.sub' (Fact.out : 1 ≤ p) h.2.2 k.2.2⟩

private theorem StrongBundle.lower {p q : ℝ≥0∞} (hp : 0 < p) (hq : q ≠ ⊤) (hle : p ≤ q)
    {u : ℕ → S3 → E} {f : S3 → E} (h : StrongBundle q u f) : StrongBundle p u f :=
  ⟨fun n => (h.1 n).mono_exponent hle,h.2.1.mono_exponent hle,
    StrongNativeConvergence.lower hp hq hle h.1 h.2.1 h.2.2⟩
end Strong

/-- The exact weak quaternion encoding as a continuous real-linear map. -/
private def encCLM : E4 →L[ℝ] Mat := fderiv ℝ encodeQ 0
private theorem encCLM_apply (v : E4) : encCLM v = encodeQ v :=
  OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume.2.2.2.2.1 _ _

private def starCLM : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := by intro c a; ext i j; simp [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul] }

private def mulCLM : Mat →L[ℝ] Mat →L[ℝ] Mat := by
  let L (a : Mat) : Mat →ₗ[ℝ] Mat :=
    { toFun := fun b => a*b, map_add' := mul_add a, map_smul' := by intro c b; exact mul_smul_comm _ _ _ }
  let T : Mat →ₗ[ℝ] (Mat →L[ℝ] Mat) :=
    { toFun := fun a => (L a).toContinuousLinearMap
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro d
        change (a+b)*d = a*d+b*d
        exact add_mul _ _ _
      map_smul' := by
        intro c a
        apply ContinuousLinearMap.ext
        intro b
        change (c • a)*b = c • (a*b)
        exact smul_mul_assoc _ _ _ }
  exact T.toContinuousLinearMap

private theorem mulCLM_apply (a b : Mat) : mulCLM a b = a*b := rfl
private theorem starCLM_apply (a : Mat) : starCLM a = a.conjTranspose := rfl

private def reTraceCLM : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (Matrix.trace a).re
      map_add' := by intro a b; rw [Matrix.trace_add,Complex.add_re]
      map_smul' := by
        intro c a
        change (Matrix.trace (c • a)).re = c * (Matrix.trace a).re
        rw [Matrix.trace_smul]
        simp [Complex.real_smul,Complex.mul_re] }
private theorem reTraceCLM_apply (a : Mat) : reTraceCLM a = (Matrix.trace a).re := rfl

private theorem StrongBundle.mul_mat {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {u v : ℕ → S3 → Mat} {f g : S3 → Mat} (h : StrongBundle p u f) (k : StrongBundle q v g) :
    StrongBundle r (fun n x => u n x * v n x) (fun x => f x * g x) :=
  h.prod k mulCLM

private theorem physicalPoint_continuous (c : E4) (r : ℝ) :
    Continuous (fun q : S3 => atPhysical c r (q : E4)) :=
  continuous_const.add (continuous_subtype_val.const_smul r)

private theorem continuous_A_read (c : E4) (r : ℝ) (O : Set E4)
    (A : Fin 4 → E4 → Mat) (hOn : ∀ p : S3, atPhysical c r (p : E4) ∈ O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (i : Fin 3) :
    Continuous (sameSmoothTangentConnectionRows originalPositiveFrame c r A i) := by
  have H (j : Fin 4) : Continuous (fun q : S3 => A j (atPhysical c r (q : E4))) := by
    rw [← continuousOn_univ]
    exact (hA j).continuousOn.comp (physicalPoint_continuous c r).continuousOn (fun q _ => hOn q)
  unfold sameSmoothTangentConnectionRows connEval scaledFrameVec
  apply continuous_finsetSum
  intro j _
  exact (continuous_const.mul (originalPositiveFrame_cont j i.succ)).smul (H j)

private theorem continuous_F_read (c : E4) (r : ℝ) (O : Set E4)
    (A : Fin 4 → E4 → Mat) (hO : IsOpen O) (hOn : ∀ p : S3, atPhysical c r (p : E4) ∈ O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (i j : Fin 3) :
    Continuous (nativeTangentCurvature c r A i j) := by
  have H (k : Fin 4) : Continuous (fun q : S3 => A k (atPhysical c r (q : E4))) := by
    rw [← continuousOn_univ]
    exact (hA k).continuousOn.comp (physicalPoint_continuous c r).continuousOn (fun q _ => hOn q)
  have HD (a b : Fin 4) : Continuous (fun q : S3 =>
      fderiv ℝ (A b) (atPhysical c r (q : E4)) (basis4 a)) := by
    rw [← continuousOn_univ]
    have hD : ContinuousOn (fun y => fderiv ℝ (A b) y (basis4 a)) O :=
      ((hA b).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
    exact hD.comp (physicalPoint_continuous c r).continuousOn (fun q _ => hOn q)
  have hmul (a b : Fin 4) : Continuous (fun q : S3 =>
      A a (atPhysical c r (q : E4)) * A b (atPhysical c r (q : E4))) :=
    (mulCLM.continuous.comp (H a)).clm_apply (H b)
  have HF (a b : Fin 4) : Continuous (fun q : S3 => nativeAmbientCurvature A a b (atPhysical c r (q : E4))) :=
    (((HD a b).sub (HD b a)).add (hmul a b)).sub (hmul b a)
  have hX (i : Fin 3) (a : Fin 4) : Continuous (fun q : S3 => (r • nativeX i q) a) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) a).comp
      (((nativeX i).continuous.comp continuous_subtype_val).const_smul r)
  unfold nativeTangentCurvature
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro b _
  exact ((hX i a).mul (hX j b)).smul (HF a b)

open private smooth_read from
  KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree
open private quaternionReadCont from
  KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree

private theorem approximate_derivative_memLp (c : E4) (r : ℝ) (O : Set E4)
    (g : E4 → Mat) (hO : IsOpen O) (hOn : ∀ p : S3, atPhysical c r (p : E4) ∈ O)
    (hg : ContDiffOn ℝ ∞ g O) (i : Fin 3) :
    MemLp (fun p : S3 => fderiv ℝ (gaugeRead c r g) (p : E4) (nativeX i p)) 3 μ := by
  let T := atPhysical c r
  have hT : ContDiff ℝ ∞ T := contDiff_const.add (contDiff_id.const_smul r)
  have hR : ContDiffOn ℝ ∞ (gaugeRead c r g) (T ⁻¹' O) :=
    (smooth_read hg).comp hT.contDiffOn (fun _ h => h)
  have hY : ContinuousOn (fun x : E4 => fderiv ℝ (gaugeRead c r g) x (nativeX i x)) (T ⁻¹' O) :=
    (hR.continuousOn_fderiv_of_isOpen (hO.preimage hT.continuous) (by simp)).clm_apply
      (nativeX i).continuous.continuousOn
  have hY' : Continuous (fun p : S3 => fderiv ℝ (gaugeRead c r g) (p : E4) (nativeX i p)) := by
    rw [← continuousOn_univ]
    exact hY.comp continuous_subtype_val.continuousOn (fun p _ => hOn p)
  exact ContinuousMap.memLp μ ℝ ⟨_,hY'⟩

private theorem same_gauge_matrix_strong_bound
    (c : E4) (r : ℝ) (g : E4 → Mat) (G : ℕ → E4 → Mat)
    (hCont : ContinuousOn g ((atPhysical c r) '' Metric.sphere (0:E4) 1))
    (hSU : ∀ p : S3, g (atPhysical c r (p : E4)) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (O : ℕ → Set E4)
    (hG : ∀ n, IsOpen (O n) ∧ (∀ p : S3, atPhysical c r (p : E4) ∈ O n) ∧
      ContDiffOn ℝ ∞ (G n) (O n) ∧ (∀ x ∈ O n, G n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hUni : TendstoUniformly (fun n (p : S3) => gaugeRead c r (G n) p)
      (fun p : S3 => gaugeRead c r g p) atTop) :
    StrongBundle ∞ (fun n (p : S3) => G n (atPhysical c r (p : E4)))
      (fun p : S3 => g (atPhysical c r (p : E4))) := by
  have hGcont (n : ℕ) : Continuous (fun p : S3 => readQ (G n (atPhysical c r (p : E4)))) := by
    apply quaternionReadCont.comp
    rw [← continuousOn_univ]
    exact ((hG n).2.2.1.continuousOn).comp (physicalPoint_continuous c r).continuousOn
      (fun p _ => (hG n).2.1 p)
  have hlim : Continuous (fun p : S3 => readQ (g (atPhysical c r (p : E4)))) := by
    apply quaternionReadCont.comp
    rw [← continuousOn_univ]
    exact hCont.comp (physicalPoint_continuous c r).continuousOn (fun p _ => mem_image_of_mem _ p.property)
  have H : StrongBundle ∞ (fun n (p : S3) => gaugeRead c r (G n) p)
      (fun p : S3 => gaugeRead c r g p) := strong_infinity_of_uniform hGcont hlim hUni
  have hQ := OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume
  have hn (n : ℕ) (p : S3) : encCLM (gaugeRead c r (G n) p) = G n (atPhysical c r p) := by
    rw [encCLM_apply]
    exact (hQ.2.2.1 _ ((hG n).2.2.2 _ ((hG n).2.1 p))).2
  have h0 (p : S3) : encCLM (gaugeRead c r g p) = g (atPhysical c r p) := by
    rw [encCLM_apply]
    exact (hQ.2.2.1 _ (hSU p)).2
  have hEqn : (fun n (p : S3) => encCLM (gaugeRead c r (G n) p)) =
      (fun n (p : S3) => G n (atPhysical c r p)) := by
    funext n p
    exact hn n p
  have hEq0 : (fun p : S3 => encCLM (gaugeRead c r g p)) =
      (fun p : S3 => g (atPhysical c r p)) := funext h0
  exact Eq.mp (congrArg₂ (StrongBundle ∞) hEqn hEq0) (H.map encCLM)

private theorem mixed_density_converges
    {P : ℕ → Fin 3 → S3 → Mat} {p : Fin 3 → S3 → Mat}
    {F : ℕ → Fin 3 → Fin 3 → S3 → Mat} {f : Fin 3 → Fin 3 → S3 → Mat}
    (hP : ∀ i, StrongBundle 3 (fun n => P n i) (p i))
    (hF : ∀ i j, StrongBundle ∞ (fun n => F n i j) (f i j)) :
    StrongBundle 1 (fun n => weakMixedCSDensity (P n) (F n)) (weakMixedCSDensity p f) := by
  have mix (i j k : Fin 3) :
      StrongBundle 1 (fun n q => P n i q * F n j k q) (fun q => p i q * f j k q) :=
    ((hP i).mul_mat (r := 3) (hF j k)).lower (by norm_num) (by norm_num) (by norm_num)
  have cube (i j k : Fin 3) :
      StrongBundle 1 (fun n q => P n i q * P n j q * P n k q) (fun q => p i q * p j q * p k q) :=
    ((hP i).mul_mat (r := tripleMiddle) (hP j)).mul_mat (r := 1) (hP k)
  have allCub := (((((cube 0 1 2).add (cube 1 2 0)).add (cube 2 0 1)).sub
    (cube 0 2 1)).sub (cube 2 1 0)).sub (cube 1 0 2)
  let scale : Mat →L[ℝ] Mat :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => (1/3 : ℂ) • M
        map_add' := smul_add _
        map_smul' := by intro r M; exact smul_comm (1/3 : ℂ) r M }
  have allMat := (((mix 0 1 2).add (mix 1 2 0)).add (mix 2 0 1)).sub (allCub.map scale)
  let L : Mat →L[ℝ] ℝ := ((8 * Real.pi ^ 2)⁻¹ : ℝ) • reTraceCLM
  have hL (T : Mat) : L T = (Matrix.trace T).re / (8 * Real.pi ^ 2) := by
    simp [L,reTraceCLM_apply,div_eq_mul_inv,mul_comm]
  have hscale (T : Mat) : scale T = (1/3 : ℂ) • T := rfl
  have hEqn : (fun n q => L (P n 0 q * F n 1 2 q + P n 1 q * F n 2 0 q + P n 2 q * F n 0 1 q -
      scale (mixedCube (P n 0 q) (P n 1 q) (P n 2 q)))) = (fun n => weakMixedCSDensity (P n) (F n)) := by
    funext n q
    rw [hL,hscale] <;> rfl
  have hEq : (fun q => L (p 0 q * f 1 2 q + p 1 q * f 2 0 q + p 2 q * f 0 1 q -
      scale (mixedCube (p 0 q) (p 1 q) (p 2 q)))) = weakMixedCSDensity p f := by
    funext q
    rw [hL,hscale] <;> rfl
  exact Eq.mp (congrArg₂ (StrongBundle 1) hEqn hEq) (allMat.map L)

/-- Strong convergence of the literal physical mixed term and cubic, with no
second weak derivatives and with the original spherical measure. -/
theorem the_original_gauge_approximants_have_their_same_weak_mixed_cs_L1_limit
    (c : E4) (r : ℝ) (O : Set E4) (A : Fin 4 → E4 → Mat) (g : E4 → Mat)
    (D : Fin 3 → S3 → E4) (G : ℕ → E4 → Mat) (W : ℕ → Set E4)
    (hO : IsOpen O) (hOn : ∀ p : S3, atPhysical c r (p : E4) ∈ O)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O)
    (hCont : ContinuousOn g ((atPhysical c r) '' Metric.sphere (0:E4) 1))
    (hSU : ∀ p : S3, g (atPhysical c r (p : E4)) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hG : ∀ n, IsOpen (W n) ∧ (∀ p : S3, atPhysical c r (p : E4) ∈ W n) ∧
      ContDiffOn ℝ ∞ (G n) (W n) ∧ (∀ x ∈ W n, G n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hUni : TendstoUniformly (fun n (p : S3) => gaugeRead c r (G n) p)
      (fun p : S3 => gaugeRead c r g p) atTop)
    (hD : ∀ i, MemLp (D i) 3 μ)
    (hDer : ∀ i, Tendsto (fun n => eLpNorm
      (fun p : S3 => fderiv ℝ (gaugeRead c r (G n)) (p:E4) (nativeX i p) - D i p) 3 μ)
      atTop (𝓝 0)) :
    let d := fun (n : ℕ) (i : Fin 3) (p : S3) =>
      fderiv ℝ (gaugeRead c r (G n)) (p : E4) (nativeX i p)
    let P := weakMixedTangentConnection c r A g D
    let F := weakMixedTangentCurvature c r A g
    let dCS := fun n => weakMixedCSDensity (weakMixedTangentConnection c r A (G n) (d n))
      (weakMixedTangentCurvature c r A (G n))
    (∀ i, MemLp (P i) 3 μ) ∧ (∀ i j, MemLp (F i j) ∞ μ) ∧
      (∀ n, Integrable (dCS n) μ) ∧ Integrable (weakMixedCSDensity P F) μ ∧
      Tendsto (fun n => eLpNorm (fun p => dCS n p - weakMixedCSDensity P F p) 1 μ) atTop (𝓝 0) := by
  intro d P F dCS
  have hM := same_gauge_matrix_strong_bound c r g G hCont hSU W hG hUni
  have hStar : StrongBundle ∞ (fun n (p : S3) => (G n (atPhysical c r (p:E4))).conjTranspose)
      (fun p : S3 => (g (atPhysical c r (p:E4))).conjTranspose) := hM.map starCLM
  have hrow (i : Fin 3) : StrongBundle 3 (fun n => d n i) (D i) :=
    ⟨fun n => approximate_derivative_memLp c r (W n) (G n) (hG n).1 (hG n).2.1 (hG n).2.2.1 i,
      hD i,hDer i⟩
  have hP (i : Fin 3) : StrongBundle 3
      (fun n => weakMixedTangentConnection c r A (G n) (d n) i) (P i) := by
    let a := sameSmoothTangentConnectionRows originalPositiveFrame c r A i
    have ha : MemLp a 3 μ := ContinuousMap.memLp μ ℝ ⟨a,continuous_A_read c r O A hOn hA i⟩
    have h1 := (hM.mul_mat (r := 3) (StrongBundle.const a ha)).mul_mat (r := 3) hStar
    have h2 := ((hrow i).map encCLM).mul_mat (r := 3) hStar
    let x := fun p : S3 => atPhysical c r (p:E4)
    have hn : (fun n p => G n (x p) * a p * (G n (x p)).conjTranspose -
        encCLM (d n i p) * (G n (x p)).conjTranspose) =
          (fun n => weakMixedTangentConnection c r A (G n) (d n) i) := by
      funext n p
      rw [encCLM_apply] <;> rfl
    have h0 : (fun p => g (x p) * a p * (g (x p)).conjTranspose -
        encCLM (D i p) * (g (x p)).conjTranspose) = P i := by
      funext p
      rw [encCLM_apply] <;> rfl
    exact Eq.mp (congrArg₂ (StrongBundle 3) hn h0) (h1.sub h2)
  have hF (i j : Fin 3) : StrongBundle ∞
      (fun n => weakMixedTangentCurvature c r A (G n) i j) (F i j) := by
    let b := nativeTangentCurvature c r A i j
    have hb : MemLp b ∞ μ := ContinuousMap.memLp μ ℝ ⟨b,continuous_F_read c r O A hO hOn hA i j⟩
    exact (hM.mul_mat (r := ∞) (StrongBundle.const b hb)).mul_mat (r := ∞) hStar
  have hLR : StrongBundle 1 dCS (weakMixedCSDensity P F) := mixed_density_converges hP hF
  exact ⟨fun i => (hP i).2.1,fun i j => (hF i j).2.1,
    fun n => (memLp_one_iff_integrable).mp (hLR.1 n),
    (memLp_one_iff_integrable).mp hLR.2.1,hLR.2.2⟩

/-- Canonical finite envelopes of the actual three connection and nine curvature rows. -/
def nativeConnectionEnvelope (P : Fin 3 → S3 → Mat) (p : S3) : ℝ :=
  ∑ i : Fin 3, ‖P i p‖

def nativeCurvatureEnvelope (F : Fin 3 → Fin 3 → S3 → Mat) (p : S3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ‖F i j p‖

private theorem matrix_entry_le (A : Mat) (a b : Fin 2) : ‖A a b‖ ≤ ‖A‖ :=
  Matrix.norm_entry_le_entrywise_sup_norm A

private theorem finite_real_sum_memLp {i : Type*} (s : Finset i) (t : ℝ≥0∞)
    (f : i → S3 → ℝ) (h : ∀ k ∈ s, MemLp (f k) t μ) :
    MemLp (fun p => ∑ k ∈ s, f k p) t μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (MemLp.zero : MemLp (0 : S3 → ℝ) t μ)
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem weak_point_abs_le_native_envelopes
    (P : Fin 3 → S3 → Mat) (F : Fin 3 → Fin 3 → S3 → Mat) (p : S3) :
    |weakMixedCSDensity P F p| ≤
      (12 * (nativeConnectionEnvelope P p * nativeCurvatureEnvelope F p) +
        16 * nativeConnectionEnvelope P p ^ 3) / (8 * Real.pi ^ 2) := by
  let U := nativeConnectionEnvelope P p
  let V := nativeCurvatureEnvelope F p
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hP (i : Fin 3) (a b : Fin 2) : ‖P i p a b‖ ≤ U :=
    (matrix_entry_le _ _ _).trans
      (Finset.single_le_sum (f := fun j : Fin 3 => ‖P j p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have hF (i j : Fin 3) (a b : Fin 2) : ‖F i j p a b‖ ≤ V := by
    refine (matrix_entry_le _ _ _).trans ((Finset.single_le_sum (f := fun k : Fin 3 => ‖F i k p‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans ?_)
    exact Finset.single_le_sum (f := fun a : Fin 3 => ∑ b : Fin 3, ‖F a b p‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  let mixed := P 0 p * F 1 2 p + P 1 p * F 2 0 p + P 2 p * F 0 1 p
  have hPair (i j k : Fin 3) : ‖Matrix.trace (P i p * F j k p)‖ ≤ 4 * (U * V) :=
    matrix_trace_pair_norm_le _ _ hU (hP i) (hF j k)
  have hMixed : ‖Matrix.trace mixed‖ ≤ 12 * (U * V) := by
    simp only [mixed,Matrix.trace_add]
    calc
      _ ≤ 3 * (4 * (U * V)) := norm_three_terms_le _ _ _ (hPair 0 1 2) (hPair 1 2 0) (hPair 2 0 1)
      _ = _ := by ring
  let cube := mixedCube (P 0 p) (P 1 p) (P 2 p)
  let T (i j k : Fin 3) := Matrix.trace (P i p * P j p * P k p)
  have hTriple (i j k : Fin 3) : ‖T i j k‖ ≤ 8 * U ^ 3 :=
    matrix_trace_triple_norm_le _ _ _ hU (hP i) (hP j) (hP k)
  have hCube : ‖Matrix.trace cube‖ ≤ 48 * U ^ 3 := by
    have ht : Matrix.trace cube =
        (T 0 1 2 + T 1 2 0 + T 2 0 1) - (T 0 2 1 + T 2 1 0 + T 1 0 2) := by
      simp only [cube,mixedCube,T,Matrix.trace_add,Matrix.trace_sub]
      ring
    rw [ht]
    calc
      _ ≤ ‖T 0 1 2 + T 1 2 0 + T 2 0 1‖ + ‖T 0 2 1 + T 2 1 0 + T 1 0 2‖ := norm_sub_le _ _
      _ ≤ 3 * (8 * U^3) + 3 * (8 * U^3) :=
        add_le_add (norm_three_terms_le _ _ _ (hTriple 0 1 2) (hTriple 1 2 0) (hTriple 2 0 1))
          (norm_three_terms_le _ _ _ (hTriple 0 2 1) (hTriple 2 1 0) (hTriple 1 0 2))
      _ = _ := by ring
  have hCoeff : ‖(1/3 : ℂ)‖ = (1/3 : ℝ) := by norm_num [norm_div]
  have hTrace : ‖Matrix.trace (mixed - (1/3 : ℂ) • cube)‖ ≤ 12 * (U*V) + 16 * U^3 := by
    rw [Matrix.trace_sub,Matrix.trace_smul]
    calc
      _ ≤ ‖Matrix.trace mixed‖ + ‖(1/3 : ℂ) • Matrix.trace cube‖ := norm_sub_le _ _
      _ = ‖Matrix.trace mixed‖ + (1/3 : ℝ) * ‖Matrix.trace cube‖ := by rw [norm_smul,hCoeff]
      _ ≤ _ := by linarith only [hMixed,hCube]
  have hDenom : 0 < 8 * Real.pi ^ 2 := by positivity
  change |(Matrix.trace (mixed - (1/3 : ℂ) • cube)).re / (8 * Real.pi ^ 2)| ≤ _
  rw [abs_div,abs_of_pos hDenom]
  exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hTrace) hDenom.le

/-- The same native weak CS density has the literal 12/16 mixed/cubic bound,
using only the actual L² curvature and L³ transformed connection rows. -/
theorem the_original_weak_mixed_cs_has_its_physical_L2_L3_bound
    (P : Fin 3 → S3 → Mat) (F : Fin 3 → Fin 3 → S3 → Mat)
    (hP : ∀ i, MemLp (P i) 3 μ) (hF : ∀ i j, MemLp (F i j) 2 μ)
    (hCS : Integrable (weakMixedCSDensity P F) μ) :
    let U := nativeConnectionEnvelope P
    let V := nativeCurvatureEnvelope F
    |∫ p, weakMixedCSDensity P F p ∂μ| ≤
      (12 * (Real.sqrt (∫ p, U p ^ 2 ∂μ) * Real.sqrt (∫ p, V p ^ 2 ∂μ)) +
        16 * (∫ p, U p ^ 3 ∂μ)) / (8 * Real.pi ^ 2) := by
  intro U V
  have hU3 : MemLp U 3 μ := by
    exact finite_real_sum_memLp Finset.univ 3 (fun i q => ‖P i q‖) (fun i _ => (hP i).norm)
  have hU2 : MemLp U 2 μ := hU3.mono_exponent (by norm_num)
  have hV2 : MemLp V 2 μ :=
    finite_real_sum_memLp Finset.univ 2 (fun i q => ∑ j : Fin 3, ‖F i j q‖)
      (fun i _ => finite_real_sum_memLp Finset.univ 2 (fun j q => ‖F i j q‖) (fun j _ => (hF i j).norm))
  have hU (q : S3) : 0 ≤ U q := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hV (q : S3) : 0 ≤ V q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hUcube : Integrable (fun p => U p ^ 3) μ := by
    have h := normPower_integrable 3 (by decide) hU3
    simpa only [Real.norm_eq_abs,show (fun p => |U p| ^ 3) = (fun p => U p ^ 3) from
      funext (fun p => by rw [abs_of_nonneg (hU p)])] using h
  have hUV : Integrable (fun p => U p * V p) μ := hU2.integrable_mul hV2
  let denom := 8 * Real.pi ^ 2
  have hDenom : 0 < denom := by dsimp [denom]; positivity
  have hMajorant : Integrable (fun p => (12 * (U p * V p) + 16 * U p ^ 3)/denom) μ :=
    ((hUV.const_mul 12).add (hUcube.const_mul 16)).div_const denom
  have hUExp : MemLp U (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hU2
  have hVExp : MemLp V (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hV2
  have hHolder : (∫ p, U p * V p ∂μ) ≤
      Real.sqrt (∫ p, U p ^ 2 ∂μ) * Real.sqrt (∫ p, V p ^ 2 ∂μ) := by
    simpa only [Real.rpow_two,← Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall hU) (Filter.Eventually.of_forall hV) hUExp hVExp
  calc
    _ ≤ ∫ p, |weakMixedCSDensity P F p| ∂μ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (weakMixedCSDensity P F) :
        ‖∫ p, weakMixedCSDensity P F p ∂μ‖ ≤ ∫ p, ‖weakMixedCSDensity P F p‖ ∂μ)
    _ ≤ ∫ p, (12 * (U p * V p) + 16 * U p ^ 3)/denom ∂μ :=
      integral_mono hCS.abs hMajorant (weak_point_abs_le_native_envelopes P F)
    _ = (12 * (∫ p, U p * V p ∂μ) + 16 * (∫ p, U p ^ 3 ∂μ))/denom := by
      rw [integral_div,integral_add (hUV.const_mul 12) (hUcube.const_mul 16),integral_const_mul,integral_const_mul]
    _ ≤ _ := div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hHolder (by norm_num)) le_rfl) hDenom.le

#print axioms the_original_gauge_approximants_have_their_same_weak_mixed_cs_L1_limit
#print axioms the_original_weak_mixed_cs_has_its_physical_L2_L3_bound
end KnotHolonomy.ProofExecution20261113.B2812NativeWeakCSAnalysis
