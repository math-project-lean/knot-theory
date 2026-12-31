import Pro002Resume.OriginalEndSpatialDivergenceRow
import Pro002V004.OriginalEndPhysicalForward
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic
import Pro002V004.OriginalFixedStripProductL2Norm
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Pro002V004.OriginalEndOrderedTargetPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002TargetFrameReturn
import Mathlib.Analysis.InnerProductSpace.PiL2
import Pro002V004.OriginalEndMeasuredInverseAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
import KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity
import Mathlib.Analysis.Normed.Operator.Bilinear
import Pro002V004.OriginalCylinderWeakProductRow
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination


section
open private jetAt_smul smooth_smul from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
#check jetAt_smul
#check smooth_smul
end
/- Exact native return basis unit: OriginalFixedStripProjectionAssembly -/
section

section

noncomputable section
open Matrix Function
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000

namespace Pro002V004.OriginalEndSpatialConnectionUniqueness

/-- The original torsion and metric identities determine every spatial
connection coefficient. This is finite-dimensional Levi-Civita uniqueness;
it places no bound on the coefficients and chooses no different metric. -/
theorem same_symmetric_metric_has_unique_symmetric_compatible_connection
    {I : Type*} [Fintype I] [DecidableEq I]
    (g : Matrix I I ℝ) (hSym : g.IsSymm) (hUnit : IsUnit g)
    (Gamma Delta : I → Matrix I I ℝ)
    (hGamma : ∀ i j k, Gamma i j k = Gamma j i k)
    (hDelta : ∀ i j k, Delta i j k = Delta j i k)
    (hMetric : ∀ i, Gamma i * g + g * (Gamma i).transpose =
      Delta i * g + g * (Delta i).transpose) : Gamma = Delta := by
  classical
  let C (i j k : I) : ℝ := (Gamma i * g) j k - (Delta i * g) j k
  have hTranspose (A : Matrix I I ℝ) (j k : I) :
      (g * A.transpose) j k = (A * g) k j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [hSym.apply l j]
    exact mul_comm _ _
  have hFirst (i j k : I) : C i j k = C j i k := by
    dsimp only [C]
    simp only [Matrix.mul_apply]
    congr 1
    · apply Finset.sum_congr rfl
      intro l _
      rw [hGamma i j l]
    · apply Finset.sum_congr rfl
      intro l _
      rw [hDelta i j l]
  have hSkew (i j k : I) : C i j k + C i k j = 0 := by
    have h := congrFun (congrFun (hMetric i) j) k
    change (Gamma i * g) j k + (g * (Gamma i).transpose) j k =
      (Delta i * g) j k + (g * (Delta i).transpose) j k at h
    rw [hTranspose (Gamma i), hTranspose (Delta i)] at h
    dsimp only [C]
    linarith
  have hZero (i j k : I) : C i j k = 0 := by
    have h1 := hSkew i j k
    have h2 := hSkew k i j
    have h3 := hSkew j k i
    rw [hFirst k i j] at h2
    rw [hFirst j k i, hFirst j i k] at h3
    linarith
  funext i j
  apply Matrix.vecMul_injective_of_isUnit hUnit
  funext k
  exact sub_eq_zero.mp (hZero i j k)

/-- Two actual constructions with the same metric derivative use the same
coefficients, even when their smooth vector-field extensions differ. -/
theorem same_metric_derivative_keeps_the_same_spatial_connection
    {I : Type*} [Fintype I] [DecidableEq I]
    (g : Matrix I I ℝ) (hSym : g.IsSymm) (hUnit : IsUnit g)
    (dg Gamma Delta : I → Matrix I I ℝ)
    (hGamma : ∀ i j k, Gamma i j k = Gamma j i k)
    (hDelta : ∀ i j k, Delta i j k = Delta j i k)
    (hMetricGamma : ∀ i, dg i = Gamma i * g + g * (Gamma i).transpose)
    (hMetricDelta : ∀ i, dg i = Delta i * g + g * (Delta i).transpose) :
    Gamma = Delta :=
  same_symmetric_metric_has_unique_symmetric_compatible_connection
    g hSym hUnit Gamma Delta hGamma hDelta
    (fun i => (hMetricGamma i).symm.trans (hMetricDelta i))

end Pro002V004.OriginalEndSpatialConnectionUniqueness

end -- original noncomputable section
end -- isolated unit

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

namespace Pro002V004.OriginalFixedStripNativeProjection

/-- The same isometric strip embedding has its canonical bounded
retraction through its closed range. No values of an arbitrary L2 class
at an individual time are used. -/
theorem same_isometric_strip_embedding_has_a_contracting_left_inverse
    {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : E →ₗᵢ[ℝ] H) :
    ∃ R : H →L[ℝ] E, (∀ v, R (J v) = v) ∧ (∀ w, ‖R w‖ ≤ ‖w‖) := by
  let K := J.toLinearMap.range
  have hK : IsClosed (K : Set H) := J.isometry.isClosedEmbedding.isClosed_range
  letI : CompleteSpace K := hK.completeSpace_coe
  let e : E ≃ₗᵢ[ℝ] K := J.equivRange
  let R : H →L[ℝ] E :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  refine ⟨R,?_,?_⟩
  · intro v
    change e.symm (K.orthogonalProjectionOnto (e v)) = v
    rw [K.orthogonalProjectionOnto_mem_subspace_eq_self,e.symm_apply_apply]
  · intro w
    change ‖e.symm (K.orthogonalProjectionOnto w)‖ ≤ ‖w‖
    rw [e.symm.norm_map]
    exact K.norm_orthogonalProjectionOnto_apply_le w

/-- The literal original time profile defines a bounded tensor embedding
on the original boundary L2 measure. This lemma records its representative
and exact norm before completing any native spatial derivative. -/
theorem same_fixed_eta_has_its_literal_boundary_L2_embedding
    {B T E : Type*} [MeasurableSpace B] [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (mu : Measure B) (tau : Measure T) [SFinite mu] [SFinite tau]
    (eta : T → ℝ) (hEta : MemLp eta 2 tau) :
    ∃ J : Lp E 2 mu →L[ℝ] Lp E 2 (mu.prod tau),
      (∀ f, (fun p => J f p) =ᵐ[mu.prod tau] fun p => eta p.2 • f p.1) ∧
      (∀ f, ‖J f‖ = ‖hEta.toLp eta‖ * ‖f‖) := by
  classical
  have hProduct (f : Lp E 2 mu) :=
    OriginalFixedStripProductL2Norm.the_same_separated_strip_coefficient_has_the_exact_product_norm
      (Lp.memLp f) hEta
  let hp (f : Lp E 2 mu) : MemLp (fun p : B × T => eta p.2 • f p.1) 2
      (mu.prod tau) := Classical.choose (hProduct f)
  let J0 : Lp E 2 mu →ₗ[ℝ] Lp E 2 (mu.prod tau) :=
    { toFun := fun f => (hp f).toLp (fun p : B × T => eta p.2 • f p.1)
      map_add' := by
        intro f g
        apply Lp.ext
        have hAdd := (Measure.quasiMeasurePreserving_fst (μ := mu) (ν := tau)).ae_eq_comp
          (Lp.coeFn_add f g)
        filter_upwards [(hp (f+g)).coeFn_toLp,(hp f).coeFn_toLp,(hp g).coeFn_toLp,
          Lp.coeFn_add ((hp f).toLp _) ((hp g).toLp _),hAdd] with p hfg hf hg hs ha
        change ((hp (f+g)).toLp _) p = (((hp f).toLp _) + ((hp g).toLp _)) p
        simp only [Pi.add_apply] at hs
        rw [hfg,hs,hf,hg]
        change eta p.2 • ((f+g) p.1) = eta p.2 • f p.1 + eta p.2 • g p.1
        change (f+g) p.1 = f p.1 + g p.1 at ha
        rw [ha,smul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        have hSmul := (Measure.quasiMeasurePreserving_fst (μ := mu) (ν := tau)).ae_eq_comp
          (Lp.coeFn_smul c f)
        filter_upwards [(hp (c • f)).coeFn_toLp,(hp f).coeFn_toLp,
          Lp.coeFn_smul c ((hp f).toLp _),hSmul] with p hcf hf hs ha
        change ((hp (c • f)).toLp _) p = (c • ((hp f).toLp _)) p
        simp only [Pi.smul_apply] at hs
        rw [hcf,hs,hf]
        change eta p.2 • ((c • f) p.1) = c • (eta p.2 • f p.1)
        change (c • f) p.1 = c • f p.1 at ha
        rw [ha,smul_comm] }
  have hNorm (f : Lp E 2 mu) : ‖J0 f‖ = ‖hEta.toLp eta‖ * ‖f‖ := by
    change ‖(hp f).toLp (fun p : B × T => eta p.2 • f p.1)‖ = ‖hEta.toLp eta‖ * ‖f‖
    simpa only [Lp.toLp_coeFn] using Classical.choose_spec (hProduct f)
  let J := J0.mkContinuous ‖hEta.toLp eta‖ (fun f => (hNorm f).le)
  exact ⟨J,fun f => (hp f).coeFn_toLp,hNorm⟩

/-- The same positive original eta norm gives a bounded left inverse of
its literal product embedding. The map is defined on the whole product
L2 space by orthogonal projection, and agrees with every true eta product.
Thus actual spatial reads of a strip lift determine a boundary derivative
without a point trace or an extra measurable frame. -/
theorem same_positive_eta_has_its_bounded_native_spatial_projection
    {B T E : Type*} [MeasurableSpace B] [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (mu : Measure B) (tau : Measure T) [SFinite mu] [SFinite tau]
    (eta : T → ℝ) (hEta : MemLp eta 2 tau) (hPositive : 0 < ‖hEta.toLp eta‖) :
    ∃ (J : Lp E 2 mu →L[ℝ] Lp E 2 (mu.prod tau))
      (R : Lp E 2 (mu.prod tau) →L[ℝ] Lp E 2 mu),
      (∀ f, (fun p => J f p) =ᵐ[mu.prod tau] fun p => eta p.2 • f p.1) ∧
      (∀ f, ‖J f‖ = ‖hEta.toLp eta‖ * ‖f‖) ∧
      R.comp J = ContinuousLinearMap.id ℝ (Lp E 2 mu) ∧
      (∀ w, ‖R w‖ ≤ ‖hEta.toLp eta‖⁻¹ * ‖w‖) := by
  obtain ⟨J,hRead,hNorm⟩ := same_fixed_eta_has_its_literal_boundary_L2_embedding (E := E) mu tau eta hEta
  let a := ‖hEta.toLp eta‖
  have ha : 0 < a := hPositive
  have ha0 : a ≠ 0 := ne_of_gt ha
  let U : Lp E 2 mu →ₗᵢ[ℝ] Lp E 2 (mu.prod tau) :=
    { toLinearMap := a⁻¹ • J.toLinearMap
      norm_map' := by
        intro f
        change ‖a⁻¹ • J f‖ = ‖f‖
        rw [norm_smul,hNorm,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
        change a⁻¹ * (a * ‖f‖) = ‖f‖
        rw [← mul_assoc,inv_mul_cancel₀ ha0,one_mul] }
  obtain ⟨V,hLeft,hBound⟩ := same_isometric_strip_embedding_has_a_contracting_left_inverse U
  let R := a⁻¹ • V
  refine ⟨J,R,hRead,hNorm,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro f
    have hScale : J f = a • U f := by
      change J f = a • (a⁻¹ • J f)
      rw [smul_smul,mul_inv_cancel₀ ha0,one_smul]
    change a⁻¹ • V (J f) = f
    rw [hScale,map_smul,hLeft,smul_smul,inv_mul_cancel₀ ha0,one_smul]
  · intro w
    change ‖a⁻¹ • V w‖ ≤ a⁻¹ * ‖w‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
    exact mul_le_mul_of_nonneg_left (hBound w) (inv_nonneg.mpr ha.le)

end Pro002V004.OriginalFixedStripNativeProjection

end -- original noncomputable section
end -- isolated unit

end -- isolated original unit

/- Exact native return basis unit: OriginalMeasurableFiberL2Equivalence -/
section

/- V004 source unit: OriginalMeasurableFiberL2Equivalence -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
open KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002TargetFrameReturn
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

namespace Pro002V004.OriginalMeasurableFiberL2Equivalence

/-- Finite actual columns measure the whole continuous-linear-map field.
This is the operator-valued input of the original chart cutoff constructor;
pointwise norm bounds alone are not used as a measurability argument. -/
theorem same_finite_operator_columns_measure_the_actual_operator_field
    {P E F : Type*} [MeasurableSpace P] (mu : Measure P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : P → E →L[ℝ] F)
    (hColumns : ∀ v : E, AEStronglyMeasurable (fun q => R q v) mu) :
    AEStronglyMeasurable R mu := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let term (i : Fin (Module.finrank ℝ E)) : F →L[ℝ] E →L[ℝ] F :=
    ContinuousLinearMap.smulRightL ℝ E F (innerSL ℝ (b i))
  have hExpansion (q : P) : R q = ∑ i, term i (R q (b i)) := by
    ext x
    change R q x = (∑ i, term i (R q (b i))) x
    rw [ContinuousLinearMap.sum_apply]
    change R q x = ∑ i, inner ℝ (b i) x • R q (b i)
    calc
      R q x = R q (∑ i, b.repr x i • b i) := congrArg (R q) (b.sum_repr x).symm
      _ = ∑ i, inner ℝ (b i) x • R q (b i) := by
        simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply]
  have hSum : AEStronglyMeasurable (fun q => ∑ i, term i (R q (b i))) mu :=
    Finset.univ.aestronglyMeasurable_fun_sum (fun i _ =>
      (term i).continuous.comp_aestronglyMeasurable (hColumns (b i)))
  exact hSum.congr (Filter.Eventually.of_forall fun q => (hExpansion q).symm)

/-- Actual finite-dimensional linear columns suffice for an AE measurable
input. The finite orthonormal expansion also applies to a frame whose
measurability is provided only almost everywhere by its published L2 read. -/
theorem same_finite_linear_columns_act_on_aestronglyMeasurable_inputs
    {P E F : Type*} [MeasurableSpace P] (mu : Measure P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : P → E →ₗ[ℝ] F)
    (hColumns : ∀ v : E, AEStronglyMeasurable (fun q => R q v) mu)
    (z : P → E) (hz : AEStronglyMeasurable z mu) :
    AEStronglyMeasurable (fun q => R q (z q)) mu := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have hExpansion (q : P) : R q (z q) =
      ∑ i, inner ℝ (b i) (z q) • R q (b i) := by
    calc
      R q (z q) = R q (∑ i, b.repr (z q) i • b i) :=
        congrArg (R q) (b.sum_repr (z q)).symm
      _ = ∑ i, inner ℝ (b i) (z q) • R q (b i) := by
        simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply]
  have hSum : AEStronglyMeasurable
      (fun q => ∑ i, inner ℝ (b i) (z q) • R q (b i)) mu :=
    Finset.univ.aestronglyMeasurable_fun_sum (fun i _ =>
      (aestronglyMeasurable_const.inner hz).smul (hColumns (b i)))
  exact hSum.congr (Filter.Eventually.of_forall fun q => (hExpansion q).symm)

/-- The inverse columns are AE measurable by the actual preserved inner
product and finite orthonormal expansion of the original source fiber. -/
theorem same_isometric_family_inverse_columns_are_aestronglyMeasurable
    {P E F : Type*} [MeasurableSpace P] (mu : Measure P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (R : P → E ≃ₗᵢ[ℝ] F)
    (hForward : ∀ v : E, AEStronglyMeasurable (fun q => R q v) mu)
    (y : F) : AEStronglyMeasurable (fun q => (R q).symm y) mu := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have hInner (q : P) (i : Fin (Module.finrank ℝ E)) :
      inner ℝ (b i) ((R q).symm y) = inner ℝ (R q (b i)) y := by
    have h := (R q).inner_map_map (b i) ((R q).symm y)
    simpa only [(R q).apply_symm_apply] using h.symm
  have hExpansion (q : P) : (R q).symm y =
      ∑ i, inner ℝ (R q (b i)) y • b i := by
    simpa only [OrthonormalBasis.repr_apply_apply,hInner] using
      (b.sum_repr ((R q).symm y)).symm
  have hSum : AEStronglyMeasurable
      (fun q => ∑ i, inner ℝ (R q (b i)) y • b i) mu :=
    Finset.univ.aestronglyMeasurable_fun_sum (fun i _ =>
      ((hForward (b i)).inner aestronglyMeasurable_const).smul aestronglyMeasurable_const)
  exact hSum.congr (Filter.Eventually.of_forall fun q => (hExpansion q).symm)

/-- A measurable family of the same finite-dimensional Hilbert isometries
acts as an exact L2 isometric equivalence, with its literal inverse on each
fiber. The proof reuses the validated bounded same-frame return. -/
theorem same_measurable_fiber_isometries_have_their_literal_L2_equivalence
    {P E F : Type*} [MeasurableSpace P] (mu : Measure P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (R : P → E ≃ₗᵢ[ℝ] F)
    (hForward : ∀ v : E, AEStronglyMeasurable (fun q => R q v) mu) :
    ∃ A : Lp E 2 mu ≃ₗᵢ[ℝ] Lp F 2 mu,
      (∀ x, (fun q => A x q) =ᵐ[mu] fun q => R q (x q)) ∧
      (∀ y, (fun q => A.symm y q) =ᵐ[mu] fun q => (R q).symm (y q)) := by
  classical
  have hInverse := same_isometric_family_inverse_columns_are_aestronglyMeasurable mu R hForward
  obtain ⟨A,hA,hANorm,_hABound⟩ :=
    same_actual_target_frame_has_the_bounded_L2_return mu (stdOrthonormalBasis ℝ F)
      (fun q => (R q).symm.toLinearIsometry) (fun i => hInverse _)
      (ContinuousLinearMap.id ℝ (Lp E 2 mu))
      (fun x => Filter.Eventually.of_forall fun q => ⟨R q (x q),(R q).symm_apply_apply _⟩)
  obtain ⟨B,hB,hBNorm,_hBBound⟩ :=
    same_actual_target_frame_has_the_bounded_L2_return mu (stdOrthonormalBasis ℝ E)
      (fun q => (R q).toLinearIsometry) (fun i => hForward _)
      (ContinuousLinearMap.id ℝ (Lp F 2 mu))
      (fun y => Filter.Eventually.of_forall fun q => ⟨(R q).symm (y q),(R q).apply_symm_apply _⟩)
  have hReadA (x : Lp E 2 mu) :
      (fun q => A x q) =ᵐ[mu] fun q => R q (x q) := by
    filter_upwards [hA x] with q hq
    have h := congrArg (R q) hq
    change R q ((R q).symm (A x q)) = R q (x q) at h
    rwa [(R q).apply_symm_apply] at h
  have hReadB (y : Lp F 2 mu) :
      (fun q => B y q) =ᵐ[mu] fun q => (R q).symm (y q) := by
    filter_upwards [hB y] with q hq
    have h := congrArg (R q).symm hq
    change (R q).symm (R q (B y q)) = (R q).symm (y q) at h
    rwa [(R q).symm_apply_apply] at h
  have hLeft (x : Lp E 2 mu) : B (A x) = x := by
    apply Lp.ext
    filter_upwards [hReadB (A x),hReadA x] with q hb ha
    rw [hb,ha,(R q).symm_apply_apply]
  have hRight (y : Lp F 2 mu) : A (B y) = y := by
    apply Lp.ext
    filter_upwards [hReadA (B y),hReadB y] with q ha hb
    rw [ha,hb,(R q).apply_symm_apply]
  let L : Lp E 2 mu ≃ₗ[ℝ] Lp F 2 mu :=
    { toLinearMap := A.toLinearMap
      invFun := B
      left_inv := hLeft
      right_inv := hRight }
  let iso : Lp E 2 mu ≃ₗᵢ[ℝ] Lp F 2 mu :=
    { toLinearEquiv := L
      norm_map' := fun x => by
        change ‖A x‖ = ‖x‖
        simpa only [ContinuousLinearMap.id_apply] using hANorm x }
  exact ⟨iso,hReadA,hReadB⟩

/-- A literal finite-dimensional field map that is isometric on the actual
conull set gives its exact L2 equivalence. Arbitrary values on the null set
are completed with one fixed orthonormal-basis equivalence; no measurability
of a classical point selector is asserted or needed. -/
theorem same_ae_literal_isometries_have_their_exact_L2_equivalence
    {P E F : Type*} [MeasurableSpace P] (mu : Measure P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : P → E →ₗ[ℝ] F)
    (hDim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hNorm : ∀ᵐ q ∂mu, ∀ v : E, ‖L q v‖ = ‖v‖)
    (hColumns : ∀ v : E, AEStronglyMeasurable (fun q => L q v) mu) :
    ∃ (R : P → E ≃ₗᵢ[ℝ] F) (A : Lp E 2 mu ≃ₗᵢ[ℝ] Lp F 2 mu),
      (∀ᵐ q ∂mu, ∀ v : E, R q v = L q v) ∧
      (∀ x, (fun q => A x q) =ᵐ[mu] fun q => L q (x q)) ∧
      (∀ y, (fun q => A.symm y q) =ᵐ[mu] fun q => (R q).symm (y q)) := by
  classical
  let base : E ≃ₗᵢ[ℝ] F :=
    (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr hDim)
  let R : P → E ≃ₗᵢ[ℝ] F := fun q =>
    if hq : ∀ v : E, ‖L q v‖ = ‖v‖ then
      ({ toLinearMap := L q, norm_map' := hq } : E →ₗᵢ[ℝ] F).toLinearIsometryEquiv hDim
    else base
  have hR : ∀ᵐ q ∂mu, ∀ v : E, R q v = L q v := by
    filter_upwards [hNorm] with q hq
    intro v
    simp only [R,dif_pos hq,LinearIsometry.toLinearIsometryEquiv_apply]
    rfl
  have hForward (v : E) : AEStronglyMeasurable (fun q => R q v) mu :=
    (hColumns v).congr (hR.mono fun q hq => (hq v).symm)
  obtain ⟨A,hA,hInv⟩ :=
    same_measurable_fiber_isometries_have_their_literal_L2_equivalence mu R hForward
  refine ⟨R,A,hR,?_,hInv⟩
  intro x
  filter_upwards [hA x,hR] with q hq hr
  exact hq.trans (hr (x q))

/-- Restriction to the same physical region, its literal product-measure
pullback, and the same measured fiber isometries form a contraction on L2.
This applies to every actual native jet slot and retains its representative
almost everywhere on the original cylinder. -/
theorem same_literal_fiber_read_has_its_bounded_region_L2_pullback
    {P C E F : Type*} [MeasurableSpace P] [MeasurableSpace C]
    (mu : Measure P) (nu : Measure C) (s : Set P) (j : C → P)
    (hMP : MeasurePreserving j nu (mu.restrict s))
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (R : C → E ≃ₗᵢ[ℝ] F)
    (hForward : ∀ v : E, AEStronglyMeasurable (fun q => R q v) nu) :
    ∃ A : Lp E 2 mu →L[ℝ] Lp F 2 nu,
      (∀ x, (fun q => A x q) =ᵐ[nu] fun q => R q (x (j q))) ∧
      (∀ x, ‖A x‖ ≤ ‖x‖) := by
  obtain ⟨fiber,hFiber,_hInverse⟩ :=
    same_measurable_fiber_isometries_have_their_literal_L2_equivalence nu R hForward
  have hLe : mu.restrict s ≤ (1 : ℝ≥0∞) • mu := by
    simpa only [one_smul] using (Measure.restrict_le_self : mu.restrict s ≤ mu)
  let restrict : Lp E 2 mu →L[ℝ] Lp E 2 (mu.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul (by norm_num : (1 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) hLe
  let pull : Lp E 2 (mu.restrict s) →ₗᵢ[ℝ] Lp E 2 nu :=
    Lp.compMeasurePreservingₗᵢ ℝ j hMP
  let A : Lp E 2 mu →L[ℝ] Lp F 2 nu :=
    fiber.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (pull.toContinuousLinearMap.comp restrict)
  refine ⟨A,?_,?_⟩
  · intro x
    have hr : (fun q => restrict x q) =ᵐ[mu.restrict s] fun q => x q :=
      Lp.coeFn_LpToLpOfMeasureLeSMul _ hLe x
    filter_upwards [hFiber (pull (restrict x)),
      Lp.coeFn_compMeasurePreserving (restrict x) hMP,
      hMP.quasiMeasurePreserving.ae_eq_comp hr] with q hf hp hr
    change fiber (pull (restrict x)) q = _
    change pull (restrict x) q = restrict x (j q) at hp
    change restrict x (j q) = x (j q) at hr
    rw [hf,hp,hr]
  · intro x
    have hRestrictNorm : ‖restrict‖ ≤ 1 := by
      simpa only [ENNReal.toReal_one,Real.one_rpow] using
        (Lp.norm_LpToLpOfMeasureLeSMul_le (E := E) (p := (2 : ℝ≥0∞))
          (by norm_num : (1 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) hLe)
    change ‖fiber (pull (restrict x))‖ ≤ ‖x‖
    rw [fiber.norm_map,pull.norm_map]
    exact (restrict.le_opNorm x).trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hRestrictNorm (norm_nonneg x))

end Pro002V004.OriginalMeasurableFiberL2Equivalence

end -- noncomputable section for OriginalMeasurableFiberL2Equivalence

end -- isolated original unit

/- Exact native return basis unit: OriginalEndSameFrameL2Reads -/
section

noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndRegionSmoothFrame
open Pro002V004.OriginalGivenEndRegionInverse
open Pro002V004.OriginalEndMeasuredNativeInverse
open Pro002V004.OriginalMeasurableFiberL2Equivalence
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndSameFrameL2Reads
universe u

/-- The same actual selected frames read every original native L2 tensor
rank on the retained physical end cylinder. The operator is a contraction,
and its representative is the literal original CFC slot in the actual end
frame. In particular this applies to the existing zero and first source
slots without changing the completed SourceSet. -/
theorem actual_source_frames_read_all_same_native_L2_slots_on_the_given_end
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : 0 < (ν : ℝ)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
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
    let Time := ↥(Set.Ioi (1 : ℝ))
    let E := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e)
    let μCyl := fun e : Bool =>
      (SphereIntegration.patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ)).prod
        (Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ))
    let endMap := fun e : Bool => ASDGeometry.openEndMap (K := K) (d := disk) e
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∃ (cyl : ∀ e, E e × Time ≃ₜ ↥(endRegion e)),
      (∀ e (p : E e × Time), ((cyl e p).val).val =
        endMap e (p.1.val, ⟨p.2.val, lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) ∧
      (∀ e (p : E e × Time), readTime e (cyl e p).val = p.2.val) ∧
      (∀ e, let j : E e × Time → P := fun p => (cyl e p).val
        MeasurableEmbedding j ∧
        Measure.map j (μCyl e) = S.measure.restrict (endRegion e) ∧
        Measure.comap j S.measure = μCyl e) ∧
      ∀ (e : Bool) (z₀ : Circle) (r : ℕ),
        let Code := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension r)
        let EndRead := PiLp 2 (fun _ : Fin r → Fin 4 => SU2HilbertTrace.HilbertSU2)
        let pos := fun t : Time =>
          (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ : ↥Completion.PositiveTime)
        let directions := fun p : E e × Time => actualEndMetricFrame S e (p.1.val,pos p.2)
          (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos p.2)) z₀
        let color := fun q : P =>
          AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (originalActualAdjointEndCoefficientLinear S.bundle e q)
        ∃ (pointRead : E e × Time → Code ≃ₗᵢ[ℝ] EndRead)
          (read : Lp Code 2 S.measure →L[ℝ] Lp EndRead 2 (μCyl e)),
          (∀ (p : E e × Time) (T : ASDAdjoint.CovariantTensor S.bundle r),
            pointRead p (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
              S.metricData.metric (cyl e p).val ASDDomains.coefficientBasis (T (cyl e p).val)) =
              WithLp.toLp 2 (fun α => color (cyl e p).val
                (T (cyl e p).val (fun j => directions p (α j))))) ∧
          (∀ v : Code, Measurable (fun p => pointRead p v)) ∧
          (∀ x, (fun p => read x p) =ᵐ[μCyl e]
            fun p => pointRead p (x (cyl e p).val)) ∧
          (∀ x, ‖read x‖ ≤ ‖x‖) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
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
  letI : BorelSpace P := ⟨rfl⟩
  intro _P Time E μCyl endMap endRegion readTime hOpen hMembership hTimeRead
  obtain ⟨cyl,hCylinder,hTime,hMeasure⟩ :=
    OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure.same_given_original_end_regions_have_their_actual_product_measure_and_coefficient_Lp_norms.{u, 0}
      S hGeom endRegion readTime hOpen hMembership hTimeRead
  refine ⟨cyl,hCylinder,hTime,?_,?_⟩
  · exact fun e => ⟨(hMeasure e).1,(hMeasure e).2.1,(hMeasure e).2.2.1⟩
  intro e z₀ r Code EndRead pos directions color
  let U : TopologicalSpace.Opens P := ⟨endRegion e,hOpen e⟩
  let ce : E e × Time ≃ₜ U := cyl e
  let inverse := sameGivenEndRegionInverse S.completion e U ce
  obtain ⟨hContinuous,hInverse,hFar,hRoundtrip,_hCompactImage⟩ :=
    same_given_end_chart_has_its_actual_positive_cylinder_inverse
      S.completion e U ce (hCylinder e)
  obtain ⟨R,hR,hInverseMeas,_hInverseNorm⟩ :=
    actual_source_frames_measure_every_same_end_native_inverse
      S hFrame hGeom hν e z₀ U inverse hContinuous hInverse hFar r
  let pointRead : E e × Time → Code ≃ₗᵢ[ℝ] EndRead := fun p => R (ce p)
  have hForward (v : Code) : Measurable (fun q : U => R q v) :=
    measurable_isometric_read_from_the_same_inverse_columns R
      (fun z => hInverseMeas (fun _ => z) measurable_const) (fun _ => v) measurable_const
  have hColumns (v : Code) : AEStronglyMeasurable (fun p => pointRead p v) (μCyl e) :=
    ((hForward v).comp ce.continuous.measurable).aestronglyMeasurable
  let j : E e × Time → P := fun p => (ce p).val
  have hMP : MeasurePreserving j (μCyl e) (S.measure.restrict (endRegion e)) :=
    ⟨(hMeasure e).1.measurable,(hMeasure e).2.1⟩
  obtain ⟨read,hRead,hBound⟩ :=
    same_literal_fiber_read_has_its_bounded_region_L2_pullback
      S.measure (μCyl e) (endRegion e) j hMP pointRead hColumns
  refine ⟨pointRead,read,?_,fun v => (hForward v).comp ce.continuous.measurable,hRead,hBound⟩
  intro p T
  have hDirections (i : Fin 4) :
      actualEndRegionDirection S.completion e (ν : ℝ) z₀ U inverse i (ce p).val =
        directions p i := by
    let d : E e × ↥Completion.PositiveTime → Model 4 := fun z =>
      ASDGeometry.endVector S.completion e (z.1.val,z.2)
        (actual_boundary_cylinder_is_off_surface S.completion e z)
        (Pro002Resume.OriginalEndJointNativeDirections.actualBoundaryCylinderDirection
          e (ν : ℝ) z₀ z i)
    have hAt : actualEndRegionDirection S.completion e (ν : ℝ) z₀ U inverse i (ce p).val =
        d (inverse (ce p)) := by
      rw [actualEndRegionDirection_value]
    refine hAt.trans ((congrArg d (hRoundtrip p)).trans ?_)
    dsimp only [d, directions, actualEndMetricFrame]
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have h := hR (ce p) T
  change R (ce p) (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric (ce p).val ASDDomains.coefficientBasis (T (ce p).val)) =
      WithLp.toLp 2 (fun α => color (ce p).val
        (T (ce p).val (fun j => actualEndRegionDirection S.completion e (ν : ℝ) z₀ U inverse
          (α j) (ce p).val))) at h
  change R (ce p) (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric (ce p).val ASDDomains.coefficientBasis (T (ce p).val)) =
      WithLp.toLp 2 (fun α => color (ce p).val
        (T (ce p).val (fun j => directions p (α j))))
  simpa only [hDirections] using h

end Pro002V004.OriginalEndSameFrameL2Reads

end -- original noncomputable section
end -- isolated original unit

/- Exact native return basis unit: OriginalCylinderCoreDensityAssembly -/
section

section

/- V004 draft unit: OriginalCylinderTestTensorCore -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261021
open Task0606TimeConvolution Task0606GenericRegularity Task0606MollifiedGraph
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Pro002V004.OriginalCylinderTestTensorCore

variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The pinned test tensor, with the boundary vector as a continuous-linear
parameter. This is the same L2 class, not a replacement test convention. -/
def sameTestTensorL (phi : SchwartzMap ℝ ℝ) : H →L[ℝ] TimeL2 H :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ H (ContinuousLinearMap.id ℝ ℝ)).compLpL₂
    2 (volume : Measure ℝ)).flip (phi.toLp 2 volume)

theorem sameTestTensorL_apply (phi : SchwartzMap ℝ ℝ) (x : H) :
    sameTestTensorL H phi x = testTensor H phi x := rfl

/-- The same dense boundary graph core retains every signed tensor pairing. -/
theorem same_dense_spatial_core_retains_the_signed_tensor_pairing
    (A : H →ₗ.[ℝ] H) (C : Type*)
    (e : C → A.graph) (hDense : DenseRange e)
    (sigma : ℝ) (u z : TimeL2 H)
    (hCore : ∀ phi : SchwartzMap ℝ ℝ, HasCompactSupport (phi : ℝ → ℝ) →
      ∀ c : C,
        sigma * inner ℝ (testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) (e c).val.1) u +
          inner ℝ (testTensor H phi (e c).val.2) u =
            inner ℝ (testTensor H phi (e c).val.1) z) :
    ∀ phi : SchwartzMap ℝ ℝ, HasCompactSupport (phi : ℝ → ℝ) →
      ∀ g : A.graph,
        sigma * inner ℝ (testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) g.val.1) u +
          inner ℝ (testTensor H phi g.val.2) u =
            inner ℝ (testTensor H phi g.val.1) z := by
  intro phi hCompact
  let lhs : A.graph → ℝ := fun g =>
    sigma * inner ℝ (sameTestTensorL H (SchwartzMap.derivCLM ℝ ℝ phi) g.val.1) u +
      inner ℝ (sameTestTensorL H phi g.val.2) u
  let rhs : A.graph → ℝ := fun g =>
    inner ℝ (sameTestTensorL H phi g.val.1) z
  have hLeft : Continuous lhs :=
    (continuous_const.mul
      (((sameTestTensorL H (SchwartzMap.derivCLM ℝ ℝ phi)).continuous.comp
        (continuous_fst.comp continuous_subtype_val)).inner continuous_const)).add
      (((sameTestTensorL H phi).continuous.comp
        (continuous_snd.comp continuous_subtype_val)).inner continuous_const)
  have hRight : Continuous rhs :=
    ((sameTestTensorL H phi).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).inner continuous_const
  intro g
  have hClosed : IsClosed {g : A.graph | lhs g = rhs g} := isClosed_eq hLeft hRight
  have hRange : Set.range e ⊆ {g : A.graph | lhs g = rhs g} := by
    rintro _ ⟨c,rfl⟩
    exact hCore phi hCompact c
  exact closure_minimal hRange hClosed (hDense g)

/-- An actual dense parameterization of the original spatial graph is
enough to test its weak cylinder equation. Continuity is in both literal
graph entries; no stronger boundary regularity is inserted. -/
theorem same_dense_spatial_core_supplies_the_full_minus_tensor_identity
    (A : H →ₗ.[ℝ] H) (C : Type*)
    (e : C → A.graph) (hDense : DenseRange e)
    (u z : TimeL2 H)
    (hCore : ∀ phi : SchwartzMap ℝ ℝ, HasCompactSupport (phi : ℝ → ℝ) →
      ∀ c : C,
        inner ℝ (testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) (e c).val.1) u +
          inner ℝ (testTensor H phi (e c).val.2) u =
            inner ℝ (testTensor H phi (e c).val.1) z) :
    MinusTensorIdentity A u z := by
  intro phi hCompact h
  let lhs : A.graph → ℝ := fun g =>
    inner ℝ (sameTestTensorL H (SchwartzMap.derivCLM ℝ ℝ phi) g.val.1) u +
      inner ℝ (sameTestTensorL H phi g.val.2) u
  let rhs : A.graph → ℝ := fun g =>
    inner ℝ (sameTestTensorL H phi g.val.1) z
  have hLeft : Continuous lhs :=
    (((sameTestTensorL H (SchwartzMap.derivCLM ℝ ℝ phi)).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).inner continuous_const).add
        (((sameTestTensorL H phi).continuous.comp
          (continuous_snd.comp continuous_subtype_val)).inner continuous_const)
  have hRight : Continuous rhs :=
    ((sameTestTensorL H phi).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).inner continuous_const
  have hAll : ∀ g : A.graph, lhs g = rhs g := by
    intro g
    have hClosed : IsClosed {g : A.graph | lhs g = rhs g} :=
      isClosed_eq hLeft hRight
    have hRange : Set.range e ⊆ {g : A.graph | lhs g = rhs g} := by
      rintro _ ⟨c,rfl⟩
      exact hCore phi hCompact c
    exact closure_minimal hRange hClosed (hDense g)
  have hPair := hAll ⟨((h : H),A h),A.mem_graph h⟩
  change inner ℝ (testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) (h : H)) u +
      inner ℝ (testTensor H phi (A h)) u =
        inner ℝ (testTensor H phi (h : H)) z at hPair
  rw [testTensor_pairing,testTensor_pairing,testTensor_pairing] at hPair
  exact hPair

/-- The literal compact tensor triple is in the same closed cylinder graph
whenever its boundary pair belongs to the original spatial graph. -/
theorem same_spatial_graph_pair_has_its_actual_tensor_cylinder_triple
    (A : H →ₗ.[ℝ] H)
    (X : ClosedSubmodule ℝ (TimeL2 H × TimeL2 H × TimeL2 H))
    (hX : ∀ v : TimeL2 H × TimeL2 H × TimeL2 H, v ∈ X.toSubmodule ↔
      WeakTimeDerivative H v.1 v.2.1 ∧
        (∀ᵐ t : ℝ ∂volume, (v.1 t,v.2.2 t) ∈ A.graph))
    (phi : SchwartzMap ℝ ℝ) (g : A.graph) :
    (testTensor H phi g.val.1,
      testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) g.val.1,
      testTensor H phi g.val.2) ∈ X.toSubmodule := by
  apply (hX _).mpr
  refine ⟨testTensor_weakTime H phi g.val.1,?_⟩
  filter_upwards [testTensor_ae H phi g.val.1,testTensor_ae H phi g.val.2]
    with t h0 h1
  rw [h0,h1]
  exact A.graph.smul_mem (phi t) g.property

end Pro002V004.OriginalCylinderTestTensorCore

end -- noncomputable section OriginalCylinderTestTensorCore

/- V004 draft unit: OriginalCylinderCompactTensorDensity -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261021
open Task0606TimeConvolution Task0606GenericRegularity Task0606MollifiedGraph
open Pro002V004.OriginalCylinderTestTensorCore
open Pro002V004.OriginalCylinderGraphGreenIdentity
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace Pro002V004.OriginalCylinderCompactTensorDensity

variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Negating the same densely defined self-adjoint partial operator keeps
its original domain. This is proved from the actual adjoint-domain test. The partial-map domain remains unchanged. -/
theorem same_negative_partial_operator_is_self_adjoint
    (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) : IsSelfAdjoint (-A) := by
  have hAdj : A.adjoint = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hDense : Dense ((-A).domain : Set H) := hA.dense_domain
  have hFormal : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
    rwa [hAdj] at h
  have hNegFormal : (-A).adjoint.IsFormalAdjoint (-A) :=
    LinearPMap.adjoint_isFormalAdjoint hDense
  have hDomain : (-A).adjoint.domain = (-A).domain := by
    apply le_antisymm
    · intro y hy
      have hMem : y ∈ A.adjoint.domain := by
        apply LinearPMap.mem_adjoint_domain_of_exists
        refine ⟨-((-A).adjoint ⟨y,hy⟩),?_⟩
        intro x
        have h := hNegFormal ⟨y,hy⟩ x
        change inner ℝ ((-A).adjoint ⟨y,hy⟩) (x : H) =
          inner ℝ y (-(A x)) at h
        simpa only [inner_neg_left,inner_neg_right,neg_neg] using congrArg Neg.neg h
      simpa only [hAdj,LinearPMap.neg_domain] using hMem
    · intro y hy
      apply LinearPMap.mem_adjoint_domain_of_exists
      refine ⟨-(A ⟨y,hy⟩),?_⟩
      intro x
      have h := hFormal ⟨y,hy⟩ x
      simpa only [LinearPMap.neg_apply,inner_neg_left,inner_neg_right] using
        congrArg Neg.neg h
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.ext hDomain
  intro y hy hyA
  apply LinearPMap.adjoint_apply_eq hDense
  intro x
  have h := hFormal ⟨y,hyA⟩ x
  simpa only [LinearPMap.neg_apply,inner_neg_left,inner_neg_right] using
    congrArg Neg.neg h

/-- The actual tensor weak row for either time sign gives all three original
cylinder entries. The only regularity input is the pinned self-adjoint
inverse-regularity theorem, applied to A or to its literal negative. -/
theorem same_signed_tensor_weak_row_has_its_actual_cylinder_triple
    (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (sigma : ℝ) (hSign : sigma = 1 ∨ sigma = -1)
    (u z : TimeL2 H)
    (hWeak : ∀ phi : SchwartzMap ℝ ℝ, HasCompactSupport (phi : ℝ → ℝ) →
      ∀ g : A.graph,
        sigma * inner ℝ (testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) g.val.1) u +
          inner ℝ (testTensor H phi g.val.2) u =
            inner ℝ (testTensor H phi g.val.1) z) :
    ∃ du bu : TimeL2 H,
      WeakTimeDerivative H u du ∧
      (∀ᵐ t : ℝ ∂volume, (u t,bu t) ∈ A.graph) ∧
      z = (-sigma) • du + bu := by
  rcases hSign with rfl | rfl
  · have hMinus : MinusTensorIdentity A u z := by
      intro phi hCompact x
      have h := hWeak phi hCompact ⟨((x : H),A x),A.mem_graph x⟩
      simp only [one_mul] at h
      rw [testTensor_pairing,testTensor_pairing,testTensor_pairing] at h
      exact h
    obtain ⟨du,bu,hdu,hbu,hz,_hEnergy⟩ := inverseRegularity H A hA u z hMinus
    refine ⟨du,bu,hdu,hbu,?_⟩
    simpa only [neg_smul,one_smul,sub_eq_add_neg,add_comm] using hz
  · have hNegSelf := same_negative_partial_operator_is_self_adjoint H A hA
    have hMinus : MinusTensorIdentity (-A) u (-z) := by
      intro phi hCompact x
      have h := hWeak phi hCompact ⟨((x : H),A x),A.mem_graph x⟩
      simp only [neg_one_mul] at h
      have hTensorNeg : testTensor H phi (-(A x)) = -(testTensor H phi (A x)) :=
        (sameTestTensorL H phi).map_neg (A x)
      have hPair :
          inner ℝ (testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) (x : H)) u +
            inner ℝ (testTensor H phi ((-A) x)) u =
              inner ℝ (testTensor H phi (x : H)) (-z) := by
        rw [LinearPMap.neg_apply,hTensorNeg,inner_neg_left,inner_neg_right]
        linarith
      rw [testTensor_pairing,testTensor_pairing,testTensor_pairing] at hPair
      exact hPair
    obtain ⟨du,negBu,hdu,hGraph,hz,_hEnergy⟩ :=
      inverseRegularity H (-A) hNegSelf u (-z) hMinus
    refine ⟨du,-negBu,hdu,?_,?_⟩
    · filter_upwards [hGraph,Lp.coeFn_neg negBu] with t ht hn
      obtain ⟨x,hx,hax⟩ := (LinearPMap.mem_graph_iff (-A)).mp ht
      apply (LinearPMap.mem_graph_iff A).mpr
      refine ⟨x,hx,?_⟩
      change -(A x) = negBu t at hax
      change A x = (-negBu) t
      rw [hn]
      change A x = -(negBu t)
      rw [← hax,neg_neg]
    · simpa [sub_eq_add_neg,neg_add_rev,add_comm] using congrArg Neg.neg hz

/-- The original spatial graph core tensored with compact Schwartz functions
is dense in the same actual closed cylinder graph. Orthogonality of its
operator images gives the genuine weak adjoint equation; inverse regularity
and the supplied exact cylinder inverse force its orthogonal complement to
vanish. Neither a new boundary graph nor a native-return premise is used. -/
theorem same_spatial_compact_core_tensors_are_dense_in_the_given_cylinder
    (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (C : Type*) (e : C → A.graph) (hDense : DenseRange e)
    (sigma shift : ℝ) (hSign : sigma = 1 ∨ sigma = -1)
    (X : ClosedSubmodule ℝ (TimeL2 H × TimeL2 H × TimeL2 H))
    (hX : ∀ v : TimeL2 H × TimeL2 H × TimeL2 H, v ∈ X.toSubmodule ↔
      WeakTimeDerivative H v.1 v.2.1 ∧
        (∀ᵐ t : ℝ ∂volume, (v.1 t,v.2.2 t) ∈ A.graph))
    (P : X →L[ℝ] TimeL2 H) (R : TimeL2 H →L[ℝ] X)
    (hP : ∀ v : X,
      P v = sigma • v.val.2.1 + v.val.2.2 + shift • v.val.1)
    (hRP : R.comp P = ContinuousLinearMap.id ℝ X)
    (hPR : P.comp R = ContinuousLinearMap.id ℝ (TimeL2 H)) :
    let generators : Set X := {v | ∃ phi : SchwartzMap ℝ ℝ,
      HasCompactSupport (phi : ℝ → ℝ) ∧ ∃ c : C,
        v.val = (testTensor H phi (e c).val.1,
          testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) (e c).val.1,
          testTensor H phi (e c).val.2)}
    Dense ((Submodule.span ℝ generators : Submodule ℝ X) : Set X) := by
  intro generators
  let S : Submodule ℝ X := Submodule.span ℝ generators
  let W : Submodule ℝ (TimeL2 H) := S.map P.toLinearMap
  have hOrth : Wᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hCore : ∀ phi : SchwartzMap ℝ ℝ, HasCompactSupport (phi : ℝ → ℝ) →
        ∀ c : C,
          sigma * inner ℝ (testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) (e c).val.1) w +
            inner ℝ (testTensor H phi (e c).val.2) w =
              inner ℝ (testTensor H phi (e c).val.1) ((-shift) • w) := by
      intro phi hCompact c
      let v : X := ⟨(testTensor H phi (e c).val.1,
        testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) (e c).val.1,
        testTensor H phi (e c).val.2),
        same_spatial_graph_pair_has_its_actual_tensor_cylinder_triple H A X hX phi (e c)⟩
      have hvGen : v ∈ generators := ⟨phi,hCompact,c,rfl⟩
      have hvS : v ∈ S := Submodule.subset_span hvGen
      have hvW : P v ∈ W := ⟨v,hvS,rfl⟩
      have hz := (Submodule.mem_orthogonal W w).mp hw (P v) hvW
      rw [hP v] at hz
      simp only [inner_add_left,real_inner_smul_left] at hz
      rw [real_inner_smul_right]
      change sigma * inner ℝ (testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) (e c).val.1) w +
          inner ℝ (testTensor H phi (e c).val.2) w +
            shift * inner ℝ (testTensor H phi (e c).val.1) w = 0 at hz
      linarith
    have hAll := same_dense_spatial_core_retains_the_signed_tensor_pairing
      H A C e hDense sigma w ((-shift) • w) hCore
    obtain ⟨dw,bw,hdw,hbw,hRow⟩ :=
      same_signed_tensor_weak_row_has_its_actual_cylinder_triple
        H A hA sigma hSign w ((-shift) • w) hAll
    have hZero : (-sigma) • dw + bw + shift • w = 0 := by
      rw [← hRow]
      simp only [neg_smul,neg_add_cancel]
    have hGraphR := (hX (R w).val).mp (R w).property
    have hGreen := same_actual_first_cylinder_graph_has_its_signed_Green_identity
      H A (LinearPMap.isSelfAdjoint_def.mp hA) sigma shift
        (R w).val.1 (R w).val.2.1 (R w).val.2.2 w dw bw
        hGraphR.1 hdw hGraphR.2 hbw
    have hPw : P (R w) = w := DFunLike.congr_fun hPR w
    rw [← hP (R w),hPw,hZero,inner_zero_right] at hGreen
    exact (inner_self_eq_zero.mp hGreen : w = 0)
  have hClosureOrth : W.topologicalClosureᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hwW : w ∈ Wᗮ :=
      (Submodule.mem_orthogonal W w).mpr (fun v hv =>
        (Submodule.mem_orthogonal W.topologicalClosure w).mp hw v
          (W.le_topologicalClosure hv))
    rwa [hOrth] at hwW
  have hTop : W.topologicalClosure = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp hClosureOrth
  have hWDense : Dense (W : Set (TimeL2 H)) := by
    rw [dense_iff_closure_eq]
    exact congrArg (fun U : Submodule ℝ (TimeL2 H) => (U : Set (TimeL2 H))) hTop
  intro x
  have hBack : R (P x) ∈ closure (S : Set X) := by
    apply map_mem_closure R.continuous (hWDense (P x))
    intro y hy
    obtain ⟨v,hv,hvEq⟩ := hy
    have hRv : R (P v) = v := DFunLike.congr_fun hRP v
    rw [← hvEq]
    change R (P v) ∈ S
    rw [hRv]
    exact hv
  have hRx : R (P x) = x := DFunLike.congr_fun hRP x
  rwa [hRx] at hBack

end Pro002V004.OriginalCylinderCompactTensorDensity

end -- noncomputable section OriginalCylinderCompactTensorDensity

end -- isolated original unit

section

noncomputable section
open Set Function
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 500000

namespace Pro002V004.OriginalCylinderNativeCompletion

/-- The whole finite sums in the same dense tensor span give a dense
linear parameterization. The parameter core is not assigned a new norm. -/
theorem same_dense_tensor_span_has_its_finite_sum_parameterization
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (generators : Set G)
    (hDense : Dense ((Submodule.span ℝ generators : Submodule ℝ G) : Set G)) :
    DenseRange (Finsupp.linearCombination ℝ ((↑) : generators → G)) := by
  change Dense (Set.range (Finsupp.linearCombination ℝ ((↑) : generators → G)))
  rw [← LinearMap.coe_range, ← Finsupp.span_eq_range_linearCombination]
  exact hDense

/-- A bound on complete finite sums extends their actual native return
into the already supplied complete source. It preserves each original
bounded read by density. The essential estimate is quantified over the
whole core, so no number-of-terms factor enters the extension. -/
theorem same_complete_source_receives_the_whole_bounded_core_return
    {Core G X E : Type*}
    [AddCommGroup Core] [Module ℝ Core]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (embed : Core →ₗ[ℝ] G) (hDense : DenseRange embed)
    (coreReturn : Core →ₗ[ℝ] X) (C : ℝ)
    (hBound : ∀ c, ‖coreReturn c‖ ≤ C * ‖embed c‖)
    (sourceRead : X →L[ℝ] E) (graphRead : G →L[ℝ] E)
    (hRead : ∀ c, sourceRead (coreReturn c) = graphRead (embed c)) :
    ∃ R : G →L[ℝ] X,
      (∀ c, R (embed c) = coreReturn c) ∧
      (∀ g, ‖R g‖ ≤ C * ‖g‖) ∧ sourceRead.comp R = graphRead := by
  let R := coreReturn.extendOfNorm embed
  have hCore (c : Core) : R (embed c) = coreReturn c :=
    LinearMap.extendOfNorm_eq hDense ⟨C,hBound⟩ c
  refine ⟨R,hCore,fun g => LinearMap.norm_extendOfNorm_apply_le hDense C hBound g,?_⟩
  apply ContinuousLinearMap.ext
  intro g
  have hClosed : IsClosed {g : G | sourceRead (R g) = graphRead g} :=
    isClosed_eq (sourceRead.continuous.comp R.continuous) graphRead.continuous
  have hRange : Set.range embed ⊆ {g : G | sourceRead (R g) = graphRead g} := by
    rintro _ ⟨c,rfl⟩
    change sourceRead (R (embed c)) = graphRead (embed c)
    rw [hCore c]
    exact hRead c
  exact closure_minimal hRange hClosed (hDense g)

end Pro002V004.OriginalCylinderNativeCompletion

end -- original noncomputable section
end -- isolated original unit

end -- isolated original unit

/- Same original boundary spatial completion unit. -/
section

noncomputable section
open Set Function MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 700000

namespace Pro002V004.OriginalBoundarySpatialCompletion

/-- The spatial read of the actual bounded strip return, followed by the
left inverse of the same eta embedding, completes the boundary derivative.
The graph carries its original norm. The identity is first imposed only
on smooth cores, and no point evaluation on an arbitrary L2 class occurs. -/
theorem same_native_strip_return_completes_its_original_spatial_read
    {Core G X V W : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : Core → G) (coreD : Core → V)
    (returnNative : G →L[ℝ] X) (nativeRead : X →L[ℝ] W)
    (J : V →L[ℝ] W) (R : W →L[ℝ] V)
    (hLeft : R.comp J = ContinuousLinearMap.id ℝ V)
    (hCore : ∀ c, nativeRead (returnNative (e c)) = J (coreD c)) :
    ∃ D : G →L[ℝ] V,
      D = R.comp (nativeRead.comp returnNative) ∧
      (∀ c, D (e c) = coreD c) ∧
      (∀ g, ‖D g‖ ≤ (‖R‖ * ‖nativeRead‖ * ‖returnNative‖) * ‖g‖) := by
  let D := R.comp (nativeRead.comp returnNative)
  refine ⟨D,rfl,?_,?_⟩
  · intro c
    change R (nativeRead (returnNative (e c))) = coreD c
    rw [hCore c]
    exact DFunLike.congr_fun hLeft (coreD c)
  · intro g
    change ‖R (nativeRead (returnNative g))‖ ≤ _
    calc
      ‖R (nativeRead (returnNative g))‖ ≤ ‖R‖ * ‖nativeRead (returnNative g)‖ :=
        R.le_opNorm _
      _ ≤ ‖R‖ * (‖nativeRead‖ * ‖returnNative g‖) :=
        mul_le_mul_of_nonneg_left (nativeRead.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖R‖ * (‖nativeRead‖ * (‖returnNative‖ * ‖g‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (returnNative.le_opNorm _) (norm_nonneg _))
          (norm_nonneg _)
      _ = (‖R‖ * ‖nativeRead‖ * ‖returnNative‖) * ‖g‖ := by ring

/-- At each time the same bounded spatial operator acts on the entire
finite sum. The bound is independent of the number of terms. This is the
estimate used before integrating the actual cylinder coefficients. -/
theorem same_completed_spatial_read_controls_whole_finite_sums
    {Core G V I : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Core → G) (coreD : Core → V) (D : G →L[ℝ] V)
    (hCore : ∀ c, D (e c) = coreD c)
    (s : Finset I) (a : I → ℝ) (c : I → Core) :
    ‖∑ i ∈ s, a i • coreD (c i)‖ ≤ ‖D‖ * ‖∑ i ∈ s, a i • e (c i)‖ := by
  have hWhole : D (∑ i ∈ s, a i • e (c i)) = ∑ i ∈ s, a i • coreD (c i) := by
    simp only [map_sum,map_smul,hCore]
  rw [← hWhole]
  exact D.le_opNorm _

end Pro002V004.OriginalBoundarySpatialCompletion

end

end -- isolated original unit

/- Exact original spatial geometry unit: OriginalActualSpatialMetricUniqueness -/
section

noncomputable section
open Matrix Function Manifold
open scoped BigOperators Manifold Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development
open KnotHolonomy.Unknotting.KnotType
open Pro002V004.OriginalEndSpatialConnectionUniqueness
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open private bframe raisedEntries raisedEntries_mul_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

namespace Pro002V004.OriginalActualSpatialMetricUniqueness

/-- Symmetry and invertibility belong to the original coordinate Gram.
The inverse is the original raised-coordinate matrix; no alternate frame
or positive-definite metric is chosen. -/
theorem actual_original_spatial_gram_is_symmetric_and_invertible
    (K : Representative) {nu : ℝ} (hNu : 0 < nu) (anchor : Circle)
    (y : KnotHolonomy.Family.KnotComplement.Complement K) :
    (SphereIntegration.patchedConeCoordinateGram K nu anchor y).IsSymm ∧
      IsUnit (SphereIntegration.patchedConeCoordinateGram K nu anchor y) := by
  constructor
  · ext i j
    change SphereIntegration.patchedConeInner K nu y
        (bframe K anchor y j) (bframe K anchor y i) =
      SphereIntegration.patchedConeInner K nu y
        (bframe K anchor y i) (bframe K anchor y j)
    exact SphereIntegration.patchedConeInner_symmetric K nu y _ _
  · exact IsUnit.of_mul_eq_one_right _ (raisedEntries_mul_gram K hNu.ne' anchor y)

/-- The actual Gram and its literal spatial derivative determine the
same coefficients at every time and for every choice of smooth test
extensions. Both compatibility identities here are precisely the ones
returned by the original spatial-connection supplier. -/
theorem same_actual_spatial_metric_keeps_its_original_connection
    (K : Representative) {nu : ℝ} (hNu : 0 < nu) (anchor : Circle)
    (y : KnotHolonomy.Family.KnotComplement.Complement K)
    (Gamma Delta : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hGamma : ∀ i j k, Gamma i j k = Gamma j i k)
    (hDelta : ∀ i j k, Delta i j k = Delta j i k)
    (hMetricGamma : ∀ i : Fin 3,
      Matrix.of ((mvfderiv (𝓡 3)
        (SphereIntegration.patchedConeCoordinateGram K nu anchor) y)
        (bframe K anchor y i)) =
      Gamma i * SphereIntegration.patchedConeCoordinateGram K nu anchor y +
        SphereIntegration.patchedConeCoordinateGram K nu anchor y * (Gamma i).transpose)
    (hMetricDelta : ∀ i : Fin 3,
      Matrix.of ((mvfderiv (𝓡 3)
        (SphereIntegration.patchedConeCoordinateGram K nu anchor) y)
        (bframe K anchor y i)) =
      Delta i * SphereIntegration.patchedConeCoordinateGram K nu anchor y +
        SphereIntegration.patchedConeCoordinateGram K nu anchor y * (Delta i).transpose) :
    Gamma = Delta := by
  obtain ⟨hSym,hUnit⟩ := actual_original_spatial_gram_is_symmetric_and_invertible
    K hNu anchor y
  exact same_metric_derivative_keeps_the_same_spatial_connection
    _ hSym hUnit _ Gamma Delta hGamma hDelta hMetricGamma hMetricDelta

/-- Once the actual coefficients agree, the complete corrected spatial
row scales with the original section. The finite contraction is exact. -/
theorem same_corrected_spatial_rows_keep_the_original_scalar_factor
    {I F : Type*} [Fintype I]
    [AddCommGroup F] [Module ℝ F]
    (Gamma : I → Matrix I I ℝ) (a : ℝ)
    (value value0 : I → F) (derivative derivative0 : I → I → F)
    (hValue : ∀ k, value k = a • value0 k)
    (hDerivative : ∀ i j, derivative i j = a • derivative0 i j)
    (i j : I) :
    derivative i j - ∑ k, Gamma i j k • value k =
      a • (derivative0 i j - ∑ k, Gamma i j k • value0 k) := by
  rw [hDerivative,smul_sub,Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [hValue,smul_comm]

end Pro002V004.OriginalActualSpatialMetricUniqueness

end

end -- isolated original unit

/- Exact original spatial geometry unit: OriginalEndSpatialTimeInvariance -/
section

noncomputable section
open Set Function Bundle Manifold Filter
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndSmoothExtendedSlice
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndSpatialDivergenceRow
open Pro002V004.OriginalEndTemporalComponentSpatialRow
open Pro002V004.OriginalEndNativeCurlContraction
open Pro002V004.OriginalActualSpatialMetricUniqueness
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

open private bframe from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
open private original_coordinate_bilinear_ext from Pro002V004.OriginalEndPhysicalForward

namespace Pro002V004.OriginalEndSpatialTimeInvariance
universe u

/-- Equality of the actual original boundary coefficients at two times
gives equality of all spatial first-jet rows. Only smooth tensors are
evaluated at a time. The proof compares their actual metric-compatible
connections using the unchanged coordinate Gram and its derivative. -/
theorem same_original_boundary_slice_keeps_all_actual_spatial_first_jet_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (ν : ℝ)) :
  let P := ASDGeometry.Complement S.completion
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
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ∀ (a a0 : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a0 →
    ∀ (side : Bool) (anchor : Circle) (tm tm0 : ↥Completion.PositiveTime),
      1 < tm.val → 1 < tm0.val →
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let q := actualEndSlice S.completion side tm
      let q0 := actualEndSlice S.completion side tm0
      (∀ y : B,
        actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a (y,tm) =
          actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a0 (y,tm0)) →
      ∀ y : B,
        let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
        let hp0 := actual_boundary_cylinder_is_off_surface S.completion side (y,tm0)
        let V := fun v : TangentSpace (𝓡 3) y =>
          ASDGeometry.endVector S.completion side (y.val,tm) hp (v,0)
        let V0 := fun v : TangentSpace (𝓡 3) y =>
          ASDGeometry.endVector S.completion side (y.val,tm0) hp0 (v,0)
        let R := fun z : ASDAdjoint.Fiber S.bundle (q y) =>
          AdjointModelIdentification.modelIdentification.val
            (originalActualAdjointEndCoefficientLinear S.bundle side (q y) z)
        let R0 := fun z : ASDAdjoint.Fiber S.bundle (q0 y) =>
          AdjointModelIdentification.modelIdentification.val
            (originalActualAdjointEndCoefficientLinear S.bundle side (q0 y) z)
        let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val a 1 (q y)
        let J0 := CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val a0 1 (q0 y)
        (∀ v : TangentSpace (𝓡 3) y,
          R (J ![V v,ASDGeometry.endVector S.completion side (y.val,tm) hp (0,1)]) =
            R0 (J0 ![V0 v,ASDGeometry.endVector S.completion side (y.val,tm0) hp0 (0,1)])) ∧
        (∀ v w : TangentSpace (𝓡 3) y, R (J ![V v,V w]) = R0 (J0 ![V0 v,V0 w])) := by
  let P := ASDGeometry.Complement S.completion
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
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro _P a a0 ha ha0 side anchor tm tm0 ht ht0 Kb B q q0 hCoefficients
  obtain ⟨f,hScalar,hForm,hRead⟩ :=
    original_smooth_rank_one_end_slice_has_its_same_smooth_extended_field
      S.bundle S.adjoint side tm a ha
  obtain ⟨f0,hScalar0,hForm0,hRead0⟩ :=
    original_smooth_rank_one_end_slice_has_its_same_smooth_extended_field
      S.bundle S.adjoint side tm0 a0 ha0
  have hSameCoordinates (y : B) :
      FixedCone.fieldCoordinates Kb (ν : ℝ) anchor (FixedCone.smoothNativeField Kb f) y =
        FixedCone.fieldCoordinates Kb (ν : ℝ) anchor (FixedCone.smoothNativeField Kb f0) y :=
    (hRead (ν : ℝ) anchor y).trans ((hCoefficients y).trans (hRead0 (ν : ℝ) anchor y).symm)
  have hSameScalar (y : B) : f.1 y = f0.1 y := by
    have h := congrArg (fun x : PiLp 2 (fun _ : Fin 4 => SU2HilbertTrace.HilbertSU2) => x 0)
      (hSameCoordinates y)
    exact h
  have hSameFrame (y : B) (i : Fin 3) :
      f.2 y (SphereIntegration.patchedConeFrame Kb (ν : ℝ) anchor y i) =
        f0.2 y (SphereIntegration.patchedConeFrame Kb (ν : ℝ) anchor y i) := by
    have h := congrArg (fun x : PiLp 2 (fun _ : Fin 4 => SU2HilbertTrace.HilbertSU2) => x i.succ)
      (hSameCoordinates y)
    fin_cases i <;> exact h
  have hSameForm (y : B) (v : TangentSpace (𝓡 3) y) : f.2 y v = f0.2 y v := by
    rw [← SphereIntegration.patchedConeFrame_expansion Kb hNu.ne' anchor y v]
    simp only [map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hSameFrame]
  have hScalar0' (y : B) : f.1 y =
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficient S.bundle side (q0 y)
          (a0 (q0 y) (fun _ => ASDGeometry.endVector S.completion side (y.val,tm0)
            (actual_boundary_cylinder_is_off_surface S.completion side (y,tm0)) (0,1)))) :=
    (hSameScalar y).trans (hScalar0 y)
  have hForm0' (y : B) (v : TangentSpace (𝓡 3) y) : f.2 y v =
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficient S.bundle side (q0 y)
          (a0 (q0 y) (fun _ => ASDGeometry.endVector S.completion side (y.val,tm0)
            (actual_boundary_cylinder_is_off_surface S.completion side (y,tm0)) (v,0)))) :=
    (hSameForm y v).trans (hForm0 y v)
  intro y hp hp0 V V0 R R0 J J0
  constructor
  · intro v
    have h := original_temporal_component_spatial_derivative_is_the_same_first_jet
      S hGeom a ha side anchor tm ht f.1 hScalar y v
    have h0 := original_temporal_component_spatial_derivative_is_the_same_first_jet
      S hGeom a0 ha0 side anchor tm0 ht0 f.1 hScalar0' y v
    exact h.symm.trans h0
  · obtain ⟨Gamma,hGamma,hMetric,hRows⟩ :=
      original_spatial_first_jet_has_its_same_corrected_boundary_rows
        S hGeom a ha side anchor tm ht f.2 hForm y
    obtain ⟨Delta,hDelta,hMetric0,hRows0⟩ :=
      original_spatial_first_jet_has_its_same_corrected_boundary_rows
        S hGeom a0 ha0 side anchor tm0 ht0 f.2 hForm0' y
    have hSameGamma := same_actual_spatial_metric_keeps_its_original_connection
      Kb hNu anchor y Gamma Delta hGamma hDelta hMetric hMetric0
    rw [← hSameGamma] at hRows0
    let C (T : ASDAdjoint.CovariantTensor S.bundle 1)
        (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (t : ↥Completion.PositiveTime) : ContinuousMultilinearMap ℝ
          (fun _ : Fin 2 => TangentSpace (𝓡 3) y) SU2HilbertTrace.HilbertSU2 :=
      (AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (originalActualAdjointEndCoefficientLinear S.bundle side
          (actualEndSlice S.completion side t y))).compContinuousMultilinearMap
        ((AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
          S.metricData.metric S.reference.val.val S.nativeAdjoint T hT 1
          (actualEndSlice S.completion side t y)).compContinuousLinearMap
            (fun _ : Fin 2 => mfderiv (𝓡 3) (𝓡 4) (actualEndSlice S.completion side t) y))
    have hC (T : ASDAdjoint.CovariantTensor S.bundle 1)
        (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (t : ↥Completion.PositiveTime) (v w : TangentSpace (𝓡 3) y) :
        C T hT t ![v,w] =
          AdjointModelIdentification.modelIdentification.val
            (originalActualAdjointEndCoefficientLinear S.bundle side
              (actualEndSlice S.completion side t y)
              (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
                S.nativeAdjoint.val T 1 (actualEndSlice S.completion side t y)
                ![ASDGeometry.endVector S.completion side (y.val,t)
                    (actual_boundary_cylinder_is_off_surface S.completion side (y,t)) (v,0),
                  ASDGeometry.endVector S.completion side (y.val,t)
                    (actual_boundary_cylinder_is_off_surface S.completion side (y,t)) (w,0)])) := by
      have hTensor := AdjointHigherCovariantJets.smoothJetTensor_full_value
        S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint T hT 1
          (actualEndSlice S.completion side t y)
      change AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle side _
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint T hT 1 _
            (fun i : Fin 2 => mfderiv (𝓡 3) (𝓡 4) (actualEndSlice S.completion side t) y
              (![v,w] i)))) = _
      have hArgs :
          (fun i : Fin 2 => mfderiv (𝓡 3) (𝓡 4) (actualEndSlice S.completion side t) y
            (![v,w] i)) =
          ![ASDGeometry.endVector S.completion side (y.val,t)
              (actual_boundary_cylinder_is_off_surface S.completion side (y,t)) (v,0),
            ASDGeometry.endVector S.completion side (y.val,t)
              (actual_boundary_cylinder_is_off_surface S.completion side (y,t)) (w,0)] := by
        funext i
        fin_cases i <;>
          exact actualEndSlice_derivative_is_original_endVector S.completion side t y _
      rw [hTensor,hArgs]
    let L := sameTwoTensorBilinear (C a ha tm).toMultilinearMap
    let L0 := sameTwoTensorBilinear (C a0 ha0 tm0).toMultilinearMap
    have hBasis (i j : Fin 3) :
        L (bframe Kb anchor y i) (bframe Kb anchor y j) =
          L0 (bframe Kb anchor y i) (bframe Kb anchor y j) := by
      change (C a ha tm) ![bframe Kb anchor y i,bframe Kb anchor y j] =
        (C a0 ha0 tm0) ![bframe Kb anchor y i,bframe Kb anchor y j]
      rw [hC,hC]
      exact (hRows i j).symm.trans (hRows0 i j)
    have hLinear := original_coordinate_bilinear_ext Kb anchor y L L0 hBasis
    intro v w
    have h := congrArg (fun l => l v w) hLinear
    change (C a ha tm) ![v,w] = (C a0 ha0 tm0) ![v,w] at h
    simpa only [hC] using h

end Pro002V004.OriginalEndSpatialTimeInvariance

end

end -- isolated original unit
