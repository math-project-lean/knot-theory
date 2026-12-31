import KnotHolonomy.ProofExecution20261113.OriginalEndCylinderScalarJetsHaveTheirActualMixedTimeDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalScalarActualSignedEndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarGraphCoreHasItsActualSignedEndRows
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002NativeEndMetricFrame

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells

universe u

def timeCell (l r : ℝ) : Measure ℝ := (volume : Measure ℝ).restrict (Ioc l r)

abbrev Axial : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))

abbrev AxialSlice {Q : Type*} [MeasurableSpace Q] (μ : Measure Q) :=
  Lp (Lp ℝ 2 μ) 2 Axial

def pairOnCell {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (l r : ℝ) (weight : ℝ → ℝ) (b : Lp ℝ 2 μ) (U : AxialSlice μ) : ℝ :=
  ∫ t, weight t * inner ℝ (U t) b ∂(timeCell l r)

/-- The pairing tests every base L² class and every C¹ time test zero at the two
literal endpoints; it has no condition on the endpoint values of the field. -/
def HasActualWeakTimeOnCell {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (l r σ : ℝ) (U V : AxialSlice μ) : Prop :=
  ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ l = 0 → φ r = 0 → ∀ b : Lp ℝ 2 μ,
    Integrable (fun t => φ t * inner ℝ (V t) b) (timeCell l r) ∧
    Integrable (fun t => deriv φ t * inner ℝ (U t) b) (timeCell l r) ∧
    σ * pairOnCell l r φ b V = -pairOnCell l r (deriv φ) b U

private theorem cell_finite (l r : ℝ) : IsFiniteMeasure (timeCell l r) := by
  constructor
  rw [timeCell, Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

private theorem bounded_on_cell {l r : ℝ} {weight : ℝ → ℝ} (hweight : Continuous weight) :
    ∃ C : ℝ, ∀ t ∈ Ioc l r, ‖weight t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn (f := fun t => ‖weight t‖)
    hweight.norm.continuousOn).bddAbove
  exact ⟨C, fun t ht => hC ⟨t, Ioc_subset_Icc_self ht, rfl⟩⟩

private theorem axialRestricted_timeCell_le {l r : ℝ} (hl : 1 < l) :
    timeCell l r ≤ Axial := by
  apply Measure.restrict_mono _ le_rfl
  exact fun _ ht => hl.trans ht.1

private theorem continuousOn_integrable_timeCell {l r : ℝ} {weight : ℝ → ℝ}
    (hweight : ContinuousOn weight (Icc l r)) : Integrable weight (timeCell l r) :=
  hweight.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem mul_continuous_integrable_timeCell {l r : ℝ} {weight g : ℝ → ℝ}
    (hweight : Continuous weight) (hg : Integrable g (timeCell l r)) :
    Integrable (fun t => weight t * g t) (timeCell l r) := by
  obtain ⟨C,hC⟩ := bounded_on_cell (l := l) (r := r) hweight
  exact hg.bdd_mul hweight.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono (fun _ ht => hC _ ht))

private theorem weak_scalar_on_cell {l r : ℝ} {F J φ : ℝ → ℝ}
    (hlr : l ≤ r) (hF : ContinuousOn F (Icc l r))
    (hDeriv : ∀ t ∈ Ioo l r, HasDerivAt F (J t) t)
    (hJ : Integrable J (timeCell l r))
    (hφ : ContDiff ℝ 1 φ) (hl : φ l = 0) (hr : φ r = 0) :
    (∫ t, φ t * J t ∂(timeCell l r)) = -(∫ t, deriv φ t * F t ∂(timeCell l r)) := by
  have hLeft : Integrable (fun t => deriv φ t * F t) (timeCell l r) :=
    continuousOn_integrable_timeCell (hφ.continuous_deriv_one.continuousOn.mul hF)
  have hRight := mul_continuous_integrable_timeCell hφ.continuous hJ
  have hInterval : IntervalIntegrable (fun t => deriv φ t * F t + φ t * J t) volume l r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlr]
    exact hLeft.add hRight
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
    (hφ.continuous.continuousOn.mul hF)
    (fun t ht => (((hφ.differentiable one_ne_zero) t).hasDerivAt.mul (hDeriv t ht))) hInterval
  rw [intervalIntegral.integral_of_le hlr] at h
  change (∫ t, deriv φ t * F t + φ t * J t ∂(timeCell l r)) = φ r * F r - φ l * F l at h
  rw [integral_add hLeft hRight,hl,hr] at h
  simp only [zero_mul,sub_zero] at h
  linarith only [h]

private theorem sample_pair_integrable {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    {l r : ℝ} (hl : 1 < l) {weight : ℝ → ℝ} (hweight : Continuous weight)
    (b : Lp ℝ 2 μ) (U : AxialSlice μ) :
    Integrable (fun t => weight t * inner ℝ (U t) b) (timeCell l r) := by
  let ell : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ b
  let : IsFiniteMeasure (timeCell l r) := cell_finite l r
  have hU : MemLp (fun t => U t) 2 (timeCell l r) :=
    (Lp.memLp U).mono_measure (axialRestricted_timeCell_le hl)
  have he := ell.integrable_comp (hU.integrable (by norm_num))
  have h := mul_continuous_integrable_timeCell hweight he
  simpa only [ell, innerSL_apply_apply, real_inner_comm b] using h

/-- The cell pairing is a continuous linear functional on the original full
iterated L² row, not a new completion of the cell. -/
theorem pairOnCell_has_continuous_linear_functional
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    {l r : ℝ} (hl : 1 < l) {weight : ℝ → ℝ} (hweight : Continuous weight) (b : Lp ℝ 2 μ) :
    ∃ L : AxialSlice μ →L[ℝ] ℝ, ∀ U, L U = pairOnCell l r weight b U := by
  let : IsFiniteMeasure (timeCell l r) := cell_finite l r
  let v := fun t : ℝ => weight t • b
  have hC : Continuous v := hweight.smul continuous_const
  obtain ⟨C,hCbd⟩ := bounded_on_cell (l := l) (r := r) hweight
  have hL : MemLp v 2 (timeCell l r) := by
    apply MemLp.of_bound hC.aestronglyMeasurable (C * ‖b‖)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    rw [show v t = weight t • b by rfl, norm_smul]
    exact mul_le_mul_of_nonneg_right (hCbd t ht) (norm_nonneg b)
  have hRestrict : Axial.restrict (Ioc l r) = timeCell l r :=
     Measure.restrict_restrict_of_subset (fun _ ht => hl.trans ht.1)
  let hg : MemLp ((Ioc l r).indicator v) 2 Axial :=
    (memLp_indicator_iff_restrict measurableSet_Ioc).2 (by simpa only [hRestrict] using hL)
  let g := hg.toLp ((Ioc l r).indicator v)
  refine ⟨innerSL ℝ g, fun U => ?_⟩
  rw [innerSL_apply_apply, ← real_inner_comm g U, L2.inner_def]
  have hEq : (fun t => inner ℝ (U t) (g t)) =ᵐ[Axial]
      (Ioc l r).indicator (fun t => weight t * inner ℝ (U t) b) := by
    filter_upwards [hg.coeFn_toLp] with t ht
    change g t = (Ioc l r).indicator v t at ht
    rw [ht]
    by_cases h : t ∈ Ioc l r
    · simp only [indicator_of_mem h, v, real_inner_smul_right]
    · simp only [indicator_of_notMem h, inner_zero_right]
  rw [integral_congr_ae hEq, integral_indicator measurableSet_Ioc]
  change (∫ t, weight t * inner ℝ (U t) b ∂(Axial.restrict (Ioc l r))) = _
  exact congrArg (fun τ : Measure ℝ => ∫ t, weight t * inner ℝ (U t) b ∂τ) hRestrict

private theorem product_pair_integrable {Q : Type*} [MeasurableSpace Q]
    {μ : Measure Q} [IsFiniteMeasure μ] {l r : ℝ}
    {weight : ℝ → ℝ} (hweight : Continuous weight) {P : ℝ × Q → ℝ} (hP : MemLp P 2 ((timeCell l r).prod μ))
    (b : Lp ℝ 2 μ) :
    Integrable (fun z : ℝ × Q => weight z.1 * (P z * b z.2)) ((timeCell l r).prod μ) := by
  let : IsFiniteMeasure (timeCell l r) := cell_finite l r
  let hB := (Lp.memLp b).comp_snd (timeCell l r)
  let p := hP.toLp P
  let q := hB.toLp (fun z : ℝ × Q => b z.2)
  have hMul : Integrable (fun z : ℝ × Q => P z * b z.2) ((timeCell l r).prod μ) := by
    apply (L2.integrable_inner (𝕜 := ℝ) p q).congr
    filter_upwards [hP.coeFn_toLp,hB.coeFn_toLp] with z hz hq
    change p z = P z at hz
    change q z = b z.2 at hq
    rw [Real.inner_apply, hz, hq]
  obtain ⟨C,hC⟩ := bounded_on_cell (l := l) (r := r) hweight
  apply hMul.bdd_mul ((hweight.measurable.comp measurable_fst).aestronglyMeasurable) (c := C)
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono
    (fun z hz => hC z.1 hz)

private theorem restricted_cylinder_pair {Q : Type*} [MeasurableSpace Q]
    {μ : Measure Q} [IsFiniteMeasure μ] {l r : ℝ} (hl : 1 < l)
    {weight : ℝ → ℝ} (hweight : Continuous weight) (b : Lp ℝ 2 μ)
    (U : AxialSlice μ) (P : Lp ℝ 2 (Axial.prod μ)) {F : ℝ × Q → ℝ}
    (hF : Measurable F)
    (hU : ∀ᵐ t ∂Axial, ∀ᵐ y ∂μ, U t y = P (t,y))
    (hRead : ∀ᵐ t ∂Axial, ∀ᵐ y ∂μ, U t y = F (t,y)) :
    Integrable (fun z : ℝ × Q => weight z.1 * (F z * b z.2)) ((timeCell l r).prod μ) ∧
    pairOnCell l r weight b U = ∫ y, (∫ t, weight t * (F (t,y) * b y) ∂(timeCell l r)) ∂μ := by
  let : IsFiniteMeasure (timeCell l r) := cell_finite l r
  have hτ : timeCell l r ≤ Axial := axialRestricted_timeCell_le hl
  have hNested : ∀ᵐ t ∂(timeCell l r), ∀ᵐ y ∂μ, P (t,y) = F (t,y) := by
    filter_upwards [ae_mono hτ hU, ae_mono hτ hRead] with t ht ht'
    filter_upwards [ht,ht'] with y hy hy'
    exact hy.symm.trans hy'
  have hPF : (fun z : ℝ × Q => P z) =ᵐ[(timeCell l r).prod μ] F :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable P).measurable hF)).2
      hNested
  have hPM : MemLp (fun z => P z) 2 ((timeCell l r).prod μ) :=
    (Lp.memLp P).mono_measure (Measure.prod_mono hτ le_rfl)
  have hInt := product_pair_integrable hweight (MemLp.ae_eq hPF hPM) b
  refine ⟨hInt,?_⟩
  rw [← integral_prod_symm _ hInt, integral_prod _ hInt]
  apply integral_congr_ae
  filter_upwards [ae_mono hτ hRead] with t ht
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ht] with y hy
  rw [Real.inner_apply,hy]

/-- Scalar integration by parts on the actual slices, with exchange of the
integrals for an arbitrary base L² class rather than only bounded test probes. -/
theorem measured_smooth_profile_has_weak_time_on_cell
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q} [IsFiniteMeasure μ]
    {l r σ : ℝ} (hl : 1 < l) (hlr : l ≤ r)
    (U V : AxialSlice μ) (P₀ P₁ : Lp ℝ 2 (Axial.prod μ))
    {F J : ℝ × Q → ℝ} (hF : Measurable F) (hJ : Measurable J)
    (hU : ∀ᵐ t ∂Axial, ∀ᵐ y ∂μ, U t y = P₀ (t,y))
    (hV : ∀ᵐ t ∂Axial, ∀ᵐ y ∂μ, V t y = P₁ (t,y))
    (hFRead : ∀ᵐ t ∂Axial, ∀ᵐ y ∂μ, U t y = F (t,y))
    (hJRead : ∀ᵐ t ∂Axial, ∀ᵐ y ∂μ, V t y = J (t,y))
    (hFc : ∀ y, ContinuousOn (fun t => F (t,y)) (Icc l r))
    (hJc : ∀ y, ContinuousOn (fun t => J (t,y)) (Icc l r))
    (hDeriv : ∀ y t, t ∈ Ioo l r → HasDerivAt (fun s => F (s,y)) (σ * J (t,y)) t) :
    HasActualWeakTimeOnCell l r σ U V := by
  intro φ hφ hφl hφr b
  have hdφ := hφ.continuous_deriv_one
  refine ⟨sample_pair_integrable (r := r) hl hφ.continuous b V,
    sample_pair_integrable (r := r) hl hdφ b U,?_⟩
  rw [(restricted_cylinder_pair hl hφ.continuous b V P₁ hJ hV hJRead).2,
    (restricted_cylinder_pair hl hdφ b U P₀ hF hU hFRead).2,
    ← integral_const_mul, ← integral_neg]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have hWeak := weak_scalar_on_cell hlr (hFc y) (fun t ht => hDeriv y t ht)
    (continuousOn_integrable_timeCell (continuousOn_const.mul (hJc y))) hφ hφl hφr
  have h₁ : (∫ t, φ t * (J (t,y) * b y) ∂(timeCell l r)) =
      b y * (∫ t, φ t * J (t,y) ∂(timeCell l r)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => by ring)
  have h₀ : (∫ t, deriv φ t * (F (t,y) * b y) ∂(timeCell l r)) =
      b y * (∫ t, deriv φ t * F (t,y) ∂(timeCell l r)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => by ring)
  have hσ : (∫ t, φ t * (σ * J (t,y)) ∂(timeCell l r)) =
      σ * (∫ t, φ t * J (t,y) ∂(timeCell l r)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => by ring)
  rw [hσ] at hWeak
  change σ * (∫ t, φ t * (J (t,y) * b y) ∂(timeCell l r)) =
    -(∫ t, deriv φ t * (F (t,y) * b y) ∂(timeCell l r))
  rw [h₁,h₀]
  linear_combination (b y) * hWeak

/-- The exact paired weak identities are closed under strong convergence of
both Hilbert rows; the sign and physical spatial test do not vary with n. -/
theorem weak_time_on_cell_of_same_strong_row_limits
    {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
    {l r σ : ℝ} (hl : 1 < l) {U V : ℕ → AxialSlice μ} {Ulim Vlim : AxialSlice μ}
    (hU : Tendsto U atTop (𝓝 Ulim)) (hV : Tendsto V atTop (𝓝 Vlim))
    (h : ∀ n, HasActualWeakTimeOnCell l r σ (U n) (V n)) :
    HasActualWeakTimeOnCell l r σ Ulim Vlim := by
  intro φ hφ hφl hφr b
  have hdφ := hφ.continuous_deriv_one
  refine ⟨sample_pair_integrable (r := r) hl hφ.continuous b Vlim,
    sample_pair_integrable (r := r) hl hdφ b Ulim,?_⟩
  obtain ⟨L,hL⟩ := pairOnCell_has_continuous_linear_functional (r := r) hl hφ.continuous b
  obtain ⟨M,hM⟩ := pairOnCell_has_continuous_linear_functional (r := r) hl hdφ b
  have hL' := (tendsto_const_nhds (x := σ)).mul ((L.continuous.tendsto Vlim).comp hV)
  have hM' := ((M.continuous.tendsto Ulim).comp hU).neg
  have hEq : (fun n => σ * L (V n)) = fun n => -M (U n) := by
    funext n
    rw [hL,hM]
    exact (h n φ hφ hφl hφr b).2.2
  change Tendsto (fun n => σ * L (V n)) atTop (𝓝 (σ * L Vlim)) at hL'
  change Tendsto (fun n => -M (U n)) atTop (𝓝 (-M Ulim)) at hM'
  rw [hEq] at hL'
  simpa only [hL,hM] using tendsto_nhds_unique hL' hM'

/-- This is the exact physical frame condition in the original end selections.
The zero coordinate points in signed physical time, not always in increasing
cylinder time. -/
def SameSignedEndFrame {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (∀ q : nativeEndRegion S.completion side, Fin 4 → TangentSpace (𝓡 4) q.val) → Prop :=
  fun frame =>
  let G := S.completion
  ∀ w : NativeEndCylinder K side,
    let p : UnitS3 × Completion.PositiveTime :=
      (w.1.val, ⟨w.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
    ∃ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
      ASDGeometry.endPoint G side p hp = (c w).val ∧
      ∀ i : Fin 4,
        let Kb := ASDGeometry.endKnot (K := K) side
        let b := ASDGeometry.endBoundaryPoint G side p hp
        let spatial := fun j : Fin 3 =>
          mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) b
            (patchedConeFrame Kb (ν : ℝ) 1 b j)
        let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
          Fin.cons (0,ASDGeometry.endTimeSign side) (fun j => (spatial j,0))
        HEq (frame (c w) i) (ASDGeometry.endVector G side p hp (v i))

private theorem mixed_value_sign (B : Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (σ : ℝ) (x y : Model 4) : B ![σ • x,y] = σ * B ![x,y] := by
  classical
  have hv : Function.update (![x,y] : Fin 2 → Model 4) 0 (σ • x) = ![σ • x,y] := by
    funext i
    fin_cases i <;> simp
  have hbase : Function.update (![x,y] : Fin 2 → Model 4) 0 x = ![x,y] :=
    Function.update_eq_self 0 _
  simpa only [hv,hbase,smul_eq_mul,ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using
    B.toContinuousMultilinearMap.map_update_smul ![x,y] 0 σ x

private theorem mixed_jet_two_time_signs
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Model 4) ℝ)
    (σ : ℝ) (hσ : σ * σ = 1) (x y : Model 4) :
    T ![σ • x,σ • x,y] = T ![x,x,y] := by
  classical
  have hv₀ : Function.update (![x,σ • x,y] : Fin 3 → Model 4) 0 (σ • x) = ![σ • x,σ • x,y] := by
    funext i
    fin_cases i <;> simp
  have hv₁ : Function.update (![x,x,y] : Fin 3 → Model 4) 1 (σ • x) = ![x,σ • x,y] := by
    funext i
    fin_cases i <;> simp
  have hz₀ : Function.update (![x,σ • x,y] : Fin 3 → Model 4) 0 x = ![x,σ • x,y] :=
    Function.update_eq_self 0 _
  have hz₁ : Function.update (![x,x,y] : Fin 3 → Model 4) 1 x = ![x,x,y] :=
    Function.update_eq_self 1 _
  have h₀ : T ![σ • x,σ • x,y] = σ • T ![x,σ • x,y] := by
    simpa only [hv₀,hz₀] using T.map_update_smul ![x,σ • x,y] 0 σ x
  have h₁ : T ![x,σ • x,y] = σ • T ![x,x,y] := by
    simpa only [hv₁,hz₁] using T.map_update_smul ![x,x,y] 1 σ x
  rw [h₀,h₁,smul_smul,hσ,one_smul]

private theorem end_real_time_positive (t : NativeEndTime) : 0 < t.val :=
  (by norm_num : (0 : ℝ) < 1).trans t.property

/-- Strong, measurable representatives of the actual selected signed end
coefficient and the actual twice-time ambient jet. The derivative is in
increasing cylinder time. -/
theorem actual_signed_smooth_end_coefficient_has_its_time_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val)
      (_hFrame : SameSignedEndFrame S side c frame)
      (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      ∀ i : Fin 3,
        let z := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
        let F := fun w => β (z w).val ![frame (z w) 0,frame (z w) i.succ]
        let J := fun w => jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z w).val ![frame (z w) 0,frame (z w) 0,frame (z w) i.succ]
        Measurable F ∧ Measurable J ∧
        (∀ q, ContinuousOn (fun t => J (t,q)) (Ioi (1 : ℝ))) ∧
        ∀ q t, 1 < t → HasDerivAt (fun s => F (s,q))
            (ASDGeometry.endTimeSign side * J (t,q)) t := by
  classical
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g Dref frame hFrame β hβ hSelf i z F J
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hG.metric.1
  let Kb := ASDGeometry.endKnot (K := K) side
  let Q := EndBase K side
  let T := Completion.PositiveTime
  let I := Completion.ambientEndModel
  let b := fun w : Q × T => (w.1.val,w.2)
  let e := patchedConeFrame Kb (ν : ℝ) 1
  let σ := ASDGeometry.endTimeSign side
  have hσσ : σ * σ = 1 := by cases side <;> norm_num [σ,ASDGeometry.endTimeSign]
  obtain ⟨off,hBoundary,_hSmoothEnd,hdEnd,hProfile⟩ :=
    OriginalEndCylinderScalarJetsHaveTheirActualMixedTimeDerivatives.the_original_end_cylinder_scalar_jets_have_their_actual_mixed_time_derivatives
      S hG hν.ne' side
  obtain ⟨hRead,a,_ha,_hSlice,hEval,hReadDt,aDt,_haDt,_hDtSm,hEvalDt,hStrong,_hExtra⟩ :=
    hProfile β hβ hSelf
  let pEnd := fun w : Q × T => ASDGeometry.endPoint G side (b w) (off w)
  let dEnd := fun w : Q × T => mfderiv I (𝓡 4) pEnd w
  let read := fun w : Q × T => β (pEnd w) ![dEnd w (0,1),dEnd w (e w.1 i,0)]
  let readDt := fun w : Q × T =>
    deriv (fun s : ℝ => read (w.1, if hs : 0 < s then ⟨s,hs⟩ else w.2)) w.2.val
  let τ : ℝ → T := fun t =>
    if ht : 1 < t then ⟨t,(by norm_num : (0 : ℝ) < 1).trans ht⟩ else ⟨2,by change (0 : ℝ) < 2; norm_num⟩
  have hτval (t : ℝ) (ht : 1 < t) : (τ t).val = t := by simp [τ,ht]
  have hτhigh (t : ℝ) : 1 < (τ t).val := by
    by_cases ht : 1 < t
    · simpa only [hτval t ht] using ht
    · simpa only [τ,dite_eq_right ht] using (by norm_num : (1 : ℝ) < 2)
  have hτM : Measurable τ := by
    have h : Measurable (fun t : ℝ => if 1 < t then t else 2) :=
      Measurable.ite measurableSet_Ioi measurable_id measurable_const
    have heq : (fun t => (τ t).val) = (fun t : ℝ => if 1 < t then t else 2) := by
      funext t
      by_cases ht : 1 < t <;> simp [τ,ht]
    rw [← heq] at h
    exact h.subtype_mk
  have hτC : ContinuousOn τ (Ioi (1 : ℝ)) := by
    have hc : ContinuousOn (fun t => (τ t).val) (Ioi (1 : ℝ)) :=
      continuous_id.continuousOn.congr (fun t ht => hτval t ht)
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hc
  let pack := fun v : ℝ × Q => (v.2, τ v.1)
  have hPack : Measurable pack := measurable_snd.prodMk (hτM.comp measurable_fst)
  have hRows (v : ℝ × Q) :
      F v = σ * read (pack v) ∧ J v = readDt (pack v) := by
    let w := endTimeCylinder K side v
    let p := b (pack v)
    have hpTime : (⟨w.2.val, end_real_time_positive w.2⟩ : T) = τ v.1 := by
      apply Subtype.ext
      by_cases ht : 1 < v.1 <;> simp [w,endTimeCylinder,τ,ht]
    have hPointFrame := hFrame w
    dsimp only at hPointFrame
    change ∃ hp : ASDGeometry.openEndMap (d := disk) side (w.1.val,⟨w.2.val,end_real_time_positive w.2⟩) ∉
      range (Completion.surfaceMap disk), _ at hPointFrame
    rw [hpTime] at hPointFrame
    change ∃ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk), _
      at hPointFrame
    obtain ⟨hp,hPoint,hfr⟩ := hPointFrame
    have hOff : hp = off (pack v) := Subsingleton.elim _ _
    subst hp
    change pEnd (pack v) = (z v).val at hPoint
    let x : Model 4 := ASDGeometry.endVector S.completion side p (off (pack v)) (0,1)
    let bEnd := ASDGeometry.endBoundaryPoint S.completion side p (off (pack v))
    let spatial (q : Q) (j : Fin 3) : Model 3 :=
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Q → UnitS3) q (e q j)
    let y : Model 4 := ASDGeometry.endVector S.completion side p (off (pack v)) (spatial v.2 i,0)
    let signedVectors : Fin 4 → TangentSpace Completion.ambientEndModel p :=
      Fin.cons (0,σ) (fun j => (spatial bEnd j,0))
    let fSigned (j : Fin 4) : Model 4 :=
      ASDGeometry.endVector S.completion side p (off (pack v)) (signedVectors j)
    let old := actualEndMetricFrame S side p (off (pack v)) 1
    have hB : bEnd = v.2 := hBoundary (pack v)
    have hStock := (OriginalScalarActualSignedEndCodifferential.the_same_actual_signed_end_jet_has_its_stock_codifferential
      S hG side p (hτhigh v.1) (off (pack v))).1
    have hOld (j : Fin 4) : fSigned j = (if j = 0 then σ else 1) • old j := hStock j
    have hSame (j : Fin 4) : (frame (z v) j : Model 4) = fSigned j := eq_of_heq (hfr j)
    have hB0 : old 0 = x := rfl
    have hScaled : fSigned 0 = σ • x := by
      have h := hOld (0 : Fin 4)
      rw [ite_eq_left (show (0 : Fin 4) = 0 from rfl),hB0] at h
      exact h
    have hSpatial : fSigned i.succ = y := by
      change (ASDGeometry.endVector S.completion side p (off (pack v))
        (spatial bEnd i,0) : Model 4) = _
      exact congrArg (fun q : Q => (ASDGeometry.endVector S.completion side p (off (pack v))
        (spatial q i,0) : Model 4)) hB
    have hf0 : (frame (z v) 0 : Model 4) = σ • x := (hSame 0).trans hScaled
    have hfi : (frame (z v) i.succ : Model 4) = y := (hSame i.succ).trans hSpatial
    have hTimeVec : dEnd (pack v) (0,1) = x := by
      rw [hdEnd]
      simp [p,b,x]
    have hSpaceVec : dEnd (pack v) (e v.2 i,0) = y := by
      rw [hdEnd]
    have hBi : old i.succ = y := by
      have h := hOld i.succ
      rwa [ite_eq_right (Fin.succ_ne_zero i),one_smul, hSpatial,eq_comm] at h
    refine ⟨?_,?_⟩
    · change β (z v).val ![frame (z v) 0,frame (z v) i.succ] =
        σ * β (pEnd (pack v)) ![dEnd (pack v) (0,1),dEnd (pack v) (e v.2 i,0)]
      rw [hf0,hfi,← hPoint,hTimeVec,hSpaceVec]
      exact mixed_value_sign _ σ x y
    · let B := jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1 (pEnd (pack v))
      have hD := (hStrong (τ v.1) (hτhigh v.1) v.2 i).2
      have hDt := (hEvalDt (τ v.1) v.2 i).1
      change aDt (τ v.1) v.2 (e v.2 i) = B ![
        actualEndMetricFrame S side p (off (pack v)) 1 0,
        actualEndMetricFrame S side p (off (pack v)) 1 0,
        actualEndMetricFrame S side p (off (pack v)) 1 i.succ] at hD
      change aDt (τ v.1) v.2 (e v.2 i) = readDt (pack v) at hDt
      change jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
        (z v).val ![frame (z v) 0,frame (z v) 0,frame (z v) i.succ] = readDt (pack v)
      rw [hf0,hfi,← hPoint]
      change B ![σ • x,σ • x,y] = readDt (pack v)
      let L : (TangentSpace (𝓡 4) (pEnd (pack v))) [×3]→L[ℝ] ℝ :=
        FirstCovariantTensor.firstTensor (n := 4) (M := P) (p := 2) ℝ g Dref
          (fun q => (β q).toContinuousMultilinearMap) hβ (pEnd (pack v))
      have hL (w : Fin 3 → Model 4) : L w = B w :=
        congrFun (FirstCovariantTensor.firstTensor_full_value (n := 4) (M := P) (p := 2)
          ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) hβ (pEnd (pack v))) w
      let L' : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Model 4) ℝ := L
      have hJetScaled : L ![σ • x,σ • x,y] = L ![x,x,y] :=
        mixed_jet_two_time_signs L' σ hσσ x y
      have hOldJet : aDt (τ v.1) v.2 (e v.2 i) = B ![old 0,old 0,old i.succ] := hD
      rw [hB0,hBi] at hOldJet
      exact (hL _).symm.trans (hJetScaled.trans ((hL _).trans (hOldJet.symm.trans hDt)))
  have hFm : Measurable F := by
    rw [show F = fun v => σ * read (pack v) from funext fun v => (hRows v).1]
    exact measurable_const.mul ((hRead i).continuous.measurable.comp hPack)
  have hJm : Measurable J := by
    rw [show J = fun v => readDt (pack v) from funext fun v => (hRows v).2]
    exact (hReadDt i).continuous.measurable.comp hPack
  refine ⟨hFm,hJm,?_,?_⟩
  · intro q
    have hc : ContinuousOn (fun t => (q,τ t)) (Ioi (1 : ℝ)) :=
      continuous_const.continuousOn.prodMk hτC
    exact (((hReadDt i).continuous.comp_continuousOn hc) :
      ContinuousOn (fun t => readDt (q,τ t)) (Ioi (1 : ℝ))).congr
      (fun t _ => (hRows (t,q)).2)
  · intro q t ht
    let t₀ := τ t
    let f := fun s : ℝ => a (if hs : 0 < s then ⟨s,hs⟩ else t₀) q (e q i)
    have ht₀ : t₀.val = t := hτval t ht
    have hD := (hStrong t₀ (hτhigh t) q i).1
    have hJ₀ := (hStrong t₀ (hτhigh t) q i).2
    have hJ₁ := (hEvalDt t₀ q i).1
    have hDJ : HasDerivAt f (J (t,q)) t := by
      have hActual := hD.congr_deriv hJ₀.symm
      rw [ht₀] at hActual
      exact hActual.congr_deriv (hJ₁.trans (hRows (t,q)).2.symm)
    have hNear : (fun s => F (s,q)) =ᶠ[𝓝 t] fun s => σ * f s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      change 1 < s at hs
      have hPos : 0 < s := (by norm_num : (0 : ℝ) < 1).trans hs
      rw [(hRows (s,q)).1]
      congr 1
      change read (q,τ s) = f s
      rw [show f s = a (τ s) q (e q i) by simp [f,τ,hs,hPos]]
      exact (hEval (τ s) q i).symm
    exact (hDJ.const_mul σ).congr_of_eventuallyEq hNear

/-- Weak time row on an arbitrary cell of this exact signed physical
cylinder, keeping its zero and first jet readings in their original L² spaces. -/
theorem the_same_signed_smooth_graph_has_its_actual_weak_time_on_every_cell :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let μ := endBaseVolume K ν side
    let τ := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
    let Slice := Lp (Lp ℝ 2 μ) 2 τ
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val)
      (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      (∀ w : NativeEndCylinder K side,
    let p : UnitS3 × Completion.PositiveTime :=
      (w.1.val, ⟨w.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
    ∃ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
      ASDGeometry.endPoint G side p hp = (c w).val ∧
      ∀ i : Fin 4,
        let Kb := ASDGeometry.endKnot (K := K) side
        let b := ASDGeometry.endBoundaryPoint G side p hp
        let spatial := fun j : Fin 3 =>
          mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) b
            (patchedConeFrame Kb (ν : ℝ) 1 b j)
        let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
          Fin.cons (0,ASDGeometry.endTimeSign side) (fun j => (spatial j,0))
        HEq (frame (c w) i) (ASDGeometry.endVector G side p hp (v i))) →
      ∀ (i : Fin 3) (U V : Slice) (P₀ P₁ : Lp ℝ 2 (τ.prod μ)),
        let z := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
        (∀ᵐ t ∂τ, ∀ᵐ b ∂μ, U t b = P₀ (t,b)) →
        (∀ᵐ t ∂τ, ∀ᵐ b ∂μ, V t b = P₁ (t,b)) →
        (∀ᵐ t ∂τ, ∀ᵐ b ∂μ,
          U t b = β (z (t,b)).val ![frame (z (t,b)) 0,frame (z (t,b)) i.succ]) →
        (∀ᵐ t ∂τ, ∀ᵐ b ∂μ,
          V t b = jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
            (z (t,b)).val ![frame (z (t,b)) 0,frame (z (t,b)) 0,frame (z (t,b)) i.succ]) →
        ∀ l r : ℝ, 1 < l → l ≤ r →
          let cell := (volume : Measure ℝ).restrict (Ioc l r)
          ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ l = 0 → φ r = 0 → ∀ b : Lp ℝ 2 μ,
            Integrable (fun t => φ t * inner ℝ (V t) b) cell ∧
            Integrable (fun t => deriv φ t * inner ℝ (U t) b) cell ∧
            ASDGeometry.endTimeSign side * (∫ t, φ t * inner ℝ (V t) b ∂cell) =
              -(∫ t, deriv φ t * inner ℝ (U t) b ∂cell) := by
  intro K disk ν omega S hG side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g Dref μ τ Slice frame β hβ hSelf hFrame i U V P₀ P₁ z hU hV hFRead hJRead l r hl hlr
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hG.metric.1
  let : IsFiniteMeasure μ := patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) side) hν
  obtain ⟨hF,hJ,hJc,hStrong⟩ :=
    actual_signed_smooth_end_coefficient_has_its_time_jet S hG side c frame hFrame β hβ hSelf i
  refine measured_smooth_profile_has_weak_time_on_cell hl hlr U V P₀ P₁ hF hJ hU hV hFRead hJRead
    (fun q t ht => ?_) (fun q => (hJc q).mono (fun _ ht => hl.trans_le ht.1))
    (fun q t ht => hStrong q t (hl.trans ht.1))
  exact (hStrong q t (hl.trans_le ht.1)).continuousAt.continuousWithinAt

end KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
