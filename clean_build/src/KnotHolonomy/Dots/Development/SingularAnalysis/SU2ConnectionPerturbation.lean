import KnotHolonomy.Dots.Development.SingularAnalysis.SU2ConnectionBlock
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2RealGraphCore

/-!
# Genuine L4 connection perturbations of the actual physical Coulomb/selfdual domain

The background here is the flat Euclidean principal operator. Input A is an actual
L4 real su(2) one-form field. The knot reference 1/r angular term is not placed in
this class. Holder constructs the actual L2 block and proves every norm constant.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm

local instance connectionFourFact : Fact (1 ≤ (4 : ℝ≥0∞)) := SU2HolderBracket.holderFourFact
local instance connectionHolderTriple : ENNReal.HolderTriple 4 4 2 := SU2HolderBracket.holderFourFourTwo

theorem eLpNorm_connectionBlock_le (A a : RealL4) :
    eLpNorm (fun x => connectionBlock (A x) (a x)) 2 volume ≤
      4 * eLpNorm A 4 volume * eLpNorm a 4 volume := by
  apply eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm connectionBlock (4 : ℝ≥0)
    connectionBlockBilinear.continuous₂ (Lp.aestronglyMeasurable A) (Lp.aestronglyMeasurable a)
  exact Filter.Eventually.of_forall fun x => norm_connectionBlock_le (A x) (a x)

theorem connectionBlock_memLp (A a : RealL4) :
    MemLp (fun x => connectionBlock (A x) (a x)) 2 volume := by
  apply lt_of_le_of_lt (eLpNorm_connectionBlock_le A a)
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (Lp.memLp A)) (Lp.memLp a)

/-- Actual L2 realization of the sixteen connection commutators. -/
def connectionLp (A a : RealL4) : RealL2 :=
  (connectionBlock_memLp A a).toLp (fun x => connectionBlock (A x) (a x))

theorem connectionLp_ae (A a : RealL4) :
    (connectionLp A a : Base → RealForm) =ᵐ[volume] (fun x => connectionBlock (A x) (a x)) :=
  (connectionBlock_memLp A a).coeFn_toLp

theorem norm_connectionLp_le (A a : RealL4) : ‖connectionLp A a‖ ≤ 4 * ‖A‖ * ‖a‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (connectionLp_ae A a)]
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top A)) (Lp.eLpNorm_ne_top a))
    (eLpNorm_connectionBlock_le A a)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, Lp.norm_def] using h

theorem connectionLp_add_right (A a b : RealL4) :
    connectionLp A (a + b) = connectionLp A a + connectionLp A b := by
  apply Lp.ext
  filter_upwards [connectionLp_ae A (a + b), connectionLp_ae A a, connectionLp_ae A b,
    Lp.coeFn_add a b, Lp.coeFn_add (connectionLp A a) (connectionLp A b)] with x h h1 h2 ha hb
  rw [h, ha, hb]
  simp only [Pi.add_apply, h1, h2, ← connectionBlockBilinear_apply, map_add]

theorem connectionLp_smul_right (c : ℝ) (A a : RealL4) : connectionLp A (c • a) = c • connectionLp A a := by
  apply Lp.ext
  filter_upwards [connectionLp_ae A (c • a), connectionLp_ae A a,
    Lp.coeFn_smul c a, Lp.coeFn_smul c (connectionLp A a)] with x h h1 hs ht
  rw [h, hs, ht]
  simp only [Pi.smul_apply, h1, ← connectionBlockBilinear_apply, map_smul]

def connectionL4Left (A : RealL4) : RealL4 →L[ℝ] RealL2 :=
  LinearMap.mkContinuous {
    toFun := connectionLp A
    map_add' := connectionLp_add_right A
    map_smul' := fun c a => connectionLp_smul_right c A a }
    (4 * ‖A‖) (norm_connectionLp_le A)

theorem norm_connectionL4Left_le (A : RealL4) : ‖connectionL4Left A‖ ≤ 4 * ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The genuine zeroth-order connection block on the existing physical H1 domain. -/
def perturbation (A : RealL4) : PhysicalH1 →L[ℝ] RealL2 := (connectionL4Left A).comp physicalEmbedding

/-- The declared finite relative graph-bound constant for this actual L4 input. -/
def perturbationBound (A : RealL4) : ℝ := (4 * ‖A‖) * EuclideanSobolev.embeddingConstant

theorem perturbationBound_nonneg (A : RealL4) : 0 ≤ perturbationBound A := by
  unfold perturbationBound
  exact mul_nonneg (by positivity) EuclideanSobolev.embeddingConstant_nonneg

theorem norm_perturbation_le (A : RealL4) : ‖perturbation A‖ ≤ perturbationBound A :=
  ((connectionL4Left A).opNorm_comp_le physicalEmbedding).trans
    (mul_le_mul (norm_connectionL4Left_le A) norm_physicalEmbedding_le (norm_nonneg _) (by positivity))

theorem norm_perturbation_apply_le (A : RealL4) (u : PhysicalH1) :
    ‖perturbation A u‖ ≤ perturbationBound A * ‖u‖ :=
  ((perturbation A).le_opNorm u).trans (mul_le_mul_of_nonneg_right (norm_perturbation_le A) (norm_nonneg u))

/-- The product uses the exact actual L2 field, not a separate unrelated L4 witness. -/
theorem perturbation_ae_value (A : RealL4) (u : PhysicalH1) :
    (perturbation A u : Base → RealForm) =ᵐ[volume] (fun x => connectionBlock (A x) (physicalValue u x)) := by
  filter_upwards [connectionLp_ae A (physicalEmbedding u), physicalEmbedding_ae_value u] with x h hu
  change perturbation A u x = _ at h
  rw [hu] at h
  exact h

/-- Linearity in the actual connection coefficient, on L4 equivalence classes. -/
theorem connectionLp_add_left (A B a : RealL4) :
    connectionLp (A + B) a = connectionLp A a + connectionLp B a := by
  apply Lp.ext
  filter_upwards [connectionLp_ae (A + B) a, connectionLp_ae A a, connectionLp_ae B a,
    Lp.coeFn_add A B, Lp.coeFn_add (connectionLp A a) (connectionLp B a)] with x h h1 h2 ha hb
  rw [h, ha, hb]
  simp only [Pi.add_apply, h1, h2, ← connectionBlockBilinear_apply, map_add, add_apply]

theorem connectionLp_smul_left (c : ℝ) (A a : RealL4) :
    connectionLp (c • A) a = c • connectionLp A a := by
  apply Lp.ext
  filter_upwards [connectionLp_ae (c • A) a, connectionLp_ae A a,
    Lp.coeFn_smul c A, Lp.coeFn_smul c (connectionLp A a)] with x h h1 hs ht
  rw [h, hs, ht]
  simp only [Pi.smul_apply, h1, ← connectionBlockBilinear_apply, map_smul, smul_apply]

def perturbationLinear : RealL4 →ₗ[ℝ] (PhysicalH1 →L[ℝ] RealL2) where
  toFun := perturbation
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro u
    exact connectionLp_add_left A B (physicalEmbedding u)
  map_smul' c A := by
    apply ContinuousLinearMap.ext
    intro u
    exact connectionLp_smul_left c A (physicalEmbedding u)

/-- A genuine common-domain operator family, with quantified dependence on its L4 coefficient. -/
def perturbationFamily : RealL4 →L[ℝ] (PhysicalH1 →L[ℝ] RealL2) :=
  perturbationLinear.mkContinuous (4 * EuclideanSobolev.embeddingConstant) (fun A => by
    change ‖perturbation A‖ ≤ (4 * EuclideanSobolev.embeddingConstant) * ‖A‖
    simpa only [perturbationBound, mul_assoc, mul_comm, mul_left_comm] using norm_perturbation_le A)

@[simp] theorem perturbationFamily_apply (A : RealL4) : perturbationFamily A = perturbation A := rfl

theorem norm_perturbationFamily_le : ‖perturbationFamily‖ ≤ 4 * EuclideanSobolev.embeddingConstant :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (by norm_num) EuclideanSobolev.embeddingConstant_nonneg) _

theorem norm_perturbation_sub_le (A B : RealL4) :
    ‖perturbation A - perturbation B‖ ≤ (4 * EuclideanSobolev.embeddingConstant) * ‖A - B‖ := by
  change ‖perturbationFamily A - perturbationFamily B‖ ≤ _
  rw [← map_sub]
  exact (perturbationFamily.le_opNorm (A - B)).trans
    (mul_le_mul_of_nonneg_right norm_perturbationFamily_le (norm_nonneg _))

/-- The actual normalized flat-background connection operator on the unchanged physical domain. -/
def coupledOperator (A : RealL4) : PhysicalH1 →L[ℝ] RealL2 := physicalFlatOperator + perturbation A

@[simp] theorem coupledOperator_apply (A : RealL4) (u : PhysicalH1) :
    coupledOperator A u = physicalFlatOperator u + perturbation A u := rfl

theorem norm_coupledOperator_le (A : RealL4) :
    ‖coupledOperator A‖ ≤ 2 * Real.pi + perturbationBound A :=
  (norm_add_le _ _).trans (add_le_add norm_physicalFlatOperator_le (norm_perturbation_le A))

/-- Operator-norm Lipschitz dependence on the actual L4 connection coefficient. -/
theorem norm_coupledOperator_sub_le (A B : RealL4) :
    ‖coupledOperator A - coupledOperator B‖ ≤ (4 * EuclideanSobolev.embeddingConstant) * ‖A - B‖ := by
  have h : coupledOperator A - coupledOperator B = perturbation A - perturbation B := by
    unfold coupledOperator
    abel
  rw [h]
  exact norm_perturbation_sub_le A B

/-- The elliptic estimate before imposing any smallness condition. -/
theorem coupled_graph_estimate_mul (A : RealL4) (u : PhysicalH1) :
    (1 - (2 * Real.pi)⁻¹ * perturbationBound A) * ‖u‖ ≤
      ‖physicalValue u‖ + (2 * Real.pi)⁻¹ * ‖coupledOperator A u‖ := by
  have h0 := physical_graph_estimate u
  have hD : ‖physicalFlatOperator u‖ ≤ ‖coupledOperator A u‖ + ‖perturbation A u‖ := by
    have heq : physicalFlatOperator u = coupledOperator A u - perturbation A u := by simp
    rw [heq]
    exact norm_sub_le _ _
  have hB := norm_perturbation_apply_le A u
  have hπ : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hD' := mul_le_mul_of_nonneg_left hD hπ
  have hB' := mul_le_mul_of_nonneg_left hB hπ
  nlinarith

/-- The actual unbounded connection graph keeps its L2 value component. -/
def coupledGraph (A : RealL4) : PhysicalH1 →L[ℝ] (RealL2 × RealL2) := physicalValue.prod (coupledOperator A)

/-- Honest small-L4 perturbation closedness; this is not Fredholmness or whole-space invertibility. -/
theorem coupledGraph_isClosed (A : RealL4) (hA : perturbationBound A < 2 * Real.pi) :
    IsClosed (Set.range (coupledGraph A)) := by
  let γ : ℝ := 1 - (2 * Real.pi)⁻¹ * perturbationBound A
  have hπ : 0 < 2 * Real.pi := by positivity
  have hγ : 0 < γ := by
    dsimp [γ]
    rw [sub_pos, ← div_eq_inv_mul]
    exact (div_lt_one hπ).mpr hA
  let C : ℝ := (1 + (2 * Real.pi)⁻¹) / γ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha : AntilipschitzWith ⟨C, hC⟩ (coupledGraph A) := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro u
    have hv : ‖physicalValue u‖ ≤ ‖coupledGraph A u‖ := le_max_left _ _
    have hd : ‖coupledOperator A u‖ ≤ ‖coupledGraph A u‖ := le_max_right _ _
    have h := coupled_graph_estimate_mul A u
    have hg : γ * ‖u‖ ≤ (1 + (2 * Real.pi)⁻¹) * ‖coupledGraph A u‖ := by
      change (1 - (2 * Real.pi)⁻¹ * perturbationBound A) * ‖u‖ ≤
        (1 + (2 * Real.pi)⁻¹) * ‖coupledGraph A u‖
      nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)]
    have hdiv : ‖u‖ ≤ ((1 + (2 * Real.pi)⁻¹) * ‖coupledGraph A u‖) / γ :=
      (le_div_iff₀ hγ).mpr (by simpa only [mul_comm] using hg)
    change ‖u‖ ≤ C * ‖coupledGraph A u‖
    simpa only [C, div_mul_eq_mul_div] using hdiv
  exact ha.isClosed_range (coupledGraph A).uniformContinuous

/-- The small-L4 coupled graph is the closure of its actual real Schwartz differential core. -/
theorem coupledGraph_closure_schwartz (A : RealL4) (hA : perturbationBound A < 2 * Real.pi) :
    closure (Set.range (fun a : SchwartzMap Base RealForm => coupledGraph A (physicalSchwartz a))) =
      Set.range (coupledGraph A) := by
  apply Set.Subset.antisymm
  · apply closure_minimal
    · rintro _ ⟨a, rfl⟩
      exact ⟨physicalSchwartz a, rfl⟩
    · exact coupledGraph_isClosed A hA
  · rintro _ ⟨u, rfl⟩
    have h := mem_closure_image (coupledGraph A).continuous.continuousAt (physicalSchwartz_denseRange u)
    simpa only [← Set.range_comp, Function.comp_def] using h

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
