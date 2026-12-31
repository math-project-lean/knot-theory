import KnotHolonomy.Dots.Development.SingularAnalysis.SU2PhysicalSobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The literal real su(2) bracket L4 x L4 to L2

The actual matrix commutator estimate has factor two in the proved trace Hilbert
norm. Holder gives an actual L2 field and a bounded real-linear multiplier for a
fixed L4 coefficient. The H1 specialization uses the constructed critical embedding.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ENNReal NNReal
open KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2HolderBracket
open SU2HilbertTrace

attribute [local instance] LieRing.ofAssociativeRing
local instance holderLieModule : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule
local instance holderFourFact : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance holderFourFourTwo : ENNReal.HolderTriple 4 4 2 := ⟨by
  change (((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
  norm_cast
  norm_num⟩

/-- The pre-existing actual Lie action, bilinear in Hilbert coordinates. -/
def bracketLinear : HilbertSU2 →ₗ[ℝ] HilbertSU2 →ₗ[ℝ] HilbertSU2 where
  toFun p := (adjoint (toActual p)).toLinearMap
  map_add' p q := by
    ext r
    simp [adjoint_apply, map_add, add_lie]
  map_smul' c p := by
    ext r
    simp [adjoint_apply, map_smul, smul_lie]

/-- Genuine bounded bilinear matrix commutator, with the proved factor two. -/
def bracket : HilbertSU2 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2 :=
  bracketLinear.mkContinuous₂ 2 (fun p q => norm_adjoint_apply_le p q)

@[simp] theorem bracket_apply (p q : HilbertSU2) : bracket p q = adjoint (toActual p) q := rfl

theorem norm_bracket_le : ‖bracket‖ ≤ 2 :=
  LinearMap.mkContinuous₂_norm_le _ (by norm_num) _

theorem bracket_matrix (p q : HilbertSU2) :
    toMatrix (bracket p q) = toMatrix p * toMatrix q - toMatrix q * toMatrix p := by
  rw [bracket_apply, toMatrix_adjoint, toActual_coe]

variable {B : Type*} [MeasurableSpace B] (μ : Measure B)

/-- Holder's inequality on the actual coefficient bracket, for an arbitrary declared measure. -/
theorem eLpNorm_bracket_le (u v : Lp HilbertSU2 4 μ) :
    eLpNorm (fun x => bracket (u x) (v x)) 2 μ ≤ 2 * eLpNorm u 4 μ * eLpNorm v 4 μ := by
  apply eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun p q => bracket p q) (2 : ℝ≥0)
    bracket.continuous₂ (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable v)
  exact Filter.Eventually.of_forall fun x => norm_adjoint_apply_le (u x) (v x)

theorem bracket_memLp (u v : Lp HilbertSU2 4 μ) :
    MemLp (fun x => bracket (u x) (v x)) 2 μ := by
  apply lt_of_le_of_lt (eLpNorm_bracket_le μ u v)
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (Lp.memLp u)) (Lp.memLp v)

/-- The actual L2 commutator of the two L4 fields. -/
def bracketLp (u v : Lp HilbertSU2 4 μ) : Lp HilbertSU2 2 μ :=
  (bracket_memLp μ u v).toLp (fun x => bracket (u x) (v x))

theorem bracketLp_ae (u v : Lp HilbertSU2 4 μ) :
    (bracketLp μ u v : B → HilbertSU2) =ᵐ[μ] (fun x => bracket (u x) (v x)) :=
  (bracket_memLp μ u v).coeFn_toLp

theorem norm_bracketLp_le (u v : Lp HilbertSU2 4 μ) : ‖bracketLp μ u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (bracketLp_ae μ u v)]
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top u)) (Lp.eLpNorm_ne_top v))
    (eLpNorm_bracket_le μ u v)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, Lp.norm_def] using h

theorem bracketLp_add_right (u v w : Lp HilbertSU2 4 μ) :
    bracketLp μ u (v + w) = bracketLp μ u v + bracketLp μ u w := by
  apply Lp.ext
  filter_upwards [bracketLp_ae μ u (v + w), bracketLp_ae μ u v, bracketLp_ae μ u w,
    Lp.coeFn_add v w, Lp.coeFn_add (bracketLp μ u v) (bracketLp μ u w)] with x h h1 h2 ha hb
  rw [h, ha, hb]
  simp only [Pi.add_apply, h1, h2, map_add]

theorem bracketLp_smul_right (c : ℝ) (u v : Lp HilbertSU2 4 μ) :
    bracketLp μ u (c • v) = c • bracketLp μ u v := by
  apply Lp.ext
  filter_upwards [bracketLp_ae μ u (c • v), bracketLp_ae μ u v,
    Lp.coeFn_smul c v, Lp.coeFn_smul c (bracketLp μ u v)] with x h h1 hs ht
  rw [h, hs, ht]
  simp only [Pi.smul_apply, h1, map_smul]

/-- A fixed L4 connection coefficient induces a genuine bounded L4-to-L2 real-linear map. -/
def bracketL4Left (u : Lp HilbertSU2 4 μ) : Lp HilbertSU2 4 μ →L[ℝ] Lp HilbertSU2 2 μ :=
  LinearMap.mkContinuous {
    toFun := bracketLp μ u
    map_add' := bracketLp_add_right μ u
    map_smul' := fun c v => bracketLp_smul_right μ c u v }
    (2 * ‖u‖) (norm_bracketLp_le μ u)

theorem norm_bracketL4Left_le (u : Lp HilbertSU2 4 μ) : ‖bracketL4Left μ u‖ ≤ 2 * ‖u‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem bracketLp_matrix_ae (u v : Lp HilbertSU2 4 μ) :
    ∀ᵐ x ∂μ, toMatrix (bracketLp μ u v x) =
      toMatrix (u x) * toMatrix (v x) - toMatrix (v x) * toMatrix (u x) := by
  filter_upwards [bracketLp_ae μ u v] with x hx
  rw [hx, bracket_matrix]

/-- Actual H1 fields produce a literal L2 bracket through the proved critical embedding. -/
def h1Bracket (u v : SU2PhysicalSobolev.Domain) :
    Lp HilbertSU2 2 (volume : Measure SU2PhysicalSobolev.Base) :=
  bracketLp volume (SU2PhysicalSobolev.physicalEmbedding u) (SU2PhysicalSobolev.physicalEmbedding v)

theorem norm_h1Bracket_le (u v : SU2PhysicalSobolev.Domain) :
    ‖h1Bracket u v‖ ≤ (2 * EuclideanSobolev.embeddingConstant ^ 2) * ‖u‖ * ‖v‖ := by
  have hC := EuclideanSobolev.embeddingConstant_nonneg
  calc
    _ ≤ 2 * ‖SU2PhysicalSobolev.physicalEmbedding u‖ * ‖SU2PhysicalSobolev.physicalEmbedding v‖ :=
      norm_bracketLp_le volume _ _
    _ ≤ 2 * (EuclideanSobolev.embeddingConstant * ‖u‖) *
        (EuclideanSobolev.embeddingConstant * ‖v‖) := by
      gcongr <;> first | positivity | exact SU2PhysicalSobolev.norm_physicalEmbedding_apply_le _
    _ = _ := by ring

/-- Quantified zeroth-order Lie multiplier on the actual physical H1 domain. -/
def h1Multiplier (A : Lp HilbertSU2 4 (volume : Measure SU2PhysicalSobolev.Base)) :
    SU2PhysicalSobolev.Domain →L[ℝ] Lp HilbertSU2 2 (volume : Measure SU2PhysicalSobolev.Base) :=
  (bracketL4Left volume A).comp SU2PhysicalSobolev.physicalEmbedding

theorem norm_h1Multiplier_le (A : Lp HilbertSU2 4 (volume : Measure SU2PhysicalSobolev.Base)) :
    ‖h1Multiplier A‖ ≤ (2 * ‖A‖) * EuclideanSobolev.embeddingConstant := by
  exact ((bracketL4Left volume A).opNorm_comp_le SU2PhysicalSobolev.physicalEmbedding).trans
    (mul_le_mul (norm_bracketL4Left_le volume A) SU2PhysicalSobolev.norm_physicalEmbedding_le
      (norm_nonneg _) (by positivity))

/-- The multiplier is literally the matrix commutator with the already existing L2 value. -/
theorem h1Multiplier_matrix_ae (A : Lp HilbertSU2 4 (volume : Measure SU2PhysicalSobolev.Base))
    (u : SU2PhysicalSobolev.Domain) :
    ∀ᵐ x ∂volume, toMatrix (h1Multiplier A u x) =
      toMatrix (A x) * toMatrix (SU2ComplexCoefficient.physicalValue u x) -
      toMatrix (SU2ComplexCoefficient.physicalValue u x) * toMatrix (A x) := by
  filter_upwards [bracketLp_matrix_ae volume A (SU2PhysicalSobolev.physicalEmbedding u),
    SU2PhysicalSobolev.physicalEmbedding_ae_value u] with x hb hu
  change toMatrix (h1Multiplier A u x) = _ at hb
  rw [hu] at hb
  exact hb

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2HolderBracket
