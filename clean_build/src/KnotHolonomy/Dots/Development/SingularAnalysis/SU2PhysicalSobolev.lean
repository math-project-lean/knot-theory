import KnotHolonomy.Dots.Development.SingularAnalysis.LpDistributionCompatibility
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2PhysicalMatrixDomain

/-!
# Critical embedding for literal real su(2) fields

The source is the already defined actual physical Bessel domain. Its Hilbert and
original su(2)-valued L2 realizations agree a.e. with the constructed L4 fields.
Both estimates retain the proved Euclidean constant and the real coefficient norm
conversion, rather than substituting a matrix Hilbert norm without proof.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ENNReal
open KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2PhysicalSobolev
open SU2ComplexCoefficient SU2HilbertTrace

local instance physicalFourFact : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Base := EuclideanSobolev.Base
abbrev Domain := AmbientPhysicalH1

/-- Constructed critical embedding with the literal real Hilbert-su(2) coefficients. -/
def physicalEmbedding : Domain →L[ℝ] Lp HilbertSU2 4 (volume : Measure Base) :=
  (realRecovery.compLpL 4 volume).comp ((EuclideanSobolev.embedding.restrictScalars ℝ).comp
    (physicalH1 (E := Base)).toSubmodule.subtypeL)

theorem norm_physicalEmbedding_apply_le (u : Domain) :
    ‖physicalEmbedding u‖ ≤ EuclideanSobolev.embeddingConstant * ‖u‖ := by
  have hR : ‖realRecovery.compLpL 4 (volume : Measure Base)‖ ≤ 1 :=
    realRecovery.norm_compLpL_le.trans norm_realRecovery_le
  calc
    _ ≤ ‖realRecovery.compLpL 4 (volume : Measure Base)‖ * ‖EuclideanSobolev.embedding u.val‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖EuclideanSobolev.embedding u.val‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
    _ ≤ _ := by simpa using EuclideanSobolev.norm_embedding_apply_le u.val

theorem norm_physicalEmbedding_le : ‖physicalEmbedding‖ ≤ EuclideanSobolev.embeddingConstant :=
  ContinuousLinearMap.opNorm_le_bound _ EuclideanSobolev.embeddingConstant_nonneg norm_physicalEmbedding_apply_le

/-- The L4 field is exactly the previously constructed real L2 field a.e. -/
theorem physicalEmbedding_ae_value (u : Domain) :
    (physicalEmbedding u : Base → HilbertSU2) =ᵐ[volume] physicalValue u := by
  filter_upwards [realRecovery.coeFn_compLpL (EuclideanSobolev.embedding u.val),
    EuclideanSobolev.embedding_ae_value u.val,
    realRecovery.coeFn_compLpL (EuclideanDerivatives.value u.val)] with x h4 hv h2
  change physicalEmbedding u x = _ at h4
  change physicalValue u x = _ at h2
  rw [h4, hv, h2]

theorem physicalValue_memLp_four (u : Domain) :
    MemLp (physicalValue u : Base → HilbertSU2) 4 volume :=
  (memLp_congr_ae (physicalEmbedding_ae_value u)).mp (Lp.memLp (physicalEmbedding u))

/-- The same actual field in the unchanged max-norm su(2) subtype. -/
def actualEmbedding : Domain →L[ℝ] Lp su2 4 (volume : Measure Base) :=
  (toActual.toContinuousLinearMap.compLpL 4 volume).comp physicalEmbedding

theorem norm_actualEmbedding_apply_le (u : Domain) :
    ‖actualEmbedding u‖ ≤ EuclideanSobolev.embeddingConstant * ‖u‖ := by
  have hpoint : ‖actualEmbedding u‖ ≤ ‖physicalEmbedding u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [toActual.toContinuousLinearMap.coeFn_compLpL (physicalEmbedding u)] with x hx
    change actualEmbedding u x = _ at hx
    rw [hx]
    exact norm_toActual_le (physicalEmbedding u x)
  exact hpoint.trans (norm_physicalEmbedding_apply_le u)

theorem actualEmbedding_ae_value (u : Domain) :
    (actualEmbedding u : Base → su2) =ᵐ[volume] actualValue u := by
  filter_upwards [toActual.toContinuousLinearMap.coeFn_compLpL (physicalEmbedding u),
    physicalEmbedding_ae_value u,
    toActual.toContinuousLinearMap.coeFn_compLpL (physicalValue u)] with x h4 hv h2
  change actualEmbedding u x = _ at h4
  change actualValue u x = _ at h2
  rw [h4, hv, h2]

theorem actualValue_memLp_four (u : Domain) : MemLp (actualValue u : Base → su2) 4 volume :=
  (memLp_congr_ae (actualEmbedding_ae_value u)).mp (Lp.memLp (actualEmbedding u))

theorem actual_value_eLpNorm_four_le (u : Domain) :
    (eLpNorm (actualValue u : Base → su2) 4 volume).toReal ≤
      EuclideanSobolev.embeddingConstant * ‖u‖ := by
  rw [← eLpNorm_congr_ae (actualEmbedding_ae_value u), ← Lp.norm_def]
  exact norm_actualEmbedding_apply_le u

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2PhysicalSobolev
