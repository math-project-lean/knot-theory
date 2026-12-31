import KnotHolonomy.Dots.Development.SingularAnalysis.SU2CoulombNormalization
import KnotHolonomy.Dots.Development.SingularAnalysis.LpDistributionCompatibility

/-!
# Critical embedding for the genuine real su(2) one-form domain

The domain is the actual complete physical Coulomb/selfdual H1 domain and the
coefficient norm is the proved trace Hilbert sum over the four form indices.
This supplies the precise field space for the forthcoming L4 connection block.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm

attribute [local instance] LieRing.ofAssociativeRing

local instance oneFormFourFact : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev RealL4 := Lp RealForm 4 (volume : Measure Base)

/-- The actual critical embedding of full real su(2) one-form fields. -/
def physicalEmbedding : PhysicalH1 →L[ℝ] RealL4 :=
  (realRecovery.compLpL 4 volume).comp ((EuclideanSobolev.embedding.restrictScalars ℝ).comp
    physicalDomain.toSubmodule.subtypeL)

theorem norm_physicalEmbedding_apply_le (u : PhysicalH1) :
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

/-- The actual L4 one-form and actual L2 one-form agree a.e. -/
theorem physicalEmbedding_ae_value (u : PhysicalH1) :
    (physicalEmbedding u : Base → RealForm) =ᵐ[volume] physicalValue u := by
  filter_upwards [realRecovery.coeFn_compLpL (EuclideanSobolev.embedding u.val),
    EuclideanSobolev.embedding_ae_value u.val,
    realRecovery.coeFn_compLpL (EuclideanDerivatives.value u.val)] with x h4 hv h2
  change physicalEmbedding u x = _ at h4
  change physicalValue u x = _ at h2
  rw [h4, hv, h2]

theorem physicalValue_memLp_four (u : PhysicalH1) : MemLp (physicalValue u : Base → RealForm) 4 volume :=
  (memLp_congr_ae (physicalEmbedding_ae_value u)).mp (Lp.memLp (physicalEmbedding u))

/-- The literal local matrix one-forms also agree; no change of gauge or form type is made. -/
theorem physicalEmbedding_matrixForm_ae (u : PhysicalH1) :
    ∀ᵐ x ∂volume, matrixForm (physicalEmbedding u x) = matrixForm (physicalValue u x) :=
  (physicalEmbedding_ae_value u).mono fun _ hx => congrArg matrixForm hx

/-- A true L4 one-form coefficient supplies an actual local matrix connection field. -/
def connectionField (A : RealL4) : Base → Base →L[ℝ] KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  fun x => matrixForm (A x)

theorem connectionField_mem_su2 (A : RealL4) (x v : Base) :
    connectionField A x v ∈ KnotHolonomy.Analysis.SU2AngularConnection.su2 :=
  matrixForm_mem_su2 (A x) v

@[simp] theorem connectionField_basis (A : RealL4) (x : Base) (j : Fin 4) :
    connectionField A x (direction j) = SU2HilbertTrace.toMatrix (A x j) :=
  matrixForm_basis (A x) j

/-- The resulting literal local matrix form has genuine L4 coefficients in its declared operator norm. -/
theorem connectionField_memLp (A : RealL4) : MemLp (connectionField A) 4 volume :=
  matrixFormMap.comp_memLp A

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
