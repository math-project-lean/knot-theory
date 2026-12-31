import KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneFormSobolev
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The actual real Schwartz graph core

A contractive H1 projection onto the physical real domain is built from the literal
coefficient recovery on Schwartz fields, using the already proved exact elliptic
energy. Its extension and surjectivity prove actual real graph-norm core density.
No Fourier-pointwise reality condition or assumed density witness is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped SchwartzMap

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm

/-- Exact physical coefficient projection formula. -/
theorem realProjection_formula (a : ComplexForm) :
    realEmbedding (realRecovery a) = (1 / 2 : ℝ) • (a + conjugation a) := by
  apply PiLp.ext
  intro i
  exact SU2ComplexCoefficient.realEmbed_realRecover (a i)

@[simp] theorem conjugation_involutive (a : ComplexForm) : conjugation (conjugation a) = a := by
  ext i c
  simp [conjugation_apply, SU2ComplexCoefficient.conjugation_apply,
    SU2ComplexCoefficient.realConjugate_apply]

@[simp] theorem realRecovery_conjugation (a : ComplexForm) : realRecovery (conjugation a) = realRecovery a := by
  apply realEmbedding.injective
  rw [realProjection_formula, realProjection_formula, conjugation_involutive, add_comm]

/-- The actual real coefficient recovery commutes with the real constant principal blocks. -/
theorem recovery_coefficient_projection (j : Fin 4) (a : ComplexForm) :
    realRecovery (coefficient j (realEmbedding (realRecovery a))) = realRecovery (coefficient j a) := by
  change realRecovery ((coefficient j).restrictScalars ℝ (realEmbedding (realRecovery a))) = _
  rw [realProjection_formula, map_smul, map_add, map_smul, map_add]
  have hc : coefficient j (conjugation a) = conjugation (coefficient j a) :=
    (symbol_conjugation (direction j) a).symm
  change (1 / 2 : ℝ) • (realRecovery (coefficient j a) + realRecovery (coefficient j (conjugation a))) = _
  rw [hc, realRecovery_conjugation, ← two_smul ℝ, smul_smul]
  norm_num

theorem norm_recoverL2_le (v : TargetL2) : ‖recoverL2 v‖ ≤ ‖v‖ := by
  exact (realRecovery.norm_compLp_le v).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right norm_realRecovery_le (norm_nonneg v))

/-- Literal real coefficient recovery of a complex Schwartz one-form. -/
def recoverSchwartz : 𝓢(Base, ComplexForm) →L[ℝ] 𝓢(Base, RealForm) :=
  SchwartzMap.postcompCLM realRecovery

@[simp] theorem recoverSchwartz_apply (a : 𝓢(Base, ComplexForm)) (x : Base) :
    recoverSchwartz a x = realRecovery (a x) := rfl

theorem value_recoveredSchwartz (a : 𝓢(Base, ComplexForm)) :
    physicalValue (physicalSchwartz (recoverSchwartz a)) =
      recoverL2 (EuclideanDerivatives.value (EuclideanSchwartzCore.lift a)) := by
  rw [physicalValue_physicalSchwartz, EuclideanSchwartzCore.value_lift]
  apply Lp.ext
  filter_upwards [(recoverSchwartz a).coeFn_toLp 2 volume,
    realRecovery.coeFn_compLpL (a.toLp 2 volume), a.coeFn_toLp 2 volume] with x hl hr ha
  change recoverL2 (a.toLp 2 volume) x = _ at hr
  rw [hl, hr, ha]
  rfl

theorem realApplyDerivative_recover (L : Base →L[ℝ] ComplexForm) :
    realApplyDerivative (realRecovery.comp L) = realRecovery (applyDerivative L) := by
  simp only [realApplyDerivative, applyDerivative, ContinuousLinearMap.comp_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact recovery_coefficient_projection j (L (direction j))

theorem flat_recoveredSchwartz (a : 𝓢(Base, ComplexForm)) :
    physicalFlatOperator (physicalSchwartz (recoverSchwartz a)) =
      recoverL2 (flatOperator (EuclideanSchwartzCore.lift a)) := by
  apply Lp.ext
  filter_upwards [physicalFlatOperator_onSchwartz_ae (recoverSchwartz a),
    realRecovery.coeFn_compLpL (flatOperator (EuclideanSchwartzCore.lift a)),
    flatOperator_onSchwartz_ae a] with x hl hr ha
  change recoverL2 (flatOperator (EuclideanSchwartzCore.lift a)) x = _ at hr
  rw [hl, hr, ha]
  have hd : fderiv ℝ (fun y => recoverSchwartz a y) x = realRecovery.comp (fderiv ℝ a x) :=
    (realRecovery.hasFDerivAt.comp x (a.hasFDerivAt x)).fderiv
  rw [hd, realApplyDerivative_recover]

/-- The real recovery is contractive in the actual H1 norm, by the exact differential energy. -/
theorem norm_recoveredSchwartz_le (a : 𝓢(Base, ComplexForm)) :
    ‖physicalSchwartz (recoverSchwartz a)‖ ≤ ‖EuclideanSchwartzCore.lift a‖ := by
  have hp := physical_energy_identity (physicalSchwartz (recoverSchwartz a))
  rw [value_recoveredSchwartz, flat_recoveredSchwartz] at hp
  have hc := flat_energy_identity (EuclideanSchwartzCore.lift a)
  have hv := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_recoverL2_le (EuclideanDerivatives.value (EuclideanSchwartzCore.lift a)))
  have hd := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_recoverL2_le (flatOperator (EuclideanSchwartzCore.lift a)))
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hdmul := mul_le_mul_of_nonneg_left hd (sq_nonneg ((2 * Real.pi)⁻¹))
  linarith

def coreProjection : 𝓢(Base, ComplexForm) →L[ℝ] PhysicalH1 := physicalSchwartz.comp recoverSchwartz

/-- Constructed contractive projection onto the actual physical real H1 domain. -/
def realH1Projection : OneFormH1 →L[ℝ] PhysicalH1 :=
  coreProjection.toLinearMap.extendOfNorm (EuclideanSchwartzCore.lift.restrictScalars ℝ).toLinearMap

@[simp] theorem realH1Projection_lift (a : 𝓢(Base, ComplexForm)) :
    realH1Projection (EuclideanSchwartzCore.lift a) = physicalSchwartz (recoverSchwartz a) := by
  have hd : DenseRange ((EuclideanSchwartzCore.lift (E := Base) (F := ComplexForm)).restrictScalars ℝ).toLinearMap :=
    EuclideanSchwartzCore.lift_denseRange
  have hb : ∀ f : 𝓢(Base, ComplexForm), ‖coreProjection.toLinearMap f‖ ≤
      (1 : ℝ) * ‖(EuclideanSchwartzCore.lift.restrictScalars ℝ).toLinearMap f‖ := by
    intro f
    change ‖physicalSchwartz (recoverSchwartz f)‖ ≤ 1 * ‖EuclideanSchwartzCore.lift f‖
    simpa only [one_mul] using norm_recoveredSchwartz_le f
  exact LinearMap.extendOfNorm_eq (f := coreProjection.toLinearMap)
    (e := (EuclideanSchwartzCore.lift.restrictScalars ℝ).toLinearMap) hd ⟨1, hb⟩ a

theorem norm_realH1Projection_le : ‖realH1Projection‖ ≤ 1 := by
  have hd : DenseRange ((EuclideanSchwartzCore.lift (E := Base) (F := ComplexForm)).restrictScalars ℝ).toLinearMap :=
    EuclideanSchwartzCore.lift_denseRange
  apply LinearMap.opNorm_extendOfNorm_le (f := coreProjection.toLinearMap)
    (e := (EuclideanSchwartzCore.lift.restrictScalars ℝ).toLinearMap) hd zero_le_one
  intro f
  change ‖physicalSchwartz (recoverSchwartz f)‖ ≤ 1 * ‖EuclideanSchwartzCore.lift f‖
  simpa only [one_mul] using norm_recoveredSchwartz_le f

/-- The projection is the literal physical-space recovery on actual L2 values. -/
theorem value_realH1Projection (u : OneFormH1) :
    physicalValue (realH1Projection u) = recoverL2 (EuclideanDerivatives.value u) := by
  refine EuclideanSchwartzCore.lift_denseRange.induction_on u ?_ ?_
  · exact isClosed_eq (physicalValue.continuous.comp realH1Projection.continuous)
      (recoverL2.continuous.comp EuclideanDerivatives.value.continuous)
  · intro a
    rw [realH1Projection_lift, value_recoveredSchwartz]

@[simp] theorem realH1Projection_physical (u : PhysicalH1) : realH1Projection u.val = u := by
  apply physicalValue_injective
  rw [value_realH1Projection]
  rfl

/-- Genuine density of actual real Schwartz one-forms in the physical H1 norm. -/
theorem physicalSchwartz_denseRange : DenseRange physicalSchwartz := by
  intro u
  have h := mem_closure_image realH1Projection.continuous.continuousAt
    (EuclideanSchwartzCore.lift_denseRange (E := Base) (F := ComplexForm) u.val)
  have hs : Set.image realH1Projection (Set.range (EuclideanSchwartzCore.lift (E := Base) (F := ComplexForm))) ⊆
      Set.range physicalSchwartz := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨recoverSchwartz a, (realH1Projection_lift a).symm⟩
  have hu := closure_mono hs h
  simpa only [realH1Projection_physical] using hu

/-- The physical real graph is exactly the closure of the actual real Schwartz differential graph. -/
theorem physicalGraph_closure_schwartz :
    closure (Set.range (fun a : 𝓢(Base, RealForm) => physicalGraph (physicalSchwartz a))) =
      Set.range physicalGraph := by
  apply Set.Subset.antisymm
  · apply closure_minimal
    · rintro _ ⟨a, rfl⟩
      exact ⟨physicalSchwartz a, rfl⟩
    · exact physicalGraph_isClosed
  · rintro _ ⟨u, rfl⟩
    have h := mem_closure_image physicalGraph.continuous.continuousAt (physicalSchwartz_denseRange u)
    simpa only [← Set.range_comp, Function.comp_def] using h

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
