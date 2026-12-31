import KnotHolonomy.Dots.Development.SingularAnalysis.SU2CoulombEnergy
import KnotHolonomy.Dots.Development.SingularAnalysis.ConjugateWeakDerivative

/-!
# The actual full real su(2) Coulomb/selfdual operator domain

Physical reality is imposed only on the physical-space value in the actual
four-component Bessel domain. Reality of every weak derivative and of the actual
normalized Coulomb/selfdual output is then proved. The real coefficient maps retain
the exact Euclidean Hilbert norms.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm

def conjugationCLM : ComplexForm →L[ℝ] ComplexForm := conjugation.toContinuousLinearEquiv.toContinuousLinearMap

def conjugateL2 : TargetL2 →L[ℝ] TargetL2 := conjugationCLM.compLpL 2 volume

def physicalDomain : ClosedSubmodule ℝ OneFormH1 :=
  (⊥ : ClosedSubmodule ℝ TargetL2).comap ((conjugateL2 - ContinuousLinearMap.id ℝ _).comp
    (EuclideanDerivatives.value.restrictScalars ℝ))

abbrev PhysicalH1 := physicalDomain
abbrev RealL2 := Lp RealForm 2 (volume : Measure Base)

@[simp] theorem mem_physicalDomain (u : OneFormH1) :
    u ∈ physicalDomain ↔ conjugateL2 (EuclideanDerivatives.value u) = EuclideanDerivatives.value u := by
  simp [physicalDomain, sub_eq_zero]

theorem physicalH1_complete : CompleteSpace PhysicalH1 := inferInstance

/-- This reality of derivatives is a consequence, not a domain assumption. -/
theorem physical_derivative_real (m : Base) (u : PhysicalH1) :
    conjugateL2 (EuclideanDerivatives.derivative m u.val) = EuclideanDerivatives.derivative m u.val :=
  ConjugateWeakDerivative.weakDerivative_fixed conjugationCLM conjugation_complex_smul m _ _
    (EuclideanDerivatives.derivative_is_weakDerivative m u.val) ((mem_physicalDomain u.val).mp u.property)

/-- The real constant symbol coefficients commute with physical-space conjugation on L2. -/
theorem conjugateL2_coefficient (j : Fin 4) (v : TargetL2) :
    conjugateL2 ((coefficient j).compLp v) = (coefficient j).compLp (conjugateL2 v) := by
  apply Lp.ext
  filter_upwards [conjugationCLM.coeFn_compLpL ((coefficient j).compLp v),
    (coefficient j).coeFn_compLp v, (coefficient j).coeFn_compLp (conjugateL2 v),
    conjugationCLM.coeFn_compLpL v] with x hl hc hr hv
  change conjugateL2 ((coefficient j).compLp v) x = _ at hl
  change conjugateL2 v x = _ at hv
  rw [hl, hc, hr, hv]
  exact symbol_conjugation (direction j) (v x)

/-- The actual full-colour differential block preserves the physical real subspace. -/
theorem flatOperator_real (u : PhysicalH1) : conjugateL2 (flatOperator u.val) = flatOperator u.val := by
  rw [flatOperator_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [conjugateL2_coefficient]
  change (coefficient j).compLp (conjugateL2 (EuclideanDerivatives.derivative (direction j) u.val)) = _
  rw [physical_derivative_real]
  rfl

def embedL2 : RealL2 →L[ℝ] TargetL2 := realEmbedding.toContinuousLinearMap.compLpL 2 volume

def recoverL2 : TargetL2 →L[ℝ] RealL2 := realRecovery.compLpL 2 volume

theorem norm_embedL2 (v : RealL2) : ‖embedL2 v‖ = ‖v‖ := by
  have hp : ∀ᵐ x ∂volume, ‖embedL2 v x‖ = ‖v x‖ := by
    filter_upwards [realEmbedding.toContinuousLinearMap.coeFn_compLpL v] with x hx
    change embedL2 v x = _ at hx
    rw [hx]
    exact realEmbedding.norm_map (v x)
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.ge))

theorem embedL2_recoverL2 (v : TargetL2) (hv : conjugateL2 v = v) : embedL2 (recoverL2 v) = v := by
  apply Lp.ext
  filter_upwards [realEmbedding.toContinuousLinearMap.coeFn_compLpL (recoverL2 v),
    realRecovery.coeFn_compLpL v, conjugationCLM.coeFn_compLpL v] with x he hr hc
  change embedL2 (recoverL2 v) x = _ at he
  change recoverL2 v x = _ at hr
  change conjugateL2 v x = _ at hc
  rw [hv] at hc
  rw [he, hr]
  exact realEmbedding_realRecovery_of_real (v x) hc.symm

theorem norm_recoverL2_of_real (v : TargetL2) (hv : conjugateL2 v = v) : ‖recoverL2 v‖ = ‖v‖ := by
  rw [← norm_embedL2, embedL2_recoverL2 v hv]

/-- Actual Hilbert-su(2) one-form value, with its four component indices retained. -/
def physicalValue : PhysicalH1 →L[ℝ] RealL2 :=
  recoverL2.comp ((EuclideanDerivatives.value.restrictScalars ℝ).comp physicalDomain.toSubmodule.subtypeL)

def physicalDerivative (m : Base) : PhysicalH1 →L[ℝ] RealL2 :=
  recoverL2.comp (((EuclideanDerivatives.derivative m).restrictScalars ℝ).comp physicalDomain.toSubmodule.subtypeL)

/-- The genuine real d* plus sqrt(2) d+ block, on full actual su(2) one-form coefficients. -/
def physicalFlatOperator : PhysicalH1 →L[ℝ] RealL2 :=
  recoverL2.comp ((flatOperator.restrictScalars ℝ).comp physicalDomain.toSubmodule.subtypeL)

@[simp] theorem embed_physicalValue (u : PhysicalH1) :
    embedL2 (physicalValue u) = EuclideanDerivatives.value u.val :=
  embedL2_recoverL2 _ ((mem_physicalDomain u.val).mp u.property)

@[simp] theorem embed_physicalDerivative (m : Base) (u : PhysicalH1) :
    embedL2 (physicalDerivative m u) = EuclideanDerivatives.derivative m u.val :=
  embedL2_recoverL2 _ (physical_derivative_real m u)

@[simp] theorem embed_physicalFlatOperator (u : PhysicalH1) :
    embedL2 (physicalFlatOperator u) = flatOperator u.val := embedL2_recoverL2 _ (flatOperator_real u)

theorem norm_physicalValue (u : PhysicalH1) : ‖physicalValue u‖ = ‖EuclideanDerivatives.value u.val‖ := by
  rw [← norm_embedL2, embed_physicalValue]

theorem norm_physicalFlatOperator (u : PhysicalH1) : ‖physicalFlatOperator u‖ = ‖flatOperator u.val‖ := by
  rw [← norm_embedL2, embed_physicalFlatOperator]

/-- Exact elliptic identity for the actual real su(2) one-form domain. -/
theorem physical_energy_identity (u : PhysicalH1) :
    ‖u‖ ^ 2 = ‖physicalValue u‖ ^ 2 + ((2 * Real.pi)⁻¹) ^ 2 * ‖physicalFlatOperator u‖ ^ 2 := by
  rw [norm_physicalValue, norm_physicalFlatOperator]
  exact flat_energy_identity u.val

theorem physical_graph_estimate (u : PhysicalH1) :
    ‖u‖ ≤ ‖physicalValue u‖ + (2 * Real.pi)⁻¹ * ‖physicalFlatOperator u‖ := by
  rw [norm_physicalValue, norm_physicalFlatOperator]
  exact flat_graph_estimate u.val

/-- The actual closed unbounded real graph; the L2 value term is retained. -/
def physicalGraph : PhysicalH1 →L[ℝ] (RealL2 × RealL2) := physicalValue.prod physicalFlatOperator

theorem physicalGraph_isClosed : IsClosed (Set.range physicalGraph) := by
  have hc : 0 ≤ 1 + (2 * Real.pi)⁻¹ := by positivity
  have ha : AntilipschitzWith ⟨1 + (2 * Real.pi)⁻¹, hc⟩ physicalGraph := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro u
    have hv : ‖physicalValue u‖ ≤ ‖physicalGraph u‖ := le_max_left _ _
    have hd : ‖physicalFlatOperator u‖ ≤ ‖physicalGraph u‖ := le_max_right _ _
    have h := physical_graph_estimate u
    change ‖u‖ ≤ (1 + (2 * Real.pi)⁻¹) * ‖physicalGraph u‖
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)]
  exact ha.isClosed_range physicalGraph.uniformContinuous

theorem physicalValue_injective : Function.Injective physicalValue := by
  intro u v h
  apply Subtype.val_injective
  apply EuclideanDerivatives.value_injective
  simpa only [embed_physicalValue] using congrArg embedL2 h

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
