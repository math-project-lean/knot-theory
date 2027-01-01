import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05CenteredChartKeepsLocalClass
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual overlap transition with the two original basepoints translated
to the origin. Only coordinates are recentered; the map is not replaced. -/
def actualCenteredOverlap (e : OpenPartialHomeomorph E E) (p : E) :
    OpenPartialHomeomorph E E :=
  ((Homeomorph.addRight p).toOpenPartialHomeomorph.trans e).trans
    (Homeomorph.subRight (e p)).toOpenPartialHomeomorph

theorem actualCenteredOverlap_apply (e : OpenPartialHomeomorph E E) (p w : E) :
    actualCenteredOverlap e p w = e (w+p) - e p := rfl

theorem actualCenteredOverlap_source_zero (e : OpenPartialHomeomorph E E) (p : E) (hp : p ∈ e.source) :
    (0:E) ∈ (actualCenteredOverlap e p).source := by
  change (0:E) ∈ univ ∩ (fun x : E => x+p) ⁻¹' e.source ∧ _ ∈ univ
  exact ⟨⟨trivial,by simpa only [mem_preimage,zero_add] using hp⟩,trivial⟩

theorem actualCenteredOverlap_zero (e : OpenPartialHomeomorph E E) (p : E) :
    actualCenteredOverlap e p 0 = 0 := by rw [actualCenteredOverlap_apply,zero_add,sub_self]

theorem actualCenteredOverlap_derivative (e : OpenPartialHomeomorph E E) (p : E)
    (L : E →L[ℝ] E) (h : HasFDerivAt e L p) :
    HasFDerivAt (actualCenteredOverlap e p) L (0:E) := by
  have u : HasFDerivAt (fun z : E => z+p) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (0:E)).add_const p
  have t : HasFDerivAt e L ((0:E)+p) := by simpa only [zero_add] using h
  have out := (t.comp 0 u).sub_const (e p)
  rw [show (actualCenteredOverlap e p : E → E) = (fun x => e (x+p)-e p) from
    funext (actualCenteredOverlap_apply e p)]
  simpa only [ContinuousLinearMap.comp_id,Function.comp_apply] using out

theorem actual_positive_translated_transition_local_id (e : OpenPartialHomeomorph E E)
    (p : E) (hp : p ∈ e.source) (smooth : DifferentiableAt ℝ e p)
    (pos : 0 < LinearMap.det (fderiv ℝ e p).toLinearMap)
    (n : ℕ) (dim : Module.finrank ℝ E = n+1) :
    (eqToHom (congrArg (integralLocalHomology (n+1)) (actualCenteredOverlap_zero e p))).hom.comp
      (integralLocalHomologyOpenPartialHomeomorphIso (n+1) (actualCenteredOverlap e p) 0
        (actualCenteredOverlap_source_zero e p hp)).hom.hom = LinearMap.id := by
  let A := (fderiv ℝ e p).toContinuousLinearEquivOfDetNeZero pos.ne'
  exact centered_positive_chart_local_degree (actualCenteredOverlap e p)
    (actualCenteredOverlap_source_zero e p hp) (actualCenteredOverlap_zero e p) A
    (actualCenteredOverlap_derivative e p _ smooth.hasFDerivAt) pos n dim

#print axioms actual_positive_translated_transition_local_id
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
