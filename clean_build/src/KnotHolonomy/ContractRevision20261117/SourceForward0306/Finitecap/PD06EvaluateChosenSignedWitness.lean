import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CertifiedWindowActualNormalization
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.defProp false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] {F : Set Z} {g : Bool → C(V 4,Z)}
theorem attachToChosenWindow {S : Type} {P Q : S → Prop} (w : ∃ s,P s) (f : ∀ s,Q s) : ∃ s,P s ∧ Q s :=
  ⟨w.choose,w.choose_spec,f _⟩
private theorem closeWindowRead {H J : Sort*} {P : H → J → Prop} {R : J → Prop} {Q : Prop}
    (rule : ∀ h j,R j → P h j → Q) (read : ∃ h j,P h j) (maps : ∀ j,R j) : Q := by
  obtain ⟨h,j,p⟩ := read
  exact rule h j (maps j) p
/-- Eliminate the signed point-chart witnesses before specializing the actual cap carrier. -/
def certifyFromWindowEvaluation (a : Z → OpenPartialHomeomorph Z (V 4)) (ac : ∀ q,q ∈ (a q).source)
    (z : supportH 4 F) (pos : positiveReadback 4 (trueFourPointOrientation a ac) z) (β : ℤ)
    (W : SignedCutWitness F g) (e : OpenPartialHomeomorph Z (V 4))
    := closeWindowRead (fun hg hq => W.global_eq_in_seam_chart a ac z pos hg β e hq)
#print axioms certifyFromWindowEvaluation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
