import Positive990Neighborhood
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry990
open GC03 GG02.Reentry983 GG02.Reentry990

def coordinate990Partial (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (a b:ℝ) (V:Set (Coord 4)) (op:IsOpen V):OpenPartialHomeomorph (Coord 4) (Coord 4) :=
  (axis953Frame a).symm.toHomeomorph.toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.ofSet V op).trans
      (P.trans (axis953Frame b).toHomeomorph.toOpenPartialHomeomorph))

theorem coordinate990_source (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (a b:ℝ) (V:Set (Coord 4)) (op:IsOpen V) (v:Coord 4):
    axis953Frame a v∈(coordinate990Partial P a b V op).source ↔ v∈V ∧ v∈P.source := by
  simp [coordinate990Partial]
theorem coordinate990_target (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (a b:ℝ) (V:Set (Coord 4)) (op:IsOpen V) (v:Coord 4):
    axis953Frame b v∈(coordinate990Partial P a b V op).target ↔ v∈P.target ∧ P.symm v∈V := by
  simp [coordinate990Partial]
theorem coordinate990_apply (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (a b:ℝ) (V:Set (Coord 4)) (op:IsOpen V) (v:Coord 4):
    coordinate990Partial P a b V op (axis953Frame a v)=axis953Frame b (P v) := by
  change axis953Frame b (P ((axis953Frame a).symm (axis953Frame a v)))=_
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem coordinate990_smooth (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (a b:ℝ) (A V:Set (Coord 4)) (op:IsOpen V) (sub:V⊆A)
    (fw:ContDiffOn ℝ ∞ P A) (bw:ContDiffOn ℝ ∞ P.symm (P '' A)):
    ContDiffOn ℝ ∞ (coordinate990Partial P a b V op) (coordinate990Partial P a b V op).source ∧
    ContDiffOn ℝ ∞ (coordinate990Partial P a b V op).symm (coordinate990Partial P a b V op).target := by
  constructor
  · change ContDiffOn ℝ ∞ (fun x=>axis953Frame b (P ((axis953Frame a).symm x))) _
    apply (axis953Frame b).contDiff.comp_contDiffOn
    apply fw.comp (axis953Frame a).symm.contDiff.contDiffOn
    intro x hx
    have h:axis953Frame a ((axis953Frame a).symm x)∈(coordinate990Partial P a b V op).source := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx
    exact sub ((coordinate990_source P a b V op _).mp h).1
  · change ContDiffOn ℝ ∞ (fun x=>axis953Frame a (P.symm ((axis953Frame b).symm x))) _
    apply (axis953Frame a).contDiff.comp_contDiffOn
    apply bw.comp (axis953Frame b).symm.contDiff.contDiffOn
    intro x hx
    have h:axis953Frame b ((axis953Frame b).symm x)∈(coordinate990Partial P a b V op).target := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx
    have hh:=(coordinate990_target P a b V op _).mp h
    exact ⟨P.symm ((axis953Frame b).symm x),sub hh.2,P.right_inv hh.1⟩

theorem coordinate990_positive (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (a b:ℝ) (V:Set (Coord 4)) (op:IsOpen V)
    (pos:∀v∈V,0<(fderiv ℝ (fun u=>axis953Frame b (P ((axis953Frame a).symm u))) (axis953Frame a v)).det):
    ∀x∈(coordinate990Partial P a b V op).source,
      0<(fderiv ℝ (coordinate990Partial P a b V op) x).det := by
  intro x hx
  obtain ⟨v,rfl⟩ := (axis953Frame a).surjective x
  exact pos v ((coordinate990_source P a b V op v).mp hx).1
#print axioms coordinate990_smooth
#print axioms coordinate990_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry990
