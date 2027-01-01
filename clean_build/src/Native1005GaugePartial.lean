import Outgoing1002Gauged
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1005
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

def gauge1005Partial (a b:Model 4≃L[ℝ]Model 4) (P:OpenPartialHomeomorph (Model 4) (Model 4)):
 OpenPartialHomeomorph (Model 4) (Model 4):=
 a.symm.toHomeomorph.toOpenPartialHomeomorph.trans (P.trans b.toHomeomorph.toOpenPartialHomeomorph)

theorem gauge1005_source (a b:Model 4≃L[ℝ]Model 4) (P:OpenPartialHomeomorph (Model 4) (Model 4)) (u:Model 4):
 u∈(gauge1005Partial a b P).source ↔ a.symm u∈P.source:=by simp [gauge1005Partial]
theorem gauge1005_target (a b:Model 4≃L[ℝ]Model 4) (P:OpenPartialHomeomorph (Model 4) (Model 4)) (u:Model 4):
 u∈(gauge1005Partial a b P).target ↔ b.symm u∈P.target:=by simp [gauge1005Partial]
theorem gauge1005_apply (a b:Model 4≃L[ℝ]Model 4) (P:OpenPartialHomeomorph (Model 4) (Model 4)) (u:Model 4):
 gauge1005Partial a b P u=b (P (a.symm u)):=rfl

theorem gauge1005_smooth (a b:Model 4≃L[ℝ]Model 4) (P:OpenPartialHomeomorph (Model 4) (Model 4))
 (fw:ContDiffOn ℝ ∞ P P.source) (bw:ContDiffOn ℝ ∞ P.symm P.target):
 ContDiffOn ℝ ∞ (gauge1005Partial a b P) (gauge1005Partial a b P).source ∧
 ContDiffOn ℝ ∞ (gauge1005Partial a b P).symm (gauge1005Partial a b P).target:=by
 constructor
 · change ContDiffOn ℝ ∞ (fun x=>b (P (a.symm x))) _
   apply b.contDiff.comp_contDiffOn
   apply fw.comp a.symm.contDiff.contDiffOn
   intro x hx
   exact (gauge1005_source a b P x).mp hx
 · change ContDiffOn ℝ ∞ (fun x=>a (P.symm (b.symm x))) _
   apply a.contDiff.comp_contDiffOn
   apply bw.comp b.symm.contDiff.contDiffOn
   intro x hx
   exact (gauge1005_target a b P x).mp hx
#print axioms gauge1005_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1005
