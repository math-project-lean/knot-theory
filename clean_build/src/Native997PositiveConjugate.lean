import Incoming995AlignedPositiveV2
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry997
open GC03 GG02.Reentry983
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem native997_frame_target (e:Coord 4≃L[ℝ]Model 4) (P:OpenPartialHomeomorph (Coord 4) (Coord 4)) (x:Model 4):
 x∈(native950FrameConjugate e P).target ↔ e.symm x∈P.target :=by
 simp [native950FrameConjugate]

theorem native997_conjugate_smooth (e:Coord 4≃L[ℝ]Model 4) (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
 (fw:ContDiffOn ℝ ∞ P P.source) (bw:ContDiffOn ℝ ∞ P.symm P.target):
 ContDiffOn ℝ ∞ (native950FrameConjugate e P) (native950FrameConjugate e P).source ∧
 ContDiffOn ℝ ∞ (native950FrameConjugate e P).symm (native950FrameConjugate e P).target :=by
 constructor
 · change ContDiffOn ℝ ∞ (fun x=>e (P (e.symm x))) _
   apply e.contDiff.comp_contDiffOn
   apply fw.comp e.symm.contDiff.contDiffOn
   intro x hx
   exact (native950_frame_source e P x).mp hx
 · change ContDiffOn ℝ ∞ (fun x=>e (P.symm (e.symm x))) _
   apply e.contDiff.comp_contDiffOn
   apply bw.comp e.symm.contDiff.contDiffOn
   intro x hx
   exact (native997_frame_target e P x).mp hx

theorem native997_conjugate_positive (e:Coord 4≃L[ℝ]Model 4) (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
 (fw:ContDiffOn ℝ ∞ P P.source) (bw:ContDiffOn ℝ ∞ P.symm P.target)
 (pos:∀u∈P.source,0<(fderiv ℝ P u).det):
 (∀u∈(native950FrameConjugate e P).source,0<(fderiv ℝ (native950FrameConjugate e P) u).det) ∧
 (∀v∈(native950FrameConjugate e P).target,0<(fderiv ℝ (native950FrameConjugate e P).symm v).det) :=by
 have sm:=native997_conjugate_smooth e P fw bw
 have forward:∀u∈(native950FrameConjugate e P).source,0<(fderiv ℝ (native950FrameConjugate e P) u).det:=by
   intro u hu
   obtain ⟨v,rfl⟩:=e.surjective u
   have hv:= (native950_frame_source e P (e v)).mp hu
   rw [e.symm_apply_apply] at hv
   change 0<(fderiv ℝ (fun x=>e (P (e.symm x))) (e v)).det
   rw [native950_frame_conjugate_det e P v ((fw.contDiffAt (P.open_source.mem_nhds hv)).differentiableAt (by simp))]
   exact pos v hv
 exact ⟨forward,GG02.Reentry985.positive985_inverse _ sm.1 sm.2 forward⟩
#print axioms native997_conjugate_smooth
#print axioms native997_conjugate_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry997
