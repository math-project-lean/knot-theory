import Coordinate990Partial
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry991
open GC03
/-- The inverse derivative is derived from the actual two-sided smooth partial homeomorphism. -/
theorem coordinate991_derivative_inverse (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
 (fw:ContDiffOn ℝ ∞ P P.source) (bw:ContDiffOn ℝ ∞ P.symm P.target)
 (x:Coord 4) (hx:x∈P.source) :
 (fderiv ℝ P.symm (P x)).comp (fderiv ℝ P x)=ContinuousLinearMap.id ℝ (Coord 4) ∧
 (fderiv ℝ P x).comp (fderiv ℝ P.symm (P x))=ContinuousLinearMap.id ℝ (Coord 4) :=by
 have df:DifferentiableAt ℝ P x:=(fw.contDiffAt (P.open_source.mem_nhds hx)).differentiableAt (by simp)
 have db:DifferentiableAt ℝ P.symm (P x):=
   (bw.contDiffAt (P.open_target.mem_nhds (P.map_source hx))).differentiableAt (by simp)
 have lg:(P.symm ∘ P)=ᶠ[𝓝 x] id:=P.eventually_left_inverse hx
 have rg:(P ∘ P.symm)=ᶠ[𝓝 (P x)] id:=P.eventually_right_inverse (P.map_source hx)
 have left:=lg.fderiv_eq (𝕜:=ℝ)
 have right:=rg.fderiv_eq (𝕜:=ℝ)
 rw [fderiv_comp x db df,fderiv_id] at left
 have df':DifferentiableAt ℝ P (P.symm (P x)):=by rwa [P.left_inv hx]
 rw [fderiv_comp (P x) df' db,P.left_inv hx,fderiv_id] at right
 exact ⟨left,right⟩


theorem positive991_inverse (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (fw:ContDiffOn ℝ ∞ P P.source) (bw:ContDiffOn ℝ ∞ P.symm P.target)
    (pos:∀u∈P.source,0<(fderiv ℝ P u).det):
    ∀y∈P.target,0<(fderiv ℝ P.symm y).det := by
  intro y hy
  have h:=(coordinate991_derivative_inverse P fw bw (P.symm y) (P.map_target hy)).1
  rw [P.right_inv hy] at h
  have det:=congrArg (fun A:Coord 4→L[ℝ]Coord 4=>A.det) h
  change LinearMap.det ((fderiv ℝ P.symm y).toLinearMap.comp (fderiv ℝ P (P.symm y)).toLinearMap) = _ at det
  rw [LinearMap.det_comp] at det
  have hd:(ContinuousLinearMap.id ℝ (Coord 4)).det=1:=LinearMap.det_id
  rw [hd] at det
  have hp:=pos (P.symm y) (P.map_target hy)
  by_contra bad
  have hn:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt bad) (le_of_lt hp)
  rw [det] at hn
  norm_num at hn
#print axioms positive991_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry991
