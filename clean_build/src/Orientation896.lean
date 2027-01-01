import Registered890FourLawV2
import Coordinate891Tangent
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03

theorem orientation896_dense_positive (A R:Set (Coord 4)) (f:Coord 4→ℝ)
    (sub:R⊆A) (dense:A⊆closure R) (cont:ContinuousOn f A)
    (nz:∀y∈A,f y≠0) (pos:∀y∈R,0<f y) : ∀y∈A,0<f y :=by
  intro y hy
  have h : f y∈closure (Ici (0:ℝ)) :=
    ((cont y hy).mono sub).mem_closure (dense hy) (fun z hz=>le_of_lt (pos z hz))
  rw [isClosed_Ici.closure_eq] at h
  exact lt_of_le_of_ne h (Ne.symm (nz y hy))

theorem coordinate896_det_continuous
    (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (A:Set (Coord 4)) (oa:IsOpen A) (fw:ContDiffOn ℝ ∞ P A) :
    ContinuousOn (fun y=>(fderiv ℝ P y).det) A :=by
  exact ContinuousLinearMap.continuous_det.comp_continuousOn
    (fw.continuousOn_fderiv_of_isOpen oa (by simp))

theorem coordinate896_det_inverse
    (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (A:Set (Coord 4)) (oa:IsOpen A) (sub:A⊆P.source)
    (fw:ContDiffOn ℝ ∞ P A) (bw:ContDiffOn ℝ ∞ P.symm (P '' A))
    (y:Coord 4) (hy:y∈A) :
    (fderiv ℝ P.symm (P y)).det * (fderiv ℝ P y).det=1 :=by
  have h:= (coordinate891_individual_derivative_inverse P A oa sub fw bw y hy).1
  have hh:=congrArg (fun L:Coord 4→L[ℝ]Coord 4=>L.det) h
  change LinearMap.det ((fderiv ℝ P.symm (P y)).toLinearMap.comp
    (fderiv ℝ P y).toLinearMap)=LinearMap.det LinearMap.id at hh
  simpa only [LinearMap.det_comp,LinearMap.det_id] using hh

theorem coordinate896_orientation_closure
    (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (A R:Set (Coord 4)) (oa:IsOpen A) (sub:A⊆P.source)
    (fw:ContDiffOn ℝ ∞ P A) (bw:ContDiffOn ℝ ∞ P.symm (P '' A))
    (rsub:R⊆A) (dense:A⊆closure R)
    (positive:∀y∈R,0<(fderiv ℝ P y).det) :
    ∀y∈A,0<(fderiv ℝ P y).det ∧ 0<(fderiv ℝ P.symm (P y)).det :=by
  have nz : ∀y∈A,(fderiv ℝ P y).det≠0 :=by
    intro y hy hz
    have h:=coordinate896_det_inverse P A oa sub fw bw y hy
    rw [hz,mul_zero] at h
    exact zero_ne_one h
  have pos:=orientation896_dense_positive A R (fun y=>(fderiv ℝ P y).det)
    rsub dense (coordinate896_det_continuous P A oa fw) nz positive
  intro y hy
  refine ⟨pos y hy,?_⟩
  have h:=coordinate896_det_inverse P A oa sub fw bw y hy
  have hp:0<(fderiv ℝ P.symm (P y)).det*(fderiv ℝ P y).det:=by rw [h]; norm_num
  exact (mul_pos_iff.mp hp).elim (fun hh=>hh.1)
    (fun hh=>False.elim ((not_lt_of_ge (le_of_lt (pos y hy))) hh.2))
#print axioms orientation896_dense_positive
#print axioms coordinate896_det_continuous
#print axioms coordinate896_det_inverse
#print axioms coordinate896_orientation_closure
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
