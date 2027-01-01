import Registered896DenseV2
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03
/-- Jacobian calibrated by the source and target oriented volume densities. -/
def calibrated904 (P:Coord 4→Coord 4) (wS wT:Coord 4→ℝ) (y:Coord 4):ℝ :=
  wT (P y) * (fderiv ℝ P y).det / wS y

theorem calibrated904_continuous
    (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (A:Set (Coord 4)) (oa:IsOpen A) (sub:A⊆P.source)
    (fw:ContDiffOn ℝ ∞ P A) (wS wT:Coord 4→ℝ)
    (cs:ContinuousOn wS A) (ct:ContinuousOn wT (P '' A))
    (ns:∀y∈A,wS y≠0) : ContinuousOn (calibrated904 P wS wT) A :=by
  exact ((ct.comp (P.continuousOn.mono sub) (fun y hy=>⟨y,hy,rfl⟩)).mul
    (coordinate896_det_continuous P A oa fw)).div cs ns

theorem calibrated904_reciprocal
    (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (A:Set (Coord 4)) (oa:IsOpen A) (sub:A⊆P.source)
    (fw:ContDiffOn ℝ ∞ P A) (bw:ContDiffOn ℝ ∞ P.symm (P '' A))
    (wS wT:Coord 4→ℝ) (ns:∀y∈A,wS y≠0) (nt:∀y∈P '' A,wT y≠0)
    (y:Coord 4) (hy:y∈A) :
    calibrated904 P.symm wT wS (P y) * calibrated904 P wS wT y=1 :=by
  have det:=coordinate896_det_inverse P A oa sub fw bw y hy
  have hs:=ns y hy
  have ht:=nt (P y) ⟨y,hy,rfl⟩
  unfold calibrated904
  rw [P.left_inv (sub hy)]
  field_simp
  nlinarith [det]

theorem calibrated904_positive_closure
    (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (A R:Set (Coord 4)) (oa:IsOpen A) (sub:A⊆P.source)
    (fw:ContDiffOn ℝ ∞ P A) (bw:ContDiffOn ℝ ∞ P.symm (P '' A))
    (wS wT:Coord 4→ℝ)
    (cs:ContinuousOn wS A) (ct:ContinuousOn wT (P '' A))
    (ns:∀y∈A,wS y≠0) (nt:∀y∈P '' A,wT y≠0)
    (rsub:R⊆A) (dense:A⊆closure R)
    (positive:∀y∈R,0<calibrated904 P wS wT y) :
    ∀y∈A,0<calibrated904 P wS wT y ∧
      calibrated904 P.symm wT wS (P y)=(calibrated904 P wS wT y)⁻¹ ∧
      0<calibrated904 P.symm wT wS (P y) :=by
  have nz:∀y∈A,calibrated904 P wS wT y≠0:=by
    intro y hy hz
    have h:=calibrated904_reciprocal P A oa sub fw bw wS wT ns nt y hy
    rw [hz,mul_zero] at h
    exact zero_ne_one h
  have pos:=orientation896_dense_positive A R (calibrated904 P wS wT) rsub dense
    (calibrated904_continuous P A oa sub fw wS wT cs ct ns) nz positive
  intro y hy
  have h:=calibrated904_reciprocal P A oa sub fw bw wS wT ns nt y hy
  have eq:calibrated904 P.symm wT wS (P y)=(calibrated904 P wS wT y)⁻¹ :=by
    apply mul_right_cancel₀ (nz y hy)
    rw [h,inv_mul_cancel₀ (nz y hy)]
  exact ⟨pos y hy,eq,eq.symm ▸ inv_pos.mpr (pos y hy)⟩
#print axioms calibrated904_continuous
#print axioms calibrated904_reciprocal
#print axioms calibrated904_positive_closure
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
