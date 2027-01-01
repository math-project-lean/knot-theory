import Coordinate880DataV2
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03

theorem coordinate891_individual_derivative_inverse
    (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (A:Set (Coord 4)) (oa:IsOpen A) (sub:A⊆P.source)
    (fw:ContDiffOn ℝ ∞ P A) (bw:ContDiffOn ℝ ∞ P.symm (P '' A))
    (a:Coord 4) (ha:a∈A):
    (fderiv ℝ P.symm (P a)).comp (fderiv ℝ P a)=ContinuousLinearMap.id ℝ (Coord 4) ∧
    (fderiv ℝ P a).comp (fderiv ℝ P.symm (P a))=ContinuousLinearMap.id ℝ (Coord 4) :=by
  have oi:IsOpen (P '' A):=P.isOpen_image_of_subset_source oa sub
  have df:DifferentiableAt ℝ P a := (fw.contDiffAt (oa.mem_nhds ha)).differentiableAt (by simp)
  have db:DifferentiableAt ℝ P.symm (P a) :=
    (bw.contDiffAt (oi.mem_nhds ⟨a,ha,rfl⟩)).differentiableAt (by simp)
  have left:(P.symm∘P)=ᶠ[𝓝 a] id:=P.eventually_left_inverse (sub ha)
  have right:(P∘P.symm)=ᶠ[𝓝 (P a)] id:=P.eventually_right_inverse (P.map_source (sub ha))
  have h1:=left.fderiv_eq (𝕜:=ℝ)
  have h2:=right.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp a db df,fderiv_id] at h1
  have df':DifferentiableAt ℝ P (P.symm (P a)):=by rwa [P.left_inv (sub ha)]
  rw [fderiv_comp (P a) df' db,P.left_inv (sub ha),fderiv_id] at h2
  exact ⟨h1,h2⟩
#print axioms coordinate891_individual_derivative_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
