import Native998Arrow
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
universe u v w
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {ι:Type v} {M:Type w} {domain:ι→Set E} {projection:ι→E→M}

theorem native950_det_comp (A B:E→L[ℝ]E) : (A.comp B).det=A.det*B.det:=LinearMap.det_comp _ _
theorem native950_det_id : (ContinuousLinearMap.id ℝ E).det=1:=LinearMap.det_id

namespace Native950Arrow
def identity (op:∀i,IsOpen (domain i)) (i:ι) : Native950Arrow domain projection where
 sourceChart:=i
 targetChart:=i
 map:=OpenPartialHomeomorph.ofSet (domain i) (op i)
 source_subset:=Subset.rfl
 target_subset:=Subset.rfl
 smooth:=contDiffOn_id
 smooth_inverse:=contDiffOn_id
 projection_eq:=by intro x _;rfl
 orientation:=by
  intro x _
  change 0<(fderiv ℝ id x).det
  rw [fderiv_id,native950_det_id]
  norm_num

def inverse (a:Native950Arrow domain projection) : Native950Arrow domain projection where
 sourceChart:=a.targetChart
 targetChart:=a.sourceChart
 map:=a.map.symm
 source_subset:=a.target_subset
 target_subset:=a.source_subset
 smooth:=a.smooth_inverse
 smooth_inverse:=a.smooth
 projection_eq:=by
  intro y hy
  exact (a.projection_eq (a.map.symm y) (a.map.map_target hy)).symm.trans
    (congrArg (projection a.targetChart) (a.map.right_inv hy))
 orientation:=by
  intro y hy
  have h:=native950_derivative_inverse a.map a.smooth a.smooth_inverse
    (a.map.symm y) (a.map.map_target hy)
  rw [a.map.right_inv hy] at h
  have det:=congrArg (fun A:E→L[ℝ]E=>A.det) h.1
  rw [native950_det_comp,native950_det_id] at det
  have pos:=a.orientation (a.map.symm y) (a.map.map_target hy)
  by_contra neg
  have bad:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt neg) (le_of_lt pos)
  rw [det] at bad
  norm_num at bad

theorem inverse_involutive (a:Native950Arrow domain projection) : a.inverse.inverse=a:=by
 cases a
 rfl

def compose (a b:Native950Arrow domain projection) (h:a.targetChart=b.sourceChart) :
 Native950Arrow domain projection where
 sourceChart:=a.sourceChart
 targetChart:=b.targetChart
 map:=a.map.trans b.map
 source_subset:=fun _ hx=>a.source_subset hx.1
 target_subset:=fun _ hy=>b.target_subset hy.1
 smooth:=by
  apply b.smooth.comp (a.smooth.mono (fun _ hx=>hx.1))
  exact fun _ hx=>hx.2
 smooth_inverse:=by
  apply a.smooth_inverse.comp (b.smooth_inverse.mono (fun _ hy=>hy.1))
  exact fun _ hy=>hy.2
 projection_eq:=by
  intro x hx
  change projection b.targetChart (b.map (a.map x))=projection a.sourceChart x
  rw [b.projection_eq (a.map x) hx.2,←h]
  exact a.projection_eq x hx.1
 orientation:=by
  intro x hx
  have da:DifferentiableAt ℝ a.map x:=
    (a.smooth.contDiffAt (a.map.open_source.mem_nhds hx.1)).differentiableAt (by simp)
  have db:DifferentiableAt ℝ b.map (a.map x):=
    (b.smooth.contDiffAt (b.map.open_source.mem_nhds hx.2)).differentiableAt (by simp)
  change 0<(fderiv ℝ (b.map ∘ a.map) x).det
  rw [fderiv_comp x db da,native950_det_comp]
  exact mul_pos (b.orientation (a.map x) hx.2) (a.orientation x hx.1)
end Native950Arrow
#print axioms Native950Arrow.identity
#print axioms Native950Arrow.inverse
#print axioms Native950Arrow.inverse_involutive
#print axioms Native950Arrow.compose
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
