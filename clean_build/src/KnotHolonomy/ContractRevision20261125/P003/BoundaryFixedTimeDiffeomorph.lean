import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndFullChart

/-! A genuine time-preserving local diffeomorphism restricts to a genuine
three-dimensional local diffeomorphism on each original end-time slice.
The inverse and both open domains are literal restrictions of the original
four-dimensional map and inverse. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryFixedTimeDiffeomorph
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open BoundaryNativeEndFullChart

def inclusion (t : Completion.PositiveTime) (x : Source) : fullEndSource := (x,t)

theorem inclusion_smooth (t : Completion.PositiveTime) :
    ContMDiff sourceModel fullEndModel ∞ (inclusion t) := contMDiff_id.prodMk contMDiff_const

variable (F : PartialDiffeomorph fullEndModel fullEndModel fullEndSource fullEndSource ∞)

def source (t : Completion.PositiveTime) : Set Source := inclusion t ⁻¹' F.source
def target (t : Completion.PositiveTime) : Set Source := inclusion t ⁻¹' F.target
def forward (t : Completion.PositiveTime) (x : Source) : Source := (F (inclusion t x)).1
def inverse (t : Completion.PositiveTime) (x : Source) : Source := (F.symm (inclusion t x)).1

variable (hTime : ∀ p ∈ F.source, (F p).2 = p.2)
include hTime

theorem inverse_time {p : fullEndSource} (hp : p ∈ F.target) : (F.symm p).2 = p.2 := by
  have h := hTime (F.symm p) (F.map_target hp)
  exact h.symm.trans (congrArg Prod.snd (F.toPartialEquiv.right_inv hp))

theorem forward_inclusion (t : Completion.PositiveTime) {x : Source}
    (hx : x ∈ source F t) : inclusion t (forward F t x) = F (inclusion t x) := by
  apply Prod.ext
  · rfl
  · exact (hTime (inclusion t x) hx).symm

theorem inverse_inclusion (t : Completion.PositiveTime) {x : Source}
    (hx : x ∈ target F t) : inclusion t (inverse F t x) = F.symm (inclusion t x) := by
  apply Prod.ext
  · rfl
  · exact (inverse_time F hTime hx).symm

theorem forward_mem (t : Completion.PositiveTime) {x : Source}
    (hx : x ∈ source F t) : forward F t x ∈ target F t := by
  change inclusion t (forward F t x) ∈ F.target
  rw [forward_inclusion F hTime t hx]
  exact F.map_source hx

theorem inverse_mem (t : Completion.PositiveTime) {x : Source}
    (hx : x ∈ target F t) : inverse F t x ∈ source F t := by
  change inclusion t (inverse F t x) ∈ F.source
  rw [inverse_inclusion F hTime t hx]
  exact F.map_target hx

theorem leftInverse (t : Completion.PositiveTime) {x : Source}
    (hx : x ∈ source F t) : inverse F t (forward F t x) = x := by
  change (F.symm (inclusion t (forward F t x))).1 = x
  rw [forward_inclusion F hTime t hx]
  exact congrArg Prod.fst (F.toPartialEquiv.left_inv hx)

theorem rightInverse (t : Completion.PositiveTime) {x : Source}
    (hx : x ∈ target F t) : forward F t (inverse F t x) = x := by
  change (F (inclusion t (inverse F t x))).1 = x
  rw [inverse_inclusion F hTime t hx]
  exact congrArg Prod.fst (F.toPartialEquiv.right_inv hx)

omit hTime in theorem forward_smooth (t : Completion.PositiveTime) :
    ContMDiffOn sourceModel sourceModel ∞ (forward F t) (source F t) :=
  contMDiff_fst.comp_contMDiffOn
    (F.contMDiffOn.comp (inclusion_smooth t).contMDiffOn (fun _ hx => hx))

omit hTime in theorem inverse_smooth (t : Completion.PositiveTime) :
    ContMDiffOn sourceModel sourceModel ∞ (inverse F t) (target F t) :=
  contMDiff_fst.comp_contMDiffOn
    (F.symm.contMDiffOn.comp (inclusion_smooth t).contMDiffOn (fun _ hx => hx))

def slice (t : Completion.PositiveTime) :
    PartialDiffeomorph sourceModel sourceModel Source Source ∞ where
  toPartialEquiv :=
    { toFun := forward F t
      invFun := inverse F t
      source := source F t
      target := target F t
      map_source' := fun _ hx => forward_mem F hTime t hx
      map_target' := fun _ hx => inverse_mem F hTime t hx
      left_inv' := fun _ hx => leftInverse F hTime t hx
      right_inv' := fun _ hx => rightInverse F hTime t hx }
  open_source := F.open_source.preimage (inclusion_smooth t).continuous
  open_target := F.open_target.preimage (inclusion_smooth t).continuous
  contMDiffOn_toFun := forward_smooth F t
  contMDiffOn_invFun := inverse_smooth F t

@[simp] theorem slice_apply (t : Completion.PositiveTime) (x : Source) :
    slice F hTime t x = (F (x,t)).1 := rfl

@[simp] theorem slice_symm_apply (t : Completion.PositiveTime) (x : Source) :
    (slice F hTime t).symm x = (F.symm (x,t)).1 := rfl

@[simp] theorem slice_source (t : Completion.PositiveTime) :
    (slice F hTime t).source = {x | (x,t) ∈ F.source} := rfl

@[simp] theorem slice_target (t : Completion.PositiveTime) :
    (slice F hTime t).target = {x | (x,t) ∈ F.target} := rfl

#print axioms slice

end KnotHolonomy.ContractRevision20261125.P003.BoundaryFixedTimeDiffeomorph
