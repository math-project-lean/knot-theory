import P043RotationRetainedArrows
import P043RotationOrdinary

/-! The unchanged original native tensor determines its fields on all
retained normal and ordinary charts. All four native arrow cases are
derived from the original core, including the full normal axes. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNoncap
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P026Ordinary P026NoncapBundle

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

def ordered (i : Index x d n S) (z : E4) : NativeOrdered 4 r AdjointModel :=
  match i with
  | .inl ⟨p,a⟩ => P043RotationRetained.ordered x d n S p a R s z
  | .inr ⟨q,a⟩ => P043RotationOrdinary.ordered x d n S R s q a z

theorem ordered_add (t : OriginalCore S r R) :
    ordered x d n S R (s+t) = ordered x d n S R s + ordered x d n S R t := by
  funext i z
  rcases i with ⟨p,a⟩ | ⟨q,a⟩
  · exact congrFun (P043RotationRetained.ordered_add x d n S p a R s t) z
  · exact congrFun (P043RotationOrdinary.ordered_add x d n S R s q a t) z

theorem ordered_smul (c : ℝ) :
    ordered x d n S R (c • s) = c • ordered x d n S R s := by
  funext i z
  rcases i with ⟨p,a⟩ | ⟨q,a⟩
  · exact congrFun (P043RotationRetained.ordered_smul x d n S p a R c s) z
  · exact congrFun (P043RotationOrdinary.ordered_smul x d n S R s q a c) z

variable {hn : 0<n} {β : ℝ}

theorem ordinary_retained_covariant
    {q : capAttachmentOriginalPiece x d S.completion}
    {b : (retained949RegularChart x d n S q).domain}
    {p : Completion.Surface d.disk} {a : retained949Domain x d n S p}
    (A : P026GG28OrdinaryRetained.FixedArrow x d n S hn β q b p a)
    (z : E4) (hz : z ∈ A.base.source) (v : Fin r → E4) :
    P043RotationRetained.ordered x d n S p a R s (A.base z)
        (fun j => fderiv ℝ A.base z (v j)) =
      A.transition z (P043RotationOrdinary.ordered x d n S R s q b z v) := by
  have hA := (A.smooth.contDiffAt (A.base.open_source.mem_nhds hz)).differentiableAt
    (by simp)
  have hInv := (A.smooth_inverse.contDiffAt
    (A.base.open_target.mem_nhds (A.base.map_source hz))).differentiableAt (by simp)
  have hi : (fderiv ℝ A.base.symm (A.base z)).comp (fderiv ℝ A.base z) =
      ContinuousLinearMap.id ℝ E4 := by
    have heq : (A.base.symm ∘ A.base) =ᶠ[𝓝 z] id := by
      filter_upwards [A.base.open_source.mem_nhds hz] with y hy
      exact A.base.left_inv hy
    have he := heq.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp z hInv hA,fderiv_id] at he
    exact he
  have hv : (fun j => fderiv ℝ A.base.symm (A.base z)
      (fderiv ℝ A.base z (v j))) = v := by
    funext j
    exact congrArg (fun L : E4 →L[ℝ] E4 => L (v j)) hi
  have h := P043RotationOrdinary.retained_ordinary_covariant x d n S R s q b
    A.reversed (A.base z) (A.base.map_source hz) (fun j => fderiv ℝ A.base z (v j))
  change P043RotationOrdinary.ordered x d n S R s q b (A.base.symm (A.base z))
      (fun j => fderiv ℝ A.base.symm (A.base z) (fderiv ℝ A.base z (v j))) =
    A.reversed.transition (A.base z)
      (P043RotationRetained.ordered x d n S p a R s (A.base z)
        (fun j => fderiv ℝ A.base z (v j))) at h
  rw [A.base.left_inv hz,hv] at h
  apply (A.reversed.transition (A.base z)).injective
  change A.reversed.transition (A.base z)
      (P043RotationRetained.ordered x d n S p a R s (A.base z)
        (fun j => fderiv ℝ A.base z (v j))) =
    A.reversed.transition (A.base z) ((A.reversed.transition (A.base z)).symm
      (P043RotationOrdinary.ordered x d n S R s q b z v))
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact h.symm

theorem ordered_covariant {i j : Index x d n S}
    (A : Arrow x d n S hn β i j) (z : E4) (hz : z ∈ A.base.source)
    (v : Fin r → E4) :
    ordered x d n S R s j (A.base z) (fun k => fderiv ℝ A.base z (v k)) =
      A.transition z (ordered x d n S R s i z v) := by
  rcases i with ⟨p,a⟩ | ⟨q,a⟩ <;> rcases j with ⟨p',b⟩ | ⟨q',b⟩
  · exact P043RotationRetainedArrows.ordered_covariant A.rrArrow R A.smooth_inverse s z hz v
  · exact P043RotationOrdinary.retained_ordinary_covariant x d n S R s q' b A.roArrow z hz v
  · exact ordinary_retained_covariant x d n S R s A.orArrow z hz v
  · exact P043RotationOrdinary.ordinary_covariant x d n S R s q a A.ooArrow z hz v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNoncap
