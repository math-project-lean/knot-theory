import P026TrivialityOriginalProjection
import P026TrivialityAttachment

/-! Pull the genuinely constructed core projection section back through
the original ambient retraction when the actual projection is constant
along its original attached ends. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261029.ActualSurfaceCoreDecomposition

variable {M Z : Type*} [TopologicalSpace M] [TopologicalSpace Z]

theorem attach_constant_end_factor (A : Set M) (P : Attach M A → Z)
    (h : ∀ (b : A) (t : EndTime),
      P (endMap A (b,t)) = P (endMap A (b,endTimeZero)))
    (q : Attach M A) : P q = P (core A (originalAttachRetraction A q)) := by
  refine Quotient.inductionOn q ?_
  intro q
  cases q with
  | inl a => rfl
  | inr b =>
    change P (endMap A (b.1,b.2)) = P (core A b.1.val)
    rw [core_eq_end_zero]
    exact h b.1 b.2

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable {K : Representative} (d : ImmersedDisk K)
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- A continuous nonzero section of the same ambient projection follows
from its literal special-block values on the original exceptional spheres
and whole ends; the original ambient space and end attachment are unchanged. -/
theorem ambientProjection_nonzero (P : C(Ambient d,W →L[𝕜] W))
    (hP : ∀ q w, P q (P q w) = P q w)
    (c : W →L[𝕜] W)
    (hex : ∀ (y : ActualDoublePoint d) (s : BlowupSphere),
      P (ambientCore d (globalExceptionalMap d y s)) = c)
    (hends : ∀ (b : AmbientBoundary d) (t : EndTime),
      P (endMap (AmbientBoundary d) (b,t)) = c)
    (v : W) (hfixed : c v = v) (hv : v ≠ 0) :
    ∃ w : C(Ambient d,W), ∀ q, P q (w q) = w q ∧ w q ≠ 0 := by
  let Q : C(GlobalBlowup d,W →L[𝕜] W) :=
    P.comp (originalCoreMap (AmbientBoundary d))
  have hi : ∀ s : UnitS3, Q (innerBoundary d s).val = c := by
    intro s
    change P (core (AmbientBoundary d) (innerBoundary d s).val) = c
    rw [core_eq_end_zero]
    exact hends (innerBoundary d s) endTimeZero
  obtain ⟨w,hw⟩ := originalProjection_nonzero d Q
    (fun q a => hP (ambientCore d q) a) c hex hi v hfixed hv
  let u : C(Ambient d,W) := w.comp (originalCoreRetraction (AmbientBoundary d))
  refine ⟨u,fun q => ?_⟩
  have hf := attach_constant_end_factor (AmbientBoundary d) P
    (fun b t => (hends b t).trans (hends b endTimeZero).symm) q
  have h := hw (originalAttachRetraction (AmbientBoundary d) q)
  change P (core (AmbientBoundary d) (originalAttachRetraction (AmbientBoundary d) q))
    (w (originalAttachRetraction (AmbientBoundary d) q)) =
    w (originalAttachRetraction (AmbientBoundary d) q) ∧
    w (originalAttachRetraction (AmbientBoundary d) q) ≠ 0 at h
  rw [← hf] at h
  exact h

#print axioms ambientProjection_nonzero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
