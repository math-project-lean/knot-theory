import P029BoundaryIntegration
import P029GlobalForget
import P029PairConnecting

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open Function CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Boundary
open SC01 SC20Actual P022Homological P029Compatibility P029Global
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance : ∀q,AddCommGroup (OmegaF x d n hn q) := filledGroups x d n hn
local instance : ∀q,Module ℂ (OmegaF x d n hn q) := filledMods x d n hn
local instance : ∀q,AddCommGroup (OmegaB x d n hn q) := boundaryGroups x d n hn
local instance : ∀q,Module ℂ (OmegaB x d n hn q) := boundaryMods x d n hn
local instance : ∀q,AddCommGroup (Erel x d n hn q) := relativeGroups x d n hn
local instance : ∀q,Module ℂ (Erel x d n hn q) := relativeMods x d n hn

/-- The actual connecting map of the unchanged native smooth boundary pair. -/
def connecting (q : ℕ) : BoundaryCohomology x d n hn q →ₗ[ℂ]
    RelativeCohomology x d n hn (q+1) :=
  P029PairConnecting.connecting (filledSmoothBoundaryPair x d n hn) q

theorem connecting_mk_of_lift (q : ℕ) (b : Cycles (differential x d n hn) q)
    (a : (AD06.absoluteAdmissible x d n hn).X q ⟶ complexCoeff)
    (ha : restriction x d n hn q a=b.val)
    (r : Cycles (relativeDifferential x d n hn) (q+1))
    (hr : relativeForgetCochain x d n hn (q+1) r.val=absoluteDifferential x d n hn q a) :
    connecting x d n hn q ((Boundaries (differential x d n hn) (differential_square x d n hn) q).mkQ b)=
      (Boundaries (relativeDifferential x d n hn) (relativeDifferential_sq x d n hn) (q+1)).mkQ r :=
  P029PairConnecting.connecting_mk_of_lift (filledSmoothBoundaryPair x d n hn) q b a ha r hr

/-- An actual filled extension of a closed boundary form differentiates to
the original trace-kernel relative complex, with its original differential. -/
def extensionDerivative (q : ℕ) (b : Cycles (dBoundary x d n hn) q)
    (a : OmegaF x d n hn q) (ha : tangentialTrace x d n hn q a=b.val) :
    Cycles (dRel x d n hn) (q+1) := by
  let r : Erel x d n hn (q+1) := ⟨dFilled x d n hn q a,by
    change tangentialTrace x d n hn (q+1) (dFilled x d n hn q a)=0
    have h := LinearMap.congr_fun (trace_chain x d n hn q) a
    change dBoundary x d n hn q (tangentialTrace x d n hn q a)=
      tangentialTrace x d n hn (q+1) (dFilled x d n hn q a) at h
    rw [←h,ha]
    exact b.property⟩
  refine ⟨r,?_⟩
  apply Subtype.ext
  change dFilled x d n hn (q+1) (dFilled x d n hn q a)=0
  exact LinearMap.congr_fun (dFilled_sq x d n hn q) a

@[simp] theorem extensionDerivative_val (q : ℕ) (b : Cycles (dBoundary x d n hn) q)
    (a : OmegaF x d n hn q) (ha : tangentialTrace x d n hn q a=b.val) :
    (extensionDerivative x d n hn q b a ha).val.val=dFilled x d n hn q a := rfl

/-- Concrete connecting compatibility: every genuine filled extension gives
the literal class of its exterior derivative in the unchanged Erel quotient. -/
theorem connecting_integrated_extension (q : ℕ) (b : Cycles (dBoundary x d n hn) q)
    (a : OmegaF x d n hn q) (ha : tangentialTrace x d n hn q a=b.val) :
    connecting x d n hn q (integrationH x d n hn q
      ((Boundaries (dBoundary x d n hn) (dBoundary_sq x d n hn) q).mkQ b)) =
    relativeIntegrationH x d n hn (q+1)
      ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) (q+1)).mkQ
        (extensionDerivative x d n hn q b a ha)) := by
  let bc : Cycles (differential x d n hn) q :=
    cycleMap (dBoundary x d n hn) (differential x d n hn)
      (integralLinear x d n hn) (integral_chain x d n hn) q b
  let rc : Cycles (relativeDifferential x d n hn) (q+1) :=
    cycleMap (dRel x d n hn) (relativeDifferential x d n hn)
      (relativeIntegralLinear x d n hn) (P029Global.relative_chain x d n hn) (q+1)
      (extensionDerivative x d n hn q b a ha)
  have hb : restriction x d n hn q (absoluteIntegralLinear x d n hn q a)=bc.val := by
    change restriction x d n hn q (absoluteIntegralLinear x d n hn q a)=integralLinear x d n hn q b.val
    rw [←integral_trace,ha]
  have hr : relativeForgetCochain x d n hn (q+1) rc.val=
      absoluteDifferential x d n hn q (absoluteIntegralLinear x d n hn q a) := by
    change relativeForgetCochain x d n hn (q+1)
      (relativeIntegralLinear x d n hn (q+1) (extensionDerivative x d n hn q b a ha).val)=_
    rw [relativeIntegration_forget,extensionDerivative_val]
    exact (LinearMap.congr_fun (P029Global.absolute_chain x d n hn q) a).symm
  exact connecting_mk_of_lift x d n hn q bc (absoluteIntegralLinear x d n hn q a) hb rc hr

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Boundary
