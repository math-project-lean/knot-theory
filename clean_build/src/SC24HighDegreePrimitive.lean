import P029GlobalComparison
import SC28ComplexPairingRelativeCup

universe uRaw36

/-! Actual admissible primitives above the geometric dimension. The
unchanged P029 comparison returns an original form and a correction. The
form vanishes on the original four-dimensional tangent fibers, leaving
that correction as a primitive on the original cochain complex. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC01 SC20Actual SC22
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (OmegaF x d n hn k) := filledGroups x d n hn
local instance : ∀ k, Module ℂ (OmegaF x d n hn k) := filledMods x d n hn
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

theorem filledForm_high_zero (k : ℕ) (hk : 4 < k) (a : OmegaF x d n hn k) : a = 0 := by
  apply Subtype.ext
  funext p
  exact finiteForm_degree_vanish (E := KnotHolonomy.Dots.SharedGeometry.E4)
    (by simpa [KnotHolonomy.Dots.SharedGeometry.E4, finrank_euclideanSpace_fin] using hk) _

include raw

theorem absolute_high_primitive_exists (k : ℕ) (hk : 4 < k+1)
    (c : Cochain (actualSmoothSingular x d n hn) (k+1))
    (hc : cochainD (actualSmoothSingular x d n hn) (k+1) c = 0) :
    ∃ H : Cochain (actualSmoothSingular x d n hn) k,
      cochainD (actualSmoothSingular x d n hn) k H = c := by
  obtain ⟨a,H,ha,hH⟩ := (P029Global.absolute_comparison x d n hn raw).lift_succ k c hc
  have ha0 : a = 0 := filledForm_high_zero x d n hn (k+1) hk a
  change c - absoluteIntegration x d n hn (k+1) a =
    cochainD (actualSmoothSingular x d n hn) k H at hH
  refine ⟨H, ?_⟩
  rw [ha0, absoluteIntegration_zero, sub_zero] at hH
  exact hH.symm

def absoluteHighPrimitive (k : ℕ) (hk : 4 < k+1)
    (c : Cochain (actualSmoothSingular x d n hn) (k+1))
    (hc : cochainD (actualSmoothSingular x d n hn) (k+1) c = 0) :
    Cochain (actualSmoothSingular x d n hn) k :=
  Classical.choose (absolute_high_primitive_exists x d n hn raw k hk c hc)

theorem absoluteHighPrimitive_boundary (k : ℕ) (hk : 4 < k+1)
    (c : Cochain (actualSmoothSingular x d n hn) (k+1))
    (hc : cochainD (actualSmoothSingular x d n hn) (k+1) c = 0) :
    cochainD (actualSmoothSingular x d n hn) k
      (absoluteHighPrimitive x d n hn raw k hk c hc) = c :=
  Classical.choose_spec (absolute_high_primitive_exists x d n hn raw k hk c hc)

theorem relative_high_primitive_exists (k : ℕ) (hk : 4 < k+1)
    (c : RelativeCochain (filledSmoothBoundaryPair x d n hn) (k+1))
    (hc : relativeCochainD (filledSmoothBoundaryPair x d n hn) (k+1) c = 0) :
    ∃ H : RelativeCochain (filledSmoothBoundaryPair x d n hn) k,
      relativeCochainD (filledSmoothBoundaryPair x d n hn) k H = c := by
  obtain ⟨a,H,ha,hH⟩ := (P029Global.relative_comparison x d n hn raw).lift_succ k c hc
  have ha0 : a = 0 := Subtype.ext (filledForm_high_zero x d n hn (k+1) hk a.val)
  change c - relativeIntegration x d n hn (k+1) a =
    relativeCochainD (filledSmoothBoundaryPair x d n hn) k H at hH
  refine ⟨H, ?_⟩
  rw [ha0, relativeIntegration_zero, sub_zero] at hH
  exact hH.symm

def relativeHighPrimitive (k : ℕ) (hk : 4 < k+1)
    (c : RelativeCochain (filledSmoothBoundaryPair x d n hn) (k+1))
    (hc : relativeCochainD (filledSmoothBoundaryPair x d n hn) (k+1) c = 0) :
    RelativeCochain (filledSmoothBoundaryPair x d n hn) k :=
  Classical.choose (relative_high_primitive_exists x d n hn raw k hk c hc)

theorem relativeHighPrimitive_boundary (k : ℕ) (hk : 4 < k+1)
    (c : RelativeCochain (filledSmoothBoundaryPair x d n hn) (k+1))
    (hc : relativeCochainD (filledSmoothBoundaryPair x d n hn) (k+1) c = 0) :
    relativeCochainD (filledSmoothBoundaryPair x d n hn) k
      (relativeHighPrimitive x d n hn raw k hk c hc) = c :=
  Classical.choose_spec (relative_high_primitive_exists x d n hn raw k hk c hc)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
