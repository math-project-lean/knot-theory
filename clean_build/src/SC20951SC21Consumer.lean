import SC20951PD12Consumer
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20951
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC20Actual
variable (D : SC20Data) (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
/-- SC21 input: actual Q-linear complex-valued cochains on the canonical
smooth boundary quotient, with its unscaled alternating-face differential. -/
abbrev SC21RelativeCochain (k : ℕ) := RelativeCochain (D.carrier x d n hn).smoothRelative k

def SC21d (k : ℕ) (a : SC21RelativeCochain D x d n hn k) :
    SC21RelativeCochain D x d n hn (k+1) :=
  relativeCochainD _ k a

theorem SC21d_sq (k : ℕ) (a : SC21RelativeCochain D x d n hn k) :
    SC21d D x d n hn (k+1) (SC21d D x d n hn k a) = 0 :=
  relativeCochainD_sq _ k a

theorem SC21_relative_forget (k : ℕ) (a : SC21RelativeCochain D x d n hn k) :
    relativeForget _ (k+1) (SC21d D x d n hn k a) =
      cochainD _ k (relativeForget _ k a) :=
  relativeForget_d _ k a

theorem SC21_original_carrier : (D.carrier x d n hn).smoothRelative =
    filledSmoothBoundaryPair x d n hn := by rw [D.actualCarrier]; rfl
/-- Concrete actual constructor, not an alias/check-only downstream. -/
theorem actual_SC21d_sq (k : ℕ) (a : SC21RelativeCochain SC20.actual x d n hn k) :
    SC21d SC20.actual x d n hn (k+1) (SC21d SC20.actual x d n hn k a) = 0 :=
  SC21d_sq SC20.actual x d n hn k a
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20951
