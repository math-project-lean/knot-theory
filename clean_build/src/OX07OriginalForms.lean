import SC24NativeProductAdmissibility
import SC24TopWedge

/-! The scalar native carrier for the original OX07 receiving statement.
Coefficients live on the original native chart domains and satisfy the
actual deck and chart-arrow pullback equations. There is no identification
with smooth forms on the ordinary coarse manifold. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
open Set
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07

variable {M : Type} [TopologicalSpace M] (N : NativeAtlasData M)

/-- Complex coefficients of full-native untwisted invariant scalar forms.
The real carrier below is the literal real-valued subspace. -/
structure InvariantForm (k : ℕ) where
  coefficient : N.Chart → N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ
  smooth : ∀ i, ContDiffOn ℝ ∞ (coefficient i) (N.domain i)
  deck_invariant : ∀ i (g : ZMod (N.order i)) z, z ∈ N.domain i →
    (coefficient i (N.deck i g z)).compContinuousLinearMap
      (N.deckDerivative i g z).toContinuousLinearMap = coefficient i z
  arrow_invariant : ∀ a z, z ∈ N.arrowDomain a →
    (coefficient (N.targetChart a) (N.arrow a z)).compContinuousLinearMap
      (N.derivative a z).toContinuousLinearMap = coefficient (N.sourceChart a) z

def Closed {k : ℕ} (a : InvariantForm N k) : Prop :=
  ∀ i z, z ∈ N.domain i → extDerivWithin (a.coefficient i) (N.domain i) z = 0

def IsReal {k : ℕ} (a : InvariantForm N k) : Prop :=
  ∀ i z, z ∈ N.domain i → ∀ v : Fin k → N.Model, (a.coefficient i z v).im = 0

abbrev RealInvariantForm (k : ℕ) := {a : InvariantForm N k // IsReal N a}

def topWedgeForm (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val)) : InvariantForm N 4 where
  coefficient i z := SC24.topWedge p (a.coefficient i z) (b.coefficient i z)
  smooth i := SC24.topWedge_smooth p _ _ (a.smooth i) (b.smooth i)
  deck_invariant i g z hz :=
    (SC24.topWedge_comp p _ _ _).trans
      (congrArg₂ (SC24.topWedge p) (a.deck_invariant i g z hz) (b.deck_invariant i g z hz))
  arrow_invariant u z hz :=
    (SC24.topWedge_comp p _ _ _).trans
      (congrArg₂ (SC24.topWedge p) (a.arrow_invariant u z hz) (b.arrow_invariant u z hz))

theorem topWedgeForm_coefficient (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val)) (i : N.Chart) (z : N.Model) :
    (topWedgeForm N p a b).coefficient i z =
      SC24.topWedge p (a.coefficient i z) (b.coefficient i z) := rfl

theorem topWedgeForm_closed (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val)) (ha : Closed N a) (hb : Closed N b) :
    Closed N (topWedgeForm N p a b) := by
  intro i z hz
  exact SC24.topWedge_closed p (a.coefficient i) (b.coefficient i) (N.domain i) z
    (a.smooth i) (b.smooth i) hz ((N.domain_open i).uniqueDiffOn z hz)
    (ha i z hz) (hb i z hz)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
