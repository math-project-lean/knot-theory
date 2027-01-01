import P032TE01Surface
import P032TE06Kronecker

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE03.OriginalSurface
open KnotHolonomy.Topology.SingularLoopClass

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

/-- A cycle of the single retained positive surface class and a dual cocycle.
The homology class is supplied by TE01; the dual normalization does not define it. -/
structure OriginalSurfaceDualCycle where
  cycle : (chainComplexQ Σ₀).cycles 2
  omega : RationalFunctional Σ₀ 2
  class_eq : (chainComplexQ Σ₀).homologyπ 2 cycle =
    TE01.surfaceFundamentalClass x d n S
  omega_closed : OriginalRationalCocycle Σ₀ 2 omega
  omega_one : omega ((chainComplexQ Σ₀).iCycles 2 cycle) = 1

def actualSurfaceDualCycle : OriginalSurfaceDualCycle x d n S :=
  Classical.choice (by
    obtain ⟨z,a,hz,ha,one⟩ := original_positive_class_evaluating_cocycle Σ₀ 2
      (TE01.surfaceFundamentalClass x d n S)
      (TE01.surfaceFundamentalClass_ne_zero x d n S)
    exact ⟨⟨z,a,hz,ha,one⟩⟩)

abbrev surfaceRepresentative : (chainComplexQ Σ₀).X 2 :=
  (chainComplexQ Σ₀).iCycles 2 (actualSurfaceDualCycle x d n S).cycle

abbrev surfaceOmega : RationalFunctional Σ₀ 2 :=
  (actualSurfaceDualCycle x d n S).omega

theorem surfaceRepresentative_closed :
    (chainComplexQ Σ₀).d 2 1 (surfaceRepresentative x d n S) = 0 :=
  originalCycle_boundary_zero Σ₀ 2 1 _

theorem surfaceOmega_same_class :
    originalKronecker Σ₀ 2 (surfaceOmega x d n S)
      (actualSurfaceDualCycle x d n S).omega_closed
      (TE01.surfaceFundamentalClass x d n S) = 1 := by
  rw [← (actualSurfaceDualCycle x d n S).class_eq,
    originalKronecker_homologyπ]
  exact (actualSurfaceDualCycle x d n S).omega_one

/-- Literal signed shuffle of two representatives of that same surface class. -/
def surfaceSquareChain : (chainComplexQ (SurfaceProduct x d n S)).X 4 :=
  original22ShuffleCycleChain Σ₀ Σ₀
    (surfaceRepresentative x d n S) (surfaceRepresentative x d n S)

theorem surfaceSquareChain_closed :
    (chainComplexQ (SurfaceProduct x d n S)).d 4 3 (surfaceSquareChain x d n S) = 0 :=
  original22Shuffle_is_cycle Σ₀ Σ₀ _ _
    (surfaceRepresentative_closed x d n S) (surfaceRepresentative_closed x d n S)

def surfaceSquareCycle : (chainComplexQ (SurfaceProduct x d n S)).cycles 4 :=
  originalCycleOfClosed _ 4 (surfaceSquareChain x d n S) (surfaceSquareChain_closed x d n S)

def surfaceSquareClass : OriginalAbsoluteHomology (SurfaceProduct x d n S) 4 :=
  (chainComplexQ (SurfaceProduct x d n S)).homologyπ 4 (surfaceSquareCycle x d n S)

def surfaceOmegaSquare : RationalFunctional (SurfaceProduct x d n S) 4 :=
  originalCrossAWFunctional Σ₀ Σ₀ 2 2 (actualAWChainMap Σ₀ Σ₀)
    (surfaceOmega x d n S) (surfaceOmega x d n S)

theorem surfaceOmegaSquare_closed :
    OriginalRationalCocycle (SurfaceProduct x d n S) 4 (surfaceOmegaSquare x d n S) :=
  originalCrossAWFunctional_is_cocycle Σ₀ Σ₀ 2 2 _ _ _
    (actualSurfaceDualCycle x d n S).omega_closed
    (actualSurfaceDualCycle x d n S).omega_closed

theorem surfaceOmegaSquare_chain_eval :
    surfaceOmegaSquare x d n S (surfaceSquareChain x d n S) = 1 := by
  have h := originalCrossAWFunctional_shuffle Σ₀ Σ₀ 2 2
    (surfaceOmega x d n S) (surfaceOmega x d n S)
    (surfaceRepresentative x d n S) (surfaceRepresentative x d n S)
  rw [originalFactorProjected_on_cycle Σ₀ 1 _
    (actualSurfaceDualCycle x d n S).omega_closed _
    (surfaceRepresentative_closed x d n S)] at h
  change surfaceOmegaSquare x d n S (surfaceSquareChain x d n S) =
    surfaceOmega x d n S (surfaceRepresentative x d n S) *
      surfaceOmega x d n S (surfaceRepresentative x d n S) at h
  rw [(actualSurfaceDualCycle x d n S).omega_one, one_mul] at h
  exact h

theorem surfaceOmegaSquare_class_eval :
    originalKronecker (SurfaceProduct x d n S) 4 (surfaceOmegaSquare x d n S)
      (surfaceOmegaSquare_closed x d n S) (surfaceSquareClass x d n S) = 1 := by
  rw [surfaceSquareClass, surfaceSquareCycle, originalKronecker_cycle]
  exact surfaceOmegaSquare_chain_eval x d n S

theorem surfaceSquareClass_ne_zero : surfaceSquareClass x d n S ≠ 0 := by
  intro h
  have e := surfaceOmegaSquare_class_eval x d n S
  rw [h, map_zero] at e
  exact zero_ne_one e

#print axioms actualSurfaceDualCycle
#print axioms surfaceOmega_same_class
#print axioms surfaceOmegaSquare_class_eval
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
