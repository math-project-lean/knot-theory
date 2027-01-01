import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PhysicalCapDoubleFamily
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PhysicalOriginalSigmaFamily
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
/-- Original cofinal orientation family. Each concrete family below produces
the true finite stages around arbitrary compact supports; the comparison
uses a smaller stage in the intersection, not pointwise uniqueness on K. -/
structure PD06Data : Prop where
  capAndClosedDouble : ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n),
    PD06.PhysicalCapAndDouble x d n hn
  originalClosedSurface : ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega),
    Geometry.GP03.OriginalSurfaceFamily x d n S
  commonRefinement : ∀ {X : Type} [TopologicalSpace X] {n : ℕ} {F : Set X} {o : ∀ p : X,PD05.supportH n ({p}:Set X)}
    {K L : Set X},IsCompact K → ∀ kl : K ⊆ L,∀ (C : PD06.SignedHullAt n F o K) (D : PD06.SignedHullAt n F o L),
      PD06.CofinalSignedHulls n F o → C.restrict = PD05.supportRestriction n kl D.restrict
namespace PD06
theorem actual : PD06Data.{u} :=
  ⟨actual_physicalCapAndDouble,Geometry.GP03.actual_originalSurfaceFamily,fun k kl C D co => C.compare k kl D co⟩
#print axioms actual
end PD06
end KnotHolonomy.ContractRevision20261117.SourceForward0306
