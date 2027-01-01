import TE06OriginalShuffleFlipLinear
import TE06OriginalExternalCocycle

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE03.OriginalSurface
open KnotHolonomy.Topology.SingularLoopClass

def originalDiagonal (X : TopCat.{0}) : X ⟶ actualProduct X X :=
  TopCat.ofHom ⟨fun x => (x,x), continuous_id.prodMk continuous_id⟩

theorem originalDiagonal_comp_flip (X : TopCat.{0}) :
    originalDiagonal X ≫ originalFactorFlip X X = originalDiagonal X := by
  apply ConcreteCategory.hom_ext
  intro x
  rfl

def originalRationalPull {X Y : TopCat.{0}} (f : X ⟶ Y) (m : ℕ)
    (a : RationalFunctional Y m) : RationalFunctional X m :=
  a.comp ((originalChainPush f).f m).hom

def originalRationalDelta (X : TopCat.{0}) (m : ℕ)
    (a : RationalFunctional X m) : RationalFunctional X (m+1) :=
  a.comp ((chainComplexQ X).d (m+1) m).hom

theorem originalRationalPull_delta {X Y : TopCat.{0}} (f : X ⟶ Y) (m : ℕ)
    (a : RationalFunctional Y m) :
    originalRationalPull f (m+1) (originalRationalDelta Y m a) =
      originalRationalDelta X m (originalRationalPull f m a) := by
  apply LinearMap.ext
  intro z
  change a ((chainComplexQ Y).d (m+1) m ((originalChainPush f).f (m+1) z)) =
    a ((originalChainPush f).f m ((chainComplexQ X).d (m+1) m z))
  exact congrArg (fun F : (chainComplexQ X).X (m+1) ⟶ (chainComplexQ Y).X m =>
    a (F z)) ((originalChainPush f).comm (m+1) m)

def originalAWCupFunctional (X : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional X q) :
    RationalFunctional X (p+q) :=
  originalRationalPull (originalDiagonal X) (p+q)
    (originalCrossAWFunctional X X p q (actualAWChainMap X X) a b)

theorem originalAWCup_is_cocycle (X : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional X q)
    (ha : OriginalRationalCocycle X p a) (hb : OriginalRationalCocycle X q b) :
    OriginalRationalCocycle X (p+q) (originalAWCupFunctional X p q a b) := by
  let F := originalChainPush (originalDiagonal X)
  let A := originalCrossAWFunctional X X p q (actualAWChainMap X X) a b
  have hA : OriginalRationalCocycle (actualProduct X X) (p+q) A :=
    originalCrossAWFunctional_is_cocycle X X p q (actualAWChainMap X X) a b ha hb
  intro z
  have h := congrArg (fun f : (chainComplexQ X).X (p+q+1) ⟶
    (chainComplexQ (actualProduct X X)).X (p+q) => f z) (F.comm (p+q+1) (p+q))
  change (chainComplexQ (actualProduct X X)).d (p+q+1) (p+q) (F.f (p+q+1) z) =
    F.f (p+q) ((chainComplexQ X).d (p+q+1) (p+q) z) at h
  change A (F.f (p+q) ((chainComplexQ X).d (p+q+1) (p+q) z)) = 0
  rw [← h]
  exact hA _

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

theorem actual_original_diagonal_preserves_boundaries (m : ℕ)
    (a : RationalFunctional (SurfaceProduct x d n S) m) :
    originalRationalPull (originalDiagonal Σ₀) (m+1) (originalRationalDelta (SurfaceProduct x d n S) m a) =
      originalRationalDelta Σ₀ m (originalRationalPull (originalDiagonal Σ₀) m a) :=
  originalRationalPull_delta (originalDiagonal Σ₀) m a

#print axioms originalDiagonal_comp_flip
#print axioms originalRationalPull_delta
#print axioms originalAWCup_is_cocycle
#print axioms actual_original_diagonal_preserves_boundaries

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
