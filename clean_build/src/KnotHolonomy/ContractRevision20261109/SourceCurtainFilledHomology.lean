import KnotHolonomy.ContractRevision20261109.SourceCurtainFilledHomotopy
import KnotHolonomy.ContractRevision20261109.SourceActualCapHigherHomology

/-! Actual H2 vanishing and the two original physical H1 generators in the
whole-curtain filled neighborhood. This uses the constructed SAME V retraction.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Limits AlgebraicTopology
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceCurtainFilledHomology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceHomology
open SourceEndpointContracts SourceActualCapNormalCharts
open SourceCurtainFilledOpenCover SourceCurtainFilledHomotopy
open SourceActualCapHomology SourceActualCapHigherHomology
open SourceGraphHigherHomology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

include hn in theorem curtainFilled_homologyTwo_isZero
    {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C) :
    IsZero (homology R (curtainFilledNeighborhood x d n) 2) :=
  ((curtainFilledSurfaceEquiv x d n hn).singularHomologyIso R 2).isZero_iff.mpr
    (sourceSurface_homologyTwo_isZero R x)

def curtainFilledH1ToSurface :
    H1Q (curtainFilledNeighborhood x d n) ≃ₗ[ℚ] H1Q (CapSurface x) :=
  homotopyEquivH1LinearEquiv (curtainFilledSurfaceEquiv x d n hn)

def curtainFilledH1Coordinates :
    H1Q (curtainFilledNeighborhood x d n) ≃ₗ[ℚ] (Fin 2→ℚ) :=
  (curtainFilledH1ToSurface x d n hn).trans (sourceSurfaceH1Coordinates x)

def curtainFilledH1Basis : Module.Basis (Fin 2) ℚ (H1Q (curtainFilledNeighborhood x d n)) :=
  (sourceSurfaceH1Basis x).map (curtainFilledH1ToSurface x d n hn).symm

theorem curtainFilledH1ToSurface_actual_map (a : H1Q (curtainFilledNeighborhood x d n)) :
    curtainFilledH1ToSurface x d n hn a=
      (H1Functor.map (TopCat.ofHom (curtainFilledRetraction x d n))).hom a := rfl

theorem curtainFilledH1Basis_actual_axis (j : Fin 2) :
    curtainFilledH1Basis x d n hn j=
      (H1Functor.map (TopCat.ofHom (curtainAxisInNeighborhood x d n hn))).hom
        (sourceSurfaceH1Basis x j) := rfl

include hn in theorem curtainFilledH1_finiteDimensional : FiniteDimensional ℚ (H1Q (curtainFilledNeighborhood x d n)) :=
  (curtainFilledH1Coordinates x d n hn).symm.finiteDimensional

include hn in theorem curtainFilledH1_finrank : Module.finrank ℚ (H1Q (curtainFilledNeighborhood x d n))=2 := by
  rw [(curtainFilledH1Coordinates x d n hn).finrank_eq]
  simp

#print axioms curtainFilled_homologyTwo_isZero
#print axioms curtainFilledH1Basis_actual_axis
end KnotHolonomy.ContractRevision20261109.SourceCurtainFilledHomology
