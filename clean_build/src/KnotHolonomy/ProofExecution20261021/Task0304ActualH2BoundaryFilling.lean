import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Actual H2 kernel gives a literal filling of the SAME actual 2-cycle.
The coefficient is still rationalCoefficient = ModuleCat.of Q (ULift Q),
and actualChains is the unchanged actual singular-chain-complex functor.
The cycle is inserted into Mathlib's canonical cycles object and its class
is the canonical cycles-to-homology projection. No alternative quotient or
chain model is introduced. This file supplies only the conditional algebraic
bridge: no W, whole-boundary identification, relative fundamental class,
comparison with the chosen c, or fixed Gauss data is supplied here. -/
noncomputable section
open CategoryTheory AlgebraicTopology
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualH2BoundaryFilling

/-- Degree-two homology of exactly the original singular chain functor. -/
abbrev actualH2Functor : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) 2

private theorem degree_two_prev : (ComplexShape.down ℕ).prev 2 = 3 :=
  (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl)

private theorem degree_two_next : (ComplexShape.down ℕ).next 2 = 1 :=
  (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)

/-- Insert the literal closed c into the actual canonical degree-two cycles.
The only isomorphism here chooses the explicit 3 -> 2 -> 1 indices in the
same HomologicalComplex; it changes neither chains nor coefficients. -/
def actualCycle2 (X : Type u) [TopologicalSpace X]
    (c : (actualChains X).X 2) (hc : ((actualChains X).d 2 1).hom c = 0) :
    (actualChains X).cycles 2 :=
  ((actualChains X).cyclesIsoSc' 3 2 1 degree_two_prev degree_two_next).inv.hom
    (((actualChains X).sc' 3 2 1).cyclesMk c hc)

/-- The canonical cycle constructed above is literally the supplied c. -/
theorem actualCycle2_inclusion (X : Type u) [TopologicalSpace X]
    (c : (actualChains X).X 2) (hc : ((actualChains X).d 2 1).hom c = 0) :
    ((actualChains X).iCycles 2).hom (actualCycle2 X c hc) = c := by
  let q := ((actualChains X).sc' 3 2 1).cyclesMk c hc
  have h := congrArg
    (fun f : ((actualChains X).sc' 3 2 1).cycles ⟶ (actualChains X).X 2 => f.hom q)
    ((actualChains X).cyclesIsoSc'_inv_iCycles 3 2 1 degree_two_prev degree_two_next)
  calc
    ((actualChains X).iCycles 2).hom (actualCycle2 X c hc) =
        (((actualChains X).sc' 3 2 1).iCycles).hom q := h
    _ = c := ((actualChains X).sc' 3 2 1).i_cyclesMk c hc

/-- The actual H2 class of the literal supplied closed chain, using canonical pi. -/
def actualH2Class (X : Type u) [TopologicalSpace X]
    (c : (actualChains X).X 2) (hc : ((actualChains X).d 2 1).hom c = 0) :
    actualH2Functor.obj (TopCat.of X) :=
  ((actualChains X).homologyπ 2).hom (actualCycle2 X c hc)

/-- An actual H2-kernel hypothesis produces a degree-three chain in the SAME W
whose actual differential is the actual pushforward of the SAME supplied c.
There is no new geometric assumption hidden in the conclusion. -/
theorem actual_h2_kernel_same_cycle_filling :
    ∀ (Sigma W : Type u) [TopologicalSpace Sigma] [TopologicalSpace W]
      (b : C(Sigma,W)) (c : (actualChains Sigma).X 2)
      (hc : ((actualChains Sigma).d 2 1).hom c = 0),
      (actualH2Functor.map (TopCat.ofHom b)).hom (actualH2Class Sigma c hc) = 0 →
      let F := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
        (TopCat.ofHom b)
      ∃ d : (actualChains W).X 3,
        (F.f 2).hom c = ((actualChains W).d 3 2).hom d := by
  intro Sigma W _ _ b c hc hH2
  let F := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
    (TopCat.ofHom b)
  let z := actualCycle2 Sigma c hc
  have hz : (HomologicalComplex.homologyMap F 2).hom
      (((actualChains Sigma).homologyπ 2).hom z) = 0 := hH2
  have hi : ((actualChains Sigma).iCycles 2).hom z = c :=
    actualCycle2_inclusion Sigma c hc
  let phi := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ)
    (ComplexShape.down ℕ) 2).map F
  have h := congrArg
    (fun f : (actualChains Sigma).cycles 2 ⟶ (actualChains W).opcycles 2 => f.hom z)
    (ShortComplex.π_homologyMap_ι phi)
  change ((actualChains W).homologyι 2).hom
      ((HomologicalComplex.homologyMap F 2).hom
        (((actualChains Sigma).homologyπ 2).hom z)) =
    ((actualChains W).pOpcycles 2).hom
      ((F.f 2).hom (((actualChains Sigma).iCycles 2).hom z)) at h
  rw [hz, map_zero, hi] at h
  have hp : ((actualChains W).pOpcycles 2).hom ((F.f 2).hom c) = 0 := h.symm
  have he := congrArg
    (fun f : (actualChains W).X 2 ⟶ ((actualChains W).sc' 3 2 1).opcycles =>
      f.hom ((F.f 2).hom c))
    ((actualChains W).pOpcycles_opcyclesIsoSc'_hom 3 2 1
      degree_two_prev degree_two_next)
  change ((actualChains W).opcyclesIsoSc' 3 2 1
      degree_two_prev degree_two_next).hom.hom
      (((actualChains W).pOpcycles 2).hom ((F.f 2).hom c)) =
    (((actualChains W).sc' 3 2 1).pOpcycles).hom ((F.f 2).hom c) at he
  rw [hp, map_zero] at he
  obtain ⟨d, hd⟩ :=
    (((actualChains W).sc' 3 2 1).moduleCat_pOpcycles_eq_zero_iff
      ((F.f 2).hom c)).mp he.symm
  exact ⟨d, hd.symm⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualH2BoundaryFilling
