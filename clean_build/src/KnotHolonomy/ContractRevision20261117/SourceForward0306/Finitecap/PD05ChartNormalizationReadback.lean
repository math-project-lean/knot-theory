import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05SignedCoordinatePointNaturality
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04NormalizedAllPointSupportClass
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05

theorem globalHomeo_localMap (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] (g : X ≃ₜ Y) (p : X)
    (hp : p ∈ g.toOpenPartialHomeomorph.source) :
    (integralLocalHomologyOpenPartialHomeomorphIso n g.toOpenPartialHomeomorph p hp).hom.hom =
      integralRelativeHomologyMap n (g : C(X,Y))
        (show MapsTo g ({p}ᶜ) ({g p}ᶜ) from fun _ hx h => hx (g.injective h)) := by
  let J := integralLocalHomologyNeighborhoodIso n p univ isOpen_univ (mem_univ p)
  have hs : (univ : Set X) ⊆ g.toOpenPartialHomeomorph.source := by
    intro _ _
    trivial
  have chart := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n
    g.toOpenPartialHomeomorph p univ isOpen_univ (mem_univ p) hs
  let gm : C(X,Y) := g
  have maps : MapsTo gm ({p}ᶜ) ({g p}ᶜ) := fun _ hx h => hx (g.injective h)
  have eq := integralRelativeHomologyMap_comp n (singularSubspaceInclusion (univ : Set X)) gm
    (neighborhoodPointComplement_mapsTo p univ (mem_univ p)) maps
  apply LinearMap.ext
  intro a
  obtain ⟨b,hb⟩ := J.toLinearEquiv.surjective a
  change J.hom.hom b = a at hb
  rw [←hb]
  exact (LinearMap.congr_fun chart b).trans (LinearMap.congr_fun eq b)

variable {X E : Type} [TopologicalSpace X] [T1Space X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
open PD04

private theorem pairMap_congr_apply {a : E} (n : ℕ) {g h : C(E,E)}
    (eq : g = h) (hg : MapsTo g ({a}ᶜ) ({(0:E)}ᶜ)) (hh : MapsTo h ({a}ᶜ) ({(0:E)}ᶜ))
    (b : integralLocalHomology n a) :
    integralRelativeHomologyMap n g hg b = integralRelativeHomologyMap n h hh b := by
  subst h
  rfl

theorem physicalChartToZero_readback (n : ℕ) (e : OpenPartialHomeomorph X E) (p : X)
    (hp : p ∈ e.source) (x : integralLocalHomology n p) :
    physicalChartToZero n e p hp x =
      shiftZ n (e p) 0 ((integralLocalHomologyOpenPartialHomeomorphIso n e p hp).hom.hom x) := by
  let g := Homeomorph.subRight (e p)
  have hg : e p ∈ g.toOpenPartialHomeomorph.source := trivial
  have map := integralLocalHomologyOpenPartialHomeomorphIso_trans n e g.toOpenPartialHomeomorph p hp hg
  let a := (integralLocalHomologyOpenPartialHomeomorphIso n e p hp).hom.hom x
  have castg : g (e p) = 0 := sub_self _
  have gZ : MapsTo g ({e p}ᶜ) ({(0:E)}ᶜ) := fun _ hx h => hx (g.injective (h.trans castg.symm))
  have gEq : (g : C(E,E)) = (shift (e p) 0 : C(E,E)) := by
    apply ContinuousMap.ext
    intro y
    change y - e p = y + (0 - e p)
    simp [sub_eq_add_neg]
  calc
    _ = (castLocal n castg) ((integralLocalHomologyOpenPartialHomeomorphIso n g.toOpenPartialHomeomorph (e p) hg).hom.hom a) :=
      congrArg (castLocal n castg) (congrArg (fun I => I.hom.hom x) map)
    _ = integralRelativeHomologyMap n (g : C(E,E)) gZ a := by
      rw [globalHomeo_localMap n g (e p) hg]
      exact local_targetPoint_cast _ _ _ castg _ _ a
    _ = _ := pairMap_congr_apply n gEq gZ (shift_avoids (e p) 0) a

#print axioms globalHomeo_localMap
#print axioms physicalChartToZero_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
