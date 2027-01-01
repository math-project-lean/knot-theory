import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ReadGlobalCapOnSignedCube
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06SignedStarInsideOriginalCube
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 GC01 GC02 DG01.RationalCap
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
theorem geometricCutForPhysicalSeam {X : Type} [TopologicalSpace X] (D : Set X) [T2Space (GC01.Double D)]
    (p : D) (f : C(V 3,D)) (zero : f 0=p) (G : C(V 4,X))
    (bot : ∀ y,y 3= -1 → G y=(f (tangentialProjection y)).val)
    (chart : GC01.Double D → Raw3 × ℝ) (u : Raw3) (ε r : ℝ) (he : 0<ε) (hr : 0<r)
    (collar : ∀ y,G y ∈ D ↔ inwardTime ε y=0)
    (clock : ∀ y,chart (inclusion D true (G y)) = (u + r • tanCube (tangentialProjection y),inwardTime ε y))
    (stars : ∀ O : Set (GC01.Double D),inclusion D true p.val ∈ O → IsOpen O →
      ∃ T : Set (GC01.Double D),IsCompact T ∧ T ⊆ range (inclusion D true) ∧ T ⊆ O ∧
       (∃ W : Set (GC01.Double D),IsOpen W ∧ inclusion D true p.val ∈ W ∧ W ∩ range (inclusion D true) ⊆ T) ∧
        ∀ t : T, Injective (supportRestriction 4 (singleton_subset_iff.mpr t.property))) :
    let g := capShellMaps D G
    ∃ (T : Set (GC01.Double D)) (cf : T ⊆ range (inclusion D true)) (glue : ∀ y,y 3= -1 → g true y=g false y)
      (av : shellSet g ⊆ Tᶜ), IsCompact T ∧ p.val ∈ interior ((inclusion D true) ⁻¹' T) ∧
      ∃ s : ℝ,s ∈ Ioo (-1:ℝ) 1 ∧ let q := g true (normalAxis s)
        ∃ qt : q ∈ T,(∀ y,g false y ≠ q) ∧ Injective (supportRestriction 4 (singleton_subset_iff.mpr qt)) := by
  let g := capShellMaps D G
  have bottom : G (normalAxis (-1)) = p.val := by rw [bot _ rfl,normalAxis_zeroTan,zero]
  have miss := physicalShell_avoids_boundaryPoint D p f zero G bot chart u hr he clock
  obtain ⟨T,tc,cf,av,inside,s,hs,qt,qn,inj⟩ := chosenStarOnTrueCube D G p ε he bottom collar miss stars
  have glue (y : V 4) (hy : y 3= -1) : g true y = g false y :=
    (inclusion_eq_iff D true false _ _).mpr ⟨rfl,Or.inr ((bot y hy) ▸ (f _).property)⟩
  exact ⟨T,cf,glue,av,tc,inside,s,hs,qt,fun y eq => qn ⟨G y,eq⟩,inj⟩
#print axioms geometricCutForPhysicalSeam
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
