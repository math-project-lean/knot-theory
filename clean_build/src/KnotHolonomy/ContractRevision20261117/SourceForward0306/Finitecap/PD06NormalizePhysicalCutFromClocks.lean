import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06UniformSignedWindowRead
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.defProp false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 GC01 GC02
variable {X : Type} [TopologicalSpace X] (D : Set X) [T2Space (GC01.Double D)]
def normalizePhysicalCutFromClocks (p : D) (f : C(V 3,D)) (zero : f 0=p) (G : C(V 4,X))
    (bot : ∀ y,y 3= -1 → G y=(f (tangentialProjection y)).val)
    (chart : OpenPartialHomeomorph (GC01.Double D) (Raw3 × ℝ)) (u : Raw3) (ε r : ℝ) (he : 0<ε) (hr : 0<r)
    (collar : ∀ y,G y ∈ D ↔ inwardTime ε y=0)
    (clock : ∀ y,capShellMaps D G true y ∈ chart.source ∧ chart (capShellMaps D G true y) = (u+r • tanCube (tangentialProjection y),inwardTime ε y))
    (a : GC01.Double D → OpenPartialHomeomorph (GC01.Double D) (V 4)) (ac : ∀ q,q ∈ (a q).source)
    (z : supportH 4 (range (inclusion D true))) (pos : positiveReadback 4 (trueFourPointOrientation a ac) z)
    (β : ℤ) (e : GC01.Double D → OpenPartialHomeomorph (GC01.Double D) (V 4))
    (cmp : ∀ q ∈ chart.source,∀ h : q ∈ (e q).source,physicalChartToZero 4 (e q) q h = physicalChartToZero 4 (a q) q (ac q)) :=
  let g := capShellMaps D G
  let okay := fun T : Set (GC01.Double D) => p.val ∈ interior ((inclusion D true) ⁻¹' T)
  fun stars unit =>
    let geom := geometricCutForPhysicalSeam D p f zero G bot chart u ε r he hr collar (fun y => (clock y).2) stars
    let windows := chooseSignedCut (range (inclusion D true)) g okay geom
    uniformWindowNormalization (g:=g) a ac z pos β e okay windows unit
      (fun s _ h => cmp _ (clock (normalAxis s)).1 h)
#print axioms normalizePhysicalCutFromClocks
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
