import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06EvaluateChosenSignedWitness
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.defProp false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] {F : Set Z} {g : Bool → C(V 4,Z)}
private theorem uniformBy {W K : Type} (key : W → K) (valid : K → Prop) (kv : ∀ w,valid (key w))
    (fit : W → Prop) (unit change : K → Prop) {done : W → Prop}
    (resolve : ∀ w,unit (key w) → change (key w) → done w)
    (window : ∃ w,fit w) (u : ∀ s,valid s → unit s) (c : ∀ s,valid s → change s) :
    ∃ w,fit w ∧ done w := attachToChosenWindow window (fun w => resolve w (u _ (kv _)) (c _ (kv _)))
def rayUnit (g : Bool → C(V 4,Z)) (β : ℤ) (e : Z → OpenPartialHomeomorph Z (V 4)) (s : ℝ) : Prop :=
  let q := g true (normalAxis s)
  ∃ (hg : MapsTo (g true) wall {q}ᶜ) (hq : q ∈ (e q).source),
    physicalChartToZero 4 (e q) q hq (integralRelativeHomologyMap 4 (g true) hg (β • wallCubeClass)) = literalFourClass
def rayChange (g : Bool → C(V 4,Z)) (a : Z → OpenPartialHomeomorph Z (V 4)) (ac : ∀ q,q ∈ (a q).source)
    (e : Z → OpenPartialHomeomorph Z (V 4)) (s : ℝ) : Prop :=
  let q := g true (normalAxis s)
  ∀ he : q ∈ (e q).source,physicalChartToZero 4 (e q) q he = physicalChartToZero 4 (a q) q (ac q)
def uniformWindowNormalization (a : Z → OpenPartialHomeomorph Z (V 4)) (ac : ∀ q,q ∈ (a q).source)
    (z : supportH 4 F) (pos : positiveReadback 4 (trueFourPointOrientation a ac) z)
    (β : ℤ) (e : Z → OpenPartialHomeomorph Z (V 4)) (OK : Set Z → Prop)
    := uniformBy (fun W : SignedCutWitness F g => W.s) (fun s => s ∈ Ioo (-1:ℝ) 1) (fun W => W.phase)
      (fun W => OK W.T) (rayUnit g β e) (rayChange g a ac e)
      (fun W => certifyFromWindowEvaluation a ac z pos β W (e W.point))
#print axioms uniformWindowNormalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
