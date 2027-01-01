import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ChartNormalizationReadback
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05
variable {U X E : Type} [TopologicalSpace U] [TopologicalSpace X] [T1Space X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def physicalChartReadMap (e : OpenPartialHomeomorph X E) (g : C(U,X)) (sub : ∀ y,g y ∈ e.source) (q : X) : C(U,E) :=
  (shift (e q) 0 : C(E,E)).comp ⟨fun y => e (g y),e.continuousOn.comp_continuous g.continuous sub⟩
theorem physicalChartReadMap_pt (e : OpenPartialHomeomorph X E) (g : C(U,X)) (sub : ∀ y,g y ∈ e.source) (q : X) (y : U) :
    physicalChartReadMap e g sub q y = e (g y) - e q := by change e (g y) + (0-e q) = e (g y)-e q; abel
theorem physicalRead_avoids (e : OpenPartialHomeomorph X E) (g : C(U,X)) (sub : ∀ y,g y ∈ e.source) (q : X)
    (hq : q ∈ e.source) {A : Set U} (avoid : MapsTo g A {q}ᶜ) : MapsTo (physicalChartReadMap e g sub q) A {(0:E)}ᶜ := by
  intro y hy hh;change physicalChartReadMap e g sub q y = 0 at hh
  rw [physicalChartReadMap_pt,sub_eq_zero] at hh
  exact avoid hy (e.injOn (sub y) hq hh)
theorem physicalRead_push_class (n : ℕ) (e : OpenPartialHomeomorph X E) (g : C(U,X)) (sub : ∀ y,g y ∈ e.source)
    (q : X) (hq : q ∈ e.source) {A : Set U} (avoid : MapsTo g A {q}ᶜ) (z : integralRelativeHomology n A) :
    physicalChartToZero n e q hq (integralRelativeHomologyMap n g avoid z) =
      integralRelativeHomologyMap n (physicalChartReadMap e g sub q) (physicalRead_avoids e g sub q hq avoid) z := by
  let V := e.source
  let P : V := ⟨q,hq⟩
  let I := singularSubspaceInclusion V
  let B := ({P} : Set V)ᶜ
  let G : C(U,V) := ⟨fun y => ⟨g y,sub y⟩,g.continuous.subtype_mk _⟩
  let M : C(V,E) := ⟨fun y => e y,e.continuousOn.domRestrict⟩
  have hg : MapsTo G A B := fun y hy h => avoid hy (congrArg Subtype.val h)
  have hi : MapsTo I B {q}ᶜ := neighborhoodPointComplement_mapsTo q V hq
  have hm : MapsTo M B {e q}ᶜ := fun y hy h => hy (Subtype.ext (e.injOn y.property hq h))
  let J := integralLocalHomologyNeighborhoodIso n q V e.open_source hq
  let c := integralLocalHomologyOpenPartialHomeomorphIso n e q hq
  have Jc : c.hom.hom.comp J.hom.hom = integralRelativeHomologyMap n M hm :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n e q V e.open_source hq Subset.rfl
  have src := LinearMap.congr_fun (integralRelativeHomologyMap_comp n G I hg hi) z
  change integralRelativeHomologyMap n g avoid z = J.hom.hom (integralRelativeHomologyMap n G hg z) at src
  have out := LinearMap.congr_fun Jc (integralRelativeHomologyMap n G hg z)
  have eq1 := LinearMap.congr_fun (integralRelativeHomologyMap_comp n G M hg hm) z
  have eq2 := LinearMap.congr_fun (integralRelativeHomologyMap_comp n (M.comp G) (shift (e q) 0 : C(E,E)) (hm.comp hg) (shift_avoids (e q) 0)) z
  rw [physicalChartToZero_readback,src]
  change shiftZ n (e q) 0 (c.hom.hom (J.hom.hom (integralRelativeHomologyMap n G hg z))) = _
  exact (congrArg (shiftZ n (e q) 0) out).trans ((congrArg (shiftZ n (e q) 0) eq1.symm).trans eq2.symm)
#print axioms physicalRead_push_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
