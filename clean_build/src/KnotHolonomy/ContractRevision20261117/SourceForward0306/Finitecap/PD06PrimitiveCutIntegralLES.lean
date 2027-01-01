import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualLowerFaceAtPhysicalPoint
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01
theorem cleanIntegralCutLES {X : Type} [TopologicalSpace X] (A : Set X)
    (a : Chain 4 X) (c : Chain 3 A)
    (hc : ((integralRelativeChainSequence A).f.f 3).hom c = ((integralSingularChains X).d 4 3).hom a) :
    ∃ (v : (integralRelativeChains A).cycles 4) (w : (integralSingularChains A).cycles 3),
      ((integralRelativeChains A).iCycles 4).hom v = ((integralRelativeChainSequence A).g.f 4).hom a ∧
      ((integralSingularChains A).iCycles 3).hom w = c ∧
      ((integralRelativeChainSequence_shortExact A).δ 4 3 rfl).hom (((integralRelativeChains A).homologyπ 4).hom v) =
        ((integralSingularChains A).homologyπ 3).hom w := by
  let S := integralRelativeChainSequence A
  have closed : ((integralSingularChains A).d 3 2).hom c = 0 := by
    haveI := (integralRelativeChainSequence_shortExact A).mono_f
    haveI : Mono (S.f.f 2) := inferInstance
    apply (ModuleCat.mono_iff_injective (S.f.f 2)).mp inferInstance
    calc
      _ = ((integralSingularChains X).d 3 2).hom ((S.f.f 3).hom c) := (ConcreteCategory.congr_hom (S.f.comm 3 2) c).symm
      _ = ((integralSingularChains X).d 3 2).hom (((integralSingularChains X).d 4 3).hom a) := congrArg _ hc
      _ = 0 := ConcreteCategory.congr_hom ((integralSingularChains X).d_comp_d 4 3 2) a
      _ = _ := (map_zero _).symm
  have rel : ((integralRelativeChains A).d 4 3).hom ((S.g.f 4).hom a) = 0 := by
    calc
      _ = (S.g.f 3).hom (((integralSingularChains X).d 4 3).hom a) := ConcreteCategory.congr_hom (S.g.comm 4 3) a
      _ = (S.g.f 3).hom ((S.f.f 3).hom c) := congrArg _ hc.symm
      _ = 0 := ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f 3) S.zero) c
  let v := (intCycleMorphism (integralRelativeChains A) 3 _ rel).hom 1
  let w := (intCycleMorphism (integralSingularChains A) 2 c closed).hom 1
  have rv := intCycleMorphism_value (integralRelativeChains A) 3 _ rel
  have rw' := intCycleMorphism_value (integralSingularChains A) 2 c closed
  exact ⟨v,w,rv,rw',(integralRelativeChainSequence_shortExact A).moduleCat_δ_homologyπ 4 3 rfl v a rv.symm w
    ((congrArg (S.f.f 3).hom rw').trans hc)⟩
#print axioms cleanIntegralCutLES
variable {X : Type} [TopologicalSpace X]
theorem signedHalf_integralCutLES (B : Set X) (G : C(V 4,X)) (C : Set (GC01.Double B))
    (bot : ∀ y,y 3 = -1 → G y ∈ B) (avoid : shellSet (capShellMaps B G) ⊆ Cᶜ) (β : ℤ) :
    let D := cutDenom B ((inclusion B true) ⁻¹' C)
    let a := β • ((integralSingularChainMap G).f 4).hom fourActual
    let c := β • halfBoundary B G C bot avoid
    ∃ (r : (integralRelativeChains D).cycles 4) (z : (integralSingularChains D).cycles 3),
      ((integralRelativeChains D).iCycles 4).hom r = ((integralRelativeChainSequence D).g.f 4).hom a ∧
      ((integralSingularChains D).iCycles 3).hom z = c ∧
      ((integralRelativeChainSequence_shortExact D).δ 4 3 rfl).hom (((integralRelativeChains D).homologyπ 4).hom r) =
        ((integralSingularChains D).homologyπ 3).hom z := by
  dsimp only
  have b := halfBoundary_chainFormula B G C bot avoid
  have h : _ := congrArg (fun w => β • w) b
  let D := cutDenom B ((inclusion B true) ⁻¹' C)
  let a := β • ((integralSingularChainMap G).f 4).hom fourActual
  let c := β • halfBoundary B G C bot avoid
  have hc : ((integralRelativeChainSequence D).f.f 3).hom c = ((integralSingularChains X).d 4 3).hom a := by
    dsimp only [a,c];rw [map_zsmul,map_zsmul];exact h
  exact cleanIntegralCutLES D a c hc
#print axioms signedHalf_integralCutLES
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
