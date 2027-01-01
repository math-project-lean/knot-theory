import P040DG11PositiveBall

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry Coefficient PD05
variable {W X E : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace E]
variable [T1Space X] [T1Space E]

def chartAfter (e : OpenPartialHomeomorph X E) (f : C(W,X))
    (inside : ∀ w, f w ∈ e.source) : C(W,E) :=
  ⟨fun w => e (f w),e.continuousOn.comp_continuous f.continuous inside⟩

theorem chartAfter_avoids (e : OpenPartialHomeomorph X E) (p : X) (hp : p ∈ e.source)
    (A : Set W) (f : C(W,X)) (inside : ∀ w, f w ∈ e.source)
    (hf : MapsTo f A ({p}ᶜ)) : MapsTo (chartAfter e f inside) A ({e p}ᶜ) := by
  intro w hw he
  exact (hf hw) (e.injOn (inside w) hp he)

/-- Actual naturality of the local chart map for any map whose image is in
its chart source. Both sides are literal integral relative maps. -/
theorem localChart_map (k : ℕ) (e : OpenPartialHomeomorph X E)
    (p : X) (hp : p ∈ e.source) (A : Set W) (f : C(W,X))
    (inside : ∀ w, f w ∈ e.source) (hf : MapsTo f A ({p}ᶜ))
    (a : integralRelativeHomology k A) :
    (integralLocalHomologyOpenPartialHomeomorphIso k e p hp).hom.hom
      (integralRelativeHomologyMap k f hf a) =
    integralRelativeHomologyMap k (chartAfter e f inside) (chartAfter_avoids e p hp A f inside hf) a := by
  let fs : C(W,e.source) := ⟨fun w => ⟨f w,inside w⟩,f.continuous.subtype_mk _⟩
  have hfs : MapsTo fs A ({(⟨p,hp⟩ : e.source)}ᶜ) := by
    intro w hw he
    exact (hf hw) (congrArg Subtype.val he)
  let φ : C(e.source,E) := ⟨fun w => e w,e.continuousOn.domRestrict⟩
  have hφ : MapsTo φ ({(⟨p,hp⟩ : e.source)}ᶜ) ({e p}ᶜ) := by
    intro w hw he
    exact hw (Subtype.ext (e.injOn w.property hp he))
  have fcomp := integralRelativeHomologyMap_comp k fs (singularSubspaceInclusion e.source)
    hfs (neighborhoodPointComplement_mapsTo p e.source hp)
  have ecomp := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
    k e p e.source e.open_source hp (Subset.refl _)
  have both := integralRelativeHomologyMap_comp k fs φ hfs hφ
  exact (congrArg (integralLocalHomologyOpenPartialHomeomorphIso k e p hp).hom.hom
    (LinearMap.congr_fun fcomp a)).trans
      ((LinearMap.congr_fun ecomp (integralRelativeHomologyMap k fs hfs a)).trans
        (LinearMap.congr_fun both a).symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
