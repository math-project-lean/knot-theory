import SC25ChartCubeMap

/-! Naturality of the original integral local-homology chart map for a
continuous singular map whose image lies in that chart. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T1Space Y] [T1Space Z]

def mapIntoChartSource (e : OpenPartialHomeomorph Y Z) (f : C(X,Y))
    (hf : ∀ z, f z ∈ e.source) : C(X,e.source) :=
  ⟨fun z => ⟨f z,hf z⟩, f.continuous.subtype_mk hf⟩

def chartComposition (e : OpenPartialHomeomorph Y Z) (f : C(X,Y))
    (hf : ∀ z, f z ∈ e.source) : C(X,Z) :=
  ⟨fun z => e (f z), e.continuousOn.comp_continuous f.continuous hf⟩

theorem mapIntoChartSource_avoids (e : OpenPartialHomeomorph Y Z) (p : Y)
    (hp : p ∈ e.source) (f : C(X,Y)) (hf : ∀ z, f z ∈ e.source)
    (A : Set X) (ha : MapsTo (⇑f) A {p}ᶜ) :
    MapsTo (⇑(mapIntoChartSource e f hf)) A {⟨p,hp⟩}ᶜ := by
  intro z hz he
  exact ha hz (congrArg Subtype.val (mem_singleton_iff.mp he))

theorem chartComposition_avoids (e : OpenPartialHomeomorph Y Z) (p : Y)
    (hp : p ∈ e.source) (f : C(X,Y)) (hf : ∀ z, f z ∈ e.source)
    (A : Set X) (ha : MapsTo (⇑f) A {p}ᶜ) :
    MapsTo (⇑(chartComposition e f hf)) A {e p}ᶜ := by
  intro z hz he
  exact ha hz (e.injOn (hf z) hp (mem_singleton_iff.mp he))

/-- The chart acts on the same integral relative class obtained by the
continuous map; the equality is forced by original neighborhood excision. -/
theorem localChart_map_readback (k : ℕ) (e : OpenPartialHomeomorph Y Z) (p : Y)
    (hp : p ∈ e.source) (f : C(X,Y)) (hf : ∀ z, f z ∈ e.source)
    (A : Set X) (ha : MapsTo (⇑f) A {p}ᶜ) :
    (integralLocalHomologyOpenPartialHomeomorphIso k e p hp).hom.hom ∘ₗ
      integralRelativeHomologyMap k f ha =
        integralRelativeHomologyMap k (chartComposition e f hf)
          (chartComposition_avoids e p hp f hf A ha) := by
  let lift := mapIntoChartSource e f hf
  let j : C(e.source,Y) := singularSubspaceInclusion e.source
  have hl : MapsTo (⇑lift) A {⟨p,hp⟩}ᶜ := mapIntoChartSource_avoids e p hp f hf A ha
  have hj : MapsTo (⇑j) {⟨p,hp⟩}ᶜ {p}ᶜ := by
    intro z hz he
    exact hz (Subtype.ext (mem_singleton_iff.mp he))
  have hfj : f = j.comp lift := by ext z; rfl
  have hfactor : integralRelativeHomologyMap k f ha =
      (integralLocalHomologyNeighborhoodIso k p e.source e.open_source hp).hom.hom ∘ₗ
        integralRelativeHomologyMap k lift hl := by
    rw [integralLocalHomologyNeighborhoodIso_hom, ← integralRelativeHomologyMap_comp]
    exact integralRelativeHomologyMap.congr_simp k f (j.comp lift) hfj ha
  rw [hfactor, ← LinearMap.comp_assoc,
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood k e p e.source e.open_source hp (Subset.refl _),
    ← integralRelativeHomologyMap_comp]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
