import P032TE06LiteralFourCube
import P032TE06PointRationalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PhysicalChartPushesOriginalPair

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW PD04 PD05 PD06 DG01 DG01.RationalCap

def originalBlockEquiv : V 4 ≃L[ℝ] V 2 × V 2 :=
  EuclideanSpace.finAddEquivProd (n:=2) (m:=2)

theorem originalBlockEquiv_apply (v : V 4) :
    originalBlockEquiv v = originalBlockSplit v := by
  apply Prod.ext <;> ext i <;> fin_cases i <;> rfl

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y]

/-- Actual ordered product chart, with the first two axes followed by the
second two axes.  Its coordinate homeomorphism is the fixed cube split. -/
def originalProductChart (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) : OpenPartialHomeomorph (X × Y) (V 4) :=
  (e.prod f).trans originalBlockEquiv.symm.toHomeomorph.toOpenPartialHomeomorph

theorem originalProductChart_mem (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) (p : X) (q : Y)
    (hp : p ∈ e.source) (hq : q ∈ f.source) : (p,q) ∈ (originalProductChart e f).source :=
  ⟨⟨hp,hq⟩,mem_univ _⟩

abbrev originalChartSourceTop (e : OpenPartialHomeomorph X (V 2)) : TopCat.{0} :=
  TopCat.of e.source

abbrev originalChartSourcePoint (e : OpenPartialHomeomorph X (V 2)) (p : X)
    (hp : p ∈ e.source) : e.source := ⟨p,hp⟩

def originalChartInclusion (e : OpenPartialHomeomorph X (V 2)) :
    originalChartSourceTop e ⟶ TopCat.of X := TopCat.ofHom (singularSubspaceInclusion e.source)

theorem originalChartInclusion_avoids (e : OpenPartialHomeomorph X (V 2)) (p : X)
    (hp : p ∈ e.source) :
    MapsTo (originalChartInclusion e) (puncture (originalChartSourceTop e)
      (originalChartSourcePoint e p hp)) (puncture (TopCat.of X) p) :=
  neighborhoodPointComplement_mapsTo p e.source hp

def originalChartRead (e : OpenPartialHomeomorph X (V 2)) (p : X) :
    originalChartSourceTop e ⟶ originalPlaneTop :=
  TopCat.ofHom (physicalChartReadMap e (singularSubspaceInclusion e.source)
    (fun z => z.property) p)

theorem originalChartRead_avoids (e : OpenPartialHomeomorph X (V 2)) (p : X)
    (hp : p ∈ e.source) :
    MapsTo (originalChartRead e p) (puncture (originalChartSourceTop e)
      (originalChartSourcePoint e p hp)) (puncture originalPlaneTop (0 : V 2)) :=
  physicalRead_avoids e (singularSubspaceInclusion e.source) (fun z => z.property)
    p hp (originalChartInclusion_avoids e p hp)

def originalProductSourceInclusion (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) :
    actualProduct (originalChartSourceTop e) (originalChartSourceTop f) ⟶
      actualProduct (TopCat.of X) (TopCat.of Y) :=
  actualProductMap (originalChartInclusion e) (originalChartInclusion f)

def originalProductSourceIso (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) :
    (e.source × f.source) ≃ₜ (e.source ×ˢ f.source) :=
  (Homeomorph.Set.prod e.source f.source).symm

def originalProductNeighborhoodIso (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) (p : X) (q : Y)
    (hp : p ∈ e.source) (hq : q ∈ f.source) (r : ℕ) :
    integralLocalHomology r (originalChartSourcePoint e p hp, originalChartSourcePoint f q hq) ≅
      integralLocalHomology r (p,q) :=
  let H := originalProductSourceIso e f
  let s := (originalChartSourcePoint e p hp, originalChartSourcePoint f q hq)
  let t : e.source ×ˢ f.source := ⟨(p,q),hp,hq⟩
  integralRelativeHomologyHomeomorphIso r H ({s}ᶜ) ({t}ᶜ)
    (fun _ hv hh => hv (H.injective hh))
    (fun _ hv hh => hv (H.symm.injective hh)) ≪≫
  integralLocalHomologyNeighborhoodIso r (p,q) (e.source ×ˢ f.source)
    (e.open_source.prod f.open_source) ⟨hp,hq⟩

theorem originalProductNeighborhoodIso_hom (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) (p : X) (q : Y)
    (hp : p ∈ e.source) (hq : q ∈ f.source) (r : ℕ)
    (h : MapsTo (originalProductSourceInclusion e f)
      ({(originalChartSourcePoint e p hp,originalChartSourcePoint f q hq)}ᶜ) ({(p,q)}ᶜ)) :
    (originalProductNeighborhoodIso e f p q hp hq r).hom.hom =
      integralRelativeHomologyMap r (originalProductSourceInclusion e f).hom h := by
  let H := originalProductSourceIso e f
  let s := (originalChartSourcePoint e p hp,originalChartSourcePoint f q hq)
  let t : e.source ×ˢ f.source := ⟨(p,q),hp,hq⟩
  have hh : MapsTo H ({s}ᶜ) ({t}ᶜ) := fun _ hv he => hv (H.injective he)
  have hi := neighborhoodPointComplement_mapsTo (p,q) (e.source ×ˢ f.source) (show _ from ⟨hp,hq⟩)
  ext z
  exact (LinearMap.congr_fun (integralRelativeHomologyMap_comp r
    (H : C(e.source × f.source,e.source ×ˢ f.source))
    (singularSubspaceInclusion (e.source ×ˢ f.source)) hh hi) z).symm

theorem originalProductRead_split (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) (p : X) (q : Y) :
    (actualProductMap (originalChartRead e p) (originalChartRead f q)).hom =
    originalBlockSplit.hom.comp (physicalChartReadMap (originalProductChart e f)
      (originalProductSourceInclusion e f).hom
      (fun z => originalProductChart_mem e f z.1.val z.2.val z.1.property z.2.property) (p,q)) := by
  apply ContinuousMap.ext
  intro z
  rw [ContinuousMap.comp_apply, ← originalBlockEquiv_apply, physicalChartReadMap_pt]
  have hl : (actualProductMap (originalChartRead e p) (originalChartRead f q)).hom z =
      (e z.1.val-e p, f z.2.val-f q) := by
    apply Prod.ext
    · exact physicalChartReadMap_pt e (singularSubspaceInclusion e.source) (fun u => u.property) p z.1
    · exact physicalChartReadMap_pt f (singularSubspaceInclusion f.source) (fun u => u.property) q z.2
  rw [hl]
  change (e z.1.val-e p, f z.2.val-f q) =
    originalBlockEquiv (originalBlockEquiv.symm (e z.1.val,f z.2.val) -
      originalBlockEquiv.symm (e p,f q))
  rw [map_sub, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

#print axioms originalProductNeighborhoodIso_hom
#print axioms originalProductRead_split
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
