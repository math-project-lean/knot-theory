import P032TE06ChartIntegralReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW PD04 PD05 PD06 DG01 DG01.RationalCap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y]

theorem originalBlockMap_integral_injective (r : ℕ) :
    Function.Injective (integralRelativeHomologyMap r originalBlockSplit.hom originalBlockSplit_avoids) := by
  let H := originalBlockEquiv.toHomeomorph
  have hH : MapsTo H ({(0 : V 4)}ᶜ) ({((0 : V 2),(0 : V 2))}ᶜ) :=
    fun v hv hh => hv (H.injective (hh.trans (map_zero originalBlockEquiv).symm))
  have hH' : MapsTo H.symm ({((0 : V 2),(0 : V 2))}ᶜ) ({(0 : V 4)}ᶜ) :=
    fun v hv hh => hv (H.symm.injective (hh.trans (map_zero originalBlockEquiv.symm).symm))
  let E := integralRelativeHomologyHomeomorphIso r H ({(0 : V 4)}ᶜ) ({((0 : V 2),(0 : V 2))}ᶜ)
    hH hH'
  have he : E.hom.hom = integralRelativeHomologyMap r originalBlockSplit.hom originalBlockSplit_avoids := by
    change integralRelativeHomologyMap r (H : C(V 4,V 2 × V 2)) hH = _
    congr 1
    exact ContinuousMap.ext originalBlockEquiv_apply
  rw [← he]
  exact P032ModuleIso.hom_injective E

theorem originalProductRead_integral_injective (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) (p : X) (q : Y)
    (hp : p ∈ e.source) (hq : q ∈ f.source) (r : ℕ) :
    Function.Injective (integralRelativeHomologyMap r (originalProductSourceRead e f p q).hom
      (originalProductSourceRead_avoids e f p q hp hq)) := by
  intro a b hab
  rw [originalProductRead_integral_factor,originalProductRead_integral_factor] at hab
  have hn := (originalBlockMap_integral_injective r) hab
  rw [← actualPhysicalChartNormalizingIso_hom r (originalProductChart e f) (p,q)
    (originalProductChart_mem e f p q hp hq)] at hn
  have hi := P032ModuleIso.hom_injective (actualPhysicalChartNormalizingIso r (originalProductChart e f) (p,q)
    (originalProductChart_mem e f p q hp hq)) hn
  rw [← originalProductNeighborhoodIso_hom e f p q hp hq r] at hi
  exact P032ModuleIso.hom_injective (originalProductNeighborhoodIso e f p q hp hq r) hi


end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
