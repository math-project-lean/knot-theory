import SC25BoundaryAffine
import SC25LocalChartGerm
import SC25RationalMapInjectivity

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter Topology CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

theorem boundaryClock_integral_injective
    {Y : Type} [TopologicalSpace Y] [T1Space Y]
    (k : ℕ) (e : OpenPartialHomeomorph Y (Fin 3 → ℝ)) (p : Y) (hp : p ∈ e.source)
    (f : C(PD04.V 3,Y)) (hfp : f 0 = p) (r : ℝ) (hr : 0 < r)
    (hc : ∀ y, e (f y) = e p + r • PD06.tanCube y) :
    Function.Injective (integralRelativeHomologyMap k f
      (boundaryClock_avoids e p f r hr.ne' hc)) := by
  let E := boundaryAffine (e p) r hr.ne'
  have he := boundaryAffine_avoids (e p) r hr.ne'
  have he' : MapsTo (⇑E.symm) {e p}ᶜ {0}ᶜ := by
    intro y hy h0
    have h : E.symm y = 0 := mem_singleton_iff.mp h0
    have hh := congrArg E h
    rw [E.apply_symm_apply,show E 0 = e p from boundaryAffine_zero _ _ _] at hh
    exact hy hh
  let I := integralRelativeHomologyHomeomorphIso k E {0}ᶜ {e p}ᶜ he he'
  have hI : I.hom.hom = integralRelativeHomologyMap k (E : C(PD04.V 3,Fin 3 → ℝ)) he :=
    integralRelativeHomologyHomeomorphIso_hom k E {0}ᶜ {e p}ᶜ he he'
  have hread := localChart_map_readback_of_germ k (0 : PD04.V 3) e p hp f hfp
    (boundaryClock_avoids e p f r hr.ne' hc) (E : C(PD04.V 3,Fin 3 → ℝ)) he
    (boundaryClock_germ e p f r hc)
  intro u v huv
  apply I.toLinearEquiv.injective
  change I.hom.hom u = I.hom.hom v
  rw [hI,← hread]
  change (integralLocalHomologyOpenPartialHomeomorphIso k e p hp).hom.hom
      (integralRelativeHomologyMap k f (boundaryClock_avoids e p f r hr.ne' hc) u) =
    (integralLocalHomologyOpenPartialHomeomorphIso k e p hp).hom.hom
      (integralRelativeHomologyMap k f (boundaryClock_avoids e p f r hr.ne' hc) v)
  exact congrArg (integralLocalHomologyOpenPartialHomeomorphIso k e p hp).hom.hom huv

theorem boundaryClock_rational_injective
    {Y : Type} [TopologicalSpace Y] [T1Space Y]
    (k : ℕ) (e : OpenPartialHomeomorph Y (Fin 3 → ℝ)) (p : Y) (hp : p ∈ e.source)
    (f : C(PD04.V 3,Y)) (hfp : f 0 = p) (r : ℝ) (hr : 0 < r)
    (hc : ∀ y, e (f y) = e p + r • PD06.tanCube y) :
    Function.Injective (HomologicalComplex.homologyMap
      (DG01.RationalCap.qSubsetMap f (boundaryClock_avoids e p f r hr.ne' hc)) k).hom :=
  rationalMap_injective_of_integral k f (boundaryClock_avoids e p f r hr.ne' hc)
    (boundaryClock_integral_injective k e p hp f hfp r hr hc)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
