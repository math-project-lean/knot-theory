import P040DG11AbsoluteProductCharts
import P040MP07SourceRechart

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 4000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
open KnotHolonomy.Dots.SharedGeometry
open DG08 DG08.NativeCut CurrentSphereGeometry P040DG11

def centeredSphereProductChart
    (e f : OpenPartialHomeomorph Sphere2 (PD04.V 2)) (p q : Sphere2) :
    OpenPartialHomeomorph (Sphere2 × Sphere2) E4 :=
  PD05.recenteredLocalChart
    (localSurfaceProductChart (X:=TopCat.of Sphere2) (Y:=TopCat.of Sphere2) e f) (p,q)

theorem centeredSphereProductChart_mem
    (e f : OpenPartialHomeomorph Sphere2 (PD04.V 2)) (p q : Sphere2)
    (hp : p ∈ e.source) (hq : q ∈ f.source) :
    (p,q) ∈ (centeredSphereProductChart e f p q).source :=
  PD05.recenteredLocalChart_mem _ _
    (localSurfaceProductChart_mem (X:=TopCat.of Sphere2) (Y:=TopCat.of Sphere2) e p hp f q hq)

theorem centeredSphereProductChart_center
    (e f : OpenPartialHomeomorph Sphere2 (PD04.V 2)) (p q : Sphere2) :
    centeredSphereProductChart e f p q (p,q) = 0 :=
  PD05.recenteredLocalChart_point _ _

theorem centeredSphereProductChart_forward_smooth
    (e f : OpenPartialHomeomorph Sphere2 (PD04.V 2)) (p q : Sphere2)
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ,PD04.V 2) ∞ e e.source)
    (hf : ContMDiffOn (𝓡 2) 𝓘(ℝ,PD04.V 2) ∞ f f.source) :
    ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ,E4) ∞
      (centeredSphereProductChart e f p q) (centeredSphereProductChart e f p q).source := by
  let J := P040SigmaModel.positiveProductCoordinates
  have ha : ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ,PD04.V 2) ∞
      (fun z : Sphere2 × Sphere2 => e z.1) (e.source ×ˢ f.source) :=
    he.comp contMDiff_fst.contMDiffOn (fun _ hz => hz.1)
  have hb : ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ,PD04.V 2) ∞
      (fun z : Sphere2 × Sphere2 => f z.2) (e.source ×ˢ f.source) :=
    hf.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2)
  have hj := J.contDiff.contMDiff.comp_contMDiffOn (ha.prodMk_space hb)
  have hout := hj.sub (contMDiffOn_const (c:=J (e p,f q)))
  change ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ,E4) ∞
    (fun z : Sphere2 × Sphere2 => J (e z.1,f z.2) - J (e p,f q)) _
  exact hout.mono (fun _ hz => hz.1.1)

theorem centeredSphereProductChart_inverse_smooth
    (e f : OpenPartialHomeomorph Sphere2 (PD04.V 2)) (p q : Sphere2)
    (he : ContMDiffOn 𝓘(ℝ,PD04.V 2) (𝓡 2) ∞ e.symm e.target)
    (hf : ContMDiffOn 𝓘(ℝ,PD04.V 2) (𝓡 2) ∞ f.symm f.target) :
    ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞
      (fun u => ((centeredSphereProductChart e f p q).symm u).1)
      (centeredSphereProductChart e f p q).target ∧
    ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞
      (fun u => ((centeredSphereProductChart e f p q).symm u).2)
      (centeredSphereProductChart e f p q).target := by
  let J := P040SigmaModel.positiveProductCoordinates
  have hJ : ContDiff ℝ ∞ (fun u : E4 => J.symm (u + J (e p,f q))) :=
    J.symm.contDiff.comp (contDiff_id.add contDiff_const)
  constructor
  · exact he.comp hJ.fst.contMDiff.contMDiffOn (fun _ hu => hu.2.2.1)
  · exact hf.comp hJ.snd.contMDiff.contMDiffOn (fun _ hu => hu.2.2.2)

#print axioms centeredSphereProductChart_forward_smooth
#print axioms centeredSphereProductChart_inverse_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
