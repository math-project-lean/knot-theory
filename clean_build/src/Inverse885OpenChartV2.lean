import Tri883ChartIsometry
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03
/-- Upgrade the inverse germ to one *open* smooth neighborhood. We only use the
finite-order C¹ germ on the inverse side; an infinite-order germ is not by itself
mistaken for uniform infinite differentiability in a neighborhood. -/
theorem inverse885_open_smooth (H:OpenPartialHomeomorph (Coord 4) (Coord 4)) (Z:Set (Coord 4)) (c:Coord 4)
 (oZ:IsOpen Z) (hc:c∈Z) (hs:Z⊆H.source) (fz:ContDiffOn ℝ ∞ (H:Coord 4→Coord 4) Z)
 (ig:ContDiffAt ℝ ∞ (H.symm:Coord 4→Coord 4) (H c)):
 ∃V:Set (Coord 4),IsOpen V ∧ H c∈V ∧ V⊆H '' Z ∧ ContDiffOn ℝ ∞ (H.symm:Coord 4→Coord 4) V:=by
  have h1:ContDiffAt ℝ 1 (H.symm:Coord 4→Coord 4) (H c):=ig.of_le (by simp)
  have hnb:=h1.eventually (by simp)
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp hnb
  let V:=H '' Z ∩ Metric.ball (H c) r
  refine ⟨V,(H.isOpen_image_of_subset_source oZ hs).inter Metric.isOpen_ball,
    ⟨⟨c,hc,rfl⟩,Metric.mem_ball_self hr⟩,inter_subset_left,?_⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩:=hy.1
  subst y
  have src:=hs hx
  have l:=H.left_inv src
  have sf:ContDiffAt ℝ ∞ (H:Coord 4→Coord 4) x:=(fz x hx).contDiffAt (oZ.mem_nhds hx)
  have d:=sf.differentiableAt (by simp)
  have b1:ContDiffAt ℝ 1 (H.symm:Coord 4→Coord 4) (H x):=sub hy.2
  have d':DifferentiableAt ℝ (H.symm:Coord 4→Coord 4) (H x):=b1.differentiableAt (by simp)
  let A:=fderiv ℝ (H:Coord 4→Coord 4) x
  let B:=fderiv ℝ (H.symm:Coord 4→Coord 4) (H x)
  have dd:HasFDerivAt (H.symm ∘ H) (B.comp A) x:=d'.hasFDerivAt.comp x d.hasFDerivAt
  have eq:(H.symm ∘ H) =ᶠ[𝓝 x] id:=by
    filter_upwards [H.open_source.mem_nhds src] with z hz
    exact H.left_inv hz
  have ii:HasFDerivAt (id:Coord 4→Coord 4) (B.comp A) x:=dd.congr_of_eventuallyEq eq.symm
  have ba:B.comp A=ContinuousLinearMap.id ℝ (Coord 4):=ii.unique (hasFDerivAt_id x)
  have ev (v:Coord 4):B (A v)=v:=congrArg (fun C:Coord 4→L[ℝ]Coord 4=>C v) ba
  have inj:Injective A:=fun v w h=>(ev v).symm.trans ((congrArg B h).trans (ev w))
  let e:=ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr inj)
     (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  apply ContDiffAt.contDiffWithinAt
  apply H.contDiffAt_symm (f₀':=e) (H.map_source src)
  · rw [l]; exact d.hasFDerivAt
  · rw [l]; exact sf
#print axioms inverse885_open_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
