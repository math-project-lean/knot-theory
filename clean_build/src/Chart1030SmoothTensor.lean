import Incoming1027SameMetricV3
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG08Reentry1030
open KnotHolonomy.Dots.SharedGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M]
def chart1030Tensor
 (G : ∀q:M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
 (e : OpenPartialHomeomorph E4 M) (y:E4) : E4→L[ℝ]E4→L[ℝ]ℝ :=
 let J:=mfderiv 𝓘(ℝ,E4) I e y
 (J.precomp ℝ).comp ((G (e y)).comp J)
theorem chart1030_smooth_slots
 (G : ∀q:M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
 (e : OpenPartialHomeomorph E4 M)
 (ej : ContMDiffOn 𝓘(ℝ,E4) I ∞ e e.source)
 (qG : ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞ (fun z:TangentBundle I M => G z.proj z.2 z.2))
 (sG : ∀q u v,G q u v=G q v u) :
 ContDiffOn ℝ ∞ (chart1030Tensor I G e) e.source := by
 let g:=chart1030Tensor I G e
 change ContDiffOn ℝ ∞ g e.source
 have ud:=e.open_source.uniqueMDiffOn (I:=𝓘(ℝ,E4))
 have qsm (v:E4) : ContDiffOn ℝ ∞ (fun y=>g y v v) e.source := by
  let eta: E4→TangentBundle 𝓘(ℝ,E4) E4:=fun y=>⟨y,v⟩
  have se:ContMDiff 𝓘(ℝ,E4) (𝓘(ℝ,E4)).tangent ∞ eta := by
   change ContMDiff 𝓘(ℝ,E4) (𝓘(ℝ,E4)).tangent ∞ ((tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,E4) (⊤ : ℕ∞)).symm ∘ (fun y:E4 => (y,v)))
   exact (tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,E4) (⊤ : ℕ∞)).symm.contMDiff.comp
     (contMDiff_id.prodMk_space contMDiff_const)
  have st:=ej.contMDiffOn_tangentMapWithin (m:=∞) (by simp) ud
  have ss:ContMDiffOn 𝓘(ℝ,E4) I.tangent ∞
      (fun y=>tangentMapWithin 𝓘(ℝ,E4) I e e.source (eta y)) e.source :=
   st.comp se.contMDiffOn (fun y hy=>hy)
  have sq:=qG.comp_contMDiffOn ss
  apply contMDiffOn_iff_contDiffOn.mp
  apply sq.congr
  intro y hy
  dsimp only [Function.comp_apply]
  rw [tangentMapWithin_eq_tangentMap (ud y hy) ((ej.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)) (p:=eta y)]
  rfl
 apply contDiffOn_clm_apply.mpr
 intro u
 apply contDiffOn_clm_apply.mpr
 intro v
 have hs:=(((qsm (u+v)).sub (qsm u)).sub (qsm v)).div_const 2
 apply hs.congr
 intro y hy
 change g y u v=(g y (u+v) (u+v)-g y u u-g y v v)/2
 have sym:g y v u=g y u v := sG _ _ _
 simp only [map_add, add_apply]
 rw [sym]
 ring


#print axioms chart1030_smooth_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG08Reentry1030
