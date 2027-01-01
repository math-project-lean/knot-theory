import Incoming872ActualCosts
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 GC06
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M]
theorem chart882_smooth_slots
 (G : ∀q:M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
 (e : OpenPartialHomeomorph (Coord 4) M)
 (ej : ContMDiffOn 𝓘(ℝ,Coord 4) I ∞ e e.source)
 (qG : ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞ (fun z:TangentBundle I M => G z.proj z.2 z.2))
 (sG : ∀q u v,G q u v=G q v u) :
 ContDiffOn ℝ ∞ (chart872Tensor I G e) e.source := by
 let g:=chart872Tensor I G e
 change ContDiffOn ℝ ∞ g e.source
 have ud:=e.open_source.uniqueMDiffOn (I:=𝓘(ℝ,Coord 4))
 have qsm (v:Coord 4) : ContDiffOn ℝ ∞ (fun y=>g y v v) e.source := by
  let eta: Coord 4→TangentBundle 𝓘(ℝ,Coord 4) (Coord 4):=fun y=>⟨y,v⟩
  have se:ContMDiff 𝓘(ℝ,Coord 4) (𝓘(ℝ,Coord 4)).tangent ∞ eta := by
   change ContMDiff 𝓘(ℝ,Coord 4) (𝓘(ℝ,Coord 4)).tangent ∞ ((tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,Coord 4) (⊤ : ℕ∞)).symm ∘ (fun y:Coord 4 => (y,v)))
   exact (tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,Coord 4) (⊤ : ℕ∞)).symm.contMDiff.comp
     (contMDiff_id.prodMk_space contMDiff_const)
  have st:=ej.contMDiffOn_tangentMapWithin (m:=∞) (by simp) ud
  have ss:ContMDiffOn 𝓘(ℝ,Coord 4) I.tangent ∞
      (fun y=>tangentMapWithin 𝓘(ℝ,Coord 4) I e e.source (eta y)) e.source :=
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

theorem chart882_original_coefficients
 (G : ∀q:M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
 (e : OpenPartialHomeomorph (Coord 4) M)
 (ej : ContMDiffOn 𝓘(ℝ,Coord 4) I ∞ e e.source)
 (qG : ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞ (fun z:TangentBundle I M => G z.proj z.2 z.2))
 (sG : ∀q u v,G q u v=G q v u) (pos:∀q v,v≠0 → 0<G q v v)
 (inj:∀q∈e.source,Injective (mfderiv 𝓘(ℝ,Coord 4) I e q)) :
 let T := fun y => tensorMatrix (chart872Tensor I G e y)
 (∀ i j,ContDiffOn ℝ ∞ (fun y=>T y i j) e.source) ∧ (∀y∈e.source,(T y).PosDef) := by
 refine ⟨tensorMatrix_contDiffOn _ _ (chart882_smooth_slots I G e ej qG sG),?_⟩
 intro y hy
 apply tensorMatrix_posDef
 · intro u v
   exact sG _ _ _
 · intro v nv
   apply pos
   intro zero
   exact nv (inj y hy (zero.trans (map_zero _).symm))
#print axioms chart882_original_coefficients
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
