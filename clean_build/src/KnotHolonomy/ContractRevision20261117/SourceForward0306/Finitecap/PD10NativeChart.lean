import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10NormalCoordinates
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
open GC02 GC03 GC04 GC05 GC06 GC07

variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- A nonempty open geodesically convex subset of one retained native ball
has a source-univ chart with radially star-convex target. The coordinates
are the actual GC05 logarithm based at a point of the subset. -/
theorem native_subset_normal_chart
    (G : FibreTensor (M:=M) I) (e : OrdinaryChart (M:=M) I m)
    (p : M) (S W : Set M) (native : IsNativeBallAt I G e p S)
    (inside : W ⊆ S) (op : IsOpen W) (ne : W.Nonempty)
    (geo : GeodesicBallLaws (m:=m) I G W) :
    ∃ c : OpenPartialHomeomorph W (Coord m),
      c.source = univ ∧ (0 : Coord m) ∈ c.target ∧ StarConvex ℝ 0 c.target := by
  classical
  obtain ⟨D,B,r,w,hr,hw,ball,fit,rfl⟩ := native
  obtain ⟨x,hx⟩ := ne
  have loc (z : M) (hz : z ∈ W) : z ∈ e.chart.source ∧
      e.chart z ∈ pathBall (nativeChartMatrix I G e.chart) e.chart.target (e.chart p) r := by
    obtain ⟨v,hv,hv'⟩ := inside hz
    subst z
    exact ⟨e.chart.map_target (fit hv), by rwa [e.chart.right_inv (fit hv)]⟩
  have closed (y : M) (hy : y ∈ W) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      e.chart.symm (normalPath B (e.chart x,e.chart y) t).1 ∈ W := by
    obtain ⟨c,c0,c1,cg,cm⟩ := geo.1 x hx y hy
    obtain ⟨Z,hZ⟩ := cg e (fun t ht => (loc _ (cm ht)).1)
    have unique := ball.unique Z (fun t ht =>
      ⟨by rw [(hZ t ht).1]; exact (loc _ (cm ht)).2, (hZ t ht).2⟩)
    have z0 : (Z 0).1 = e.chart x := by
      rw [(hZ 0 (by norm_num)).1, c0]
    have z1 : (Z 1).1 = e.chart y := by
      rw [(hZ 1 (by norm_num)).1, c1]
    rw [z0,z1] at unique
    have he : (normalPath B (e.chart x,e.chart y) t).1 = e.chart (c t) :=
      (congrArg Prod.fst (unique ht)).symm.trans (hZ t ht).1
    rw [he,e.chart.left_inv (loc _ (cm ht)).1]
    exact cm ht
  let base := e.chart.trans (nativeFiberChart B (e.chart x)).symm
  have fits : W ⊆ base.source := by
    intro y hy
    exact ⟨(loc y hy).1,(ball.connects _ (loc x hx).2 _ (loc y hy).2).1⟩
  let Wopen : TopologicalSpace.Opens M := ⟨W,op⟩
  let c : OpenPartialHomeomorph W (Coord m) :=
    base.subtypeRestr (s:=Wopen) ⟨⟨x,hx⟩⟩
  have source : c.source = univ := by
    change (base.subtypeRestr (s:=Wopen) ⟨⟨x,hx⟩⟩).source = univ
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    apply Set.eq_univ_of_forall
    intro y
    exact fits y.property
  have readback (y : W) : c y = (nativeFiberChart B (e.chart x)).symm (e.chart y) := rfl
  have zero : c ⟨x,hx⟩ = 0 := by
    rw [readback]
    exact nativeFiber_log_self B (Subset.refl _) _
      (ball.connects _ (loc x hx).2 _ (loc x hx).2).1
  refine ⟨c,source,?_,?_⟩
  · rw [← zero]
    exact c.map_source (by rw [source]; trivial)
  · rw [starConvex_zero_iff]
    intro v hv t ht ht1
    let y : W := c.symm v
    have hxy := ball.connects _ (loc x hx).2 _ (loc y y.property).2
    let yt : W := ⟨e.chart.symm (normalPath B (e.chart x,e.chart y) t).1,
      closed y y.property t ⟨ht,ht1⟩⟩
    have he : c yt = t • v := by
      rw [readback]
      change (nativeFiberChart B (e.chart x)).symm
        (e.chart (e.chart.symm (normalPath B (e.chart x,e.chart y) t).1)) = _
      rw [e.chart.right_inv (fit (hxy.2.2.2 t ⟨ht,ht1⟩).1)]
      rw [native_normalPath_scaled_endpoint B (Subset.refl _) _ _ hxy.1 t ⟨ht,ht1⟩]
      rw [(nativeFiberChart B (e.chart x)).left_inv
        (nativeFiber_source_smul B _ _ ((nativeFiberChart B (e.chart x)).map_target hxy.1)
          t ht ht1)]
      rw [← readback y]
      exact congrArg (fun z => t • z) (c.right_inv hv)
    rw [← he]
    exact c.map_source (by rw [source]; trivial)

/-- Convert the actual log coordinates from the native sup-norm model to
PD04's original Euclidean four-cube model by a continuous linear equivalence. -/
theorem native_subset_euclidean_chart
    (G : FibreTensor (M:=M) I) (e : OrdinaryChart (M:=M) I 4)
    (p : M) (S W : Set M) (native : IsNativeBallAt I G e p S)
    (inside : W ⊆ S) (op : IsOpen W) (ne : W.Nonempty)
    (geo : GeodesicBallLaws (m:=4) I G W) :
    ∃ c : OpenPartialHomeomorph W (PD04.V 4),
      c.source = univ ∧ (0 : PD04.V 4) ∈ c.target ∧ StarConvex ℝ 0 c.target := by
  obtain ⟨c,src,zero,star⟩ := native_subset_normal_chart I G e p S W native inside op ne geo
  let L : Coord 4 ≃L[ℝ] PD04.V 4 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Coord,PD04.V])
  let d := c.trans L.toHomeomorph.toOpenPartialHomeomorph
  have ds : d.source = univ := by
    simp [d,OpenPartialHomeomorph.trans_source,src]
  have dt : d.target = L '' c.target := by
    rw [OpenPartialHomeomorph.trans_target]
    change univ ∩ L.symm ⁻¹' c.target = L '' c.target
    rw [univ_inter]
    ext z
    change L.symm z ∈ c.target ↔ ∃ v ∈ c.target, L v = z
    constructor
    · intro hz
      exact ⟨L.symm z,hz,L.apply_symm_apply z⟩
    · rintro ⟨v,hv,rfl⟩
      simpa using hv
  refine ⟨d,ds,?_,?_⟩
  · rw [dt]
    exact ⟨0,zero,L.map_zero⟩
  · rw [dt]
    rw [starConvex_zero_iff]
    rintro v ⟨w,hw,rfl⟩ t ht ht1
    refine ⟨t • w,(starConvex_zero_iff.mp star) hw ht ht1,?_⟩
    exact L.map_smul t w

#print axioms native_subset_normal_chart
#print axioms native_subset_euclidean_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
