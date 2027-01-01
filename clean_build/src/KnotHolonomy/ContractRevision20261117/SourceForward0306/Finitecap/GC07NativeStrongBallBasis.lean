import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OriginalGeodesicJet
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeChartRegularity
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Bundle Manifold Matrix
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC02 GC03 GC04
variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
local notation "V" => Coord m
local notation "Iv" => 𝓘(ℝ,V)
open GC05 GC06
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
theorem native_strong_ball_inneighborhood (G : FibreTensor (M := M) I)
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    (e : OpenPartialHomeomorph M V)
    (es : ContMDiffOn I Iv ∞ e e.source) (ei : ContMDiffOn Iv I ∞ e.symm e.target)
    (p : M) (hp : p ∈ e.source) (U : Set M) (hU : IsOpen U) (pU : p ∈ U) :
    let g := nativeChartMatrix I G e
    ∃ (D : GC03Data g {e p} e.target e.target) (B : GC05Data D) (c w : ℝ),
      0 < c ∧ 0 < w ∧ StrongNormalBall B e.target (e p) c w ∧
      pathBall g e.target (e p) c ⊆ e.target ∧
      let S := e.symm '' pathBall g e.target (e p) c
      p ∈ S ∧ IsOpen S ∧ closure S ⊆ U := by
  intro g
  have smooth (x : V) (hx : x ∈ e.target) (i j : Fin m) :=
    native_matrix_smooth I G sm e ei x hx i j
  have so (i j : Fin m) : ContDiffOn ℝ ∞ (fun x => g x i j) e.target :=
    fun x hx => (smooth x hx i j).contDiffWithinAt
  have positive := native_matrix_positive I G sym pos e ei es
  have sub : ({e p} : Set V) ⊆ e.target := singleton_subset_iff.mpr (e.map_source hp)
  let D := buildGC03 g {e p} e.target e.target isCompact_singleton sub e.open_target Subset.rfl e.open_target so positive
  let sm' := fun x (hx : x ∈ e.target) i j => smooth x hx i j
  let nd := fun x (hx : x ∈ e.target) => (positive x hx).det_pos.ne'
  let A := buildGC04 D sub e.open_target Subset.rfl sm' nd
  let B := buildGC05 D A isCompact_singleton sub e.open_target Subset.rfl sm' nd
  let C := buildGC06 D A B isCompact_singleton sub e.open_target Subset.rfl e.open_target so positive
  obtain ⟨W,hWp,hWclosed,hWU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds pU)
  have target := (e.symm.continuousOn_toFun.continuousAt (e.open_target.mem_nhds (e.map_source hp))).preimage_mem_nhds
    (show W ∈ 𝓝 (e.symm (e p)) by rwa [e.left_inv hp])
  obtain ⟨w,hw,win⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds (e.map_source hp)) target)
  obtain ⟨c,hc,H⟩ := C.strong_balls w hw
  have ball := H (e p) (mem_singleton _)
  have fit := fun x (hx : x ∈ pathBall g e.target (e p) c) => win (ball.contained hx)
  have tt : pathBall g e.target (e p) c ⊆ e.target := fun x hx => (fit x hx).1
  refine ⟨D,B,c,w,hc,hw,ball,tt,⟨e p,ball.center,e.left_inv hp⟩,
    e.symm.isOpen_image_of_subset_source ball.isOpen tt,?_⟩
  apply Subset.trans _ hWU
  apply hWclosed.closure_subset_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (fit x hx).2
#print axioms native_strong_ball_inneighborhood
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
