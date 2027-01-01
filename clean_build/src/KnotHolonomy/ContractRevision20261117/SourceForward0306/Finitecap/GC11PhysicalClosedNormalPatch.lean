import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11ClosedNormalPieces
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11NormalLogarithmRays
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeBallLaws
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Bundle Manifold Matrix
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC07
open GC02 GC03 GC04
variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
local notation "V" => Coord m
local notation "Iv" => 𝓘(ℝ,V)
open GC05 GC06
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

structure ClosedNativePatch (G : FibreTensor (M:=M) I) (e : OrdinaryChart (M:=M) I m) (p : M) where
  D : GC03Data (nativeChartMatrix I G e.chart) {e.chart p} e.chart.target e.chart.target
  A : GC04Data D
  B : GC05Data D
  c : ℝ
  r : ℝ
  cp : 0 < c
  rp : 0 < r
  strong : StrongNormalBall B e.chart.target (e.chart p) c r
  fit : closure (pathBall (nativeChartMatrix I G e.chart) e.chart.target (e.chart p) c) ⊆ e.chart.target
  pair : ∀ x ∈ closure (pathBall (nativeChartMatrix I G e.chart) e.chart.target (e.chart p) c),
    ∀ y ∈ closure (pathBall (nativeChartMatrix I G e.chart) e.chart.target (e.chart p) c),
    (x,y) ∈ B.chart.target ∧ ∀ t ∈ Icc (0:ℝ) 1,(normalPath B (x,y) t).1 ∈ closure (pathBall (nativeChartMatrix I G e.chart) e.chart.target (e.chart p) c)
variable {I}
namespace ClosedNativePatch
variable {G : FibreTensor (M:=M) I} {e : OrdinaryChart (M:=M) I m} {p : M}
def ball (P : ClosedNativePatch I G e p) := pathBall (nativeChartMatrix I G e.chart) e.chart.target (e.chart p) P.c
def carrier (P : ClosedNativePatch I G e p) := e.chart.symm '' closure P.ball
def inside (P : ClosedNativePatch I G e p) := e.chart.symm '' P.ball
theorem inside_open (P : ClosedNativePatch I G e p) : IsOpen P.inside :=
  e.chart.symm.isOpen_image_of_subset_source P.strong.isOpen (subset_closure.trans P.fit)
theorem carrier_compact (P : ClosedNativePatch I G e p) : IsCompact P.carrier := by
  have cs : IsCompact (closure P.ball) := (isCompact_closedBall (e.chart p) P.r).of_isClosed_subset isClosed_closure
    (closure_minimal (P.strong.contained.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)
  exact cs.image_of_continuousOn (e.chart.continuousOn_symm.mono P.fit)
theorem location (P : ClosedNativePatch I G e p) {q : M} (hq : q ∈ P.carrier) : q ∈ e.chart.source ∧ e.chart q ∈ closure P.ball := by
  obtain ⟨z,hz,rfl⟩ := hq
  exact ⟨e.chart.map_target (P.fit hz),by rwa [e.chart.right_inv (P.fit hz)]⟩
end ClosedNativePatch
variable (I)
theorem build_closed_native_patch (G : FibreTensor (M:=M) I) (sm : ChartSmoothTensorOn I G univ)
    (sym : ∀ q u v,G q u v = G q v u) (pos : ∀ q v,v ≠ 0 → 0 < G q v v)
    (e : OrdinaryChart (M:=M) I m) (p : M) (hp : p ∈ e.chart.source) (U : Set M) (hU : IsOpen U) (pU : p ∈ U) :
    ∃ P : ClosedNativePatch I G e p, p ∈ P.inside ∧ P.carrier ⊆ U := by
  let g := nativeChartMatrix I G e.chart
  have smooth (x : V) (hx : x ∈ e.chart.target) (i j : Fin m) :=
    native_matrix_smooth I G sm e.chart e.inverse x hx i j
  have so (i j : Fin m) : ContDiffOn ℝ ∞ (fun x => g x i j) e.chart.target :=
    fun x hx => (smooth x hx i j).contDiffWithinAt
  have positive := native_matrix_positive I G sym pos e.chart e.inverse e.smooth
  have sub : ({e.chart p} : Set V) ⊆ e.chart.target := singleton_subset_iff.mpr (e.chart.map_source hp)
  let D := buildGC03 g {e.chart p} e.chart.target e.chart.target isCompact_singleton sub e.chart.open_target Subset.rfl e.chart.open_target so positive
  let sm' := fun x (hx : x ∈ e.chart.target) i j => smooth x hx i j
  let nd := fun x (hx : x ∈ e.chart.target) => (positive x hx).det_pos.ne'
  let A := buildGC04 D sub e.chart.open_target Subset.rfl sm' nd
  let B := buildGC05 D A isCompact_singleton sub e.chart.open_target Subset.rfl sm' nd
  let C := buildGC06 D A B isCompact_singleton sub e.chart.open_target Subset.rfl e.chart.open_target so positive

  let Q := e.chart.target ∩ e.chart.symm ⁻¹' U
  have oq : IsOpen Q := e.chart.symm.continuousOn_toFun.isOpen_inter_preimage e.chart.open_target hU
  have pq : e.chart p ∈ Q := ⟨e.chart.map_source hp,by change e.chart.symm (e.chart p) ∈ U; rwa [e.chart.left_inv hp]⟩
  obtain ⟨c,hc,r,hr,H,sub,_,seg⟩ := closed_native_piece_in_window A B C (e.chart p) (mem_singleton _) Q oq pq
  let P : ClosedNativePatch I G e p := ⟨D,A,B,c,r,hc,hr,H,fun _ h => (sub h).1,seg⟩
  refine ⟨P,⟨e.chart p,H.center,e.chart.left_inv hp⟩,?_⟩
  rintro z ⟨y,hy,rfl⟩
  exact (sub hy).2
#print axioms build_closed_native_patch
#print axioms ClosedNativePatch.carrier_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
