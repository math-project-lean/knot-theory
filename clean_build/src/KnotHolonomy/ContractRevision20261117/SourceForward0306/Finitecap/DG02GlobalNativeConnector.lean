import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC02 GC03 GC07
variable {m : ℕ} {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    {G : FibreTensor (M:=Y) I} {F M collar : Set Y} {height : Y → ℝ}
variable (Z : GC07Data I m G F M collar height)
def diagonalWindow : Set (Y × Y) := ⋃ i ∈ Z.centers, Z.ball i ×ˢ Z.ball i
theorem diagonalWindow_open : IsOpen (diagonalWindow Z) :=
  isOpen_iUnion fun i => isOpen_iUnion fun _ => (Z.open_ball i).prod (Z.open_ball i)
theorem diagonalWindow_contains {p : Y} (hp : p ∈ F) : (p,p) ∈ diagonalWindow Z := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (Z.cover_F hp)
  obtain ⟨hc,hm⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hc,hm,hm⟩⟩
theorem global_connector (q : diagonalWindow Z) :
    ∃ c : ℝ → Y, c 0 = q.val.1 ∧ c 1 = q.val.2 ∧ NativeGeo (m:=m) I G c ∧
      ∀ i : F, q.val.1 ∈ Z.ball i → q.val.2 ∈ Z.ball i → MapsTo c (Icc 0 1) (Z.ball i) := by
  let J := {i : F | q.val.1 ∈ Z.ball i ∧ q.val.2 ∈ Z.ball i}
  obtain ⟨i,hi⟩ := mem_iUnion.mp q.property
  obtain ⟨hc,hm⟩ := mem_iUnion.mp hi
  have nJ : J.Nonempty := ⟨i,hm⟩
  have law := (Z.intersections J nJ).1
  have h1 : q.val.1 ∈ ⋂ i ∈ J,Z.ball i := mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hi.1
  have h2 : q.val.2 ∈ ⋂ i ∈ J,Z.ball i := mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hi.2
  obtain ⟨c,c0,c1,cg,cm⟩ := law.1 _ h1 _ h2
  exact ⟨c,c0,c1,cg,fun i hi hj t ht => mem_iInter.mp (mem_iInter.mp (cm ht) i) (show i ∈ J from ⟨hi,hj⟩)⟩
def chosenConnector (q : diagonalWindow Z) := (global_connector Z q).choose
theorem chosenConnector_unique (q : diagonalWindow Z) (i : F) (h0 : q.val.1 ∈ Z.ball i)
    (h1 : q.val.2 ∈ Z.ball i) (c : ℝ → Y) (c0 : c 0 = q.val.1) (c1 : c 1 = q.val.2)
    (cg : NativeGeo (m:=m) I G c) (cm : MapsTo c (Icc 0 1) (Z.ball i)) :
    EqOn (chosenConnector Z q) c (Icc 0 1) := by
  have A := (global_connector Z q).choose_spec
  have L : GeodesicBallLaws (m:=m) I G (Z.ball i) := by simpa using (Z.intersections {i} (singleton_nonempty i)).1
  exact L.2 _ _ A.2.2.1 cg (A.1.trans c0.symm) (A.2.1.trans c1.symm) (A.2.2.2 i h0 h1) cm
#print axioms global_connector
#print axioms chosenConnector_unique
#print axioms diagonalWindow_contains
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
