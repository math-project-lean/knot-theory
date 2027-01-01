import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11PhysicalClosedNormalPatch
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11CommonClosedNormalStar
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11.ClosedNativePatch
open GC02 GC03 GC04 GC05 GC06 GC07
variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
variable {G : FibreTensor (M:=M) I} {e : OrdinaryChart (M:=M) I m} {p : M}
def curve (P : ClosedNativePatch I G e p) (x y : M) (t : ℝ) := e.chart.symm (normalPath P.B (e.chart x,e.chart y) t).1
def coord (P : ClosedNativePatch I G e p) (x y : M) := normalLog P.B (e.chart x) (e.chart y)
theorem curve_laws (P : ClosedNativePatch I G e p) (sm : ChartSmoothTensorOn I G univ)
    (sym : ∀ q u v,G q u v = G q v u) (pos : ∀ q v,v ≠ 0 → 0 < G q v v)
    (x y : M) (hx : x ∈ P.carrier) (hy : y ∈ P.carrier) :
    P.curve x y 0 = x ∧ P.curve x y 1 = y ∧ NativeGeo (m:=m) I G (P.curve x y) ∧
    MapsTo (P.curve x y) (Icc 0 1) P.carrier ∧
    ∀ t ∈ Icc (0:ℝ) 1,P.coord x (P.curve x y t) = t • P.coord x y := by
  have xx := P.location hx
  have yy := P.location hy
  have J := P.pair _ xx.2 _ yy.2
  have L := normalPath_laws P.A P.B _ J.1
  refine ⟨(congrArg e.chart.symm (congrArg Prod.fst L.1)).trans (e.chart.left_inv xx.1),
    (congrArg e.chart.symm L.2.1).trans (e.chart.left_inv yy.1),?_,?_,?_⟩
  · exact geo_of_local_lift I G sm sym pos e _ (fun t ht => ⟨P.fit (J.2 t ht),(L.2.2 t ht).2.1⟩)
  · exact fun t ht => ⟨_,J.2 t ht,rfl⟩
  · intro t ht
    unfold coord curve; rw [e.chart.right_inv (P.fit (J.2 t ht))]
    exact log_normal_segment P.B Subset.rfl _ _ J.1 t ht
theorem inside_sub (P : ClosedNativePatch I G e p) : P.inside ⊆ P.carrier :=
  Set.image_mono subset_closure
#print axioms curve_laws
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11.ClosedNativePatch
