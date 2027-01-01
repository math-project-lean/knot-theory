import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11PositiveNormalJacobian
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11ClosedNativeConnector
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

/-- A genuine positive-Jacobian chart relative to the chosen ordinary physical
chart e; the statement applies equally to closed intersections and signed cuts. -/
theorem positive_physical_star (P : ClosedNativePatch I G e p)
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v,G q u v = G q v u)
    (pos : ∀ q v,v ≠ 0 → 0 < G q v v) (T : Set M) (sub : T ⊆ P.carrier)
    (x : M) (hx : x ∈ T) (star : StarConvex ℝ 0 (P.coord x '' T)) :
    let f := normalLog P.B (e.chart x)
    let ex := fun v : Coord m => (P.B.chart (e.chart x,v)).2
    let L := fderiv ℝ ex 0
    L.det ≠ 0 ∧ StarConvex ℝ 0 ((fun y => L (P.coord x y)) '' T) ∧
      ∀ y ∈ T,0 < (fderiv ℝ (fun b => L (f b)) (e.chart y)).det := by
  intro f ex L
  let A := e.chart '' T
  have ee : normalLog P.B (e.chart x) '' A = P.coord x '' T := by rw [Set.image_image]; rfl
  have dom : ∀ a ∈ A,(e.chart x,a) ∈ P.B.chart.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact (P.pair _ (P.location (sub hx)).2 _ (P.location (sub hy)).2).1
  have g := P.curve_laws sm sym pos x x (sub hx) (sub hx)
  have z := g.2.2.2.2 0 (by norm_num)
  rw [g.1,zero_smul] at z
  have zo : 0 ∈ normalLog P.B (e.chart x) '' A := ee ▸ ⟨x,hx,z⟩
  obtain ⟨nz,ss,pp⟩ := positive_normal_log_on_star P.B (e.chart x) A dom zo (ee ▸ star)
  refine ⟨nz,?_,fun y hy => pp _ ⟨y,hy,rfl⟩⟩
  change StarConvex ℝ 0 ((fun a => L (normalLog P.B (e.chart x) a)) '' (e.chart '' T)) at ss
  rw [Set.image_image] at ss
  exact ss
#print axioms positive_physical_star
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11.ClosedNativePatch
