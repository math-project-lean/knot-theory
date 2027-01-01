import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11CalibratedConjugateChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OrdinaryManifoldChart
noncomputable section
set_option autoImplicit false
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC02 GC03 GC04 GC05 GC06 GC07
variable {m : ℕ} {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]
theorem signed_normalized_physical_chart (G : FibreTensor (M:=Y) 𝓘(ℝ,E))
    (sm : ChartSmoothTensorOn 𝓘(ℝ,E) G univ)
    (sym : ∀ q u v,G q u v = G q v u) (pos : ∀ q v,v ≠ 0 → 0 < G q v v)
    (J : E ≃L[ℝ] Coord m) (p : Y) (P : ClosedNativePatch 𝓘(ℝ,E) G (ordinaryManifoldChart J p) p)
    (T : Set Y) (sub : T ⊆ P.carrier) (x : Y) (hx : x ∈ T) (star : StarConvex ℝ 0 (P.coord x '' T))
    (R : E →L[ℝ] E) (s : Y → ℝ) (cal : ∀ y ∈ T,0 < R.det * s y) :
    let e := ordinaryManifoldChart J p
    let ex := fun v : Coord m => (P.B.chart (e.chart x,v)).2
    let A := fderiv ℝ ex 0
    let f := fun z => A (normalLog P.B (e.chart x) z)
    let H := fun u : E => R (J.symm (f (J u)))
    StarConvex ℝ 0 ((fun y => H (chartAt E p y)) '' T) ∧
      ∀ y ∈ T,0 < (fderiv ℝ H (chartAt E p y)).det * s y := by
  intro e ex A f H
  obtain ⟨nz,st,positive⟩ := P.positive_physical_star sm sym pos T sub x hx star
  refine ⟨?_,?_⟩
  · have st' := corrected_star_image J R _ st
    rw [Set.image_image] at st'
    exact st'
  · intro y hy
    have py := (P.pair _ (P.location (sub hx)).2 _ (P.location (sub hy)).2).1
    obtain ⟨ou,_,sf,_⟩ := normalLog_coordinates P.B (e.chart x)
    have df : DifferentiableAt ℝ f (e.chart y) := A.differentiableAt.comp _
      ((sf.contDiffAt (ou.mem_nhds py)).differentiableAt (by simp))
    exact calibrated_chart_conjugation J R f _ _ df (positive y hy) (cal y hy)
#print axioms signed_normalized_physical_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
