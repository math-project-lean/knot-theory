import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11SignedNormalizedStar
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC02 GC03 GC05 GC07
variable {m : ℕ} {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]
/-- A chart object with an actual smooth inverse on an OPEN target. The whole
(closed, or collar-clipped) intersection is inside its open source. -/
theorem typed_positive_chart (G : FibreTensor (M:=Y) 𝓘(ℝ,E))
    (sm : ChartSmoothTensorOn 𝓘(ℝ,E) G univ)
    (sym : ∀ q u v,G q u v = G q v u) (pos : ∀ q v,v ≠ 0 → 0 < G q v v)
    (J : E ≃L[ℝ] Coord m) (p : Y) (P : ClosedNativePatch 𝓘(ℝ,E) G (ordinaryManifoldChart J p) p)
    (T : Set Y) (sub : T ⊆ P.carrier) (x : Y) (hx : x ∈ T) (star : StarConvex ℝ 0 (P.coord x '' T))
    (R : E →L[ℝ] E) (s : Y → ℝ) (cal : ∀ y ∈ T,0 < R.det * s y) :
    let e := ordinaryManifoldChart J p
    let A := fderiv ℝ (fun v : Coord m => (P.B.chart (e.chart x,v)).2) 0
    let H := fun u : E => R (J.symm (A (normalLog P.B (e.chart x) (J u))))
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) Y E ∞,
      T ⊆ Φ.source ∧ (∀ y, Φ y = H (chartAt E p y)) ∧ StarConvex ℝ 0 (Φ '' T) ∧
      ∀ y ∈ T,0 < (fderiv ℝ H (chartAt E p y)).det * s y := by
  intro e A H
  let f := normalLog P.B (e.chart x)
  let ex := fun v : Coord m => (P.B.chart (e.chart x,v)).2
  let U := (fun y : Coord m => (e.chart x,y)) ⁻¹' P.B.chart.target
  let V := (fun v : Coord m => (e.chart x,v)) ⁻¹' P.B.chart.source
  obtain ⟨ou,ov,sf,se,fm,em,le,lf⟩ := normalLog_coordinates P.B (e.chart x)
  let N : PartialDiffeomorph 𝓘(ℝ,Coord m) 𝓘(ℝ,Coord m) (Coord m) (Coord m) ∞ := {
    toPartialEquiv := {toFun := f,invFun := ex,source := U,target := V,map_source' := fm,map_target' := em,
                       left_inv' := le,right_inv' := lf}
    open_source := ou
    open_target := ov
    contMDiffOn_toFun := sf.contMDiffOn
    contMDiffOn_invFun := se.contMDiffOn }
  let O : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,Coord m) Y (Coord m) ∞ := {
    toPartialEquiv := e.chart.toPartialEquiv
    open_source := e.chart.open_source
    open_target := e.chart.open_target
    contMDiffOn_toFun := e.smooth
    contMDiffOn_invFun := e.inverse }
  have an := (P.positive_physical_star sm sym pos T sub x hx star).1
  have rn : R.det ≠ 0 := fun he => by have hh := cal x hx; rw [he,zero_mul] at hh; exact lt_irrefl _ hh
  let AE := (A.toLinearMap.equivOfDetNeZero an).toContinuousLinearEquiv
  let RE := (R.toLinearMap.equivOfDetNeZero rn).toContinuousLinearEquiv
  let L := AE.trans (J.symm.trans RE)
  let Φ := (O.trans N).trans L.toDiffeomorph.toPartialDiffeomorph
  have ff (y : Y) : Φ y = H (chartAt E p y) := rfl
  have hh := signed_normalized_physical_chart G sm sym pos J p P T sub x hx star R s cal
  refine ⟨Φ,?_,ff,hh.1,hh.2⟩
  intro y hy
  exact ⟨⟨(P.location (sub hy)).1,(P.pair _ (P.location (sub hx)).2 _ (P.location (sub hy)).2).1⟩,mem_univ _⟩
#print axioms typed_positive_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
