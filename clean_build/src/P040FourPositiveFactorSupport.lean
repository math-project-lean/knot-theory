import P040FourPositiveProductSupport

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set Function Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXSupport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GC02 GC03 GC05 GC07 GC11 PD04 PD05 PD06 P040FourOrientation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (V 4) M]
    [IsManifold 𝓘(ℝ,V 4) ∞ M] [CompactSpace M] [T2Space M]

/-- The factor family uses the same original native stars, physical
positive chart transitions, and literal four-cube as the product family. -/
theorem positive_four_support (O : SmoothOrientation (n:=4) M)
    (G : FibreTensor (M:=M) 𝓘(ℝ,V 4))
    (sm : ChartSmoothTensorOn 𝓘(ℝ,V 4) G univ)
    (sym : ∀ q u v,G q u v=G q v u) (pos : ∀ q v,v≠0 → 0<G q v v)
    (K W : Set M) (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ L : Set M, K ⊆ interior L ∧ IsCompact L ∧ L ⊆ W ∧
      Subsingleton (supportH 5 L) ∧ allPointRestrictionInjective 4 L ∧
      ∃ z : supportH 4 L, positiveReadback (X:=M) 4
        (primitivePointOrientation 4 literalFourClass
          (fourPointChart O) (fourPointChart_source O)) z := by
  classical
  choose U uo up us R rr cal using (fun p : M => actualOrientationCoefficientWindow O p)
  let J : V 4 ≃L[ℝ] Coord 4 := ContinuousLinearEquiv.ofFinrankEq (by simp [V,Coord])
  obtain ⟨P,fit,stars⟩ := indexed_closed_stars 𝓘(ℝ,V 4) G sm sym pos
    (fun p : K => p.val) (ordinaryManifoldChart J) (ordinaryManifoldChart_center J)
    (fun p => W ∩ U p.val) (fun p => hW.inter (uo p.val))
    (fun p => ⟨hKW p.property,up p.val⟩)
  obtain ⟨a,cover⟩ := hK.elim_finite_subcover (fun p : K => (P p).inside)
    (fun p => (P p).inside_open)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,(fit ⟨y,hy⟩).1⟩)
  let X := fun p : K => (P p).carrier
  let L := ⋃ p ∈ a, X p
  have compact : IsCompact L := by
    have closed : IsClosed L := isClosed_biUnion_finset (fun p _ => (P p).carrier_compact.isClosed)
    exact closed.isCompact
  have cov : K ⊆ interior L := by
    intro y hy
    obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp (cover hy)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((P p).inside_open.mem_nhds h)
      (fun z hz => mem_iUnion₂.mpr ⟨p,hp,(P p).inside_sub hz⟩))
  have sub : L ⊆ W := by
    intro y hy
    obtain ⟨p,_,hp⟩ := mem_iUnion₂.mp hy
    exact ((fit p).2 hp).1
  have geom : SignedFiniteChartGeometry (fourPointChart O) X := by
    intro b bn ne
    obtain ⟨i,hi⟩ := bn
    let A := ⋂ j∈(b : Set K),X j
    have eq : closedStarIntersection X b = A := by ext y; simp [closedStarIntersection,A]
    rw [eq] at ne
    obtain ⟨q,hq⟩ := ne
    have sa : A ⊆ (P i).carrier := fun _ h => mem_iInter₂.mp h i hi
    have st := stars (b : Set K) i hi q hq
    obtain ⟨e,es,estar,ep⟩ := four_positive_factor O G sm sym pos J i.val
      (P i) A sa q hq st (R i.val)
      (fun y hy => cal _ y ((fit i).2 (sa hy)).2)
    refine ⟨e,?_⟩
    rw [eq]
    exact ⟨es,estar,ep⟩
  obtain ⟨h5,h4,z,hz,_⟩ := PD05.actual.positive4 (fourPointChart O) (fourPointChart_source O)
    X (fun i => (P i).carrier_compact) geom a
  exact ⟨L,cov,compact,sub,h5 5 (by decide),h4,z,hz⟩

/-- On the whole original compact four-manifold, point restrictions
separate classes and there is a unique actual positive fundamental class. -/
theorem positive_four_whole (O : SmoothOrientation (n:=4) M)
    (G : FibreTensor (M:=M) 𝓘(ℝ,V 4))
    (sm : ChartSmoothTensorOn 𝓘(ℝ,V 4) G univ)
    (sym : ∀ q u v,G q u v=G q v u) (pos : ∀ q v,v≠0 → 0<G q v v) :
    Subsingleton (supportH 5 (univ : Set M)) ∧ allPointRestrictionInjective 4 (univ : Set M) ∧
      ∃! z : supportH 4 (univ : Set M), positiveReadback (X:=M) 4
        (primitivePointOrientation 4 literalFourClass (fourPointChart O) (fourPointChart_source O)) z := by
  obtain ⟨L,cov,_,_,h5,h4,z,hz⟩ := positive_four_support O G sm sym pos
    univ univ isCompact_univ isOpen_univ Subset.rfl
  have eq : L = univ := subset_antisymm (subset_univ _) (cov.trans interior_subset)
  subst L
  refine ⟨h5,h4,z,hz,?_⟩
  intro w hw
  exact h4 _ _ (fun p => (hw p).trans (hz p).symm)

#print axioms positive_four_support
#print axioms positive_four_whole
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXSupport
