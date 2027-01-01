import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Atlas
import KnotHolonomy.ContractRevision20261125.P003.BoundaryL2

/-! Compactness converts continuous full-chart representatives into a global
bound, using their proved physical norm readback. This does not require a
deleted-axis compact support condition or an integrability field in a core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalBounds
open KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u v w
variable {M : Type u} [TopologicalSpace M] [CompactSpace M]
  {X : Type v} {F : Type w} [NormedAddCommGroup F]

theorem bounded_of_local_bounds (ι : X → M) (f : X → F)
    (h : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ C : ℝ, ∀ q : X, ι q ∈ U → ‖f q‖ ≤ C) :
    ∃ C : ℝ, ∀ q : X, ‖f q‖ ≤ C := by
  classical
  choose U hU hp C hC using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU (by
    intro p hp'
    exact mem_iUnion.mpr ⟨p,hp p⟩)
  refine ⟨∑ p ∈ s, max (C p) 0,?_⟩
  intro q
  obtain ⟨p,hps,hqp⟩ := mem_iUnion₂.mp (hs (mem_univ (ι q)))
  exact (hC p q hqp).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun _ _ => le_max_right _ _) hps))

variable (A : NativeAtlasData M) (ι : X → M) (f : X → F)
  {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)]

/-- The chart projection is open at the actual axis as well as on the regular
part. Full-chart continuity supplies a neighborhood bound; the physical norm
identity transfers it to every original point in that neighborhood. -/
theorem local_bound_of_chart_readback
    (T : ∀ i, A.Model → V i)
    (hT : ∀ i, ContinuousOn (T i) (A.domain i))
    (hread : ∀ i x, x ∈ A.domain i → ∀ q : X,
      A.projection i x = ι q → ‖T i x‖ = ‖f q‖) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ C : ℝ, ∀ q : X, ι q ∈ U → ‖f q‖ ≤ C := by
  obtain ⟨i,x,hx,hxp⟩ := A.covers p
  have hc : ContinuousAt (fun y => ‖T i y‖) x :=
    ((hT i).continuousAt ((A.domain_open i).mem_nhds hx)).norm
  have hb : ∀ᶠ y in 𝓝 x, ‖T i y‖ < ‖T i x‖ + 1 :=
    hc.eventually (isOpen_Iio.mem_nhds (lt_add_one _))
  obtain ⟨W,hWsub,hW,hxW⟩ := mem_nhds_iff.mp
    (hb.and ((A.domain_open i).mem_nhds hx))
  have hWD : W ⊆ A.domain i := fun y hy => (hWsub hy).2
  refine ⟨A.projection i '' W,A.projection_open i W hW hWD,⟨x,hxW,hxp⟩,
    ‖T i x‖+1,?_⟩
  intro q hq
  obtain ⟨y,hy,hyq⟩ := hq
  rw [← hread i y (hWD hy) q hyq]
  exact (hWsub hy).1.le

theorem bounded_of_chart_readback
    (T : ∀ i, A.Model → V i)
    (hT : ∀ i, ContinuousOn (T i) (A.domain i))
    (hread : ∀ i x, x ∈ A.domain i → ∀ q : X,
      A.projection i x = ι q → ‖T i x‖ = ‖f q‖) :
    ∃ C : ℝ, ∀ q : X, ‖f q‖ ≤ C :=
  bounded_of_local_bounds ι f (local_bound_of_chart_readback A ι f T hT hread)

theorem memLp_of_chart_readback [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (T : ∀ i, A.Model → V i)
    (hT : ∀ i, ContinuousOn (T i) (A.domain i))
    (hread : ∀ i x, x ∈ A.domain i → ∀ q : X,
      A.projection i x = ι q → ‖T i x‖ = ‖f q‖)
    (hmeas : AEStronglyMeasurable f μ) : MemLp f 2 μ := by
  obtain ⟨C,hC⟩ := bounded_of_chart_readback A ι f T hT hread
  exact MemLp.of_bound hmeas C (Eventually.of_forall hC)

#print axioms bounded_of_chart_readback
#print axioms memLp_of_chart_readback

end KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalBounds
