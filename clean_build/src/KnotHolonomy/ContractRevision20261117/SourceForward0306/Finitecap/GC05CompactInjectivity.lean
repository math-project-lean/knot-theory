import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC05LocalLog
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03 GC04
/-- Finite subcover of LOCAL inverse neighborhoods → no collisions on ONE
open tube of the whole compact zero section, even with bases just outside K.
The equality of base points comes from the actual endpoint map, not an
assumed global uniqueness theorem on the spray. -/
theorem compact_endpoint_injective {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hK : IsCompact K) (hi : IsOpen inner) (hio : inner ⊆ outer)
    (hs : ∀ p ∈ inner, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ inner, (g p).det ≠ 0) :
    ∃ δ > 0, δ ≤ D.radius ∧ InjOn (endpointPair D) (Metric.thickening δ (phaseZero K)) := by
  classical
  have loc (p : K) : ∃ r > 0, InjOn (endpointPair D) (Metric.ball (p.val,0) (2*r)) := by
    obtain ⟨e,ef,he,_,_,_,_⟩ := local_log D hi hio hs hn p p.property
    obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he)
    refine ⟨r/2,half_pos hr,?_⟩
    rw [← ef,show 2*(r/2) = r by ring]
    exact e.injOn.mono hrS
  choose r hr hloc using loc
  have cover : K ⊆ ⋃ p : K, Metric.ball p.val (r p) :=
    fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,Metric.mem_ball_self (hr _)⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun p : K => Metric.ball p.val (r p)) (fun _ => Metric.isOpen_ball) cover
  have mins (v : Finset K) : ∃ δ > 0, δ ≤ D.radius ∧ ∀ p ∈ v, δ ≤ r p := by
    induction v using Finset.induction_on with
    | empty => exact ⟨D.radius,D.radius_pos,le_rfl,by simp⟩
    | @insert p v hp ih =>
      obtain ⟨d,hd,dR,le⟩ := ih
      refine ⟨min d (r p),lt_min hd (hr p),(min_le_left _ _).trans dR,?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | h
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (le b h)
  obtain ⟨δ,hd,hR,le⟩ := mins s
  refine ⟨δ,hd,hR,?_⟩
  rintro ⟨q,v⟩ hv ⟨q',w⟩ hw eq
  have bases : q = q' := congrArg Prod.fst eq
  subst q'
  obtain ⟨_,⟨p,hp,rfl⟩,hdv⟩ := Metric.mem_thickening_iff.mp hv
  obtain ⟨_,⟨p',_,rfl⟩,hdw⟩ := Metric.mem_thickening_iff.mp hw
  obtain ⟨b,hb,hpb⟩ := mem_iUnion₂.mp (hs hp)
  have dv : dist q p < δ ∧ ‖v‖ < δ := by simpa [Prod.dist_eq] using hdv
  have dw : ‖w‖ < δ := ((show dist q p' < δ ∧ ‖w‖ < δ from by simpa [Prod.dist_eq] using hdw)).2
  have hdist : dist q b.val < 2*r b := by
    have hh := Metric.mem_ball.mp hpb
    linarith [dist_triangle q p b.val,dv.1,le b hb]
  apply hloc b _ _ eq
  · simpa [Metric.mem_ball,Prod.dist_eq] using And.intro hdist (show ‖v‖ < 2*r b by linarith [dv.2,le b hb,hr b])
  · simpa [Metric.mem_ball,Prod.dist_eq] using And.intro hdist (show ‖w‖ < 2*r b by linarith [dw,le b hb,hr b])
#print axioms compact_endpoint_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
