import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03ChartContainmentFixed
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03
theorem compact_geodesics_in_chart {m : ℕ} (g : MetricCoeff m) (K : Set (Coord m × Coord m))
    (hK : IsCompact K) (U : Set (Coord m)) (hU : IsOpen U)
    (hz : ∀ z ∈ K, z.1 ∈ U)
    (hs : ∀ z ∈ K, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) z.1)
    (hn : ∀ z ∈ K, (g z.1).det ≠ 0) :
    ∃ ε > 0, ∃ V : Set (Coord m × Coord m), IsOpen V ∧ K ⊆ V ∧
      ∀ x ∈ V, ∃ Y : ℝ → Coord m × Coord m, Y 0 = x ∧
        ∀ t ∈ Ioo (-ε) ε, (Y t).1 ∈ U ∧ HasDerivAt Y (spray g (Y t)) t := by
  choose δ hd F hF using fun z : K =>
    geodesics_in_chart g z.val (hs z z.property) (hn z z.property) U hU (hz z z.property)
  let B := fun z : K => Metric.ball z.val (δ z)
  have cover : K ⊆ ⋃ z : K, B z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self (hd ⟨z,hz⟩)⟩
  obtain ⟨s,hcover⟩ := hK.elim_finite_subcover B (fun _ => Metric.isOpen_ball) cover
  have minpos (a : Finset K) : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ a, ε ≤ δ z := by
    classical
    induction a using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert b a hb ih =>
      obtain ⟨e,he,hle⟩ := ih
      refine ⟨min e (δ b),lt_min he (hd b),?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle z h)
  obtain ⟨ε,he,hle⟩ := minpos s
  refine ⟨ε,he,⋃ z ∈ s, B z,isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball,hcover,?_⟩
  intro x hx
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨h0,htraj⟩ := hF z x hx
  exact ⟨fun t => F z (x,t),h0,fun t ht => htraj t
    ⟨lt_of_le_of_lt (neg_le_neg (hle z hz)) ht.1,ht.2.trans_le (hle z hz)⟩⟩
#print axioms compact_geodesics_in_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03
