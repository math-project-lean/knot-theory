import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07CommonComparisonWindow
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
/-- A compatible auxiliary metric, not a hypothesized global Riemannian
distance. Every two intersecting small sets are in the same larger chart ball
selected at the first center. This is uniform even across chart borders. -/
theorem compact_star_radius {Y : Type*} [PseudoMetricSpace Y] (F : Set Y) (hF : IsCompact F)
    (W : F → Set Y) (op : ∀ p, IsOpen (W p)) (cen : ∀ p : F, p.val ∈ W p) :
    ∃ r > 0, ∀ p : F, ∃ k : F, ∀ q : Y, ∀ U V : Set Y,
      U ⊆ ball p.val r → V ⊆ ball q r → (U ∩ V).Nonempty → U ∪ V ⊆ W k := by
  classical
  choose R Rpos inc using fun p : F => Metric.isOpen_iff.mp (op p) p.val (cen p)
  let O := fun p : F => ball p.val (R p/4)
  obtain ⟨s,hs⟩ := hF.elim_finite_subcover O (fun p => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (by simpa [O] using div_pos (Rpos ⟨x,hx⟩) (by norm_num : (0:ℝ)<4))⟩)
  have finite (a : Finset F) : ∃ r > 0, ∀ k ∈ a, r ≤ R k/4 := by
    induction a using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | insert i a _ ih =>
      obtain ⟨r,hr,h⟩ := ih
      refine ⟨min r (R i/4),lt_min hr (div_pos (Rpos i) (by norm_num)),?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h k hk)
  obtain ⟨r,hr,small⟩ := finite s
  refine ⟨r,hr,?_⟩
  intro p
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hs p.property)
  obtain ⟨hks,hpk⟩ := mem_iUnion.mp hk
  have pk : dist p.val k.val < R k/4 := hpk
  refine ⟨k,?_⟩
  intro q U V hu hv inter x hx
  apply inc k
  change dist x k.val < R k
  obtain ⟨z,hz,hz'⟩ := inter
  have zp : dist z p.val < r := hu hz
  have qz : dist q z < r := by simpa [dist_comm] using (show dist z q < r from hv hz')
  obtain hx|hx := hx
  · have xp : dist x p.val < r := hu hx
    linarith [small k hks,dist_triangle x p.val k.val]
  · have xq : dist x q < r := hv hx
    linarith [small k hks,dist_triangle x q z,dist_triangle x z p.val,dist_triangle x p.val k.val]
#print axioms compact_star_radius
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
