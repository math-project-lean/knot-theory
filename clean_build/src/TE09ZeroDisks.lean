import TE09LocalAnalysis

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09LocalAnalysis

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- The actual closed coordinate disk in the original base carrier. -/
def coordinateDisk (e : OpenPartialHomeomorph X V) (r : ℝ) : Set X :=
  e.symm '' Metric.closedBall 0 r

/-- Radius choices for the supplied, unchanged charts. Orientation information
attached to those charts is thus retained verbatim; the constructor only
shrinks radii. -/
structure DisjointCoordinateDisks (Z : Set X) (chart : Z → OpenPartialHomeomorph X V) where
  radius : Z → ℝ
  radius_pos : ∀ z, 0 < radius z
  closedBall_target : ∀ z, Metric.closedBall 0 (radius z) ⊆ (chart z).target
  center : ∀ z, (chart z).symm 0 = (z : X)
  center_mem : ∀ z, (z : X) ∈ coordinateDisk (chart z) (radius z)
  source : ∀ z, coordinateDisk (chart z) (radius z) ⊆ (chart z).source
  compact : ∀ z, IsCompact (coordinateDisk (chart z) (radius z))
  disjoint : Pairwise fun z w =>
    Disjoint (coordinateDisk (chart z) (radius z)) (coordinateDisk (chart w) (radius w))
  zero_exact : ∀ z y, y ∈ coordinateDisk (chart z) (radius z) → (y ∈ Z ↔ y = z)
  inverse_exact : ∀ z v, v ∈ Metric.closedBall 0 (radius z) →
    chart z ((chart z).symm v) = v

/-- Finitely many actual zeros admit mutually disjoint positive-radius
closed disks in their already chosen centered charts. -/
theorem exists_disjoint_coordinate_disks (Z : Set X) (hZ : Z.Finite)
    (chart : Z → OpenPartialHomeomorph X V)
    (hsource : ∀ z, (z : X) ∈ (chart z).source)
    (hcenter : ∀ z, chart z (z : X) = 0) :
    Nonempty (DisjointCoordinateDisks Z chart) := by
  classical
  obtain ⟨U, hU, hdisj⟩ := hZ.t2_separation
  have hsymm : ∀ z, (chart z).symm 0 = (z : X) := by
    intro z
    rw [← hcenter z]
    exact (chart z).left_inv (hsource z)
  have hsmall : ∀ z : Z, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall 0 r ⊆ (chart z).target ∩ (chart z).symm ⁻¹' U z := by
    intro z
    have hopen := (chart z).isOpen_inter_preimage_symm (hU z).2
    have h0 : (0 : V) ∈ (chart z).target ∩ (chart z).symm ⁻¹' U z := by
      constructor
      · rw [← hcenter z]
        exact (chart z).map_source (hsource z)
      · change (chart z).symm 0 ∈ U z
        rw [hsymm z]
        exact (hU z).1
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds h0)
    exact ⟨ε / 2, half_pos hε,
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose r hr hsmall using hsmall
  have htarget : ∀ z, Metric.closedBall 0 (r z) ⊆ (chart z).target :=
    fun z _ hv => (hsmall z hv).1
  have hsubU : ∀ z, coordinateDisk (chart z) (r z) ⊆ U z := by
    intro z y hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact (hsmall z hv).2
  refine ⟨⟨r, hr, htarget, hsymm, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z
    exact ⟨0, Metric.mem_closedBall_self (le_of_lt (hr z)), hsymm z⟩
  · intro z y hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact (chart z).map_target (htarget z hv)
  · intro z
    exact (isCompact_closedBall (0 : V) (r z)).image_of_continuousOn
      ((chart z).symm.continuousOn.mono (htarget z))
  · intro z w hne
    apply (hdisj z.property w.property (fun h => hne (Subtype.ext h))).mono
    · exact hsubU z
    · exact hsubU w
  · intro z y hy
    constructor
    · intro hyZ
      by_contra hne
      exact Set.disjoint_left.mp
        (hdisj z.property hyZ (Ne.symm hne)) (hsubU z hy) (hU y).1
    · rintro rfl
      exact z.property
  · intro z v hv
    exact (chart z).right_inv (htarget z hv)

#print axioms exists_disjoint_coordinate_disks

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09LocalAnalysis
