import P053E28FiniteJets

/-! A produced invariant native cutoff descends to the actual coarse
space without deleting axis fibres. Smoothness on every original native
chart follows from the actual complete overlap lifts. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 700000
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open P038.Cutoffs
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model}

def coarseCutoff (c : NativeCutoff A i K) (q : M) : ℝ :=
  if h : ∃ z ∈ A.domain i, A.projection i z = q then c.value h.choose else 0

theorem coarseCutoff_on (c : NativeCutoff A i K) (z : A.Model) (hz : z ∈ A.domain i) :
    coarseCutoff c (A.projection i z) = c.value z := by
  have h : ∃ y ∈ A.domain i, A.projection i y = A.projection i z := ⟨z,hz,rfl⟩
  rw [coarseCutoff, dif_pos h]
  obtain ⟨g,hg⟩ := (A.projection_fibres i h.choose z h.choose_spec.1 hz).mp h.choose_spec.2
  exact (c.invariant g h.choose h.choose_spec.1).symm.trans (congrArg c.value hg)

theorem coarseCutoff_zero_outside (c : NativeCutoff A i K) (q : M)
    (hq : q ∉ A.projection i '' c.carrier) : coarseCutoff c q = 0 := by
  unfold coarseCutoff
  split_ifs with h
  · by_contra hn
    exact hq ⟨h.choose,c.support_subset (subset_tsupport _ hn),h.choose_spec.2⟩
  · rfl

theorem coarseCutoff_support (c : NativeCutoff A i K) :
    tsupport (coarseCutoff c) ⊆ A.projection i '' c.carrier := by
  apply closure_minimal _
    (c.compact_carrier.image_of_continuousOn
      ((A.projection_continuous i).mono c.carrier_subset)).isClosed
  intro q hq
  by_contra hn
  exact hq (coarseCutoff_zero_outside c q hn)

theorem coarseCutoff_compact (c : NativeCutoff A i K) : HasCompactSupport (coarseCutoff c) :=
  (c.compact_carrier.image_of_continuousOn
    ((A.projection_continuous i).mono c.carrier_subset)).of_isClosed_subset
      isClosed_closure (coarseCutoff_support c)

theorem coarseCutoff_range (c : NativeCutoff A i K) (q : M) :
    0 ≤ coarseCutoff c q ∧ coarseCutoff c q ≤ 1 := by
  unfold coarseCutoff
  split_ifs with h
  · exact c.range h.choose
  · norm_num

theorem coarseCutoff_one (c : NativeCutoff A i K) (q : M)
    (hq : q ∈ A.projection i '' K) : coarseCutoff c q = 1 := by
  obtain ⟨z,hz,rfl⟩ := hq
  rw [coarseCutoff_on c z (c.carrier_subset (c.plateau_subset (c.contains hz)))]
  exact c.one z (c.contains hz)

/-- This is the original overlap completeness property. It is supplied by
D7.laws in dimension four and BoundaryActualAtlas.lift_complete in dimension
three; it contains no estimate or desired partition conclusion. -/
def NativeLiftComplete (A : NativeAtlasData M) : Prop :=
  ∀ i j x y, x ∈ A.domain i → y ∈ A.domain j → A.projection i x = A.projection j y →
    ∃ a : A.Arrow, A.sourceChart a = i ∧ A.targetChart a = j ∧
      x ∈ A.arrowDomain a ∧ A.arrow a x = y

theorem coarseCutoff_native_smooth (hLift : NativeLiftComplete A)
    (c : NativeCutoff A i K) (j : A.Chart) :
    ContDiffOn ℝ ∞ (coarseCutoff c ∘ A.projection j) (A.domain j) := by
  intro z hz
  by_cases hq : A.projection j z ∈ A.projection i '' c.carrier
  · obtain ⟨y,hy,hyp⟩ := hq
    obtain ⟨a,hs,ht,ha,haz⟩ := hLift j i z y hz (c.carrier_subset hy) hyp.symm
    have hh : ContDiffAt ℝ ∞ (fun w => c.value (A.arrow a w)) z :=
      c.smooth.contDiffAt.comp z
        ((A.arrow_smooth a).contDiffAt ((A.arrowDomain_open a).mem_nhds ha))
    apply (hh.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(A.arrowDomain_open a).mem_nhds ha] with w hw
    have hm := A.arrow_mem a w hw
    have hp := A.arrow_projection a w hw
    rw [hs,ht] at hp
    rw [ht] at hm
    change coarseCutoff c (A.projection j w) = c.value (A.arrow a w)
    rw [← hp, coarseCutoff_on c _ hm]
  · have hc : IsClosed (A.projection i '' c.carrier) :=
      (c.compact_carrier.image_of_continuousOn
        ((A.projection_continuous i).mono c.carrier_subset)).isClosed
    have hproj := (A.projection_continuous j).continuousAt ((A.domain_open j).mem_nhds hz)
    have he : (coarseCutoff c ∘ A.projection j) =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [hproj.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hq)] with w hw
      exact coarseCutoff_zero_outside c _ hw
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

theorem coarse_nested_guard_one {L : Set A.Model} (c : NestedCutoffs A i L)
    (q : M) (hq : q ∈ tsupport (coarseCutoff c.inner)) :
    coarseCutoff c.outer q = 1 := by
  obtain ⟨z,hz,rfl⟩ := coarseCutoff_support c.inner hq
  rw [coarseCutoff_on c.outer z (c.inner.carrier_subset hz)]
  exact c.outer.one z (c.outer.contains (c.middle.plateau_subset (c.middle.contains hz)))

theorem coarse_nested_guard_one_nhds {L : Set A.Model} (c : NestedCutoffs A i L) :
    ∀ᶠ q in 𝓝ˢ (tsupport (coarseCutoff c.inner)), coarseCutoff c.outer q = 1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro q hq
  obtain ⟨z,hz,rfl⟩ := coarseCutoff_support c.inner hq
  have hplateau : z ∈ c.outer.plateau :=
    c.outer.contains (c.middle.plateau_subset (c.middle.contains hz))
  have hopen := A.projection_open i c.outer.plateau c.outer.open_plateau
    (c.outer.plateau_subset.trans c.outer.carrier_subset)
  filter_upwards [hopen.mem_nhds (mem_image_of_mem _ hplateau)] with q hq
  obtain ⟨w,hw,rfl⟩ := hq
  rw [coarseCutoff_on c.outer w (c.outer.carrier_subset (c.outer.plateau_subset hw))]
  exact c.outer.one w hw

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
