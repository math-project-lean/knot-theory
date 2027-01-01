import GG39bActualNativeCoreWeights

/-! Native chart restrictions and native bumps supported in any prescribed
open neighborhood. Restrictions retain the literal projection, deck action,
and all positive finite group conventions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeOpen
open GC10Primitive1085
variable {X : Type*} [TopologicalSpace X]

def restrictChart (C : Chart X) (U : Set X) (hU : IsOpen U) : Chart X where
  domain := C.domain ∩ C.projection ⁻¹' U
  domain_open := C.projection_continuous.isOpen_inter_preimage C.domain_open hU
  projection := C.projection
  projection_continuous := C.projection_continuous.mono inter_subset_left
  projection_open V hV hVD := C.projection_open V hV (fun z hz => (hVD hz).1)
  order := C.order
  order_pos := C.order_pos
  deck := C.deck
  deck_mem a z hz := ⟨C.deck_mem a z hz.1,by
    change C.projection (C.deck a z)∈U
    rw [C.deck_projection a z hz.1]
    exact hz.2⟩
  deck_zero z hz := C.deck_zero z hz.1
  deck_add a b z hz := C.deck_add a b z hz.1
  deck_projection a z hz := C.deck_projection a z hz.1
  projection_fibres z w hz hw := C.projection_fibres z w hz.1 hw.1
  deck_smooth a := (C.deck_smooth a).mono inter_subset_left

variable [T2Space X] {N : ℕ} (A : Atlas X N)

/-- An actual native bump at any point inside any prescribed open set. -/
theorem seed_in_open (U : Set X) (hU : IsOpen U) (q : X) (hq : q∈U) :
    ∃ F : X → ℝ, Continuous F ∧ HasCompactSupport F ∧ tsupport F⊆U ∧ F q=1 ∧
      (∀ y,F y∈Icc 0 1) ∧ (calculus A).regular F := by
  classical
  obtain ⟨i,z,hz,hzq⟩ := A.covers q
  let C := A.chart i
  let C' := restrictChart C U hU
  have hz' : z∈C'.domain := ⟨hz,by change (A.chart i).projection z∈U;rw [hzq];exact hq⟩
  obtain ⟨K,f,hK,hKD,hf,hf01,hf1,hf0⟩ := orbit_bump C' z hz'
  obtain ⟨L,hL,hLD,hfL⟩ := average_compact_support C' K hK hKD f hf0
  have hLC : L⊆C.domain := fun y hy => (hLD hy).1
  have havg0 : ∀ y∈C.domain,y∉L → average C f y=0 := by
    intro y hy hyL
    by_cases hUy : C.projection y∈U
    · exact hfL y ⟨hy,hUy⟩ hyL
    · have hzero : ∀ a : ZMod C.order, f (C.deck a y)=0 := by
        intro a
        apply hf0
        intro hka
        have hu : C.projection (C.deck a y)∈U := (hKD hka).2
        rw [C.deck_projection a y hy] at hu
        exact hUy hu
      simp only [average,hzero,Finset.sum_const_zero,zero_div]
  let M := C.projection '' L
  have hMc : IsCompact M := hL.image_of_continuousOn (C.projection_continuous.mono hLC)
  have hMU : M⊆U := by rintro _ ⟨y,hy,rfl⟩;exact (hLD hy).2
  let F := descend C (average C f)
  have hF0 : ∀ y∉M,F y=0 := descend_outside C (average C f) L havg0
  have hsm : (calculus A).regular F := by
    intro j w hw
    by_cases hi : (A.chart j).projection w∈C.projection '' C.domain
    · exact (cross_germ A i j (average C f) (average_smooth C f hf)
        (average_invariant C f) w hw hi).contDiffWithinAt
    · have hwM : (A.chart j).projection w∉M := by
        intro h
        exact hi (image_mono hLC h)
      have hc : ContinuousAt (A.chart j).projection w :=
        (A.chart j).projection_continuous.continuousAt ((A.chart j).domain_open.mem_nhds hw)
      have he : (F ∘ (A.chart j).projection)=ᶠ[𝓝 w] 0 := by
        filter_upwards [hc.preimage_mem_nhds (hMc.isClosed.isOpen_compl.mem_nhds hwM)] with y hy
        exact hF0 _ hy
      exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  have hFs : tsupport F⊆M := closure_minimal (fun y hy => by
    by_contra h;exact hy (hF0 y h)) hMc.isClosed
  refine ⟨F,coarse_continuous A F hsm,hMc.of_isClosed_subset isClosed_closure hFs,hFs.trans hMU,?_,?_,hsm⟩
  · rw [←hzq]
    exact (descend_readback C (average C f) (average_invariant C f) z hz).trans
      (average_one C f z hf1)
  · intro y
    by_cases hy : y∈M
    · obtain ⟨w,hw,rfl⟩ := hy
      rw [show F (C.projection w)=average C f w from
        descend_readback C (average C f) (average_invariant C f) w (hLC hw)]
      exact average_range C f hf01 w
    · rw [hF0 y hy]
      norm_num

#print axioms seed_in_open
#print axioms restrictChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeOpen
