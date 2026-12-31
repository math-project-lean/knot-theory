import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedComplementPreservesNativeCoreConnectedness
import KnotHolonomy.ProofExecution20261113.OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell

noncomputable section
open Set Filter Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalWholeCompactBodyB3743
universe u

/-! Compress both actual cylindrical ends by the same positive time change.
The seam and compact core are fixed. Existing B1087 and B1086 supply the
literal blowup and its actual axis-deleted completion, respectively; this
file identifies the entire strict interior, not a selected coordinate ball.
-/

private abbrev SideTime := Completion.EndTime

private theorem time_nonneg (t : SideTime) : 0 ≤ (t : ℝ) := t.property

private def shrinkTime (t : SideTime) : SideTime :=
  ⟨4 * (t : ℝ) / (4 + (t : ℝ)),
    div_nonneg (mul_nonneg (by norm_num) (time_nonneg t)) (by linarith [time_nonneg t])⟩

private theorem shrink_zero : shrinkTime Completion.endTimeZero = Completion.endTimeZero :=
  Subtype.ext (by change 4 * (0 : ℝ) / (4 + 0) = 0; norm_num)

private theorem shrink_lt (t : SideTime) : (shrinkTime t : ℝ) < 4 := by
  change 4 * (t : ℝ) / (4 + (t : ℝ)) < 4
  exact (div_lt_iff₀ (by linarith [time_nonneg t])).mpr (by linarith)

private theorem shrink_pos {t : SideTime} (ht : 0 < (t : ℝ)) :
    0 < (shrinkTime t : ℝ) := by
  change 0 < 4 * (t : ℝ) / (4 + (t : ℝ))
  exact div_pos (mul_pos (by norm_num) ht) (by linarith)

private theorem shrink_continuous : Continuous shrinkTime := by
  have h : Continuous (fun t : SideTime => (4 : ℝ) * t.val / (4 + t.val)) :=
    (continuous_const.mul continuous_subtype_val).div
      (continuous_const.add continuous_subtype_val)
      (fun t => ne_of_gt (by linarith [time_nonneg t]))
  exact h.subtype_mk _

private def expandTime (t : SideTime) (ht : (t : ℝ) < 4) : SideTime :=
  ⟨4 * (t : ℝ) / (4 - (t : ℝ)),
    div_nonneg (mul_nonneg (by norm_num) (time_nonneg t)) (by linarith)⟩

private theorem shrink_expand (t : SideTime) (ht : (t : ℝ) < 4) :
    shrinkTime (expandTime t ht) = t := by
  apply Subtype.ext
  have hd : 0 < 4 - (t : ℝ) := by linarith
  have hv : (0 : ℝ) ≤ 4 * (t : ℝ) / (4 - (t : ℝ)) := time_nonneg (expandTime t ht)
  change 4 * (4 * (t : ℝ) / (4 - (t : ℝ))) /
    (4 + 4 * (t : ℝ) / (4 - (t : ℝ))) = (t : ℝ)
  apply (div_eq_iff (ne_of_gt (by linarith [hv]))).mpr
  field_simp [ne_of_gt hd]; ring

private def shrinkPieces {X : Type*} (A : Set X) :
    Completion.Pieces X A → Completion.Pieces X A :=
  Sum.map id (Prod.map id shrinkTime)

private def shrinkAttach {X : Type*} (A : Set X) :
    Completion.Attach X A → Completion.Attach X A :=
  Quotient.map (shrinkPieces A) (by
    intro x y h
    change Relation.EqvGen (Completion.seam A) x y at h
    change Relation.EqvGen (Completion.seam A) (shrinkPieces A x) (shrinkPieces A y)
    induction h with
    | rel x y h =>
      obtain ⟨a, rfl, rfl⟩ := h
      apply Relation.EqvGen.rel
      refine ⟨a, rfl, ?_⟩
      change Sum.inr (a, shrinkTime Completion.endTimeZero) =
        Sum.inr (a, Completion.endTimeZero)
      rw [shrink_zero]
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂)

private theorem shrink_core {X : Type*} (A : Set X) (x : X) :
    shrinkAttach A (Completion.core A x) = Completion.core A x := rfl

private theorem shrink_end {X : Type*} (A : Set X) (a : A) (t : SideTime) :
    shrinkAttach A (Completion.endMap A (a,t)) =
      Completion.endMap A (a,shrinkTime t) := rfl

private theorem shrink_attach_continuous {X : Type*} [TopologicalSpace X] (A : Set X) :
    Continuous (shrinkAttach A) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact continuous_quotient_mk'.comp
    (continuous_id.sumMap (continuous_id.prodMap shrink_continuous))

private def heightPieces {X : Type*} (A : Set X) : Completion.Pieces X A → ℝ :=
  Sum.elim (fun _ => 0) (fun p => p.2.val)

private def heightAttach {X : Type*} (A : Set X) : Completion.Attach X A → ℝ :=
  Quotient.lift (heightPieces A) (by
    intro x y h
    change Relation.EqvGen (Completion.seam A) x y at h
    induction h with
    | rel x y h => obtain ⟨a, rfl, rfl⟩ := h; rfl
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

private theorem height_attach_continuous {X : Type*} [TopologicalSpace X] (A : Set X) :
    Continuous (heightAttach A) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact continuous_sum_dom.mpr ⟨continuous_const, continuous_subtype_val.comp continuous_snd⟩

private theorem height_core {X : Type*} (A : Set X) (x : X) :
    heightAttach A (Completion.core A x) = 0 := rfl

private theorem height_end {X : Type*} (A : Set X) (a : A) (t : SideTime) :
    heightAttach A (Completion.endMap A (a,t)) = (t : ℝ) := rfl

private theorem height_shrink_lt {X : Type*} (A : Set X) (x : Completion.Attach X A) :
    heightAttach A (shrinkAttach A x) < 4 := by
  refine Quotient.inductionOn x ?_
  intro v
  rcases v with x | ⟨a,t⟩
  · exact (by norm_num : (0 : ℝ) < 4)
  · exact shrink_lt t

private theorem shrink_surject_on_lt {X : Type*} (A : Set X)
    (x : Completion.Attach X A) (hx : heightAttach A x < 4) :
    ∃ y, shrinkAttach A y = x := by
  revert hx
  refine Quotient.inductionOn x ?_
  intro v hv
  rcases v with x | ⟨a,t⟩
  · exact ⟨Completion.core A x, rfl⟩
  · change (t : ℝ) < 4 at hv
    refine ⟨Completion.endMap A (a, expandTime t hv), ?_⟩
    rw [shrink_end, shrink_expand]
    rfl

private theorem ambient_boundary_cases {K : Representative} (disk : ImmersedDisk K)
    (a : Completion.AmbientBoundary disk) :
    a ∈ range (Completion.outerBoundary disk) ∨ a ∈ range (Completion.innerBoundary disk) := by
  have ha := a.property
  change a.val ∈ (𝓡∂ 4).boundary (GlobalBlowup disk) at ha
  rw [global_boundary_collar_ends disk] at ha
  rcases ha with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact Or.inl ⟨s, Subtype.ext hs⟩
  · exact Or.inr ⟨s, Subtype.ext hs⟩

private theorem openEnd_ambient_surface {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (a : Completion.AmbientBoundary disk) (t u : SideTime)
    (ht : 0 < (t : ℝ)) (hu : 0 < (u : ℝ)) :
    Completion.ambientEnd disk (a,u) ∈ range (Completion.surfaceMap disk) ↔
      Completion.ambientEnd disk (a,t) ∈ range (Completion.surfaceMap disk) := by
  let t' : Completion.PositiveTime := ⟨(t : ℝ), ht⟩
  let u' : Completion.PositiveTime := ⟨(u : ℝ), hu⟩
  rcases ambient_boundary_cases disk a with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · change (s,u') ∈ Completion.outerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk) ↔
      (s,t') ∈ Completion.outerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
    rw [G.outerOpenEnd_surface_preimage]
    rfl
  · change (s,u') ∈ Completion.innerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk) ↔
      (s,t') ∈ Completion.innerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
    rw [G.innerOpenEnd_surface_preimage]
    rfl

private theorem shrink_surface_iff {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (x : Completion.Ambient disk) :
    shrinkAttach (Completion.AmbientBoundary disk) x ∈ range (Completion.surfaceMap disk) ↔
      x ∈ range (Completion.surfaceMap disk) := by
  refine Quotient.inductionOn x ?_
  intro v
  rcases v with z | ⟨a,t⟩
  · rfl
  · change Completion.ambientEnd disk (a, shrinkTime t) ∈ range (Completion.surfaceMap disk) ↔
      Completion.ambientEnd disk (a,t) ∈ range (Completion.surfaceMap disk)
    by_cases h : (t : ℝ) = 0
    · have hzero : t = Completion.endTimeZero := Subtype.ext h
      rw [hzero, shrink_zero]
    · have ht : 0 < (t : ℝ) := lt_of_le_of_ne (time_nonneg t) (Ne.symm h)
      exact openEnd_ambient_surface G a t (shrinkTime t) ht (shrink_pos ht)

private def shrinkPhysical {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (q : ASDGeometry.Complement G) : ASDGeometry.Complement G :=
  ⟨shrinkAttach (Completion.AmbientBoundary disk) q.val,
    fun h => q.property ((shrink_surface_iff G q.val).mp h)⟩

private theorem shrink_physical_continuous {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) : Continuous (shrinkPhysical G) :=
  ((shrink_attach_continuous (Completion.AmbientBoundary disk)).comp continuous_subtype_val).subtype_mk _

/-- The original closed cutoff is the weak sublevel of the literal
attachment time, with the entire compact blowup core at time zero. -/
private theorem original_compact_body_eq_sublevel {K : Representative} (disk : ImmersedDisk K) :
    originalCompletionCompactBody disk 4 =
      heightAttach (Completion.AmbientBoundary disk) ⁻¹' Iic (4 : ℝ) := by
  unfold originalCompletionCompactBody
  ext x
  constructor
  · rintro (⟨m,rfl⟩ | ⟨⟨a,t⟩,ht,rfl⟩)
    · exact (by norm_num : (0 : ℝ) ≤ 4)
    · exact ht.2
  · refine Quotient.inductionOn x ?_
    intro v hv
    rcases v with m | ⟨a,t⟩
    · exact Or.inl ⟨m,rfl⟩
    · exact Or.inr ⟨(a,t),⟨mem_univ _,hv⟩,rfl⟩

private theorem interior_height_sublevel {X : Type*} [TopologicalSpace X] (A : Set X) :
    interior (heightAttach A ⁻¹' Iic (4 : ℝ)) = heightAttach A ⁻¹' Iio (4 : ℝ) := by
  apply le_antisymm
  · intro x
    refine Quotient.inductionOn x ?_
    intro v hv
    rcases v with x | ⟨a,t⟩
    · exact (by norm_num : (0 : ℝ) < 4)
    · let upperTime (s : ℝ) : SideTime := ⟨max s 0, show (0 : ℝ) ≤ max s 0 from le_max_right s 0⟩
      let g (s : ℝ) := Completion.endMap A (a, upperTime s)
      have htmap : Continuous upperTime := (continuous_id.max continuous_const).subtype_mk _
      have hg : Continuous g := (Completion.endMap_continuous A).comp
        (continuous_const.prodMk htmap)
      have hopen : IsOpen (g ⁻¹' interior (heightAttach A ⁻¹' Iic (4 : ℝ))) :=
        isOpen_interior.preimage hg
      have hsub : g ⁻¹' interior (heightAttach A ⁻¹' Iic (4 : ℝ)) ⊆ Iic (4 : ℝ) := by
        intro s hs
        change g s ∈ interior (heightAttach A ⁻¹' Iic (4 : ℝ)) at hs
        have hs0 : g s ∈ heightAttach A ⁻¹' Iic (4 : ℝ) :=
          interior_subset (s := heightAttach A ⁻¹' Iic (4 : ℝ)) hs
        change max s 0 ≤ 4 at hs0
        exact (le_max_left s 0).trans hs0
      have hlift : upperTime (t : ℝ) = t := Subtype.ext (max_eq_left (time_nonneg t))
      have htinside : (t : ℝ) ∈ g ⁻¹' interior (heightAttach A ⁻¹' Iic (4 : ℝ)) := by
        change Completion.endMap A (a, upperTime (t : ℝ)) ∈
          interior (heightAttach A ⁻¹' Iic (4 : ℝ))
        rw [hlift]
        exact hv
      have hs := interior_maximal hsub hopen htinside
      rw [interior_Iic] at hs
      exact hs
  · refine interior_maximal ?_ (isOpen_Iio.preimage (height_attach_continuous A))
    intro x hx
    change heightAttach A x < 4 at hx
    change heightAttach A x ≤ 4
    exact hx.le

private theorem shrink_physical_range {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) :
    range (shrinkPhysical G) =
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ⁻¹'
        (heightAttach (Completion.AmbientBoundary disk) ⁻¹' Iio (4 : ℝ)) := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    exact height_shrink_lt (Completion.AmbientBoundary disk) x.val
  · intro hq
    have hlt : heightAttach (Completion.AmbientBoundary disk) q.val < 4 := hq
    obtain ⟨y,hy⟩ := shrink_surject_on_lt (Completion.AmbientBoundary disk) q.val hlt
    have hOffAxis : y ∉ range (Completion.surfaceMap disk) := by
      intro h
      have hs := (shrink_surface_iff G y).mpr h
      rw [hy] at hs
      exact q.property hs
    exact ⟨⟨y,hOffAxis⟩, Subtype.ext hy⟩

theorem the_marked_component_is_the_whole_actual_compact_body_off_axis :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (mark : ASDGeometry.Complement S.completion),
    let Body : Set (ASDGeometry.Complement S.completion) :=
      Subtype.val ⁻¹' interior (originalCompletionCompactBody disk 4)
    mark ∈ Body → connectedComponentIn Body mark = Body := by
  intro K disk ν omega S mark Body hMark
  have hCore : PreconnectedSpace (GlobalBlowup disk) :=
    (OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell.same_actual_global_blowup_is_connected_over_the_same_shell
      disk).2.2.2.2
  let : PreconnectedSpace (ASDGeometry.Complement S.completion) :=
    (OriginalASDCompletedComplementPreservesNativeCoreConnectedness.same_native_completion_and_deleted_axis_are_preconnected_from_the_actual_core
      S hCore).2.2.2
  have hBody : Body = range (shrinkPhysical S.completion) := by
    change Subtype.val ⁻¹' interior (originalCompletionCompactBody disk 4) = _
    rw [original_compact_body_eq_sublevel disk, interior_height_sublevel, shrink_physical_range]
  have hConn : IsPreconnected Body := hBody.symm ▸
    isPreconnected_range (shrink_physical_continuous S.completion)
  exact hConn.connectedComponentIn hMark

end KnotHolonomy.ProofExecution20261113.OriginalWholeCompactBodyB3743
