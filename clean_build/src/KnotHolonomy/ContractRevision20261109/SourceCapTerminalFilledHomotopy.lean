import KnotHolonomy.ContractRevision20261109.SourceCapTerminalLiftData

/-!
Extend the internally constructed half-open lift across the SAME filled cap axis
and terminal time. Continuity at both loci follows from the actual projection
limit theorem, not an assumed continuous extension or altered normal cover.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapTerminalFilledHomotopy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledAxisLimit
open SourceHalfOpenHomotopyLift SourceCapTerminalLiftData

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  {A : Type*} [TopologicalSpace A] (D : TerminalData x d n A)

theorem initial_axis_of_not_cover (a : A)
    (h : D.initial a∉range (capCoverInclusion x d n)) :
    ∃p,D.initial a=capBranchInclusion x d n p := by
  cases he : D.initial a with
  | inl e => exact False.elim (h ⟨e,he.symm⟩)
  | inr p => exact ⟨p,rfl⟩

def terminalFilledHomotopy (q : unitInterval×A) : CapFilledCarrier x d n := by
  classical
  exact if ht : q.1.val<1 then
    if ha : D.initial q.2∈range (capCoverInclusion x d n) then
      capCoverInclusion x d n (terminalComplementLift x d n D
        (⟨q.1.val,q.1.property.1,ht⟩,⟨q.2,ha⟩))
    else D.initial q.2
  else capBranchInclusion x d n (terminalAxisParameter x d n D q.2)

theorem terminalFilledHomotopy_interior (q : unitInterval×A) (ht : q.1.val<1)
    (ha : D.initial q.2∈range (capCoverInclusion x d n)) :
    terminalFilledHomotopy x d n D q=capCoverInclusion x d n
      (terminalComplementLift x d n D (⟨q.1.val,q.1.property.1,ht⟩,⟨q.2,ha⟩)) := by
  simp only [terminalFilledHomotopy,dif_pos ht,dif_pos ha]

theorem terminalFilledHomotopy_one (a : A) :
    terminalFilledHomotopy x d n D (1,a)=
      capBranchInclusion x d n (terminalAxisParameter x d n D a) := by
  exact dif_neg (show ¬(1:unitInterval).val<1 from lt_irrefl (1:ℝ))

theorem terminalFilledHomotopy_projection (q : unitInterval×A) :
    capBranchedProjection x d n (terminalFilledHomotopy x d n D q)=D.base q := by
  by_cases ht : q.1.val<1
  · by_cases ha : D.initial q.2∈range (capCoverInclusion x d n)
    · rw [terminalFilledHomotopy_interior x d n D q ht ha,capBranchedProjection_cover]
      exact terminalComplementLift_projection x d n D
        (⟨q.1.val,q.1.property.1,ht⟩,⟨q.2,ha⟩)
    · obtain ⟨p,hp⟩ := initial_axis_of_not_cover x d n D q.2 ha
      simp only [terminalFilledHomotopy,dif_pos ht,dif_neg ha]
      rw [hp,D.axis_fixed q.1 q.2 p hp]
      rfl
  · have ht1 : q.1=1 := Subtype.ext (le_antisymm q.1.property.2 (le_of_not_gt ht))
    simp only [terminalFilledHomotopy,dif_neg ht]
    change capAxisPointInBall x d (terminalAxisParameter x d n D q.2)=D.base q
    rw [terminalAxisParameter_projection]
    exact congrArg D.base (Prod.ext ht1.symm rfl)

theorem terminalFilledHomotopy_zero (a : A) :
    terminalFilledHomotopy x d n D (0,a)=D.initial a := by
  by_cases ha : D.initial a∈range (capCoverInclusion x d n)
  · rw [terminalFilledHomotopy_interior x d n D (0,a) zero_lt_one ha]
    exact (congrArg (capCoverInclusion x d n)
      (terminalComplementLift_zero x d n D ⟨a,ha⟩)).trans
      (initialCoverReadback_inclusion x d n D ⟨a,ha⟩)
  · unfold terminalFilledHomotopy
    rw [dif_pos (show (0:unitInterval).val<1 from zero_lt_one),dif_neg ha]

theorem terminalFilledHomotopy_axis (t : unitInterval) (a : A) (p : CapSurface x)
    (hp : D.initial a=capBranchInclusion x d n p) :
    terminalFilledHomotopy x d n D (t,a)=capBranchInclusion x d n p := by
  have ha : D.initial a∉range (capCoverInclusion x d n) := by
    rintro ⟨e,he⟩
    exact capCoverInclusion_ne_branch x d n e p (he.trans hp)
  by_cases ht : t.val<1
  · simp only [terminalFilledHomotopy,dif_pos ht,dif_neg ha,hp]
  · simp only [terminalFilledHomotopy,dif_neg ht]
    apply congrArg (capBranchInclusion x d n)
    apply (sourceCap x d).isClosedEmbedding.injective
    have h := terminalAxisParameter_projection x d n D a
    rw [D.axis_fixed 1 a p hp] at h
    exact congrArg Subtype.val h

def terminalInteriorLocus : Set (unitInterval×A) :=
  {q | q.1.val<1 ∧ q.2∈initialCoverLocus x d n D}

theorem terminalInteriorLocus_isOpen : IsOpen (terminalInteriorLocus x d n D) :=
  (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
    ((initialCoverLocus_isOpen x d n D).preimage continuous_snd)

def terminalInteriorParameters :
    C(terminalInteriorLocus x d n D,OpenTime×initialCoverLocus x d n D) where
  toFun q := (⟨q.val.1.val,q.val.1.property.1,q.property.1⟩,⟨q.val.2,q.property.2⟩)
  continuous_toFun :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

theorem terminalFilledHomotopy_continuousOn_interior :
    ContinuousOn (terminalFilledHomotopy x d n D) (terminalInteriorLocus x d n D) := by
  rw [continuousOn_iff_continuous_restrict]
  have he : (fun q : terminalInteriorLocus x d n D => terminalFilledHomotopy x d n D q.val)=
      fun q => capCoverInclusion x d n
        (terminalComplementLift x d n D (terminalInteriorParameters x d n D q)) := by
    funext q
    exact terminalFilledHomotopy_interior x d n D q.val q.property.1 q.property.2
  change Continuous (fun q : terminalInteriorLocus x d n D => terminalFilledHomotopy x d n D q.val)
  rw [he]
  exact (capCoverInclusion_continuous x d n).comp
    ((terminalComplementLift x d n D).continuous.comp
      (terminalInteriorParameters x d n D).continuous)

theorem terminalFilledHomotopy_outside_interior_axis (q : unitInterval×A)
    (h : q∉terminalInteriorLocus x d n D) :
    ∃p,terminalFilledHomotopy x d n D q=capBranchInclusion x d n p := by
  by_cases ht : q.1.val<1
  · have ha : D.initial q.2∉range (capCoverInclusion x d n) := fun ha => h ⟨ht,ha⟩
    obtain ⟨p,hp⟩ := initial_axis_of_not_cover x d n D q.2 ha
    exact ⟨p,terminalFilledHomotopy_axis x d n D q.1 q.2 p hp⟩
  · refine ⟨terminalAxisParameter x d n D q.2,?_⟩
    simp only [terminalFilledHomotopy,dif_neg ht]

theorem terminalFilledHomotopy_continuous (hn : 0<n) :
    Continuous (terminalFilledHomotopy x d n D) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q∈terminalInteriorLocus x d n D
  · exact (terminalFilledHomotopy_continuousOn_interior x d n D).continuousAt
      ((terminalInteriorLocus_isOpen x d n D).mem_nhds hq)
  · obtain ⟨p,hp⟩ := terminalFilledHomotopy_outside_interior_axis x d n D q hq
    change Tendsto (terminalFilledHomotopy x d n D) (𝓝 q)
      (𝓝 (terminalFilledHomotopy x d n D q))
    rw [hp]
    apply tendsto_axis_of_projection x d n hn p
    have hvalue : D.base q=capAxisPointInBall x d p := by
      rw [←terminalFilledHomotopy_projection x d n D q,hp]
      rfl
    have hc := D.base.continuous.tendsto q
    rw [hvalue] at hc
    simpa only [terminalFilledHomotopy_projection] using hc

def terminalFilledMap (hn : 0<n) : C(unitInterval×A,CapFilledCarrier x d n) :=
  ⟨terminalFilledHomotopy x d n D,terminalFilledHomotopy_continuous x d n D hn⟩

#print axioms terminalFilledHomotopy_continuous
#print axioms terminalFilledHomotopy_zero
#print axioms terminalFilledHomotopy_axis
end KnotHolonomy.ContractRevision20261109.SourceCapTerminalFilledHomotopy
