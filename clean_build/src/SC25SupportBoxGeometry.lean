import SC25SupportChartCover

/-! The eight open faces cover the complement of the exact closed
coordinate box. Every nonempty finite intersection is convex inside a
convex chart domain; this supplies the actual finite comparison cells. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory
open scoped Simplicial Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace AD05H1051 AD05T1059

def coordinateBox (a b : Fin 4 → ℝ) : Set E4 :=
  {z | ∀ i, a i ≤ z i ∧ z i ≤ b i}

def boxSideIndex : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv

def boxSide (a b : Fin 4 → ℝ) (i : Fin 8) : Set E4 :=
  Sum.elim (fun j => {z | z j < a j}) (fun j => {z | b j < z j}) (boxSideIndex.symm i)

theorem boxSide_open (a b : Fin 4 → ℝ) (i : Fin 8) : IsOpen (boxSide a b i) := by
  unfold boxSide
  cases he : boxSideIndex.symm i with
  | inl j => exact isOpen_lt (EuclideanSpace.proj j).continuous continuous_const
  | inr j => exact isOpen_lt continuous_const (EuclideanSpace.proj j).continuous

theorem boxSide_convex (a b : Fin 4 → ℝ) (i : Fin 8) : Convex ℝ (boxSide a b i) := by
  unfold boxSide
  cases he : boxSideIndex.symm i with
  | inl j => exact convex_halfSpace_lt { map_add := fun _ _ => map_add (EuclideanSpace.proj j) _ _, map_smul := fun _ _ => map_smul (EuclideanSpace.proj j) _ _ } (a j)
  | inr j => exact convex_halfSpace_gt { map_add := fun _ _ => map_add (EuclideanSpace.proj j) _ _, map_smul := fun _ _ => map_smul (EuclideanSpace.proj j) _ _ } (b j)

theorem boxSide_outside (a b : Fin 4 → ℝ) (i : Fin 8) {z : E4}
    (hz : z ∈ boxSide a b i) : z ∉ coordinateBox a b := by
  intro hbox
  unfold boxSide at hz
  cases he : boxSideIndex.symm i with
  | inl j =>
      rw [he] at hz
      exact (not_lt_of_ge (hbox j).1) hz
  | inr j =>
      rw [he] at hz
      exact (not_lt_of_ge (hbox j).2) hz

theorem boxSide_covers (a b : Fin 4 → ℝ) {z : E4}
    (hz : z ∉ coordinateBox a b) : ∃ i, z ∈ boxSide a b i := by
  classical
  obtain ⟨j,hj⟩ := not_forall.mp hz
  by_cases hlo : a j ≤ z j
  · have hhi : b j < z j := lt_of_not_ge (fun h => hj ⟨hlo,h⟩)
    refine ⟨boxSideIndex (Sum.inr j),?_⟩
    simpa only [boxSide, Equiv.symm_apply_apply, Sum.elim_inr, Set.mem_setOf_eq] using hhi
  · have hlow : z j < a j := lt_of_not_ge hlo
    refine ⟨boxSideIndex (Sum.inl j),?_⟩
    simpa only [boxSide, Equiv.symm_apply_apply, Sum.elim_inl, Set.mem_setOf_eq] using hlow

theorem box_complement_cell_convex (V : Set E4) (hV : Convex ℝ V)
    (a b : Fin 4 → ℝ) (k : ℕ) (l : actualOrderedLabels (ι:=Fin 8) (k+1)) :
    Convex ℝ (chartCell (V \ coordinateBox a b) (boxSide a b) l) := by
  have he : chartCell (V \ coordinateBox a b) (boxSide a b) l =
      {z | z ∈ V ∧ ∀ j, z ∈ boxSide a b (l j)} := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1.1,hz.2⟩
    · intro hz
      exact ⟨⟨hz.1,boxSide_outside a b (l 0) (hz.2 0)⟩,hz.2⟩
  rw [he]
  intro z hz w hw s t hs ht hst
  exact ⟨hV hz.1 hw.1 hs ht hst,
    fun j => boxSide_convex a b (l j) (hz.2 j) (hw.2 j) hs ht hst⟩

theorem chart_box_complement_quasiIso
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : SC01.Filled x d n) (V : Set E4) (hV : Convex ℝ V)
    (htarget : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) (a b : Fin 4 → ℝ) :
    QuasiIso (P013Local.absoluteInclusion x d n hn
      (chartDomainInclusion x d n hn p (V \ coordinateBox a b)
        (fun _ hz => htarget hz.1))) :=
  chart_finite_convex_cover_quasiIso x d n hn p (V \ coordinateBox a b)
    (fun _ hz => htarget hz.1) (boxSide a b) (boxSide_open a b)
    (fun _ hz => boxSide_covers a b hz.2) (box_complement_cell_convex V hV a b)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
