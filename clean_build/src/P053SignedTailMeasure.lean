import P037ProductWindowMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Extend the already proved signed-window measure identity along the
literal positive product tail. Only the existing core-plus-closed-tail
measure, actual posting maps and their disjoint positive images are used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 100000
open Set Function MeasureTheory
namespace P053.SignedTailMeasure
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P037WindowMeasure
variable {Y : Type*} [MeasurableSpace Y]

abbrev Tail (γ : ℝ) := Y × Ioi (-γ)
abbrev ClosedTail := Y × Ici (0 : ℝ)
abbrev PositiveTail := Y × Ioi (0 : ℝ)
abbrev Window (γ : ℝ) := Y × Ioo (-γ) γ

def real (J : Set ℝ) (q : Y × J) : Y × ℝ := (q.1,q.2.val)

theorem real_embedding (J : Set ℝ) (hJ : MeasurableSet J) :
    MeasurableEmbedding (real (Y := Y) J) :=
  MeasurableEmbedding.prodMap
    (hg := (MeasurableEmbedding.id : MeasurableEmbedding (id : Y → Y)))
    (hf := MeasurableEmbedding.subtype_coe hJ)

def positiveTail (γ : ℝ) (hγ : 0 < γ) (q : PositiveTail (Y := Y)) : Tail (Y := Y) γ :=
  (q.1,⟨q.2.val,(neg_lt_zero.mpr hγ).trans q.2.property⟩)

def positiveClosed (q : PositiveTail (Y := Y)) : ClosedTail (Y := Y) :=
  (q.1,⟨q.2.val,by exact (show (0 : ℝ) < q.2.val from q.2.property).le⟩)

def windowTail (γ : ℝ) (q : Window (Y := Y) γ) : Tail (Y := Y) γ :=
  (q.1,⟨q.2.val,q.2.property.1⟩)

theorem positiveTail_measurable (γ : ℝ) (hγ : 0 < γ) :
    Measurable (positiveTail (Y := Y) γ hγ) :=
  measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).subtype_mk)

theorem positiveClosed_measurable : Measurable (positiveClosed (Y := Y)) :=
  measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).subtype_mk)

theorem windowTail_measurable (γ : ℝ) : Measurable (windowTail (Y := Y) γ) :=
  measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).subtype_mk)

theorem positiveTail_range (γ : ℝ) (hγ : 0 < γ) :
    range (positiveTail (Y := Y) γ hγ) = {q | 0 < q.2.val} := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    exact p.2.property
  · intro hq
    exact ⟨(q.1,⟨q.2.val,hq⟩),Prod.ext rfl (Subtype.ext rfl)⟩

theorem windowTail_range (γ : ℝ) :
    range (windowTail (Y := Y) γ) = {q | q.2.val < γ} := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    exact p.2.property.2
  · intro hq
    exact ⟨(q.1,⟨q.2.val,q.2.property,hq⟩),Prod.ext rfl (Subtype.ext rfl)⟩

private theorem preimage_range_comp {A B C : Type*} (f : B → C) (hf : Injective f) (g : A → B) :
    f ⁻¹' range (f ∘ g) = range g := by
  ext b
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,hf ha⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,rfl⟩

variable {C N : Type*} [MeasurableSpace C] [MeasurableSpace N]

theorem full_tail_of_signed_window (γ : ℝ) (hγ : 0 < γ)
    (μ : Measure (Y × ℝ)) (κ : Measure C)
    (c : C → N) (tc : ClosedTail (Y := Y) → N) (r : Tail (Y := Y) γ → N)
    (hc : Measurable c) (ht : Measurable tc) (hti : Injective tc)
    (hr : MeasurableEmbedding r)
    (hpost : ∀ p : PositiveTail (Y := Y),
      r (positiveTail γ hγ p) = tc (positiveClosed p))
    (hnoCore : c ⁻¹' range (r ∘ positiveTail γ hγ) = ∅)
    (hwindow :
      (Measure.map c κ + Measure.map tc (Measure.comap (real (Ici 0)) μ)).restrict
        (range (r ∘ windowTail γ)) =
      Measure.map (r ∘ windowTail γ) (Measure.comap (real (Ioo (-γ) γ)) μ)) :
    (Measure.map c κ + Measure.map tc (Measure.comap (real (Ici 0)) μ)).restrict (range r) =
      Measure.map r (Measure.comap (real (Ioi (-γ))) μ) := by
  let ν := Measure.map c κ + Measure.map tc (Measure.comap (real (Ici 0)) μ)
  let ρ := Measure.map r (Measure.comap (real (Ioi (-γ))) μ)
  have hposMeas : MeasurableSet (range (r ∘ positiveTail γ hγ)) := by
    rw [range_comp,positiveTail_range]
    exact hr.measurableSet_image' (measurableSet_lt measurable_const
      (measurable_subtype_coe.comp measurable_snd))
  have hwinMeas : MeasurableSet (range (r ∘ windowTail γ)) := by
    rw [range_comp,windowTail_range]
    exact hr.measurableSet_image' (measurableSet_lt
      (measurable_subtype_coe.comp measurable_snd) measurable_const)
  have hpc := map_comap_through (real (Y := Y) (Ici 0)) positiveClosed μ
    (real_embedding _ isClosed_Ici.measurableSet) positiveClosed_measurable
    (real_embedding (Y := Y) (Ioi 0) isOpen_Ioi.measurableSet)
  have hpr := map_comap_through (real (Y := Y) (Ioi (-γ))) (positiveTail γ hγ) μ
    (real_embedding _ isOpen_Ioi.measurableSet) (positiveTail_measurable γ hγ)
    (real_embedding (Y := Y) (Ioi 0) isOpen_Ioi.measurableSet)
  have hwr := map_comap_through (real (Y := Y) (Ioi (-γ))) (windowTail γ) μ
    (real_embedding _ isOpen_Ioi.measurableSet) (windowTail_measurable γ)
    (real_embedding (Y := Y) (Ioo (-γ) γ) isOpen_Ioo.measurableSet)
  have hpreT : tc ⁻¹' range (r ∘ positiveTail γ hγ) = range (positiveClosed (Y := Y)) := by
    ext q
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨p,hti ((hpost p).symm.trans hp)⟩
    · rintro ⟨p,rfl⟩
      exact ⟨p,hpost p⟩
  have hcomp : tc ∘ positiveClosed = r ∘ positiveTail γ hγ := funext (fun p => (hpost p).symm)
  have hνpos : ν.restrict (range (r ∘ positiveTail γ hγ)) =
      Measure.map (r ∘ positiveTail γ hγ) (Measure.comap (real (Ioi 0)) μ) := by
    change (Measure.map c κ + Measure.map tc _).restrict _ = _
    rw [Measure.restrict_add,Measure.restrict_map hc hposMeas,
      Measure.restrict_map ht hposMeas,hnoCore,Measure.restrict_empty,Measure.map_zero,zero_add,hpreT,
      ← hpc,Measure.map_map ht positiveClosed_measurable,hcomp] <;> rfl
  have hρpos : ρ.restrict (range (r ∘ positiveTail γ hγ)) =
      Measure.map (r ∘ positiveTail γ hγ) (Measure.comap (real (Ioi 0)) μ) := by
    change (Measure.map r _).restrict _ = _
    rw [Measure.restrict_map hr.measurable hposMeas,
      preimage_range_comp r hr.injective,← hpr,
      Measure.map_map hr.measurable (positiveTail_measurable γ hγ)] <;> rfl
  have hρwin : ρ.restrict (range (r ∘ windowTail γ)) =
      Measure.map (r ∘ windowTail γ) (Measure.comap (real (Ioo (-γ) γ)) μ) := by
    change (Measure.map r _).restrict _ = _
    rw [Measure.restrict_map hr.measurable hwinMeas,
      preimage_range_comp r hr.injective,← hwr,
      Measure.map_map hr.measurable (windowTail_measurable γ)] <;> rfl
  have hcover : range (r ∘ windowTail γ) ∪ range (r ∘ positiveTail γ hγ) = range r := by
    rw [range_comp,range_comp,← image_union,windowTail_range,positiveTail_range]
    have hfull : {q : Tail (Y := Y) γ | q.2.val < γ} ∪ {q | 0 < q.2.val} = univ := by
      ext q
      simp only [mem_union,mem_setOf_eq,mem_univ,iff_true]
      by_cases hq : q.2.val < γ
      · exact Or.inl hq
      · exact Or.inr (lt_of_lt_of_le hγ (not_lt.mp hq))
    rw [hfull,image_univ]
  have hall : ν.restrict (range (r ∘ windowTail γ) ∪ range (r ∘ positiveTail γ hγ)) =
      ρ.restrict (range (r ∘ windowTail γ) ∪ range (r ∘ positiveTail γ hγ)) :=
    Measure.restrict_union_congr.mpr ⟨hwindow.trans hρwin.symm,hνpos.trans hρpos.symm⟩
  rw [hcover] at hall
  have hpre : r ⁻¹' range r = univ := by ext q; simp
  change ν.restrict (range r) = (Measure.map r _).restrict (range r) at hall
  rw [Measure.restrict_map hr.measurable hr.measurableSet_range,hpre,Measure.restrict_univ] at hall
  exact hall

end P053.SignedTailMeasure
#print axioms P053.SignedTailMeasure.full_tail_of_signed_window
