import P043ShortTailMeasure

/-! The literal clock used by both original cap/cylinder copies sends
the whole short tail to the actual cylinder half-space.  Its product
measure is unchanged: the real clock is translation followed by
reflection, with no extra boundary or covering-degree factor. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
open Set Function MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043ShortTailMeasure
variable {Y : Type*} [MeasurableSpace Y]

def clock (gamma : ℝ) (q : Y×Ioi (-gamma)) : Y×ℝ := (q.1,2-q.2.val)

theorem clock_measurable (gamma : ℝ) : Measurable (clock (Y:=Y) gamma) :=
  measurable_fst.prodMk (measurable_const.sub (measurable_subtype_coe.comp measurable_snd))

theorem clock_range (gamma : ℝ) :
    range (clock (Y:=Y) gamma)={p : Y×ℝ | p.2<2+gamma} := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    change 2-q.2.val<2+gamma
    have h := q.2.property
    change -gamma<q.2.val at h
    linarith only [h]
  · intro hp
    refine ⟨(p.1,⟨2-p.2,by change -gamma<2-p.2;change p.2<2+gamma at hp;linarith only [hp]⟩),?_⟩
    apply Prod.ext
    · rfl
    · change 2-(2-p.2)=p.2
      ring

theorem clock_product (lam : Measure Y) [IsFiniteMeasure lam] (gamma : ℝ) :
    Measure.map (clock gamma) (shortMeasure lam gamma)=
      (lam.prod (volume : Measure ℝ)).restrict {p : Y×ℝ | p.2<2+gamma} := by
  let i := shortReal (Y:=Y) gamma
  let j : Y×ℝ→Y×ℝ := Prod.map id (fun t : ℝ=>2-t)
  let mu := lam.prod (volume : Measure ℝ)
  let U : Set (Y×ℝ) := {p | p.2<2+gamma}
  let V : Set (Y×ℝ) := univ×ˢIoi (-gamma)
  letI : Measure.IsNegInvariant (volume : Measure ℝ) :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular (volume : Measure ℝ)
  have hi : Measurable i := (shortReal_embedding (Y:=Y) gamma).measurable
  have hj : Measurable j := measurable_id.prodMap (measurable_const.sub measurable_id)
  have hJ : Measure.map j mu=mu := by
    have ht : Measurable (fun t : ℝ=>2-t) := measurable_const.sub measurable_id
    have hprod := Measure.map_prod_map (f:=(id : Y→Y)) (g:=fun t : ℝ=>2-t)
      lam (volume : Measure ℝ) measurable_id ht
    have htime : Measure.map (fun t : ℝ=>2-t) (volume : Measure ℝ)=volume :=
      Measure.map_sub_left_eq_self (volume : Measure ℝ) 2
    exact hprod.symm.trans (by rw [Measure.map_id,htime])
  have hpre : j⁻¹' U=V := by
    ext p
    change 2-p.2<2+gamma ↔ p.1∈(univ:Set Y) ∧ -gamma<p.2
    simp only [mem_univ,true_and]
    constructor <;> intro h <;> linarith only [h]
  have hU : MeasurableSet U := measurable_snd isOpen_Iio.measurableSet
  change Measure.map (j∘i) (shortMeasure lam gamma)=mu.restrict U
  rw [←Measure.map_map hj hi,shortMeasure,(shortReal_embedding (Y:=Y) gamma).map_comap,
    shortReal_range]
  change Measure.map j (mu.restrict V)=mu.restrict U
  rw [←hpre,←Measure.restrict_map hj hU,hJ]

theorem clock_product_smul (lam : Measure Y) [IsFiniteMeasure lam] (gamma : ℝ)
    (c : ℝ≥0∞) :
    Measure.map (clock gamma) (c • shortMeasure lam gamma)=
      (c • lam.prod (volume : Measure ℝ)).restrict {p : Y×ℝ | p.2<2+gamma} := by
  rw [Measure.map_smul _ (clock_measurable gamma).aemeasurable,
    clock_product,Measure.restrict_smul]

#print axioms clock_product
#print axioms clock_product_smul
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043ShortTailMeasure
