import P037ProductWindowMeasure

/-! Product measure on the entire short tail (-gamma,infinity). Its
negative collar uses the original reflected accepted clock and its
nonnegative half-line uses the unchanged real Lebesgue pullback. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
open Set Function MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043ShortTailMeasure
open P037WindowMeasure
variable {Y : Type*} [MeasurableSpace Y]

def shortReal (gamma : ℝ) (q : Y×Ioi (-gamma)) : Y×ℝ := (q.1,q.2.val)
def closedReal (q : Y×Ici (0:ℝ)) : Y×ℝ := (q.1,q.2.val)

theorem shortReal_embedding (gamma : ℝ) : MeasurableEmbedding (shortReal (Y:=Y) gamma) :=
  MeasurableEmbedding.prodMap
    (hg:=(MeasurableEmbedding.id : MeasurableEmbedding (id : Y→Y)))
    (hf:=MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet)

theorem closedReal_embedding : MeasurableEmbedding (closedReal (Y:=Y)) :=
  MeasurableEmbedding.prodMap
    (hg:=(MeasurableEmbedding.id : MeasurableEmbedding (id : Y→Y)))
    (hf:=MeasurableEmbedding.subtype_coe isClosed_Ici.measurableSet)

theorem shortReal_range (gamma : ℝ) : range (shortReal (Y:=Y) gamma)=univ×ˢIoi (-gamma) := by
  ext q
  exact ⟨fun ⟨p,hp⟩=>hp ▸ ⟨mem_univ _,p.2.property⟩,
    fun h=>⟨(q.1,⟨q.2,h.2⟩),rfl⟩⟩

theorem closedReal_range : range (closedReal (Y:=Y))=univ×ˢIci (0:ℝ) := by
  ext q
  exact ⟨fun ⟨p,hp⟩=>hp ▸ ⟨mem_univ _,p.2.property⟩,
    fun h=>⟨(q.1,⟨q.2,h.2⟩),rfl⟩⟩

def negative (gamma : ℝ) (q : Y×Ioo (0:ℝ) gamma) : Y×Ioi (-gamma) :=
  (q.1,⟨-q.2.val,neg_lt_neg q.2.property.2⟩)

def nonnegative (gamma : ℝ) (hg : 0<gamma) (q : Y×Ici (0:ℝ)) : Y×Ioi (-gamma) :=
  (q.1,⟨q.2.val,(neg_lt_zero.mpr hg).trans_le q.2.property⟩)

theorem negative_measurable (gamma : ℝ) : Measurable (negative (Y:=Y) gamma) :=
  measurable_fst.prodMk (((measurable_subtype_coe.comp measurable_snd).neg).subtype_mk)

theorem nonnegative_measurable (gamma : ℝ) (hg : 0<gamma) :
    Measurable (nonnegative (Y:=Y) gamma hg) :=
  measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).subtype_mk)

def closedMeasure (lam : Measure Y) : Measure (Y×Ici (0:ℝ)) :=
  Measure.comap closedReal (lam.prod (volume : Measure ℝ))

def shortMeasure (lam : Measure Y) (gamma : ℝ) : Measure (Y×Ioi (-gamma)) :=
  Measure.comap (shortReal gamma) (lam.prod (volume : Measure ℝ))

variable (lam : Measure Y) [IsFiniteMeasure lam] (gamma : ℝ) (hg : 0<gamma)

theorem short_time_product :
    Measure.map (negative gamma) (rawMeasure lam gamma)+
      Measure.map (nonnegative gamma hg) (closedMeasure lam)=shortMeasure lam gamma := by
  let k := shortReal (Y:=Y) gamma
  let i : (Y×Ioo (0:ℝ) gamma)→Y×ℝ := realMap 0 gamma
  let j : Y×ℝ→Y×ℝ := Prod.map id Neg.neg
  let mu : Measure (Y×ℝ) := lam.prod (volume : Measure ℝ)
  let U : Set (Y×ℝ) := univ×ˢIoo (-gamma) 0
  let V : Set (Y×ℝ) := univ×ˢIoo (0:ℝ) gamma
  let W : Set (Y×ℝ) := univ×ˢIci (0:ℝ)
  have hP : Measure.map i (rawMeasure lam gamma)=mu.restrict V := by
    rw [rawMeasure,(realMap_embedding (Y:=Y) 0 gamma).map_comap,realMap_range]
  letI : Measure.IsNegInvariant (volume : Measure ℝ) :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular (volume : Measure ℝ)
  have hi : Measurable i := (realMap_embedding (Y:=Y) 0 gamma).measurable
  have hj : Measurable j := measurable_id.prodMap measurable_neg
  have hJ : Measure.map j mu=mu := by
    change Measure.map (Prod.map (id : Y→Y) (Neg.neg : ℝ→ℝ)) _=_
    rw [←Measure.map_prod_map _ _ measurable_id measurable_neg,Measure.map_id,Measure.map_neg_eq_self]
  have hmU : MeasurableSet U := MeasurableSet.univ.prod isOpen_Ioo.measurableSet
  have hpre : j⁻¹' U=V := by
    ext q
    change (q.1∈(univ:Set Y) ∧ -gamma < -q.2 ∧ -q.2<0)↔
      (q.1∈(univ:Set Y) ∧ 0<q.2 ∧ q.2<gamma)
    constructor
    · rintro ⟨hy,hL,hR⟩
      exact ⟨hy,neg_lt_zero.mp hR,neg_lt_neg_iff.mp hL⟩
    · rintro ⟨hy,hL,hR⟩
      exact ⟨hy,neg_lt_neg hR,neg_lt_zero.mpr hL⟩
  have hN : Measure.map (j∘i) (rawMeasure lam gamma)=mu.restrict U := by
    rw [←Measure.map_map hj hi,hP,←hpre,←Measure.restrict_map hj hmU,hJ]
  have hW : Measure.map (closedReal (Y:=Y)) (closedMeasure lam)=mu.restrict W := by
    rw [closedMeasure,closedReal_embedding.map_comap,closedReal_range]
  have hK : range k=U∪W := by
    rw [shortReal_range]
    ext q
    change (q.1∈(univ:Set Y) ∧ -gamma<q.2)↔
      (q.1∈(univ:Set Y) ∧ -gamma<q.2 ∧ q.2<0) ∨ (q.1∈(univ:Set Y) ∧ 0≤q.2)
    constructor
    · rintro ⟨hy,ht⟩
      by_cases hq : q.2<0
      · exact Or.inl ⟨hy,ht,hq⟩
      · exact Or.inr ⟨hy,le_of_not_gt hq⟩
    · rintro (⟨hy,ht,_⟩|⟨hy,ht⟩)
      · exact ⟨hy,ht⟩
      · exact ⟨hy,(neg_lt_zero.mpr hg).trans_le ht⟩
  have hUW : Disjoint U W := by
    apply Set.disjoint_left.mpr
    intro q hu hw
    exact (not_lt_of_ge hw.2) hu.2.2
  have hmW : MeasurableSet W := MeasurableSet.univ.prod isClosed_Ici.measurableSet
  have hk := shortReal_embedding (Y:=Y) gamma
  apply hk.map_injective
  rw [Measure.map_add _ _ hk.measurable,
    Measure.map_map hk.measurable (negative_measurable (Y:=Y) gamma),
    Measure.map_map hk.measurable (nonnegative_measurable (Y:=Y) gamma hg),
    shortMeasure,hk.map_comap,hK,Measure.restrict_union hUW hmW]
  change Measure.map (j∘i) (rawMeasure lam gamma)+
    Measure.map (closedReal (Y:=Y)) (closedMeasure lam)=mu.restrict U+mu.restrict W
  rw [hN,hW]

#print axioms short_time_product
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043ShortTailMeasure
