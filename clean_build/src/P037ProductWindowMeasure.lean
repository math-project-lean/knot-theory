import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1500000
open Set Function MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037WindowMeasure
variable {Y : Type*} [MeasurableSpace Y]

def realMap (a b : ℝ) (q : Y × Ioo a b) : Y × ℝ := (q.1,q.2.val)

theorem realMap_embedding (a b : ℝ) : MeasurableEmbedding (realMap (Y := Y) a b) :=
  MeasurableEmbedding.prodMap
    (hg := (MeasurableEmbedding.id : MeasurableEmbedding (id : Y → Y)))
    (hf := MeasurableEmbedding.subtype_coe isOpen_Ioo.measurableSet)

theorem realMap_range (a b : ℝ) : range (realMap (Y := Y) a b) = univ ×ˢ Ioo a b := by
  ext q
  exact ⟨fun ⟨p,hp⟩ => hp ▸ ⟨trivial,p.2.property⟩,
    fun h => ⟨(q.1,⟨q.2,h.2⟩),rfl⟩⟩

def rawMeasure (lam : Measure Y) (γ : ℝ) : Measure (Y × Ioo (0:ℝ) γ) :=
  Measure.comap (realMap 0 γ) (lam.prod (volume : Measure ℝ))

def negativeAccepted (γ : ℝ) (hγ : 0<γ) (q : Y × Ioo (0:ℝ) γ) : Y × Ioo (-γ) γ :=
  (q.1,⟨-q.2.val,neg_lt_neg q.2.property.2,(neg_lt_zero.mpr q.2.property.1).trans hγ⟩)

def positiveAccepted (γ : ℝ) (hγ : 0<γ) (q : Y × Ioo (0:ℝ) γ) : Y × Ioo (-γ) γ :=
  (q.1,⟨q.2.val,(neg_lt_zero.mpr hγ).trans q.2.property.1,q.2.property.2⟩)

theorem negativeAccepted_measurable (γ : ℝ) (hγ : 0<γ) :
    Measurable (negativeAccepted (Y := Y) γ hγ) :=
  measurable_fst.prodMk (((measurable_subtype_coe.comp measurable_snd).neg).subtype_mk)

theorem positiveAccepted_measurable (γ : ℝ) (hγ : 0<γ) :
    Measurable (positiveAccepted (Y := Y) γ hγ) :=
  measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).subtype_mk)

theorem map_comap_through {A D T : Type*}
    [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace T]
    (i : D → T) (j : A → D) (μ : Measure T)
    (hi : MeasurableEmbedding i) (hj : Measurable j)
    (hij : MeasurableEmbedding (i ∘ j)) :
    Measure.map j (Measure.comap (i ∘ j) μ) =
      (Measure.comap i μ).restrict (range j) := by
  ext s hs
  rw [Measure.map_apply hj hs,hij.comap_apply,Measure.restrict_apply hs,hi.comap_apply]
  congr 1
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨j q,⟨hq,⟨q,rfl⟩⟩,rfl⟩
  · rintro ⟨v,⟨hv,⟨q,rfl⟩⟩,rfl⟩
    exact ⟨q,hv,rfl⟩

variable (lam : Measure Y) [IsFiniteMeasure lam] (γ : ℝ) (hγ : 0<γ)

theorem signed_time_product :
    Measure.map (negativeAccepted γ hγ) (rawMeasure lam γ) +
      Measure.map (positiveAccepted γ hγ) (rawMeasure lam γ) =
    Measure.comap (realMap (-γ) γ) ((lam).prod (volume : Measure ℝ)) := by
  let k := realMap (Y := Y) (-γ) γ
  let i : (Y × Ioo (0:ℝ) γ) → Y × ℝ := Prod.map id Subtype.val
  let j : Y × ℝ → Y × ℝ := Prod.map id Neg.neg
  let μ : Measure (Y × ℝ) := (lam).prod (volume : Measure ℝ)
  let U : Set (Y × ℝ) := univ ×ˢ Ioo (-γ) 0
  let Z : Set (Y × ℝ) := univ ×ˢ {0}
  let V : Set (Y × ℝ) := univ ×ˢ Ioo (0:ℝ) γ
  have hP : Measure.map i (rawMeasure lam γ) = μ.restrict V :=
    by
      change Measure.map (realMap 0 γ) (rawMeasure lam γ) = _
      rw [rawMeasure, (realMap_embedding (Y := Y) 0 γ).map_comap,realMap_range]
  letI : Measure.IsNegInvariant (volume : Measure ℝ) :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular (volume : Measure ℝ)
  have hi : Measurable i :=
    measurable_id.prodMap (MeasurableEmbedding.subtype_coe isOpen_Ioo.measurableSet).measurable
  have hj : Measurable j := measurable_id.prodMap measurable_neg
  have hJ : Measure.map j μ = μ := by
    change Measure.map (Prod.map (id : Y → Y) (Neg.neg : ℝ → ℝ)) _ = _
    rw [← Measure.map_prod_map _ _ measurable_id measurable_neg,Measure.map_id,Measure.map_neg_eq_self]
  have hmU : MeasurableSet U := MeasurableSet.univ.prod isOpen_Ioo.measurableSet
  have hpre : j ⁻¹' U = V := by
    ext q
    change (q.1 ∈ (univ : Set Y) ∧ -γ < -q.2 ∧ -q.2 < 0) ↔
      (q.1 ∈ (univ : Set Y) ∧ 0 < q.2 ∧ q.2 < γ)
    constructor
    · rintro ⟨hy,hL,hR⟩
      exact ⟨hy,neg_lt_zero.mp hR,neg_lt_neg_iff.mp hL⟩
    · rintro ⟨hy,hL,hR⟩
      exact ⟨hy,neg_lt_neg hR,neg_lt_zero.mpr hL⟩
  have hN : Measure.map (j ∘ i) (rawMeasure lam γ) = μ.restrict U := by
    rw [← Measure.map_map hj hi,hP,← hpre,← Measure.restrict_map hj hmU,hJ]
  have hK : range k = (U ∪ Z) ∪ V := by
    ext q
    constructor
    · rintro ⟨p,rfl⟩
      rcases lt_trichotomy p.2.val 0 with h | h | h
      · exact Or.inl (Or.inl ⟨mem_univ _,p.2.property.1,h⟩)
      · exact Or.inl (Or.inr ⟨mem_univ _,h⟩)
      · exact Or.inr ⟨mem_univ _,h,p.2.property.2⟩
    · have hβ : 0 < γ := hγ
      rintro ((⟨_,hL,hN⟩ | ⟨_,hZ⟩) | ⟨_,hP,hR⟩)
      · exact ⟨(q.1,⟨q.2,hL,by linarith⟩),rfl⟩
      · have h := Set.mem_singleton_iff.mp hZ
        exact ⟨(q.1,⟨q.2,by linarith,by linarith⟩),rfl⟩
      · exact ⟨(q.1,⟨q.2,by linarith,hR⟩),rfl⟩
  have hUZ : Disjoint U Z := by
    apply Set.disjoint_left.mpr
    intro q hu hz
    have he : q.2 = 0 := Set.mem_singleton_iff.mp hz.2
    exact (lt_irrefl (0:ℝ)) (he ▸ hu.2.2)
  have hUV : Disjoint (U ∪ Z) V := by
    apply Set.disjoint_left.mpr
    rintro q (hu | hz) hv
    · exact (not_lt_of_ge hv.2.1.le) hu.2.2
    · have he : q.2 = 0 := Set.mem_singleton_iff.mp hz.2
      exact (lt_irrefl (0:ℝ)) (he ▸ hv.2.1)
  have hzμ : μ.restrict Z = 0 := by
    apply Measure.restrict_eq_zero.mpr
    change ((lam).prod (volume : Measure ℝ)) ((univ : Set Y) ×ˢ ({0} : Set ℝ)) = 0
    rw [Measure.prod_prod,Real.volume_singleton,mul_zero]
  have hmV : MeasurableSet V := MeasurableSet.univ.prod isOpen_Ioo.measurableSet
  have hmZ : MeasurableSet Z := MeasurableSet.univ.prod (isClosed_singleton.measurableSet)
  have hk := realMap_embedding (Y := Y) (-γ) γ
  apply hk.map_injective
  rw [Measure.map_add _ _ hk.measurable,
    Measure.map_map hk.measurable (negativeAccepted_measurable (Y := Y) γ hγ),
    Measure.map_map hk.measurable (positiveAccepted_measurable (Y := Y) γ hγ),
    hk.map_comap,hK,Measure.restrict_union hUV hmV,Measure.restrict_union hUZ hmZ,hzμ,add_zero]
  change Measure.map (j ∘ i) (rawMeasure lam γ) + Measure.map i (rawMeasure lam γ) =
    μ.restrict U + μ.restrict V
  rw [hN,hP]


#print axioms signed_time_product
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037WindowMeasure
