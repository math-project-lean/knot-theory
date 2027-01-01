import P037IncomingPhysicalSignedMeasure
import P037AuxiliaryBandPoints

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1500000
open Set Function MeasureTheory
open scoped ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandMeasure
open P037WindowMeasure P037BandPoints

variable {Y : Type*} [MeasurableSpace Y]

/-- The exact original open matching band, with its unmodified Lebesgue clock. -/
def bandMeasure (lam : Measure Y) (γ : ℝ) : Measure (Y × BandOffset γ) :=
  Measure.comap (realMap (γ / 3) (2 * γ / 3)) (lam.prod (volume : Measure ℝ))

def negativeBand (γ : ℝ) (hγ : 0 < γ) (p : Y × BandOffset γ) : Y × Ioo (-γ) γ :=
  (p.1, ⟨-p.2.val, neg_lt_neg (BandOffset_bounds γ hγ p.2).2,
    (neg_lt_zero.mpr (BandOffset_bounds γ hγ p.2).1).trans hγ⟩)

theorem negativeBand_measurable (γ : ℝ) (hγ : 0 < γ) :
    Measurable (negativeBand (Y := Y) γ hγ) :=
  measurable_fst.prodMk (((measurable_subtype_coe.comp measurable_snd).neg).subtype_mk)

theorem negativeBand_range_measurable (γ : ℝ) (hγ : 0 < γ) :
    MeasurableSet (range (negativeBand (Y := Y) γ hγ)) := by
  have he : range (negativeBand (Y := Y) γ hγ) =
      {p : Y × Ioo (-γ) γ | p.2.val ∈ Ioo (-2 * γ / 3) (-γ / 3)} := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      change -2 * γ / 3 < -q.2.val ∧ -q.2.val < -γ / 3
      constructor <;> linarith [q.2.property.1,q.2.property.2]
    · intro hp
      have hb : -p.2.val ∈ Ioo (γ / 3) (2 * γ / 3) := by
        constructor <;> linarith [hp.1,hp.2]
      refine ⟨(p.1,⟨-p.2.val,hb⟩),?_⟩
      exact Prod.ext rfl (Subtype.ext (neg_neg p.2.val))
  rw [he]
  exact isOpen_Ioo.measurableSet.preimage (measurable_subtype_coe.comp measurable_snd)

/-- Reflection is applied once to the actual interval; it preserves the
Lebesgue factor, including the endpoints' exclusion. -/
theorem negativeBand_map (lam : Measure Y) [IsFiniteMeasure lam]
    (γ : ℝ) (hγ : 0 < γ) :
    Measure.map (negativeBand γ hγ) (bandMeasure lam γ) =
      (Measure.comap (realMap (-γ) γ) (lam.prod (volume : Measure ℝ))).restrict
        (range (negativeBand γ hγ)) := by
  let i := realMap (Y := Y) (γ / 3) (2 * γ / 3)
  let k := realMap (Y := Y) (-γ) γ
  let j := negativeBand (Y := Y) γ hγ
  let J : Y × ℝ → Y × ℝ := Prod.map id Neg.neg
  let μ := lam.prod (volume : Measure ℝ)
  have hi : MeasurableEmbedding i := realMap_embedding _ _
  have hJ : MeasurableEmbedding J := MeasurableEmbedding.id.prodMap measurableEmbedding_neg
  have hij : MeasurableEmbedding (k ∘ j) := hJ.comp hi
  letI : Measure.IsNegInvariant (volume : Measure ℝ) :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular (volume : Measure ℝ)
  have hm : Measure.map J μ = μ := by
    change Measure.map (Prod.map (id : Y → Y) (Neg.neg : ℝ → ℝ)) _ = _
    rw [← Measure.map_prod_map _ _ measurable_id measurable_neg,
      Measure.map_id,Measure.map_neg_eq_self]
  have hc : Measure.comap J μ = μ := by
    conv_lhs => rw [← hm]
    exact hJ.comap_map μ
  have hcomp : Measure.comap (k ∘ j) μ = bandMeasure lam γ := by
    change Measure.comap (J ∘ i) μ = Measure.comap i μ
    rw [← Measure.comap_comap (fun s hs => hi.measurableSet_image.mpr hs)
      hJ.injective (fun s hs => hJ.measurableSet_image.mpr hs) μ,hc]
  rw [← hcomp]
  exact map_comap_through k j μ (realMap_embedding _ _)
    (negativeBand_measurable γ hγ) hij

/-- Restrict a genuine posted chart to a smaller genuine interval. -/
theorem restrict_subchart {A D N : Type*}
    [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace N]
    (P : D → N) (j : A → D) (μ : Measure N) (ν : Measure D) (τ : Measure A)
    (hP : MeasurableEmbedding P) (hj : Measurable j)
    (hr : MeasurableSet (range j))
    (hfull : μ.restrict (range P) = Measure.map P ν)
    (hsmall : Measure.map j τ = ν.restrict (range j)) :
    μ.restrict (range (P ∘ j)) = Measure.map (P ∘ j) τ := by
  have hsub : range (P ∘ j) ⊆ range P := by
    rintro _ ⟨a,rfl⟩
    exact ⟨j a,rfl⟩
  have hrP : MeasurableSet (range (P ∘ j)) := by
    rw [Set.range_comp]
    exact hP.measurableSet_image.mpr hr
  have hpre : P ⁻¹' range (P ∘ j) = range j := by
    rw [Set.range_comp,hP.injective.preimage_image]
  rw [← Measure.restrict_restrict_of_subset hsub,hfull,
    Measure.restrict_map hP.measurable hrP,hpre,← hsmall,
    Measure.map_map hP.measurable hj]

def cylinderParameter (γ : ℝ) (p : Y × BandOffset γ) : Y × ℝ := (p.1,2+p.2.val)

theorem cylinderParameter_measurable (γ : ℝ) :
    Measurable (cylinderParameter (Y := Y) γ) :=
  measurable_fst.prodMk (measurable_const.add (measurable_subtype_coe.comp measurable_snd))

theorem cylinderParameter_map (lam : Measure Y) [IsFiniteMeasure lam] (γ : ℝ) :
    Measure.map (cylinderParameter γ) (bandMeasure lam γ) =
      (lam.prod (volume : Measure ℝ)).restrict
        (univ ×ˢ Ioo (2+γ/3) (2+2*γ/3)) := by
  let i := realMap (Y := Y) (γ/3) (2*γ/3)
  let J : Y × ℝ → Y × ℝ := Prod.map id (fun t : ℝ => 2+t)
  let μ := lam.prod (volume : Measure ℝ)
  have hJ : Measurable J := measurable_id.prodMap (measurable_const.add measurable_id)
  have hm : Measure.map J μ = μ := by
    have ht : Measurable (fun t : ℝ => 2+t) := measurable_const.add measurable_id
    change Measure.map (Prod.map (id : Y → Y) (fun t : ℝ => 2+t))
      (lam.prod (volume : Measure ℝ)) = lam.prod (volume : Measure ℝ)
    rw [← Measure.map_prod_map _ _ measurable_id ht,
      Measure.map_id,Measure.IsAddLeftInvariant.map_add_left_eq_self]
  have hr : J ⁻¹' (univ ×ˢ Ioo (2+γ/3) (2+2*γ/3)) =
      univ ×ˢ Ioo (γ/3) (2*γ/3) := by
    ext p
    change (p.1 ∈ (univ : Set Y) ∧ 2+γ/3 < 2+p.2 ∧ 2+p.2 < 2+2*γ/3) ↔
      (p.1 ∈ (univ : Set Y) ∧ γ/3 < p.2 ∧ p.2 < 2*γ/3)
    simp only [add_lt_add_iff_left]
  change Measure.map (J ∘ i) (Measure.comap i μ) = _
  rw [← Measure.map_map hJ (realMap_embedding (Y := Y) _ _).measurable,
    (realMap_embedding (Y := Y) _ _).map_comap,realMap_range,← hr,
    ← Measure.restrict_map hJ (MeasurableSet.univ.prod isOpen_Ioo.measurableSet),hm]

#print axioms negativeBand_map
#print axioms restrict_subchart
#print axioms cylinderParameter_map
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandMeasure
