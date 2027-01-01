import SurfaceSplit036

noncomputable section

open Set
open Filter
open MeasureTheory
open scoped BigOperators

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

theorem surface_partition {ι : Type*} [Fintype ι] {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (B : ι → Axis2 → ℝ) (u : ι → X → ℝ) (v : ι → Bool → Y → ℝ)
    (a : X → ℝ) (b : Bool → Y → ℝ)
    (h : ∀ l, Integrable (u l) μ ∧ (∀ s, Integrable (v l s) ν) ∧
      (∫ p, B l p) = (∫ x, u l x ∂μ) + ∑ s : Bool, ∫ y, v l s y ∂ν)
    (hu : ∀ᵐ x ∂μ, ∑ l, u l x = a x) (hv : ∀ s, ∀ᵐ y ∂ν, ∑ l, v l s y = b s y) :
    (∑ l, ∫ p, B l p) = (∫ x, a x ∂μ) + ∑ s : Bool, ∫ y, b s y ∂ν := by
  have ha : (∑ l, ∫ x, u l x ∂μ) = ∫ x, a x ∂μ := by
    calc
      _ = ∫ x, ∑ l, u l x ∂μ := (integral_finsetSum Finset.univ (fun l _ => (h l).1)).symm
      _ = _ := integral_congr_ae hu
  have hb (s : Bool) : (∑ l, ∫ y, v l s y ∂ν) = ∫ y, b s y ∂ν := by
    calc
      _ = ∫ y, ∑ l, v l s y ∂ν := (integral_finsetSum Finset.univ (fun l _ => (h l).2.1 s)).symm
      _ = _ := integral_congr_ae (hv s)
  calc
    _ = ∑ l, ((∫ x, u l x ∂μ) + ∑ s : Bool, ∫ y, v l s y ∂ν) :=
      Finset.sum_congr rfl (fun l _ => (h l).2.2)
    _ = (∑ l, ∫ x, u l x ∂μ) + ∑ s : Bool, ∑ l, ∫ y, v l s y ∂ν := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = _ := by simp only [ha, hb]

theorem interior_integral {V U : Set Axis2} (hV : MeasurableSet V) (hU : MeasurableSet U)
    (hi : U ⊆ V) (hn : volume (V \ U) = 0) (w : V → ℝ) (v : Axis2 → ℝ)
    (he : ∀ (x : V), x.val ∈ U → w x = v x.val) (hv : IntegrableOn v U volume) :
    Integrable w (Measure.comap Subtype.val volume) ∧
      (∫ x, w x ∂Measure.comap Subtype.val volume) = ∫ x in U, v x := by
  have hEmpty : U \ V = ∅ := by
    ext x
    constructor
    · intro hx
      exact (hx.2 (hi hx.1)).elim
    · simp
  have hEq : V =ᵐ[(volume : Measure Axis2)] U := ae_eq_set.mpr
    ⟨hn, by rw [hEmpty, measure_empty]⟩
  have hRestrict : (volume : Measure Axis2).restrict V = volume.restrict U :=
    Measure.restrict_congr_set hEq
  have hInt : IntegrableOn v V volume := by simpa only [IntegrableOn, hRestrict] using hv
  let e : V → Axis2 := Subtype.val
  have hEmb : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hV
  have hGood : ∀ᵐ x ∂Measure.comap e volume, e x ∈ U := by
    rw [ae_iff]
    have hBad : MeasurableSet {x : V | e x ∉ U} := hU.compl.preimage hEmb.measurable
    rw [Measure.comap_apply e hEmb.injective (fun _ hs => hEmb.measurableSet_image.mpr hs) _ hBad]
    have hImage : e '' {x : V | e x ∉ U} = V \ U := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · rintro ⟨hxV, hxU⟩
        exact ⟨⟨x, hxV⟩, hxU, rfl⟩
    rw [hImage, hn]
  have hRead : (fun x : V => v (e x)) =ᵐ[Measure.comap e volume] w :=
    hGood.mono fun x hx => (he x hx).symm
  have hComp : Integrable (fun x : V => v (e x)) (Measure.comap e volume) :=
    (integrableOn_iff_comap_subtypeVal hV).mp hInt
  refine ⟨hComp.congr hRead, ?_⟩
  calc
    _ = ∫ x : V, v (e x) ∂Measure.comap e volume := integral_congr_ae hRead.symm
    _ = ∫ x in V, v x := integral_subtype_comap hV v
    _ = _ := by rw [hRestrict]

#print axioms Knot036.Chart.surface_partition
#print axioms Knot036.Chart.interior_integral

end Knot036.Chart
