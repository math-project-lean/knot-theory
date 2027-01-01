import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC10
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
noncomputable section
set_option autoImplicit false
open Set Function Topology MeasureTheory
open scoped BigOperators ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC10Data
variable {X ι:Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
 {region:ι→Set X} {Smooth:(X→ℝ)→Prop}
theorem localized_lintegral (D:GC10Data univ ι region Smooth)
 (op:∀i,MeasurableSet (region i)) (μ:Measure X) (F:X→ℝ≥0∞) (hf:Measurable F):
 (∫⁻x,F x ∂μ)=∑p:D.labels,∫⁻x in region (D.index p),ENNReal.ofReal (D.weight p.val x)*F x ∂μ :=by
 have unity:∀x,∑p:D.labels,D.weight p.val x=1:=by
  intro x
  change (∑p∈D.labels.attach,D.weight p.val x)=1
  exact (Finset.sum_attach D.labels (fun p=>D.weight p x)).trans (D.unity x (mem_univ x))
 have eu:∀x,∑p:D.labels,ENNReal.ofReal (D.weight p.val x)=1:=by
  intro x
  rw [←ENNReal.ofReal_sum_of_nonneg (fun p _=>D.nonnegative p x),unity]
  norm_num
 have cut:∀p:D.labels,
  (∫⁻x in region (D.index p),ENNReal.ofReal (D.weight p.val x)*F x ∂μ)=
  (∫⁻x,ENNReal.ofReal (D.weight p.val x)*F x ∂μ):=by
  intro p
  have ss:Function.support (fun x=>ENNReal.ofReal (D.weight p.val x)*F x)⊆region (D.index p):=by
   intro x hx
   by_contra out
   have hz:D.weight p.val x=0:=by
    by_contra h
    exact out (D.subordinate p (subset_closure h))
   apply hx
   change ENNReal.ofReal (D.weight p.val x)*F x=0
   rw [hz,ENNReal.ofReal_zero,zero_mul]
  rw [←lintegral_indicator (op (D.index p)),Set.indicator_eq_self.mpr ss]
 calc
  (∫⁻x,F x ∂μ)=(∫⁻x,∑p:D.labels,ENNReal.ofReal (D.weight p.val x)*F x ∂μ):=by
   apply lintegral_congr
   intro x
   rw [←Finset.sum_mul,eu,one_mul]
  _=∑p:D.labels,∫⁻x,ENNReal.ofReal (D.weight p.val x)*F x ∂μ:=
   lintegral_finsetSum Finset.univ (fun p _=>(D.continuous p).measurable.ennreal_ofReal.mul hf)
  _=∑p:D.labels,∫⁻x in region (D.index p),ENNReal.ofReal (D.weight p.val x)*F x ∂μ:=by
   apply Finset.sum_congr rfl
   intro p _
   exact (cut p).symm
#print axioms localized_lintegral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC10Data
