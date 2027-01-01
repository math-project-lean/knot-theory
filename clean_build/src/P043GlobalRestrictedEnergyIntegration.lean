import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrating a local energy comparison through two actual measurable
embeddings. The comparison measure is the original measure restricted to
the true retained image. No lower bound for a noncompact weight appears. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRestrictedEnergyIntegration
universe u v w
variable {X : Type u} {Y : Type v} {U : Type w}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  (f : U→X) (g : U→Y) (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
  (mu : Measure X) (nu : Measure Y)
  (hmeasure : nu.restrict (range g)=Measure.map g (Measure.comap f mu))

include hf hg hmeasure

theorem integral_bound
    (e : X→ℝ) (E : Y→ℝ) (heM : StronglyMeasurable e) (hEM : StronglyMeasurable E)
    (he : Integrable e mu) (hE : Integrable E nu) (he0 : ∀x,0≤e x)
    (hzero : ∀y,y∉range g→E y=0) (C : ℝ)
    (hpoint : ∀p,E (g p)≤C^2*e (f p)) :
    (∫y,E y ∂nu)≤C^2*(∫x,e x ∂mu) := by
  have hePull : Integrable (fun p=>e (f p)) (Measure.comap f mu) := by
    apply (integrable_map_measure heM.aestronglyMeasurable hf.measurable.aemeasurable).mp
    rw [hf.map_comap]
    exact he.mono_measure Measure.restrict_le_self
  have hEPull : Integrable (fun p=>E (g p)) (Measure.comap f mu) := by
    apply (integrable_map_measure hEM.aestronglyMeasurable hg.measurable.aemeasurable).mp
    rw [←hmeasure]
    exact hE.mono_measure Measure.restrict_le_self
  have hrestrict : (∫y in range g,E y ∂nu)=(∫y,E y ∂nu) := by
    rw [←setIntegral_univ (f:=E) (μ:=nu)]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
      (subset_univ _) (fun y hy=>hzero y hy.2)).symm
  have hread : (∫y,E y ∂nu)=(∫p,E (g p) ∂Measure.comap f mu) := by
    rw [←hrestrict,hmeasure]
    exact integral_map_of_stronglyMeasurable hg.measurable hEM
  have hsource : (∫p,e (f p) ∂Measure.comap f mu)≤∫x,e x ∂mu := by
    calc
      _=(∫x,e x ∂Measure.map f (Measure.comap f mu)) :=
        (integral_map_of_stronglyMeasurable hf.measurable heM).symm
      _=(∫x in range f,e x ∂mu) := by rw [hf.map_comap]
      _≤∫x,e x ∂mu :=
        integral_mono_measure Measure.restrict_le_self (Eventually.of_forall he0) he
  rw [hread]
  calc
    _≤∫p,C^2*e (f p) ∂Measure.comap f mu :=
      integral_mono hEPull (hePull.const_mul _) hpoint
    _=C^2*(∫p,e (f p) ∂Measure.comap f mu) := integral_const_mul _ _
    _≤C^2*(∫x,e x ∂mu) := mul_le_mul_of_nonneg_left hsource (sq_nonneg C)

theorem norm_bound
    (e : X→ℝ) (E : Y→ℝ) (heM : StronglyMeasurable e) (hEM : StronglyMeasurable E)
    (he : Integrable e mu) (hE : Integrable E nu) (he0 : ∀x,0≤e x)
    (hzero : ∀y,y∉range g→E y=0) (C N M : ℝ) (hC : 0≤C) (hN : 0≤N) (hM : 0≤M)
    (hpoint : ∀p,E (g p)≤C^2*e (f p))
    (hN2 : N^2=∫y,E y ∂nu) (hM2 : M^2=∫x,e x ∂mu) : N≤C*M := by
  apply (sq_le_sq₀ hN (mul_nonneg hC hM)).mp
  rw [mul_pow,hN2,hM2]
  exact integral_bound f g hf hg mu nu hmeasure e E heM hEM he hE he0 hzero C hpoint

#print axioms integral_bound
#print axioms norm_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRestrictedEnergyIntegration
