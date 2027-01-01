import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Finite-energy estimates through the actual cap component of a full
physical measure.  The source component is dominated by the whole source
measure.  A receiving tail contributes zero only when its actual output
energy is proved to vanish there. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalDominatedEnergyIntegration
universe u v w
variable {X : Type u} {Y : Type v} {U : Type w}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  (f : U→X) (g : U→Y) (hf : Measurable f) (hg : Measurable g)
  (mu : Measure X) (nu : Measure Y) (kappa : Measure U)
  (hsource : Measure.map f kappa≤mu)

include hf hg hsource in
theorem integral_bound
    (hmeasure : nu.restrict (range g)=Measure.map g kappa)
    (e : X→ℝ) (E : Y→ℝ) (heM : StronglyMeasurable e) (hEM : StronglyMeasurable E)
    (he : Integrable e mu) (hE : Integrable E nu) (he0 : ∀x,0≤e x)
    (hzero : ∀y,y∉range g→E y=0) (C : ℝ)
    (hpoint : ∀p,E (g p)≤C^2*e (f p)) :
    (∫y,E y ∂nu)≤C^2*(∫x,e x ∂mu) := by
  have hePull : Integrable (fun p=>e (f p)) kappa :=
    (integrable_map_measure heM.aestronglyMeasurable hf.aemeasurable).mp (he.mono_measure hsource)
  have hEPull : Integrable (fun p=>E (g p)) kappa := by
    apply (integrable_map_measure hEM.aestronglyMeasurable hg.aemeasurable).mp
    rw [←hmeasure]
    exact hE.mono_measure Measure.restrict_le_self
  have hrestrict : (∫y in range g,E y ∂nu)=(∫y,E y ∂nu) := by
    rw [←setIntegral_univ (f:=E) (μ:=nu)]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
      (subset_univ _) (fun y hy=>hzero y hy.2)).symm
  have hread : (∫y,E y ∂nu)=(∫p,E (g p) ∂kappa) := by
    rw [←hrestrict,hmeasure]
    exact integral_map_of_stronglyMeasurable hg hEM
  have hsourceIntegral : (∫p,e (f p) ∂kappa)≤∫x,e x ∂mu := by
    rw [←integral_map_of_stronglyMeasurable hf heM]
    exact integral_mono_measure hsource (Eventually.of_forall he0) he
  rw [hread]
  calc
    _≤∫p,C^2*e (f p) ∂kappa := integral_mono hEPull (hePull.const_mul _) hpoint
    _=C^2*(∫p,e (f p) ∂kappa) := integral_const_mul _ _
    _≤C^2*(∫x,e x ∂mu) := mul_le_mul_of_nonneg_left hsourceIntegral (sq_nonneg C)

include hf hg hsource in
theorem integral_bound_of_decomposition
    (eta : Measure Y) (hmeasure : nu=Measure.map g kappa+eta)
    (e : X→ℝ) (E : Y→ℝ) (heM : StronglyMeasurable e) (hEM : StronglyMeasurable E)
    (he : Integrable e mu) (hE : Integrable E nu) (he0 : ∀x,0≤e x)
    (hzero : E=ᵐ[eta]0) (C : ℝ) (hpoint : ∀p,E (g p)≤C^2*e (f p)) :
    (∫y,E y ∂nu)≤C^2*(∫x,e x ∂mu) := by
  have hePull : Integrable (fun p=>e (f p)) kappa :=
    (integrable_map_measure heM.aestronglyMeasurable hf.aemeasurable).mp (he.mono_measure hsource)
  have hgMeasure : Measure.map g kappa≤nu := by rw [hmeasure]; exact Measure.le_add_right le_rfl
  have hetaMeasure : eta≤nu := by rw [hmeasure]; exact Measure.le_add_left le_rfl
  have hEmap := hE.mono_measure hgMeasure
  have hEeta := hE.mono_measure hetaMeasure
  have hEPull : Integrable (fun p=>E (g p)) kappa :=
    (integrable_map_measure hEM.aestronglyMeasurable hg.aemeasurable).mp hEmap
  have hread : (∫y,E y ∂nu)=(∫p,E (g p) ∂kappa) := by
    rw [hmeasure,integral_add_measure hEmap hEeta,integral_congr_ae hzero]
    simp only [Pi.zero_apply,integral_zero,add_zero]
    exact integral_map_of_stronglyMeasurable hg hEM
  have hsourceIntegral : (∫p,e (f p) ∂kappa)≤∫x,e x ∂mu := by
    rw [←integral_map_of_stronglyMeasurable hf heM]
    exact integral_mono_measure hsource (Eventually.of_forall he0) he
  rw [hread]
  calc
    _≤∫p,C^2*e (f p) ∂kappa := integral_mono hEPull (hePull.const_mul _) hpoint
    _=C^2*(∫p,e (f p) ∂kappa) := integral_const_mul _ _
    _≤C^2*(∫x,e x ∂mu) := mul_le_mul_of_nonneg_left hsourceIntegral (sq_nonneg C)


include hf hg hsource in
theorem restricted_integral_bound
    (hmeasure : nu.restrict (range g)=Measure.map g kappa)
    (e : X→ℝ) (E : Y→ℝ) (heM : StronglyMeasurable e) (hEM : StronglyMeasurable E)
    (he : Integrable e mu) (hE : Integrable E nu) (he0 : ∀x,0≤e x)
    (C : ℝ) (hpoint : ∀p,E (g p)≤C^2*e (f p)) :
    (∫y in range g,E y ∂nu)≤C^2*(∫x,e x ∂mu) := by
  have hePull : Integrable (fun p=>e (f p)) kappa :=
    (integrable_map_measure heM.aestronglyMeasurable hf.aemeasurable).mp (he.mono_measure hsource)
  have hEPull : Integrable (fun p=>E (g p)) kappa := by
    apply (integrable_map_measure hEM.aestronglyMeasurable hg.aemeasurable).mp
    rw [←hmeasure]
    exact hE.mono_measure Measure.restrict_le_self
  have hsourceIntegral : (∫p,e (f p) ∂kappa)≤∫x,e x ∂mu := by
    rw [←integral_map_of_stronglyMeasurable hf heM]
    exact integral_mono_measure hsource (Eventually.of_forall he0) he
  rw [hmeasure,integral_map_of_stronglyMeasurable hg hEM]
  calc
    _≤∫p,C^2*e (f p) ∂kappa := integral_mono hEPull (hePull.const_mul _) hpoint
    _=C^2*(∫p,e (f p) ∂kappa) := integral_const_mul _ _
    _≤C^2*(∫x,e x ∂mu) := mul_le_mul_of_nonneg_left hsourceIntegral (sq_nonneg C)

theorem integral_cover_two (s t : Set Y) (E : Y→ℝ) (hE : Integrable E nu)
    (hE0 : ∀y,0≤E y) (hzero : ∀y,y∉s∪t→E y=0) :
    (∫y,E y ∂nu)≤(∫y in s,E y ∂nu)+(∫y in t,E y ∂nu) := by
  have hs := hE.mono_measure (Measure.restrict_le_self (μ:=nu) (s:=s))
  have ht := hE.mono_measure (Measure.restrict_le_self (μ:=nu) (s:=t))
  have hread : (∫y,E y ∂nu)=(∫y in s∪t,E y ∂nu) := by
    rw [←setIntegral_univ (f:=E) (μ:=nu)]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
      (subset_univ _) (fun y hy=>hzero y hy.2)
  rw [hread]
  calc
    _≤∫y,E y ∂(nu.restrict s+nu.restrict t) :=
      integral_mono_measure (Measure.restrict_union_le s t) (Eventually.of_forall hE0) (hs.add_measure ht)
    _=_ := integral_add_measure hs ht

#print axioms integral_bound
#print axioms integral_bound_of_decomposition
#print axioms restricted_integral_bound
#print axioms integral_cover_two
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalDominatedEnergyIntegration
