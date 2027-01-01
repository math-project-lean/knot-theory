import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Extend a genuine compactly supported coordinate homeomorphism through a
genuine open partial homeomorphism. Compact support strictly inside the
source supplies continuity across the target boundary; no extension
theorem or unproved ambient isotopy is an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCompactChartConjugation
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem supportedHomeomorph_maps (h : X≃ₜX) (K : Set X)
    (hfix : ∀x,x∉K→h x=x) : MapsTo h K K := by
  intro x hx
  by_contra hn
  have he : h x=x := h.injective (hfix (h x) hn)
  exact hn (he.symm ▸ hx)

theorem supportedHomeomorph_symm_fixed (h : X≃ₜX) (K : Set X)
    (hfix : ∀x,x∉K→h x=x) (x : X) (hx : x∉K) : h.symm x=x := by
  apply h.injective
  rw [h.apply_symm_apply,hfix x hx]

theorem supportedHomeomorph_maps_superset (h : X≃ₜX) (K S : Set X)
    (hKS : K⊆S) (hfix : ∀x,x∉K→h x=x) : MapsTo h S S := by
  intro x hx
  by_cases hk : x∈K
  · exact hKS (supportedHomeomorph_maps h K hfix hk)
  · rwa [hfix x hk]

def chartConjugate (e : OpenPartialHomeomorph X Y) (h : X≃ₜX) (y : Y) : Y := by
  classical
  exact if y∈e.target then e (h (e.symm y)) else y

theorem chartConjugate_of_mem (e : OpenPartialHomeomorph X Y) (h : X≃ₜX)
    {y : Y} (hy : y∈e.target) : chartConjugate e h y=e (h (e.symm y)) := by
  classical
  exact if_pos hy

theorem chartConjugate_of_not_mem (e : OpenPartialHomeomorph X Y) (h : X≃ₜX)
    {y : Y} (hy : y∉e.target) : chartConjugate e h y=y := by
  classical
  exact if_neg hy

theorem chartConjugate_source (e : OpenPartialHomeomorph X Y) (h : X≃ₜX)
    {x : X} (hx : x∈e.source) : chartConjugate e h (e x)=e (h x) := by
  rw [chartConjugate_of_mem e h (e.map_source hx),e.left_inv hx]

theorem chartConjugate_fixed (e : OpenPartialHomeomorph X Y) (h : X≃ₜX)
    (K : Set X) (hfix : ∀x,x∉K→h x=x) (y : Y) (hy : y∉e '' K) :
    chartConjugate e h y=y := by
  by_cases ht : y∈e.target
  · have hk : e.symm y∉K := by
      intro hk
      exact hy ⟨e.symm y,hk,e.right_inv ht⟩
    rw [chartConjugate_of_mem e h ht,hfix _ hk,e.right_inv ht]
  · exact chartConjugate_of_not_mem e h ht

theorem chartConjugate_left_inverse (e : OpenPartialHomeomorph X Y) (h : X≃ₜX)
    (K : Set X) (hKS : K⊆e.source) (hfix : ∀x,x∉K→h x=x) :
    LeftInverse (chartConjugate e h.symm) (chartConjugate e h) := by
  intro y
  by_cases ht : y∈e.target
  · have hx := e.map_target ht
    have hh := supportedHomeomorph_maps_superset h K e.source hKS hfix hx
    rw [chartConjugate_of_mem e h ht,chartConjugate_source e h.symm hh,
      h.symm_apply_apply,e.right_inv ht]
  · rw [chartConjugate_of_not_mem e h ht,chartConjugate_of_not_mem e h.symm ht]

theorem chartConjugate_continuous [T2Space Y] (e : OpenPartialHomeomorph X Y)
    (h : X≃ₜX) (K : Set X) (hK : IsCompact K) (hKS : K⊆e.source)
    (hfix : ∀x,x∉K→h x=x) : Continuous (chartConjugate e h) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases ht : y∈e.target
  · have hx := supportedHomeomorph_maps_superset h K e.source hKS hfix (e.map_target ht)
    have hc1 : ContinuousAt (fun z : Y=>h (e.symm z)) y :=
      h.continuous.continuousAt.comp (e.symm.continuousAt ht)
    have hc : ContinuousAt (fun z : Y=>e (h (e.symm z))) y :=
      ContinuousAt.comp (f := fun z : Y=>h (e.symm z)) (x := y) (e.continuousAt hx) hc1
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    exact chartConjugate_of_mem e h hz
  · have hclosed : IsClosed (e '' K) :=
      (hK.image_of_continuousOn (e.continuousOn.mono hKS)).isClosed
    have hk : y∉e '' K := by
      rintro ⟨x,hx,rfl⟩
      exact ht (e.map_source (hKS hx))
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [hclosed.isOpen_compl.mem_nhds hk] with z hz
    exact chartConjugate_fixed e h K hfix z hz

def compactChartConjugation [T2Space Y] (e : OpenPartialHomeomorph X Y)
    (h : X≃ₜX) (K : Set X) (hK : IsCompact K) (hKS : K⊆e.source)
    (hfix : ∀x,x∉K→h x=x) : Y≃ₜY where
  toFun := chartConjugate e h
  invFun := chartConjugate e h.symm
  left_inv := chartConjugate_left_inverse e h K hKS hfix
  right_inv := by
    intro y
    have hi := supportedHomeomorph_symm_fixed h K hfix
    simpa only [Homeomorph.symm_symm] using chartConjugate_left_inverse e h.symm K hKS hi y
  continuous_toFun := chartConjugate_continuous e h K hK hKS hfix
  continuous_invFun := chartConjugate_continuous e h.symm K hK hKS
    (supportedHomeomorph_symm_fixed h K hfix)

def chartScalarExtension (e : OpenPartialHomeomorph X Y) (g : X→ℝ) (y : Y) : ℝ := by
  classical
  exact if y∈e.target then g (e.symm y) else 0

theorem chartScalarExtension_of_mem (e : OpenPartialHomeomorph X Y) (g : X→ℝ)
    {y : Y} (hy : y∈e.target) : chartScalarExtension e g y=g (e.symm y) := by
  classical
  exact if_pos hy

theorem chartScalarExtension_source (e : OpenPartialHomeomorph X Y) (g : X→ℝ)
    {x : X} (hx : x∈e.source) : chartScalarExtension e g (e x)=g x := by
  rw [chartScalarExtension_of_mem e g (e.map_source hx),e.left_inv hx]

theorem chartScalarExtension_fixed (e : OpenPartialHomeomorph X Y) (g : X→ℝ)
    (K : Set X) (hzero : ∀x,x∉K→g x=0) (y : Y) (hy : y∉e '' K) :
    chartScalarExtension e g y=0 := by
  classical
  by_cases ht : y∈e.target
  · have hk : e.symm y∉K := fun hk=>hy ⟨e.symm y,hk,e.right_inv ht⟩
    rw [chartScalarExtension_of_mem e g ht,hzero _ hk]
  · exact if_neg ht

theorem chartScalarExtension_continuous [T2Space Y] (e : OpenPartialHomeomorph X Y)
    (g : X→ℝ) (hg : Continuous g) (K : Set X) (hK : IsCompact K) (hKS : K⊆e.source)
    (hzero : ∀x,x∉K→g x=0) : Continuous (chartScalarExtension e g) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases ht : y∈e.target
  · have hc : ContinuousAt (fun z=>g (e.symm z)) y :=
      hg.continuousAt.comp (e.symm.continuousAt ht)
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    exact chartScalarExtension_of_mem e g hz
  · have hclosed : IsClosed (e '' K) :=
      (hK.image_of_continuousOn (e.continuousOn.mono hKS)).isClosed
    have hk : y∉e '' K := by
      rintro ⟨x,hx,rfl⟩
      exact ht (e.map_source (hKS hx))
    apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hclosed.isOpen_compl.mem_nhds hk] with z hz
    exact chartScalarExtension_fixed e g K hzero z hz

theorem chartScalarExtension_nonpos (e : OpenPartialHomeomorph X Y) (g : X→ℝ)
    (hg : ∀x,g x≤0) (y : Y) : chartScalarExtension e g y≤0 := by
  classical
  unfold chartScalarExtension
  split_ifs <;> first | exact hg _ | exact le_rfl

#print axioms compactChartConjugation
#print axioms chartScalarExtension_continuous
end KnotHolonomy.ContractRevision20261109.SourceCompactChartConjugation
