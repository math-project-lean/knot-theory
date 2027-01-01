import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
set_option Elab.async false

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentCompactChartConjugation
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
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentCompactChartConjugation

/-!
Jointly continuous compactly supported families are extended by identity
through the same actual chart. Invertibility is unnecessary for this
homotopy construction; actual source preservation is checked explicitly.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentCompactChartFamily
variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

def chartMapFamily (e : OpenPartialHomeomorph X Y) (f : P→X→X) (p : P) (y : Y) : Y := by
  classical
  exact if y∈e.target then e (f p (e.symm y)) else y

theorem chartMapFamily_mem (e : OpenPartialHomeomorph X Y) (f : P→X→X)
    (p : P) {y : Y} (hy : y∈e.target) : chartMapFamily e f p y=e (f p (e.symm y)) := by
  classical
  exact if_pos hy

theorem chartMapFamily_source (e : OpenPartialHomeomorph X Y) (f : P→X→X)
    (p : P) {x : X} (hx : x∈e.source) : chartMapFamily e f p (e x)=e (f p x) := by
  rw [chartMapFamily_mem e f p (e.map_source hx),e.left_inv hx]

theorem chartMapFamily_fixed (e : OpenPartialHomeomorph X Y) (f : P→X→X)
    (K : Set X) (hfix : ∀p x,x∉K→f p x=x) (p : P) (y : Y) (hy : y∉e '' K) :
    chartMapFamily e f p y=y := by
  classical
  by_cases ht : y∈e.target
  · have hk : e.symm y∉K := fun hk=>hy ⟨e.symm y,hk,e.right_inv ht⟩
    rw [chartMapFamily_mem e f p ht,hfix p _ hk,e.right_inv ht]
  · exact if_neg ht

theorem chartMapFamily_continuous [T2Space Y] (e : OpenPartialHomeomorph X Y)
    (f : P→X→X) (hf : Continuous (fun q : P×X=>f q.1 q.2))
    (K : Set X) (hK : IsCompact K) (hKS : K⊆e.source)
    (hfix : ∀p x,x∉K→f p x=x) (hsource : ∀p,MapsTo (f p) e.source e.source) :
    Continuous (fun q : P×Y=>chartMapFamily e f q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases ht : z.2∈e.target
  · have hi : ContinuousAt (fun q : P×Y=>(q.1,e.symm q.2)) z :=
      continuous_fst.continuousAt.prodMk ((e.symm.continuousAt ht).comp continuous_snd.continuousAt)
    have hf' : ContinuousAt (fun q : P×Y=>f q.1 (e.symm q.2)) z :=
      hf.continuousAt.comp hi
    have hs := hsource z.1 (e.map_target ht)
    have hc : ContinuousAt (fun q : P×Y=>e (f q.1 (e.symm q.2))) z :=
      ContinuousAt.comp (f := fun q : P×Y=>f q.1 (e.symm q.2)) (x := z)
        (e.continuousAt hs) hf'
    apply hc.congr_of_eventuallyEq
    filter_upwards [(e.open_target.preimage continuous_snd).mem_nhds ht] with q hq
    exact chartMapFamily_mem e f q.1 hq
  · have hclosed : IsClosed (e '' K) :=
      (hK.image_of_continuousOn (e.continuousOn.mono hKS)).isClosed
    have hk : z.2∉e '' K := by
      rintro ⟨x,hx,hxv⟩
      exact ht (hxv ▸ e.map_source (hKS hx))
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [(hclosed.isOpen_compl.preimage continuous_snd).mem_nhds hk] with q hq
    exact chartMapFamily_fixed e f K hfix q.1 q.2 hq

theorem chartMapFamily_identity (e : OpenPartialHomeomorph X Y) (f : P→X→X)
    (p : P) (hp : ∀x,f p x=x) (y : Y) : chartMapFamily e f p y=y := by
  classical
  by_cases ht : y∈e.target
  · rw [chartMapFamily_mem e f p ht,hp,e.right_inv ht]
  · exact if_neg ht

theorem chartMapFamily_maps_support (e : OpenPartialHomeomorph X Y) (f : P→X→X)
    (K : Set X) (hKS : K⊆e.source) (hmap : ∀p,MapsTo (f p) K K) (p : P) :
    MapsTo (chartMapFamily e f p) (e '' K) (e '' K) := by
  rintro y ⟨x,hx,rfl⟩
  rw [chartMapFamily_source e f p (hKS hx)]
  exact ⟨f p x,hmap p hx,rfl⟩

#print axioms chartMapFamily_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentCompactChartFamily

/-! The exact monotone collar clamp homotopy with compact support in its time interval. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentIntervalClampHomotopy

abbrev ClampTime := Icc (0:ℝ) 1

def clampTime (c : ℝ) (s : ClampTime) (t : ℝ) : ℝ := (1-s.val)*t+s.val*max t c

theorem clampTime_ge (c : ℝ) (s : ClampTime) (t : ℝ) : t≤clampTime c s t := by
  unfold clampTime
  nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr (le_max_left t c))]

theorem clampTime_le_max (c : ℝ) (s : ClampTime) (t : ℝ) : clampTime c s t≤max t c := by
  unfold clampTime
  nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr (le_max_left t c))]

theorem clampTime_fixed (c : ℝ) (s : ClampTime) (t : ℝ) (ht : c≤t) : clampTime c s t=t := by
  rw [clampTime,max_eq_left ht]
  ring

@[simp] theorem clampTime_zero (c t : ℝ) : clampTime c (⟨0,by norm_num⟩ : ClampTime) t=t := by
  simp [clampTime]

@[simp] theorem clampTime_one (c t : ℝ) : clampTime c (⟨1,by norm_num⟩ : ClampTime) t=max t c := by
  simp [clampTime]

theorem clampTime_continuous (c : ℝ) : Continuous (fun q : ClampTime×ℝ=>clampTime c q.1 q.2) := by
  unfold clampTime
  fun_prop

def clampInterval (w c : ℝ) (hc : c≤w) (s : ClampTime) (t : Icc (0:ℝ) w) : Icc (0:ℝ) w :=
  ⟨clampTime c s t.val,t.property.1.trans (clampTime_ge c s t.val),
    (clampTime_le_max c s t.val).trans (max_le t.property.2 hc)⟩

theorem clampInterval_continuous (w c : ℝ) (hc : c≤w) :
    Continuous (fun q : ClampTime×Icc (0:ℝ) w=>clampInterval w c hc q.1 q.2) := by
  apply Continuous.subtype_mk
  exact (clampTime_continuous c).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem clampInterval_lt {w c : ℝ} (hc : c<w) (s : ClampTime) (t : Icc (0:ℝ) w)
    (ht : t.val<w) : (clampInterval w c hc.le s t).val<w :=
  lt_of_le_of_lt (clampTime_le_max c s t.val) (max_lt ht hc)

def coordinateClamp (A : Type*) (w c : ℝ) (hc : c≤w) (s : ClampTime)
    (q : A×Icc (0:ℝ) w) : A×Icc (0:ℝ) w := (q.1,clampInterval w c hc s q.2)

theorem coordinateClamp_continuous (A : Type*) [TopologicalSpace A]
    (w c : ℝ) (hc : c≤w) :
    Continuous (fun q : ClampTime×(A×Icc (0:ℝ) w)=>coordinateClamp A w c hc q.1 q.2) :=
  continuous_snd.fst.prodMk ((clampInterval_continuous w c hc).comp
    (continuous_fst.prodMk continuous_snd.snd))

theorem coordinateClamp_zero (A : Type*) (w c : ℝ) (hc : c≤w) (q : A×Icc (0:ℝ) w) :
    coordinateClamp A w c hc ⟨0,by norm_num⟩ q=q := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact clampTime_zero c q.2.val

theorem coordinateClamp_fixed (A : Type*) (w c : ℝ) (hc : c≤w)
    (s : ClampTime) (q : A×Icc (0:ℝ) w) (hq : c≤q.2.val) :
    coordinateClamp A w c hc s q=q := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact clampTime_fixed c s q.2.val hq

theorem coordinateClamp_mem_initial (A : Type*) (w c : ℝ) (hc : c≤w)
    (s : ClampTime) (q : A×Icc (0:ℝ) w) (hq : q.2.val≤c) :
    (coordinateClamp A w c hc s q).2.val≤c := by
  have h := clampTime_le_max c s q.2.val
  rwa [max_eq_right hq] at h

theorem coordinateClamp_endpoint_ge (A : Type*) (w c : ℝ) (hc : c≤w)
    (q : A×Icc (0:ℝ) w) : c≤(coordinateClamp A w c hc ⟨1,by norm_num⟩ q).2.val := by
  change c≤clampTime c ⟨1,by norm_num⟩ q.2.val
  rw [clampTime_one]
  exact le_max_right _ _

#print axioms coordinateClamp_continuous
#print axioms coordinateClamp_endpoint_ge
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentIntervalClampHomotopy
