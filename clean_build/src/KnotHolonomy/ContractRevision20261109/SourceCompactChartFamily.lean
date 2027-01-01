import KnotHolonomy.ContractRevision20261109.SourceCompactChartConjugation

/-!
Jointly continuous compactly supported families are extended by identity
through the same actual chart. Invertibility is unnecessary for this
homotopy construction; actual source preservation is checked explicitly.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCompactChartFamily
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
end KnotHolonomy.ContractRevision20261109.SourceCompactChartFamily
