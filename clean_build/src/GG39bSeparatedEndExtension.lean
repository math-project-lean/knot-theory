import GG39bContinuousSquare

/-! Genuine extension through one of two separated open ends. The prefactor
vanishes near the remaining compact part. Support and continuity are proved
on the entire space, not only on the tail chart domain. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Set Function Filter Topology
attribute [local instance] Classical.propDecidable
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bSeparatedEnd
variable {M Y T : Type*} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace T]
  (e : OpenPartialHomeomorph M (Y×T))
  (V : Set M) (hV : IsOpen V) (hdis : Disjoint e.source V)
  (a : M→ℝ) (ha : Continuous a) (hcover : tsupport a⊆e.source∪V)

def localize (f : Y→ℝ) (x : M) : ℝ := if x∈e.source then a x*f (e x).1 else 0

theorem localize_on (f : Y→ℝ) {x : M} (hx : x∈e.source) :
    localize e a f x=a x*f (e x).1 := if_pos hx

theorem localize_off (f : Y→ℝ) {x : M} (hx : x∉e.source) : localize e a f x=0 := if_neg hx

include hV hdis hcover in
theorem localize_zero_near_off (f : Y→ℝ) {x : M} (hx : x∉e.source) :
    localize e a f =ᶠ[𝓝 x] 0 := by
  classical
  by_cases hs : x∈tsupport a
  · have hv : x∈V := (hcover hs).resolve_left hx
    filter_upwards [hV.mem_nhds hv] with y hy
    have hny : y∉e.source := fun hys => Set.disjoint_left.mp hdis hys hy
    exact localize_off e a f hny
  · have hz := notMem_tsupport_iff_eventuallyEq.mp hs
    filter_upwards [hz] with y hy
    change a y=0 at hy
    simp [localize,hy]

include hV hdis hcover in
theorem localize_support (f : Y→ℝ) : tsupport (localize e a f)⊆tsupport a∩e.source := by
  intro x hx
  constructor
  · apply (closure_mono (show support (localize e a f)⊆support a from ?_)) hx
    intro y hy h0
    exact hy (by simp [localize,h0])
  · by_contra he
    exact (notMem_tsupport_iff_eventuallyEq.mpr (localize_zero_near_off e V hV hdis a hcover f he)) hx

include hV hdis ha hcover in
theorem localize_continuous (f : Y→ℝ) (hf : Continuous f) : Continuous (localize e a f) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x∈e.source
  · have he : ContinuousAt e x := e.continuousOn.continuousAt (e.open_source.mem_nhds hx)
    apply (ha.continuousAt.mul (hf.continuousAt.comp (continuous_fst.continuousAt.comp he))).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact localize_on e a f hy
  · exact continuousAt_const.congr_of_eventuallyEq (localize_zero_near_off e V hV hdis a hcover f hx)

include hV hdis hcover in
theorem localize_tsupport_readback (f : Y→ℝ) {x : M} (hx : x∈tsupport (localize e a f)) :
    (e x).1∈tsupport f := by
  have he := (localize_support e V hV hdis a hcover f hx).2
  by_contra hf
  have hz := notMem_tsupport_iff_eventuallyEq.mp hf
  have hec : ContinuousAt (fun z => (e z).1) x :=
    continuous_fst.continuousAt.comp (e.continuousOn.continuousAt (e.open_source.mem_nhds he))
  have hzero : localize e a f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hz.comp_tendsto hec] with y hy
    change f (e y).1=0 at hy
    simp [localize,hy]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hx

variable {ι : Type*} [Fintype ι] (p : GG39bContinuousSquare.Data ι Y)
  (b : M→ℝ) (hb : ∀ᶠx in 𝓝ˢ (tsupport a),b x=1)

include hV hdis hcover hb in
theorem localize_guard_one_nhds (i : ι) :
    ∀ᶠx in 𝓝ˢ (tsupport (localize e a (p.scalar i))),localize e b (p.guard i) x=1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  obtain ⟨hax,hex⟩ := localize_support e V hV hdis a hcover _ hx
  have hpx := localize_tsupport_readback e V hV hdis a hcover _ hx
  have hba := hb.filter_mono (nhds_le_nhdsSet hax)
  have hpg := (p.guard_one_nhds i).filter_mono (nhds_le_nhdsSet hpx)
  have hec : ContinuousAt (fun z => (e z).1) x :=
    continuous_fst.continuousAt.comp (e.continuousOn.continuousAt (e.open_source.mem_nhds hex))
  filter_upwards [hba,hec.eventually hpg,e.open_source.mem_nhds hex] with y hy hp he
  simp [localize,hy,hp,he]

theorem localize_square_sum (x : M) :
    ∑i,localize e a (p.scalar i) x^2=if x∈e.source then a x^2 else 0 := by
  classical
  by_cases hx : x∈e.source
  · simp only [localize,hx,if_true,mul_pow,←Finset.mul_sum,p.square_sum,mul_one]
  · simp [localize,hx]

#print axioms localize_continuous
#print axioms localize_guard_one_nhds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bSeparatedEnd
