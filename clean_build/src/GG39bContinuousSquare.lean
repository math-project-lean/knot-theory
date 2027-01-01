import GG39bBoundaryDescent

/-! Topological descent and support bookkeeping for genuine native square
partitions. Native smoothness is retained separately by exact readback, since
the branched physical boundary does not have the same smooth structure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1400000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bContinuousSquare
open GG39bBoundaryDescent
variable {ι X Y : Type*} [Fintype ι] [TopologicalSpace X] [TopologicalSpace Y]
structure Data (ι X : Type*) [Fintype ι] [TopologicalSpace X] where
  scalar : ι→X→ℝ
  guard : ι→X→ℝ
  continuous : ∀i,Continuous (scalar i)
  guard_continuous : ∀i,Continuous (guard i)
  nonnegative : ∀i x,0≤scalar i x
  guard_range : ∀i x,guard i x∈Icc 0 1
  square_sum : ∀x,∑i,scalar i x^2=1
  guard_one_nhds : ∀i,∀ᶠx in 𝓝ˢ (tsupport (scalar i)),guard i x=1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H Y] {U : ι→Set Y}
def ofSmooth (p : GG39bSquareCover.Data I Y ι univ U) : Data ι Y where
  scalar := p.scalar
  guard := p.guard
  continuous i := (p.smooth i).continuous
  guard_continuous i := (p.guard_smooth i).continuous
  nonnegative := p.nonnegative
  guard_range i y := ⟨p.guard_nonnegative i y,p.guard_le_one i y⟩
  square_sum y := p.square_sum y (mem_univ y)
  guard_one_nhds := p.guard_one_nhds

omit [ChartedSpace H Y] in
theorem quotient_open_of_orbits (π : Y→X) (hπ : IsQuotientMap π) (T : Y→Y) (hT : Continuous T)
    (hproj : ∀y,π (T y)=π y) (hfibre : ∀p q,π p=π q→∃k : ℕ,T^[k] q=p) : IsOpenMap π := by
  intro V hV
  apply hπ.isCoinducing.isOpen_preimage.mp
  have he : π ⁻¹' (π '' V)=⋃k : ℕ,(T^[k]) ⁻¹' V := by
    ext y
    constructor
    · rintro ⟨z,hz,heq⟩
      obtain ⟨k,hk⟩ := hfibre z y heq
      exact mem_iUnion.mpr ⟨k,by change T^[k] y∈V;rw [hk];exact hz⟩
    · intro hy
      obtain ⟨k,hk⟩ := mem_iUnion.mp hy
      refine ⟨T^[k] y,hk,?_⟩
      clear hk
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',hproj,ih]
  rw [he]
  exact isOpen_iUnion (fun k => hV.preimage (hT.iterate k))

omit [ChartedSpace H Y] in
theorem descend_tsupport_preimage (π : Y→X) (hπ : IsQuotientMap π) (hop : IsOpenMap π)
    (f : Y→ℝ) (hf : ∀a b,π a=π b→f a=f b) :
    π ⁻¹' tsupport (descend π hπ.surjective f)=tsupport f := by
  change π ⁻¹' closure (support (descend π hπ.surjective f))=closure (support f)
  rw [hop.preimage_closure_eq_closure_preimage hπ.continuous]
  congr 1
  ext y
  change descend π hπ.surjective f (π y)≠0↔f y≠0
  rw [descend_readback π hπ.surjective f hf]

omit [ChartedSpace H Y] in
def descendData (p : Data ι Y) (π : Y→X) (hπ : IsQuotientMap π) (hop : IsOpenMap π)
    (hs : ∀i a b,π a=π b→p.scalar i a=p.scalar i b)
    (hg : ∀i a b,π a=π b→p.guard i a=p.guard i b) : Data ι X where
  scalar i := descend π hπ.surjective (p.scalar i)
  guard i := descend π hπ.surjective (p.guard i)
  continuous i := descend_continuous π hπ _ (hs i) (p.continuous i)
  guard_continuous i := descend_continuous π hπ _ (hg i) (p.guard_continuous i)
  nonnegative i y := p.nonnegative i _
  guard_range i y := p.guard_range i _
  square_sum y := p.square_sum (surjInv hπ.surjective y)
  guard_one_nhds i := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro y hy
    obtain ⟨z,rfl⟩ := hπ.surjective y
    have hz : z∈tsupport (p.scalar i) := by
      rw [← descend_tsupport_preimage π hπ hop _ (hs i)]
      exact hy
    have hn := (p.guard_one_nhds i).filter_mono (nhds_le_nhdsSet hz)
    rw [←hop.map_nhds_eq hπ.continuous.continuousAt]
    change ∀ᶠw in 𝓝 z,descend π hπ.surjective (p.guard i) (π w)=1
    filter_upwards [hn] with w hw
    rw [descend_readback π hπ.surjective _ (hg i)]
    exact hw

#print axioms quotient_open_of_orbits
#print axioms descendData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bContinuousSquare
