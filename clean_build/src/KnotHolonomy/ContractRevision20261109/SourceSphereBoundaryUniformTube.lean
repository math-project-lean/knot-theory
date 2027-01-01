import KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryLocalTube

/-!
One actual common positive width for all original knot points. Local inverse
charts and compactness internally supply both injectivity and the local
diffeomorphism domain of the generated two-sided boundary ribbon.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryUniformTube
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSphereBoundaryExtension
open SourceSphereBoundaryRibbon SourceSphereBoundaryLocalTube SourceActualCapUniformInjectivity

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def boundaryZeroChart (k : Circle) :
    PartialDiffeomorph SphereBoundaryRibbonModel (𝓡 3) SphereBoundaryRibbonSource S3 ∞ :=
  (sphereBoundaryRibbon_zero_isLocalDiffeomorphAt x d k).choose

theorem boundaryZeroChart_mem (k : Circle) : ((k,0),0)∈(boundaryZeroChart x d k).source :=
  (sphereBoundaryRibbon_zero_isLocalDiffeomorphAt x d k).choose_spec.1

theorem boundaryZeroChart_value (k : Circle) :
    EqOn (sphereBoundaryRibbon x d) (boundaryZeroChart x d k) (boundaryZeroChart x d k).source :=
  (sphereBoundaryRibbon_zero_isLocalDiffeomorphAt x d k).choose_spec.2

theorem boundaryZeroChart_injOn (k : Circle) :
    InjOn (sphereBoundaryRibbon x d) (boundaryZeroChart x d k).source := by
  intro q hq r hr he
  apply (boundaryZeroChart x d k).injOn hq hr
  rwa [←boundaryZeroChart_value x d k hq,←boundaryZeroChart_value x d k hr]

def boundaryRibbonGoodPairs : Set (SphereBoundaryRibbonSource × SphereBoundaryRibbonSource) :=
  ((sphereBoundaryRibbonSmoothDomain x d ×ˢ sphereBoundaryRibbonSmoothDomain x d) ∩
    {q | sphereBoundaryRibbon x d q.1≠sphereBoundaryRibbon x d q.2}) ∪
    ⋃ k : Circle,(boundaryZeroChart x d k).source ×ˢ (boundaryZeroChart x d k).source

theorem boundaryRibbonGoodPairs_isOpen : IsOpen (boundaryRibbonGoodPairs x d) := by
  apply IsOpen.union ?_ (isOpen_iUnion (fun k=>(boundaryZeroChart x d k).open_source.prod
    (boundaryZeroChart x d k).open_source))
  rw [isOpen_iff_mem_nhds]
  rintro ⟨q,r⟩ ⟨⟨hq,hr⟩,hne⟩
  have hqC : ContinuousAt (sphereBoundaryRibbon x d) q :=
    (sphereBoundaryRibbon_smoothOn x d).continuousOn.continuousAt
      ((sphereBoundaryRibbonSmoothDomain_isOpen x d).mem_nhds hq)
  have hrC : ContinuousAt (sphereBoundaryRibbon x d) r :=
    (sphereBoundaryRibbon_smoothOn x d).continuousOn.continuousAt
      ((sphereBoundaryRibbonSmoothDomain_isOpen x d).mem_nhds hr)
  have hC : ContinuousAt (fun z : SphereBoundaryRibbonSource × SphereBoundaryRibbonSource=>
      (sphereBoundaryRibbon x d z.1,sphereBoundaryRibbon x d z.2)) (q,r) :=
    by fun_prop
  exact inter_mem
    (((sphereBoundaryRibbonSmoothDomain_isOpen x d).prod
      (sphereBoundaryRibbonSmoothDomain_isOpen x d)).mem_nhds ⟨hq,hr⟩)
    (hC.preimage_mem_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne))

theorem boundaryRibbonGoodPairs_zero (k l : Circle) :
    (((k,0),0),((l,0),0))∈boundaryRibbonGoodPairs x d := by
  by_cases hkl : k=l
  · subst l
    exact Or.inr (mem_iUnion.mpr ⟨k,boundaryZeroChart_mem x d k,boundaryZeroChart_mem x d k⟩)
  · refine Or.inl ⟨⟨sphereBoundaryRibbonSmoothDomain_zero x d k,
      sphereBoundaryRibbonSmoothDomain_zero x d l⟩,?_⟩
    intro he
    apply hkl
    apply d.representative.isEmbedding.injective
    simpa only [sphereBoundaryRibbon_zero,sphereBoundaryExtension_zero] using he

theorem boundaryRibbonGoodPairs_equal (q r : SphereBoundaryRibbonSource)
    (hqr : (q,r)∈boundaryRibbonGoodPairs x d)
    (he : sphereBoundaryRibbon x d q=sphereBoundaryRibbon x d r) : q=r := by
  rcases hqr with h|h
  · exact False.elim (h.2 he)
  · obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact boundaryZeroChart_injOn x d k hk.1 hk.2 he

theorem exists_boundaryRibbon_closed_injective_width :
    ∃ r : ℝ,0<r ∧ InjOn (sphereBoundaryRibbon x d)
      {q : SphereBoundaryRibbonSource | ‖(q.1.2,q.2)‖≤r} := by
  let H : ((Circle × Circle) × ((ℝ × ℝ) × (ℝ × ℝ)))→
      (SphereBoundaryRibbonSource × SphereBoundaryRibbonSource) :=
    fun q=>(((q.1.1,q.2.1.1),q.2.1.2),((q.1.2,q.2.2.1),q.2.2.2))
  have hH : Continuous H := by fun_prop
  obtain ⟨r,hr,hgood⟩ := compact_base_uniform_closed_radius
    (H ⁻¹' boundaryRibbonGoodPairs x d) ((boundaryRibbonGoodPairs_isOpen x d).preimage hH)
    (fun kl=>boundaryRibbonGoodPairs_zero x d kl.1 kl.2)
  refine ⟨r,hr,?_⟩
  intro q hq s hs he
  apply boundaryRibbonGoodPairs_equal x d q s _ he
  apply hgood (q.1.1,s.1.1) ((q.1.2,q.2),(s.1.2,s.2))
  rw [Prod.norm_mk]
  exact max_le hq hs

theorem exists_boundaryRibbon_closed_local_width :
    ∃ r : ℝ,0<r ∧ ∀ k : Circle,∀ v : ℝ × ℝ, ‖v‖≤r→
      ((k,v.1),v.2)∈boundaryRibbonLocalDomain x d := by
  let H : Circle × (ℝ × ℝ)→SphereBoundaryRibbonSource := fun q=>((q.1,q.2.1),q.2.2)
  have hH : Continuous H := by fun_prop
  exact compact_base_uniform_closed_radius (H ⁻¹' boundaryRibbonLocalDomain x d)
    ((boundaryRibbonLocalDomain_isOpen x d).preimage hH) (fun k=>boundaryRibbonLocalDomain_zero x d k)

def boundaryRibbonWidth : ℝ :=
  min (exists_boundaryRibbon_closed_injective_width x d).choose
    (min (exists_boundaryRibbon_closed_local_width x d).choose
      (sphereBoundaryExtensionWidth x d/2))

theorem boundaryRibbonWidth_pos : 0<boundaryRibbonWidth x d :=
  lt_min (exists_boundaryRibbon_closed_injective_width x d).choose_spec.1
    (lt_min (exists_boundaryRibbon_closed_local_width x d).choose_spec.1
      (half_pos (sphereBoundaryExtensionWidth_pos x d)))

theorem boundaryRibbonWidth_lt_extension : boundaryRibbonWidth x d<sphereBoundaryExtensionWidth x d :=
  lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (half_lt_self (sphereBoundaryExtensionWidth_pos x d))

def boundaryRibbonTubeDomain : Set SphereBoundaryRibbonSource :=
  {q | ‖(q.1.2,q.2)‖<boundaryRibbonWidth x d}

theorem boundaryRibbonTubeDomain_isOpen : IsOpen (boundaryRibbonTubeDomain x d) := by
  exact isOpen_Iio.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd).norm

theorem boundaryRibbonTubeDomain_zero (k : Circle) : ((k,0),0)∈boundaryRibbonTubeDomain x d := by
  change ‖((0:ℝ),(0:ℝ))‖<boundaryRibbonWidth x d
  simpa only [Prod.norm_mk,norm_zero,max_self] using boundaryRibbonWidth_pos x d

theorem boundaryRibbonTubeDomain_local (q : SphereBoundaryRibbonSource)
    (hq : q∈boundaryRibbonTubeDomain x d) : q∈boundaryRibbonLocalDomain x d := by
  have hb : boundaryRibbonWidth x d≤(exists_boundaryRibbon_closed_local_width x d).choose :=
    (min_le_right _ _).trans (min_le_left _ _)
  exact (exists_boundaryRibbon_closed_local_width x d).choose_spec.2 q.1.1 (q.1.2,q.2)
    (hq.le.trans hb)

theorem boundaryRibbonTubeDomain_injective :
    InjOn (sphereBoundaryRibbon x d) (boundaryRibbonTubeDomain x d) := by
  apply (exists_boundaryRibbon_closed_injective_width x d).choose_spec.2.mono
  intro q hq
  change ‖(q.1.2,q.2)‖<boundaryRibbonWidth x d at hq
  exact hq.le.trans (min_le_left _ _)

#print axioms exists_boundaryRibbon_closed_injective_width
#print axioms exists_boundaryRibbon_closed_local_width
#print axioms boundaryRibbonTubeDomain_injective
end KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryUniformTube
