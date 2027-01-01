import KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryParameter

/-!
Actual local normal charts of the chosen SOURCE cap.  The ambient window
excludes the image of the part of the compact surface outside the source
chart.  Consequently the displayed zero-normal locus describes the WHOLE
divisor in that window, not merely one immersed sheet.

These charts are actual charts of E4.  The half-space condition for the
ambient ball and the compatible pair-collar are separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Manifold Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNormalCharts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapBoundaryParameter
open SurfaceLocalGeometry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev CapSurface := (sourceCapSurface x).core.carrier

theorem capImmersion : IsImmersion boundaryModel 𝓘(ℝ,E4) ∞ (sourceCap x d).map :=
  (sourceCap x d).map.isImmersion

/-- The actual complement has real dimension two; the complex plane is generated. -/
theorem capImmersionAt (p : CapSurface x) :
    IsImmersionAtOfComplement ℂ boundaryModel 𝓘(ℝ,E4) ∞
      (sourceCap x d).map p := by
  obtain ⟨F, instG, instS, hF⟩ := capImmersion x d
  let _ := instG
  let _ := instS
  have hAt := hF p
  let e : (Plane × F) ≃L[ℝ] E4 := hAt.equiv
  let l : F →ₗ[ℝ] E4 := e.toLinearMap.comp (LinearMap.inr ℝ Plane F)
  have hl : Injective l := by
    intro a b hab
    have he := e.injective hab
    exact congrArg Prod.snd he
  let _ : FiniteDimensional ℝ F := FiniteDimensional.of_injective l hl
  have hdim := e.toLinearEquiv.finrank_eq
  have h2 : Module.finrank ℝ Plane=2 := by simp [Plane]
  have h4 : Module.finrank ℝ E4=4 := by
    simp [E4,KnotHolonomy.Unknotting.SphereChart.E4]
  have heq : Module.finrank ℝ F=Module.finrank ℝ ℂ := by
    rw [Module.finrank_prod,h2,h4] at hdim
    rw [Complex.finrank_real_complex]
    omega
  exact hAt.trans_F (ContinuousLinearEquiv.ofFinrankEq heq)

def capSurfaceChart (p : CapSurface x) : OpenPartialHomeomorph (CapSurface x) HalfPlane :=
  (capImmersionAt x d p).domChart

def capAmbientChart (p : CapSurface x) :
    OpenPartialHomeomorph E4 (Plane × ℂ) :=
  (capImmersionAt x d p).codChart.transHomeomorph
    (capImmersionAt x d p).equiv.symm.toHomeomorph

theorem capSurfaceChart_source (p : CapSurface x) :
    p ∈ (capSurfaceChart x d p).source :=
  (capImmersionAt x d p).mem_domChart_source

theorem capAmbientChart_source (p : CapSurface x) :
    (sourceCap x d).map p ∈ (capAmbientChart x d p).source := by
  simpa [capAmbientChart] using (capImmersionAt x d p).mem_codChart_source

theorem capSurfaceChart_maximal (p : CapSurface x) :
    capSurfaceChart x d p ∈ IsManifold.maximalAtlas boundaryModel ∞ (CapSurface x) :=
  (capImmersionAt x d p).domChart_mem_maximalAtlas

theorem capAmbientChart_maps_cap (p q : CapSurface x)
    (hq : q ∈ (capSurfaceChart x d p).source) :
    (sourceCap x d).map q ∈ (capAmbientChart x d p).source := by
  simpa [capAmbientChart] using
    (capImmersionAt x d p).source_subset_preimage_source hq

theorem capAmbientChart_cap_value (p q : CapSurface x)
    (hq : q ∈ (capSurfaceChart x d p).source) :
    capAmbientChart x d p ((sourceCap x d).map q) =
      ((capSurfaceChart x d p).extend boundaryModel q, 0) := by
  have hq' : q ∈ ((capSurfaceChart x d p).extend boundaryModel).source := by
    simpa only [OpenPartialHomeomorph.extend_source] using hq
  have ht : (capSurfaceChart x d p).extend boundaryModel q ∈
      ((capSurfaceChart x d p).extend boundaryModel).target :=
    ((capSurfaceChart x d p).extend boundaryModel).map_source hq'
  have hw := (capImmersionAt x d p).writtenInCharts ht
  change (capImmersionAt x d p).codChart.extend 𝓘(ℝ,E4)
      ((sourceCap x d).map
        (((capSurfaceChart x d p).extend boundaryModel).symm
          ((capSurfaceChart x d p).extend boundaryModel q))) = _ at hw
  rw [((capSurfaceChart x d p).extend boundaryModel).left_inv hq'] at hw
  change (capImmersionAt x d p).equiv.symm
      ((capImmersionAt x d p).codChart ((sourceCap x d).map q)) = _
  apply (capImmersionAt x d p).equiv.injective
  simpa using hw

def capChartWindow (p : CapSurface x) : Set E4 :=
  (capAmbientChart x d p).source \ 
    ((sourceCap x d).map '' (capSurfaceChart x d p).sourceᶜ)

theorem capChartWindow_isOpen (p : CapSurface x) : IsOpen (capChartWindow x d p) := by
  have hclosed : IsClosed ((sourceCap x d).map '' (capSurfaceChart x d p).sourceᶜ) :=
    ((capSurfaceChart x d p).open_source.isClosed_compl.isCompact.image
      (sourceCap x d).map.contMDiff.continuous).isClosed
  exact (capAmbientChart x d p).open_source.sdiff hclosed

theorem capChartWindow_contains (p : CapSurface x) :
    (sourceCap x d).map p ∈ capChartWindow x d p := by
  refine ⟨capAmbientChart_source x d p, ?_⟩
  rintro ⟨q,hq,he⟩
  have heq : q=p := (sourceCap x d).map.isEmbedding.injective he
  exact hq (heq ▸ capSurfaceChart_source x d p)

theorem capChartWindow_preimage (p q : CapSurface x)
    (hq : (sourceCap x d).map q ∈ capChartWindow x d p) :
    q ∈ (capSurfaceChart x d p).source := by
  by_contra hn
  exact hq.2 ⟨q,hn,rfl⟩

/-- The original entire embedded divisor, with all other source points excluded. -/
theorem capChartWindow_divisor_iff (p : CapSurface x) (y : E4)
    (hy : y ∈ capChartWindow x d p) :
    y ∈ sourceCapDivisor x d ↔
      ∃ u ∈ ((capSurfaceChart x d p).extend boundaryModel).target,
        capAmbientChart x d p y = (u,0) := by
  constructor
  · rintro ⟨q,rfl⟩
    have hq := capChartWindow_preimage x d p q hy
    have hq' : q ∈ ((capSurfaceChart x d p).extend boundaryModel).source := by
      simpa only [OpenPartialHomeomorph.extend_source] using hq
    exact ⟨_, ((capSurfaceChart x d p).extend boundaryModel).map_source hq',
      capAmbientChart_cap_value x d p q hq⟩
  · rintro ⟨u,hu,he⟩
    let q := ((capSurfaceChart x d p).extend boundaryModel).symm u
    have hq : q ∈ (capSurfaceChart x d p).source := by
      simpa only [OpenPartialHomeomorph.extend_source] using
        ((capSurfaceChart x d p).extend boundaryModel).map_target hu
    have hvalue : capAmbientChart x d p ((sourceCap x d).map q) =
        capAmbientChart x d p y := by
      rw [capAmbientChart_cap_value x d p q hq,
        ((capSurfaceChart x d p).extend boundaryModel).right_inv hu, he]
    exact ⟨q, (capAmbientChart x d p).injOn
      (capAmbientChart_maps_cap x d p q hq) hy.1 hvalue⟩

theorem capChartWindow_boundary_iff (p : CapSurface x) (y : E4)
    (hy : y ∈ capChartWindow x d p) :
    y ∈ sourceCapDivisor x d ∧ ‖y‖=1 ↔
      ∃ u ∈ ((capSurfaceChart x d p).extend boundaryModel).target,
        u 0=0 ∧ capAmbientChart x d p y = (u,0) := by
  constructor
  · rintro ⟨⟨q,rfl⟩,hNorm⟩
    have hq := capChartWindow_preimage x d p q hy
    have hq' : q ∈ ((capSurfaceChart x d p).extend boundaryModel).source := by
      simpa only [OpenPartialHomeomorph.extend_source] using hq
    have hb := (sourceCap x d).norm_eq_one_iff q |>.mp hNorm
    exact ⟨_, ((capSurfaceChart x d p).extend boundaryModel).map_source hq',
      (maximalChart_boundary_iff _ (capSurfaceChart_maximal x d p) hq).mp hb,
      capAmbientChart_cap_value x d p q hq⟩
  · rintro ⟨u,hu,hu0,he⟩
    have hdiv := (capChartWindow_divisor_iff x d p y hy).mpr ⟨u,hu,he⟩
    obtain ⟨q,hqval⟩ := hdiv
    subst y
    have hq := capChartWindow_preimage x d p q hy
    have hc := capAmbientChart_cap_value x d p q hq
    have huq : (capSurfaceChart x d p).extend boundaryModel q=u :=
      congrArg Prod.fst (hc.symm.trans he)
    refine ⟨⟨q,rfl⟩,(sourceCap x d).norm_eq_one_iff q |>.mpr ?_⟩
    exact (maximalChart_boundary_iff _ (capSurfaceChart_maximal x d p) hq).mpr
      (huq.symm ▸ hu0)

theorem capAmbientChart_smooth (p : CapSurface x) :
    ContDiffOn ℝ ∞ (capAmbientChart x d p) (capAmbientChart x d p).source ∧
    ContDiffOn ℝ ∞ (capAmbientChart x d p).symm (capAmbientChart x d p).target := by
  have hcod := (capImmersionAt x d p).codChart_mem_maximalAtlas
  constructor
  · exact (capImmersionAt x d p).equiv.symm.contDiff.comp_contDiffOn
      (contMDiffOn_of_mem_maximalAtlas hcod).contDiffOn
  · apply (contMDiffOn_symm_of_mem_maximalAtlas hcod).contDiffOn.comp
      (capImmersionAt x d p).equiv.contDiff.contDiffOn
    intro y hy
    simpa [capAmbientChart] using hy

/-- Compactness chooses actual finitely many ambient windows before analytic data. -/
theorem capChartWindow_finite_cover :
    ∃ ps : Finset (CapSurface x), sourceCapDivisor x d ⊆
      ⋃ p ∈ ps, capChartWindow x d p := by
  classical
  exact (sourceCapDivisor_isCompact x d).elim_finite_subcover
    (capChartWindow x d) (capChartWindow_isOpen x d) (by
      rintro y ⟨p,rfl⟩
      exact mem_iUnion.mpr ⟨p,capChartWindow_contains x d p⟩)

#print axioms capChartWindow_divisor_iff
#print axioms capChartWindow_boundary_iff
#print axioms capAmbientChart_smooth
#print axioms capChartWindow_finite_cover
end KnotHolonomy.ContractRevision20261109.SourceActualCapNormalCharts
