import FinitePush036
import HalfBump036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


open SC01
open Manifold
open scoped Manifold
universe u v w
local notation "eu" => 𝓘(ℝ,Plane)
local notation "hc" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold hc ∞ M] [T2Space M]

theorem push_interior [CompactSpace M] (K : Set M) (hK : IsCompact K)
    (hi : K ⊆ (hc).interior M) :
    ∃ F : M → M, ContMDiff hc hc ∞ F ∧ (∀ q, F q ∈ (hc).interior M) ∧
      ∀ q ∈ K, F =ᶠ[𝓝 q] id := by
  classical
  apply finite_push _ K (ModelWithCorners.isOpen_interior (n := ∞) (by simp))
  intro p hp
  let S : Set Plane := range (hc)
  let e := extChartAt hc p
  have hs : p ∈ e.source := mem_extChartAt_source p
  have ht : e p ∈ e.target := e.map_source hs
  have hS : e.target ⊆ S := by
    dsimp only [e, S]
    rw [extChartAt_target]
    exact inter_subset_right
  have he : e.source = (chartAt (EuclideanHalfSpace 4) p).source := extChartAt_source hc p
  have hc' : ContMDiffOn hc (eu) ∞ e e.source := by
    rw [he]
    exact contMDiffOn_extChartAt (x := p)
  have ho : IsOpen e.source := he.symm ▸ (chartAt (EuclideanHalfSpace 4) p).open_source
  have ht' : e.target ∈ 𝓝[S] (e p) := extChartAt_target_mem_nhdsWithin p
  have hp' : e.symm (e p) ∈ Kᶜ := by
    rw [e.left_inv hs]
    exact fun h => hp (hi h)
  have hpre : e.symm ⁻¹' Kᶜ ∈ 𝓝[e.target] (e p) :=
    (continuousOn_extChartAt_symm p _ ht).preimage_mem_nhdsWithin
      (hK.isClosed.isOpen_compl.mem_nhds hp')
  obtain ⟨V,hV,hVV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
  obtain ⟨D,hD,hDD⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht'
  let W := V ∩ D
  obtain ⟨f,L,hf,hL,hLW,hid,hfp,hfi,hfL⟩ := half_bump S (hc).convex_range
    (hc).nonempty_interior (e p) (hS ht) W (inter_mem hV hD)
  have hfs (z) (hz : z ∈ S) : f z ∈ S := by
    rcases hfi z hz with h|h
    · rwa [h]
    exact interior_subset h
  have hft (z) (hz : z ∈ e.target) : f z ∈ e.target := by
    by_cases hz' : z ∈ L
    · exact hDD ⟨(hfL z hz').2, hfs _ (hS hz)⟩
    rwa [hid z hz']
  have hinto (z) (hz : z ∈ e.target) (hu : z ∈ interior S) :
      e.symm z ∈ (hc).interior M := by
    apply (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := hc) (n := ∞)
      (by simp) (chart_mem_atlas _ p) (show e.symm z ∈ (chartAt (EuclideanHalfSpace 4) p).source by rw [← he]; exact e.map_target hz)).mpr
    change e (e.symm z) ∈ interior e.target
    rw [e.right_inv hz]
    have ho' : IsOpen ((hc).symm ⁻¹' (chartAt (EuclideanHalfSpace 4) p).target) :=
      (chartAt (EuclideanHalfSpace 4) p).open_target.preimage (hc).continuous_symm
    dsimp only [e] at hz ⊢
    rw [extChartAt_target] at hz ⊢
    rw [interior_inter, ho'.interior_eq]
    exact ⟨hz.1, hu⟩
  let F : M → M := fun q => if q ∈ e.source then e.symm (f (e q)) else q
  have heq (q) (hq : q ∈ e.source) : F q = e.symm (f (e q)) := ite_eq_left hq
  let A := e.symm '' (L ∩ S)
  have hlt : L ∩ S ⊆ e.target := fun z hz => hDD ⟨(hLW hz.1).2, hz.2⟩
  have ha : IsClosed A := ((hL.inter_right (hc).isClosed_range).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono hlt)).isClosed
  have hea (q) (hq : q ∉ A) : F =ᶠ[𝓝 q] id := by
    filter_upwards [ha.isOpen_compl.mem_nhds hq] with y hy
    by_cases h : y ∈ e.source
    · have hl : e y ∉ L := fun hy' => hy ⟨e y, ⟨hy', hS (e.map_source h)⟩, e.left_inv h⟩
      rw [heq y h, hid _ hl, e.left_inv h]
      rfl
    exact ite_eq_right h
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro q
    by_cases h : q ∈ e.source
    · have hsm : ContMDiffOn hc hc ∞ (e.symm ∘ f ∘ e) e.source :=
        (contMDiffOn_extChartAt_symm p).comp
          (hf.contMDiff.comp_contMDiffOn hc')
          (fun y hy => hft _ (e.map_source hy))
      exact (hsm.contMDiffAt (ho.mem_nhds h)).congr_of_eventuallyEq
        ((ho.eventually_mem h).mono heq)
    apply contMDiffAt_id.congr_of_eventuallyEq
    apply hea
    rintro ⟨z,hz,rfl⟩
    exact h (e.map_target (hlt hz))
  · rw [heq p hs]
    exact hinto _ (hft _ ht) hfp
  · intro q
    by_cases h : q ∈ e.source
    · rw [heq q h]
      rcases hfi _ (hS (e.map_source h)) with h'|h'
      · exact Or.inl (by rw [h', e.left_inv h])
      exact Or.inr (hinto _ (hft _ (e.map_source h)) h')
    exact Or.inl (ite_eq_right h)
  · intro q hq
    apply hea
    rintro ⟨z,hz,rfl⟩
    exact hVV ⟨(hLW hz.1).1, hlt hz⟩ hq

#print axioms push_interior
end Knot036.Tail
end
