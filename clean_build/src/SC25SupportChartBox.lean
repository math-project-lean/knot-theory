import SC25SupportChartDomain
import SC25SupportComparison

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory Manifold
open scoped Simplicial Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledHausdorff

theorem coordinateBox_compact (a b : Fin 4 → ℝ) : IsCompact (coordinateBox a b) := by
  let e := (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph
  have he : coordinateBox a b = e ⁻¹' Set.Icc a b := by
    ext z
    change (∀ i, a i ≤ z i ∧ z i ≤ b i) ↔ ((∀ i, a i ≤ z i) ∧ ∀ i, z i ≤ b i)
    constructor
    · intro h
      exact ⟨fun i => (h i).1,fun i => (h i).2⟩
    · intro h i
      exact ⟨h.1 i,h.2 i⟩
  rw [he]
  exact e.isCompact_preimage.mpr isCompact_Icc

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def chartBox (p : SC01.Filled x d n) (a b : Fin 4 → ℝ) : Set (SC01.Filled x d n) := by
  letI := capFilledChartedSpace x d n hn
  exact (extChartAt (𝓡∂4) p).symm '' coordinateBox a b

theorem chartBox_compact (p : SC01.Filled x d n) (a b : Fin 4 → ℝ)
    (ht : letI := capFilledChartedSpace x d n hn
      coordinateBox a b ⊆ (extChartAt (𝓡∂4) p).target) :
    IsCompact (chartBox x d n hn p a b) := by
  letI := capFilledChartedSpace x d n hn
  exact (coordinateBox_compact a b).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I:=𝓡∂4) p).mono ht)

theorem chartBox_closed (p : SC01.Filled x d n) (a b : Fin 4 → ℝ)
    (ht : letI := capFilledChartedSpace x d n hn
      coordinateBox a b ⊆ (extChartAt (𝓡∂4) p).target) :
    IsClosed (chartBox x d n hn p a b) := by
  letI := capFilled_t2Space x d n
  exact (chartBox_compact x d n hn p a b ht).isClosed

theorem chartBox_mem_iff (p : SC01.Filled x d n) (a b : Fin 4 → ℝ)
    (ht : letI := capFilledChartedSpace x d n hn
      coordinateBox a b ⊆ (extChartAt (𝓡∂4) p).target)
    (y : SC01.Filled x d n)
    (hy : letI := capFilledChartedSpace x d n hn
      y ∈ (extChartAt (𝓡∂4) p).source) :
    letI := capFilledChartedSpace x d n hn
    y ∈ chartBox x d n hn p a b ↔ extChartAt (𝓡∂4) p y ∈ coordinateBox a b := by
  letI := capFilledChartedSpace x d n hn
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [(extChartAt (𝓡∂4) p).right_inv (ht hz)]
    exact hz
  · intro hz
    exact ⟨extChartAt (𝓡∂4) p y,hz,(extChartAt (𝓡∂4) p).left_inv hy⟩

theorem chartBox_subset_region (p : SC01.Filled x d n) (V : Set E4)
    (hV : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) (a b : Fin 4 → ℝ)
    (hbox : coordinateBox a b ⊆ V) :
    chartBox x d n hn p a b ⊆ chartRegion x d n hn p V := by
  letI := capFilledChartedSpace x d n hn
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨(extChartAt (𝓡∂4) p).map_target (hV (hbox hz)),?_⟩
  change extChartAt (𝓡∂4) p ((extChartAt (𝓡∂4) p).symm z) ∈ V
  rw [(extChartAt (𝓡∂4) p).right_inv (hV (hbox hz))]
  exact hbox hz

def chartRegionOutsideCoordinates (p : SC01.Filled x d n) (V : Set E4)
    (hV : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) (a b : Fin 4 → ℝ)
    (hbox : coordinateBox a b ⊆ V) :
    (Subtype.val ⁻¹' (chartBox x d n hn p a b)ᶜ : Set (chartRegion x d n hn p V)) ≃ₜ
      ↥(V \ coordinateBox a b) := by
  let e := chartRegionCoordinates x d n hn p V hV
  have he : (Subtype.val ⁻¹' (chartBox x d n hn p a b)ᶜ : Set (chartRegion x d n hn p V)) =
      e ⁻¹' outsideBoxDomain V a b := by
    ext y
    exact not_congr (chartBox_mem_iff x d n hn p a b (fun z hz => hV (hbox hz)) y.val y.property.1)
  exact (e.sets he).trans (outsideBoxHomeomorph V a b)

theorem chartRegionOutside_quasiIso (p : SC01.Filled x d n) (V : Set E4)
    (hconv : Convex ℝ V)
    (hV : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) (a b : Fin 4 → ℝ)
    (hbox : coordinateBox a b ⊆ V) :
    QuasiIso (P013Local.absoluteInclusion x d n hn
      (localRestriction x d n (chartRegionInclusion x d n hn p V)
        (Subtype.val ⁻¹' (chartBox x d n hn p a b)ᶜ))) := by
  letI := capFilledChartedSpace x d n hn
  apply chart_model_cover_quasiIso x d n hn _ p (V \ coordinateBox a b)
    (chartRegionOutsideCoordinates x d n hn p V hV a b hbox) (fun z hz => hV hz.1)
    _ (boxSide a b) (boxSide_open a b)
    (fun z hz => boxSide_covers a b hz.2) (box_complement_cell_convex V hconv a b)
  intro y
  change y.val.val = (extChartAt (𝓡∂4) p).symm (extChartAt (𝓡∂4) p y.val.val)
  exact ((extChartAt (𝓡∂4) p).left_inv y.val.property.1).symm

theorem filled_chartBox_comparison (p : SC01.Filled x d n) (V : Set E4)
    (hopen : IsOpen V) (hconv : Convex ℝ V) (v : V)
    (hV : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) (a b : Fin 4 → ℝ)
    (hbox : coordinateBox a b ⊆ V) :
    QuasiIso (SSetPair.chainComplexMap
      (supportedComparison (show SC20Actual.filledSmoothSingular x d n hn ≤ ⊤ from le_top)
        (chartBox x d n hn p a b)ᶜ) SC20Actual.rationalCoeff) := by
  letI := capFilledChartedSpace x d n hn
  apply supportedComparison_of_local _
    (AD02Reentry1015.smooth_affine_closed (𝓡∂4) SC20.actual AD01Data.actual)
    (chartRegion x d n hn p V) _ (chartRegion_open x d n hn p V hopen)
    (chartBox_closed x d n hn p a b (fun z hz => hV (hbox hz))).isOpen_compl
  · apply Set.eq_univ_of_forall
    intro y
    by_cases hy : y ∈ chartBox x d n hn p a b
    · exact Or.inl (chartBox_subset_region x d n hn p V hV a b hbox hy)
    · exact Or.inr hy
  · exact chartRegion_quasiIso x d n hn p V hconv v hV
  · exact chartRegionOutside_quasiIso x d n hn p V hconv hV a b hbox

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
