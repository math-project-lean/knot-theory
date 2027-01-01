import KnotHolonomy.ContractRevision20261020.NativeEndTensorSobolev
import KnotHolonomy.ContractRevision20261020.NativeEndPhysicalInverse
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! A genuine ordinary chart of the SAME physical complement, followed
by its original end inverse, is a genuine smooth end parameter chart.
This supplies the ordinary patches used in a fixed compact baseline
cover; no separate parametrized geometry is selected. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeOrdinaryEndParameterChart
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeEndPhysicalInverse NativeEndTranslationGeometry NativeEndTranslationMeasure

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def nativeOrdinaryEndParameterChart (side : Bool) (anchor : endSource (G := G) side)
    (q : ASDGeometry.Complement G) :
    OpenPartialHomeomorph (Model 4) (endSource (G := G) side) :=
  (chartAt (Model 4) q).symm.trans (nativeEndBaseChart G side anchor).symm

theorem nativeOrdinaryEndParameterChart_source_iff
    (side : Bool) (anchor : endSource (G := G) side) (q : ASDGeometry.Complement G)
    (z : Model 4) :
    z ∈ (nativeOrdinaryEndParameterChart G side anchor q).source ↔
      z ∈ (chartAt (Model 4) q).target ∧
        ((chartAt (Model 4) q).symm z).val ∈ actualEndOpen G side := by
  simp only [nativeOrdinaryEndParameterChart,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,Set.mem_inter_iff,Set.mem_preimage,
    nativeEndBaseChart_target_iff]

theorem nativeOrdinaryEndParameterChart_base
    (side : Bool) (anchor : endSource (G := G) side) (q : ASDGeometry.Complement G)
    (z : Model 4) (hz : z ∈ (nativeOrdinaryEndParameterChart G side anchor q).source) :
    endSourcePoint (G := G) side (nativeOrdinaryEndParameterChart G side anchor q z) =
      (chartAt (Model 4) q).symm z := by
  have he := ((nativeOrdinaryEndParameterChart_source_iff G side anchor q z).mp hz).2
  exact (nativeEndBaseChart G side anchor).right_inv
    ((nativeEndBaseChart_target_iff G side anchor _).mpr he)

theorem nativeOrdinaryEndParameterChart_time
    (side : Bool) (anchor : endSource (G := G) side) (q : ASDGeometry.Complement G)
    (z : Model 4) (hz : z ∈ (nativeOrdinaryEndParameterChart G side anchor q).source) :
    (nativeOrdinaryEndParameterChart G side anchor q z).val.2.val =
      actualAttachedTime d ((chartAt (Model 4) q).symm z).val := by
  rw [← nativeOrdinaryEndParameterChart_base G side anchor q z hz]
  exact (actualAttachedTime_openEnd_all d side _).symm

theorem nativeOrdinaryEndParameterChart_contMDiffOn
    (side : Bool) (anchor : endSource (G := G) side) (q : ASDGeometry.Complement G) :
    ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞
      (nativeOrdinaryEndParameterChart G side anchor q)
      (nativeOrdinaryEndParameterChart G side anchor q).source := by
  intro z hz
  obtain ⟨hzc,hze⟩ := (nativeOrdinaryEndParameterChart_source_iff G side anchor q z).mp hz
  have hi : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ (chartAt (Model 4) q).symm z :=
    (contMDiffOn_chart_symm (I := 𝓡 4) (x := q) (n := ∞)).contMDiffAt
      ((chartAt (Model 4) q).open_target.mem_nhds hzc)
  exact ((nativeEndBaseChart_symm_contMDiffAt G side anchor
    ((chartAt (Model 4) q).symm z) hze).comp z hi).contMDiffWithinAt

theorem nativeOrdinaryEndParameterChart_symm_contMDiffOn
    (side : Bool) (anchor : endSource (G := G) side) (q : ASDGeometry.Complement G) :
    ContMDiffOn Completion.ambientEndModel 𝓘(ℝ,Model 4) ∞
      (nativeOrdinaryEndParameterChart G side anchor q).symm
      (nativeOrdinaryEndParameterChart G side anchor q).target := by
  intro p hp
  change p ∈ (nativeEndBaseChart G side anchor).source ∧
    nativeEndBaseChart G side anchor p ∈ (chartAt (Model 4) q).source at hp
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (chartAt (Model 4) q)
      (endSourcePoint (G := G) side p) :=
    (contMDiffOn_chart (I := 𝓡 4) (x := q) (n := ∞)).contMDiffAt
      ((chartAt (Model 4) q).open_source.mem_nhds hp.2)
  exact (hc.comp p ((endSourcePoint_contMDiff (G := G) side) p)).contMDiffWithinAt

theorem nativeOrdinaryEndParameterChart_center
    (side : Bool) (anchor : endSource (G := G) side) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) :
    chartAt (Model 4) q q ∈ (nativeOrdinaryEndParameterChart G side anchor q).source := by
  apply (nativeOrdinaryEndParameterChart_source_iff G side anchor q _).mpr
  refine ⟨(chartAt (Model 4) q).map_source (mem_chart_source (Model 4) q),?_⟩
  rwa [(chartAt (Model 4) q).left_inv (mem_chart_source (Model 4) q)]

theorem nativeOrdinaryEndParameterChart_translated_image
    (side : Bool) (anchor : endSource (G := G) side) (q : ASDGeometry.Complement G)
    (c : ℝ) (hc : 0 ≤ c) (W : Set (Model 4)) :
    nativeTranslatedEndChart G side c hc anchor
      (nativeOrdinaryEndParameterChart G side anchor q) '' W =
      nativePhysicalEndTranslation G side anchor c hc '' ((chartAt (Model 4) q).symm '' W) := by
  rw [image_image]
  rfl

end KnotHolonomy.ContractRevision20261020.NativeOrdinaryEndParameterChart
