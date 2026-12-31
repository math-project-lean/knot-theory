import KnotHolonomy.ProofExecution20261021.Task0304RegularFibreAmbientThreeChart
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Choose

open Set Function Filter Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualRegularLevelThreeManifold

open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.ProofExecution20261021.Task0304RegularFibreAmbientThreeChart
  (actual_regular_fibre_ambient_three_chart)

universe u v w

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev ZeroInOpen (f : E4 → ℝ) (U : Set E4) :=
  {x : E4 // x ∈ U ∧ f x = 0}

private def levelOpen (f : E4 → ℝ) (U : Set E4) (hU : IsOpen U) (p : E4) :
    TopologicalSpace.Opens {x : E4 // f x = f p} :=
  ⟨{x | x.val ∈ U}, hU.preimage continuous_subtype_val⟩

private def zeroOpenHomeomorph (f : E4 → ℝ) (U : Set E4) (hU : IsOpen U)
    (p : E4) (hp : f p = 0) : ZeroInOpen f U ≃ₜ levelOpen f U hU p where
  toFun x := ⟨⟨x.val, x.property.2.trans hp.symm⟩, x.property.1⟩
  invFun x := ⟨x.val.val, ⟨x.property, x.val.property.trans hp⟩⟩
  left_inv := by
    intro x
    apply Subtype.ext
    rfl
  right_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    rfl
  continuous_toFun := by
    have h : Continuous (fun x : ZeroInOpen f U =>
        (⟨x.val, x.property.2.trans hp.symm⟩ : {y : E4 // f y = f p})) :=
      continuous_subtype_val.subtype_mk _
    exact h.subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem actual_zero_chart
    (f : E4 → ℝ) (U : Set E4) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hdf : ∀ x ∈ U, f x = 0 → fderiv ℝ f x ≠ 0)
    (p : ZeroInOpen f U) :
    ∃ e : OpenPartialHomeomorph (ZeroInOpen f U) E3,
      p ∈ e.source ∧ e p = 0 ∧
      ContDiffOn ℝ ∞ (fun z : E3 => (e.symm z).val) e.target ∧
      (∀ z ∈ e.target,
        Injective (fderiv ℝ (fun y : E3 => (e.symm y).val) z)) ∧
      ∃ k : E4 → E3, ContDiff ℝ ∞ k ∧
        (∀ x ∈ e.source, e x = k x.val) := by
  classical
  obtain ⟨chi, ⟨hpChi, hcenter, hsource, hinv, hinj⟩, k, hk, hforward⟩ :=
    actual_regular_fibre_ambient_three_chart f U hU hf p.val p.property.1
      (hdf p.val p.property.1 p.property.2)
  let W := levelOpen f U hU p.val
  let H : ZeroInOpen f U ≃ₜ W := zeroOpenHomeomorph f U hU p.val p.property.2
  let hW : Nonempty W := ⟨H p⟩
  let er : OpenPartialHomeomorph W E3 := chi.subtypeRestr hW
  let e : OpenPartialHomeomorph (ZeroInOpen f U) E3 :=
    H.toOpenPartialHomeomorph.trans er
  have heTarget : e.target = er.target := by
    change er.target ∩ er.symm ⁻¹' (Set.univ : Set W) = er.target
    simp
  have heSub : e.target ⊆ chi.target := by
    rw [heTarget]
    exact chi.subtypeRestr_target_subset hW
  have hpSource : p ∈ e.source := by
    change p ∈ H.toOpenPartialHomeomorph.source ∧
      H.toOpenPartialHomeomorph p ∈ er.source
    constructor
    · trivial
    · change H p ∈ (chi.subtypeRestr hW).source
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact hpChi
  have hphysical (z : E3) (hz : z ∈ e.target) :
      (e.symm z).val = (chi.symm z).val := by
    have hzR : z ∈ er.target := heTarget ▸ hz
    have hval : (er.symm z).val = chi.symm z := by
      simpa only [Function.comp_def] using chi.subtypeRestr_symm_apply hW hzR
    change (er.symm z).val.val = (chi.symm z).val
    exact congrArg Subtype.val hval
  have hlocal (z : E3) (hz : z ∈ e.target) :
      (fun y : E3 => (e.symm y).val) =ᶠ[𝓝 z]
        (fun y : E3 => (chi.symm y).val) := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact hphysical y hy
  have hchiSource (x : ZeroInOpen f U) (hx : x ∈ e.source) :
      (H x).val ∈ chi.source := by
    change x ∈ H.toOpenPartialHomeomorph.source ∧
      H.toOpenPartialHomeomorph x ∈ er.source at hx
    have hxR : H x ∈ (chi.subtypeRestr hW).source := hx.2
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hxR
    exact hxR
  refine ⟨e, hpSource, ?_, ?_, ?_, k, hk, ?_⟩
  · change chi (H p).val = 0
    exact hcenter
  · exact (hinv.mono heSub).congr hphysical
  · intro z hz
    rw [(hlocal z hz).fderiv_eq]
    exact hinj z (heSub hz)
  · intro x hx
    change chi (H x).val = k x.val
    exact hforward (H x).val (hchiSource x hx)

section Overlap

variable {X : Type u} [TopologicalSpace X]

private theorem regular_fibre_chart_transition
    (i : X → E4) (chip chiq : OpenPartialHomeomorph X E3)
    (hphysical : ContDiffOn ℝ ∞ (fun z : E3 => i (chip.symm z)) chip.target)
    (kq : E4 → E3) (hkq : ContDiff ℝ ∞ kq)
    (hforward : ∀ x ∈ chiq.source, chiq x = kq (i x)) :
    ContDiffOn ℝ ∞ (chip.symm.trans chiq) (chip.symm.trans chiq).source := by
  have hmem (z : E3) (hz : z ∈ (chip.symm.trans chiq).source) :
      z ∈ chip.target ∧ chip.symm z ∈ chiq.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
    exact hz
  have hsource : (chip.symm.trans chiq).source ⊆ chip.target := by
    intro z hz
    exact (hmem z hz).1
  have hbase : ContDiffOn ℝ ∞ (fun z : E3 => kq (i (chip.symm z))) chip.target :=
    hkq.fun_comp_contDiffOn hphysical
  apply (hbase.mono hsource).congr
  intro z hz
  rw [OpenPartialHomeomorph.trans_apply]
  exact hforward (chip.symm z) (hmem z hz).2

private theorem regular_fibre_ordered_pair_transitions
    (i : X → E4) (chip chiq : OpenPartialHomeomorph X E3)
    (hphysicalp : ContDiffOn ℝ ∞ (fun z : E3 => i (chip.symm z)) chip.target)
    (hphysicalq : ContDiffOn ℝ ∞ (fun z : E3 => i (chiq.symm z)) chiq.target)
    (kp kq : E4 → E3) (hkp : ContDiff ℝ ∞ kp) (hkq : ContDiff ℝ ∞ kq)
    (hforwardp : ∀ x ∈ chip.source, chip x = kp (i x))
    (hforwardq : ∀ x ∈ chiq.source, chiq x = kq (i x)) :
    ContDiffOn ℝ ∞ (chip.symm.trans chiq) (chip.symm.trans chiq).source ∧
      ContDiffOn ℝ ∞ (chiq.symm.trans chip) (chiq.symm.trans chip).source := by
  exact ⟨regular_fibre_chart_transition i chip chiq hphysicalp kq hkq hforwardq,
    regular_fibre_chart_transition i chiq chip hphysicalq kp hkp hforwardp⟩

end Overlap

/-- This uses the supplied topology on X. It does not construct a topology. -/
private def chosenE3ChartedSpace
    {X : Type u} [TopologicalSpace X]
    (e : X → OpenPartialHomeomorph X E3)
    (hp : ∀ p : X, p ∈ (e p).source) : ChartedSpace E3 X where
  atlas := Set.range e
  chartAt := e
  mem_chart_source := hp
  chart_mem_atlas := fun p => ⟨p, rfl⟩

/-- All atlas transitions are tested on their actual OpenPartialHomeomorph source. -/
private theorem chosenE3_isManifold_of_contDiffOn
    {X : Type u} [TopologicalSpace X]
    (e : X → OpenPartialHomeomorph X E3)
    (hp : ∀ p : X, p ∈ (e p).source)
    (htrans : ∀ p q : X,
      ContDiffOn ℝ ∞ ((e p).symm.trans (e q))
        ((e p).symm.trans (e q)).source) :
    letI : ChartedSpace E3 X := chosenE3ChartedSpace e hp
    IsManifold 𝓘(ℝ, E3) ∞ X := by
  letI : ChartedSpace E3 X := chosenE3ChartedSpace e hp
  apply isManifold_of_contDiffOn 𝓘(ℝ, E3) ∞ X
  intro f g hf hg
  change f ∈ Set.range e at hf
  change g ∈ Set.range e at hg
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id', Set.preimage_id, Set.range_id,
    Set.inter_univ] using htrans p q


private theorem actual_preferred_chart_inverse_smooth_immersion
    {E3 : Type v} [NormedAddCommGroup E3] [NormedSpace ℝ E3]
    {E4 : Type w} [NormedAddCommGroup E4] [NormedSpace ℝ E4]
    (X : Type u) [TopologicalSpace X] [ChartedSpace E3 X]
    (i : X → E4)
    (hInv : ∀ p : X,
      ContDiffOn ℝ ∞ (fun z : E3 => i ((chartAt E3 p).symm z))
        (chartAt E3 p).target)
    (hInj : ∀ (p : X) (z : E3), z ∈ (chartAt E3 p).target →
      Injective (fderiv ℝ (fun y : E3 => i ((chartAt E3 p).symm y)) z)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E4) ∞ i ∧
      ∀ p : X, Injective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E4) i p) := by
  have hSmooth : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E4) ∞ i := by
    intro p
    have hTarget : chartAt E3 p p ∈ (chartAt E3 p).target :=
      (chartAt E3 p).map_source (mem_chart_source E3 p)
    have hInvAt : ContDiffAt ℝ ∞
        (fun z : E3 => i ((chartAt E3 p).symm z)) (chartAt E3 p p) :=
      (hInv p).contDiffAt ((chartAt E3 p).open_target.mem_nhds hTarget)
    rw [contMDiffAt_iff_source]
    simpa only [extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_def, Function.id_comp, Function.comp_id, id_eq, Set.range_id] using
      (hInvAt.contMDiffAt.contMDiffWithinAt (s := Set.univ))
  refine ⟨hSmooth, ?_⟩
  intro p
  have hTarget : chartAt E3 p p ∈ (chartAt E3 p).target :=
    (chartAt E3 p).map_source (mem_chart_source E3 p)
  have hMDiff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E4) i p :=
    (hSmooth p).mdifferentiableAt (by simp)
  have hWritten : writtenInExtChartAt 𝓘(ℝ, E3) 𝓘(ℝ, E4) p i =
      (fun z : E3 => i ((chartAt E3 p).symm z)) := by
    funext z
    simp only [writtenInExtChartAt, Function.comp_apply,
      ext_chart_model_space_apply, extChartAt_coe_symm,
      modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq]
  have hPoint : extChartAt 𝓘(ℝ, E3) p p = chartAt E3 p p := rfl
  rw [hMDiff.mfderiv, hWritten]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hPoint]
  intro v1 v2 hv
  apply (tangentSpaceCastModel 𝓘(ℝ, E3) p).injective
  apply hInj p (chartAt E3 p p) hTarget
  apply (tangentSpaceCastModel 𝓘(ℝ, E4) (i p)).symm.injective
  exact hv

-- The family e is the actual preferred-chart family, not an arbitrary chart provider.
private theorem actual_chosen_chart_inverse_smooth_immersion
    {E3 : Type v} [NormedAddCommGroup E3] [NormedSpace ℝ E3]
    {E4 : Type w} [NormedAddCommGroup E4] [NormedSpace ℝ E4]
    (X : Type u) [TopologicalSpace X] [ChartedSpace E3 X]
    (e : X → OpenPartialHomeomorph X E3)
    (hChart : ∀ p : X, chartAt E3 p = e p)
    (i : X → E4)
    (hInv : ∀ p : X,
      ContDiffOn ℝ ∞ (fun z : E3 => i ((e p).symm z)) (e p).target)
    (hInj : ∀ (p : X) (z : E3), z ∈ (e p).target →
      Injective (fderiv ℝ (fun y : E3 => i ((e p).symm y)) z)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E4) ∞ i ∧
      ∀ p : X, Injective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E4) i p) := by
  apply actual_preferred_chart_inverse_smooth_immersion X i
  · intro p
    simpa only [hChart p] using hInv p
  · intro p z hz
    have hz' : z ∈ (e p).target := by simpa only [hChart p] using hz
    simpa only [hChart p] using hInj p z hz'

/-- The literal regular zero level inside its original open ambient domain,
with the inherited topology and an actual smooth immersed three-manifold structure. -/
theorem actual_regular_zero_level_three_manifold :
  ∀ (f : SphereChart.E4 → ℝ) (U : Set SphereChart.E4) (hU : IsOpen U)
  (hf : ContDiffOn ℝ ∞ f U)
  (hdf : ∀ x ∈ U, f x = 0 → fderiv ℝ f x ≠ 0),
  let X : Type := {x : SphereChart.E4 // x ∈ U ∧ f x = 0}
  ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X,
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X := cs
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ X ∧
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, SphereChart.E4) ∞
      (fun x : X => x.val) ∧
    ∀ x : X, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, SphereChart.E4) (fun y : X => y.val) x) := by
  intro f U hU hf hdf
  let X : Type := ZeroInOpen f U
  have hcharts : ∀ p : X,
      ∃ e : OpenPartialHomeomorph X E3,
        p ∈ e.source ∧ e p = 0 ∧
        ContDiffOn ℝ ∞ (fun z : E3 => (e.symm z).val) e.target ∧
        (∀ z ∈ e.target,
          Injective (fderiv ℝ (fun y : E3 => (e.symm y).val) z)) ∧
        ∃ k : E4 → E3, ContDiff ℝ ∞ k ∧
          (∀ x ∈ e.source, e x = k x.val) := by
    intro p
    exact actual_zero_chart f U hU hf hdf p
  choose e hmem hzero hInv hInj k hk hforward using hcharts
  have htrans : ∀ p q : X,
      ContDiffOn ℝ ∞ ((e p).symm.trans (e q))
        ((e p).symm.trans (e q)).source := by
    intro p q
    exact (regular_fibre_ordered_pair_transitions (fun x : X => x.val)
      (e p) (e q) (hInv p) (hInv q) (k p) (k q) (hk p) (hk q)
      (hforward p) (hforward q)).1
  let cs : ChartedSpace E3 X := chosenE3ChartedSpace e hmem
  refine ⟨cs, ?_⟩
  letI : ChartedSpace E3 X := cs
  have hM : IsManifold 𝓘(ℝ,E3) ∞ X :=
    chosenE3_isManifold_of_contDiffOn e hmem htrans
  have hI := actual_chosen_chart_inverse_smooth_immersion X e
    (fun _ => rfl) (fun x : X => x.val) hInv hInj
  exact ⟨hM, hI.1, hI.2⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualRegularLevelThreeManifold
