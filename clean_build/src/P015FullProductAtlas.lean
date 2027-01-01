import P015ProductExtensions
import P015OutgoingBoundary

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Function Topology Filter
open scoped ContDiff Topology Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Product

theorem chart_transition_source_set {Y : Type*} [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph Y BoundaryCoord) (a b : ℝ) :
    ((chart e a).symm.trans (chart f b)).source =
      (e.symm.trans f).source ×ˢ (univ : Set ℝ) := by
  ext q
  rw [chart_transition_source]
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_prod, mem_inter_iff, mem_preimage, mem_univ, and_true]

theorem chart_transition_smooth {Y : Type*} [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph Y BoundaryCoord) (a b : ℝ)
    (h : ContDiffOn ℝ ∞ (fun u => f (e.symm u)) (e.symm.trans f).source) :
    ContDiffOn ℝ ∞ (fun q => ((chart e a).symm.trans (chart f b)) q)
      ((chart e a).symm.trans (chart f b)).source := by
  rw [chart_transition_eq_liftMap, chart_transition_source_set]
  exact liftMap_contDiffOn _ _ _ _ h

variable {Y ι : Type*} [TopologicalSpace Y]
  (atlas : ι → OpenPartialHomeomorph Y BoundaryCoord)
  (hcover : ∀ y, ∃ i, y ∈ (atlas i).source)

/-- All raw translations of precisely the supplied original boundary charts.
The selected chart at a point uses the same original finite cover. -/
def translatedProductAtlas : ChartedSpace Model (Y × ℝ) where
  atlas := range (fun ia : ι × ℝ => chart (atlas ia.1) ia.2)
  chartAt p := chart (atlas (Classical.choose (hcover p.1))) 0
  mem_chart_source p := ⟨Classical.choose_spec (hcover p.1), mem_univ _⟩
  chart_mem_atlas p := ⟨(Classical.choose (hcover p.1),0),rfl⟩

theorem translatedProductAtlas_smooth
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun u => atlas j ((atlas i).symm u))
      ((atlas i).symm.trans (atlas j)).source) :
    letI := translatedProductAtlas atlas hcover
    IsManifold (modelWithCornersSelf ℝ Model) ∞ (Y × ℝ) := by
  letI := translatedProductAtlas atlas hcover
  refine { compatible := ?_ }
  intro e f he hf
  obtain ⟨⟨i,a⟩,rfl⟩ := he
  obtain ⟨⟨j,b⟩,rfl⟩ := hf
  have hij := chart_transition_smooth (atlas i) (atlas j) a b (hsmooth i j)
  have hji := chart_transition_smooth (atlas j) (atlas i) b a (hsmooth j i)
  change
    ContDiffOn ℝ ∞ (fun q => ((chart (atlas i) a).symm.trans (chart (atlas j) b)) q)
      ((id : Model → Model) ⁻¹'
        ((chart (atlas i) a).symm.trans (chart (atlas j) b)).source ∩ range id) ∧
    ContDiffOn ℝ ∞ (fun q => ((chart (atlas j) b).symm.trans (chart (atlas i) a)) q)
      ((id : Model → Model) ⁻¹'
        ((chart (atlas j) b).symm.trans (chart (atlas i) a)).source ∩ range id)
  simpa only [preimage_id, range_id, inter_univ] using And.intro hij hji

/-- The full product atlas contains each fixed original boundary chart at every raw shift. -/
theorem translatedProductAtlas_mem (i : ι) (a : ℝ) :
    chart (atlas i) a ∈ (translatedProductAtlas atlas hcover).atlas := ⟨(i,a),rfl⟩

theorem chart_transition_both_slots
    (e f : OpenPartialHomeomorph Y BoundaryCoord) (a b : ℝ) (q u v : Model)
    (h : ContDiffOn ℝ ∞ (fun z => f (e.symm z)) (e.symm.trans f).source)
    (hq : q ∈ ((chart e a).symm.trans (chart f b)).source) :
    fderiv ℝ (fun z => ((chart e a).symm.trans (chart f b)) z) q u =
      (fderiv ℝ (fun z => f (e.symm z)) q.1 u.1,u.2) ∧
    fderiv ℝ (fun z => ((chart e a).symm.trans (chart f b)) z) q v =
      (fderiv ℝ (fun z => f (e.symm z)) q.1 v.1,v.2) := by
  have hq' : q.1 ∈ (e.symm.trans f).source := by
    rw [chart_transition_source_set] at hq
    exact hq.1
  have hd := (h.differentiableOn (by simp)).differentiableAt
    ((e.symm.trans f).open_source.mem_nhds hq')
  exact ⟨chart_transition_fderiv e f a b q u hd,
    chart_transition_fderiv e f a b q v hd⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Product

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open GG41Product

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The outgoing cylinder is the original full GG25 boundary, with its own raw real clock. -/
abbrev OutgoingCylinder := OutgoingBoundary x d n × ℝ

def outgoingCylinderChart (i : OutgoingChartIndex x d n hn) (a : ℝ) :
    OpenPartialHomeomorph (OutgoingCylinder x d n) GG41Product.Model :=
  chart (outgoingFixedBoundaryChart x d n hn i) a

def outgoingCylinderAtlas : ChartedSpace GG41Product.Model (OutgoingCylinder x d n) :=
  translatedProductAtlas (outgoingFixedBoundaryChart x d n hn)
    (outgoingFixedBoundaryChart_cover x d n hn)

theorem outgoingCylinderAtlas_smooth :
    letI := outgoingCylinderAtlas x d n hn
    IsManifold (modelWithCornersSelf ℝ GG41Product.Model) ∞ (OutgoingCylinder x d n) := by
  exact translatedProductAtlas_smooth (outgoingFixedBoundaryChart x d n hn)
    (outgoingFixedBoundaryChart_cover x d n hn)
    (fun i j => outgoingBoundaryChart_transition_smooth x d n hn i.val j.val)

theorem outgoingCylinderChart_cover (a : OutgoingChartIndex x d n hn → ℝ)
    (p : OutgoingCylinder x d n) :
    ∃ i, p ∈ (outgoingCylinderChart x d n hn i (a i)).source :=
  chart_cover _ (outgoingFixedBoundaryChart_cover x d n hn) a p

theorem outgoingCylinderChart_exact (i : OutgoingChartIndex x d n hn) (a : ℝ) :
    (outgoingCylinderChart x d n hn i a).source =
        (outgoingFixedBoundaryChart x d n hn i).source ×ˢ univ ∧
    (outgoingCylinderChart x d n hn i a).target =
        (outgoingFixedBoundaryChart x d n hn i).target ×ˢ univ ∧
    (∀ p, outgoingCylinderChart x d n hn i a p =
      (outgoingFixedBoundaryChart x d n hn i p.1,p.2+a)) ∧
    (∀ q, (outgoingCylinderChart x d n hn i a).symm q =
      ((outgoingFixedBoundaryChart x d n hn i).symm q.1,q.2-a)) :=
  ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem outgoingCylinder_transition_both_slots
    (i j : OutgoingChartIndex x d n hn) (a b : ℝ) (q u v : GG41Product.Model)
    (hq : q ∈ ((outgoingCylinderChart x d n hn i a).symm.trans
      (outgoingCylinderChart x d n hn j b)).source) :
    let B := fun z => outgoingFixedBoundaryChart x d n hn j
      ((outgoingFixedBoundaryChart x d n hn i).symm z)
    let F := fun z => ((outgoingCylinderChart x d n hn i a).symm.trans
      (outgoingCylinderChart x d n hn j b)) z
    fderiv ℝ F q u = (fderiv ℝ B q.1 u.1,u.2) ∧
    fderiv ℝ F q v = (fderiv ℝ B q.1 v.1,v.2) := by
  exact chart_transition_both_slots _ _ _ _ _ _ _
    (outgoingBoundaryChart_transition_smooth x d n hn i.val j.val) hq

#print axioms outgoingCylinderAtlas_smooth
#print axioms outgoingCylinderChart_cover
#print axioms outgoingCylinder_transition_both_slots

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
