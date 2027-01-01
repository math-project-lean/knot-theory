import P040DG11PositiveRescale
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
open Set Function Filter CategoryTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry DG07 P040DG03 P040DG06
variable (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y E4)
variable {S : Type} [TopologicalSpace S] (a b : C(S,Y))

def pairCoincidences : Set S := {q | a q = b q}

/-- Actual source-positive transverse normal coordinates. These are only
chart and first-derivative data of the original ordered pair, with the
normal rule literally second minus first. -/
structure ActualTransverseChart (p : pairCoincidences Y a b) where
  chart : OpenPartialHomeomorph S E4
  point_source : p.val ∈ chart.source
  centered : chart p.val = 0
  derivative : E4 ≃L[ℝ] E4
  has_derivative : HasFDerivAt
    (fun v => e (a p.val) (b (chart.symm v)) - e (a p.val) (a (chart.symm v)))
    derivative.toContinuousLinearMap 0

namespace ActualTransverseChart
variable {Y e a b} {p : pairCoincidences Y a b}
variable (C : ActualTransverseChart Y e a b p)

lemma source_center : C.chart.symm 0 = p.val := by
  rw [←C.centered]
  exact C.chart.left_inv C.point_source

def coordinateWindow : Set E4 :=
  (C.chart.target ∩ (fun v => a (C.chart.symm v)) ⁻¹' (e (a p.val)).source) ∩
    (C.chart.target ∩ (fun v => b (C.chart.symm v)) ⁻¹' (e (a p.val)).source)

lemma coordinateWindow_open : IsOpen C.coordinateWindow := by
  have ha := (a.continuous.comp_continuousOn C.chart.continuousOn_symm).isOpen_inter_preimage
    C.chart.open_target (e (a p.val)).open_source
  have hb := (b.continuous.comp_continuousOn C.chart.continuousOn_symm).isOpen_inter_preimage
    C.chart.open_target (e (a p.val)).open_source
  exact ha.inter hb

lemma zero_coordinateWindow (ec : ∀ y, y ∈ (e y).source) : (0:E4) ∈ C.coordinateWindow := by
  have ht : (0:E4) ∈ C.chart.target := C.centered ▸ C.chart.map_source C.point_source
  have hp : a p.val = b p.val := p.property
  refine ⟨⟨ht,?_⟩,⟨ht,?_⟩⟩
  · change a (C.chart.symm 0) ∈ (e (a p.val)).source
    rw [C.source_center]
    exact ec _
  · change b (C.chart.symm 0) ∈ (e (a p.val)).source
    rw [C.source_center,←hp]
    exact ec _

def rawNormal (v : E4) : E4 :=
  e (a p.val) (b (C.chart.symm v)) - e (a p.val) (a (C.chart.symm v))

def scaledNormal (r : ℝ) (v : E4) : E4 := r⁻¹ • C.rawNormal v

def scaledBase (r : ℝ) (v : E4) : E4 :=
  r⁻¹ • (e (a p.val) (a (C.chart.symm v)) - e (a p.val) (a p.val))

lemma scaledNormal_zero (r : ℝ) : C.scaledNormal r 0 = 0 := by
  have hp : a p.val = b p.val := p.property
  simp only [scaledNormal,rawNormal,C.source_center,←hp,sub_self,smul_zero]

lemma scaledBase_zero (r : ℝ) : C.scaledBase r 0 = 0 := by
  simp only [scaledBase,C.source_center,sub_self,smul_zero]

lemma firstCoordinate_continuousOn :
    ContinuousOn (fun v => e (a p.val) (a (C.chart.symm v))) C.coordinateWindow :=
  (e (a p.val)).continuousOn.comp
    (a.continuous.comp_continuousOn
      (C.chart.continuousOn_symm.mono (fun _ hv => hv.1.1))) (fun _ hv => hv.1.2)

lemma secondCoordinate_continuousOn :
    ContinuousOn (fun v => e (a p.val) (b (C.chart.symm v))) C.coordinateWindow :=
  (e (a p.val)).continuousOn.comp
    (b.continuous.comp_continuousOn
      (C.chart.continuousOn_symm.mono (fun _ hv => hv.1.1))) (fun _ hv => hv.2.2)

lemma scaledNormal_continuousOn (r : ℝ) : ContinuousOn (C.scaledNormal r) C.coordinateWindow :=
  (C.secondCoordinate_continuousOn.sub C.firstCoordinate_continuousOn).const_smul r⁻¹

lemma scaledBase_continuousOn (r : ℝ) : ContinuousOn (C.scaledBase r) C.coordinateWindow :=
  (C.firstCoordinate_continuousOn.sub continuousOn_const).const_smul r⁻¹

/-- Shrink in the actual target chart until both the base and the true
normal coordinates are in the identity window of the retained clamp. -/
theorem stableWindow_exists (ec : ∀ y, y ∈ (e y).source) (r : ℝ) :
    ∃ U : Set E4, IsOpen U ∧ (0:E4) ∈ U ∧ U ⊆ C.coordinateWindow ∧
      (∀ v ∈ U, PD06.clamped4 (C.scaledNormal r v) = C.scaledNormal r v) ∧
      (∀ v ∈ U, PD06.clamped4 (C.scaledBase r v) = C.scaledBase r v) := by
  have hu := C.coordinateWindow_open.mem_nhds (C.zero_coordinateWindow ec)
  have hn : Tendsto (C.scaledNormal r) (𝓝 0) (𝓝 0) := by
    simpa only [C.scaledNormal_zero r] using ((C.scaledNormal_continuousOn r).continuousAt hu).tendsto
  have hb : Tendsto (C.scaledBase r) (𝓝 0) (𝓝 0) := by
    simpa only [C.scaledBase_zero r] using ((C.scaledBase_continuousOn r).continuousAt hu).tendsto
  have hn' := hn.eventually P040DG03.clamped4_eventually_id
  have hb' := hb.eventually P040DG03.clamped4_eventually_id
  obtain ⟨U,hU,Uopen,zU⟩ := mem_nhds_iff.mp (inter_mem hu (inter_mem hn' hb'))
  exact ⟨U,Uopen,zU,fun v hv => (hU hv).1,
    fun v hv => (hU hv).2.1,fun v hv => (hU hv).2.2⟩

structure StableWindow (r : ℝ) where
  window : Set E4
  isOpen : IsOpen window
  zero_mem : (0:E4) ∈ window
  inside : window ⊆ C.coordinateWindow
  clamp_normal : ∀ v ∈ window, PD06.clamped4 (C.scaledNormal r v) = C.scaledNormal r v
  clamp_base : ∀ v ∈ window, PD06.clamped4 (C.scaledBase r v) = C.scaledBase r v

def stableWindow (ec : ∀ y, y ∈ (e y).source) (r : ℝ) : C.StableWindow r :=
  Classical.choice (by
    obtain ⟨U,ho,h0,inside,hn,hb⟩ := C.stableWindow_exists ec r
    exact ⟨⟨U,ho,h0,inside,hn,hb⟩⟩)

def regularCoordinates (r : ℝ) (hr : 0<r) (W : C.StableWindow r) :
    RegularZeroCoordinates (pairCoincidences Y a b) p.val where
  chart := C.chart
  point_source := C.point_source
  centered := C.centered
  window := W.window
  window_open := W.isOpen
  zero_window := W.zero_mem
  normal := C.scaledNormal r
  normal_continuous := (C.scaledNormal_continuousOn r).mono W.inside
  derivative := positiveRadiusDerivative r hr C.derivative
  has_derivative := positiveRadiusDerivative_hasFDerivAt r hr C.derivative C.rawNormal C.has_derivative
  zeros q hq hw := by
    change (r⁻¹ • (e (a p.val) (b (C.chart.symm (C.chart q))) -
      e (a p.val) (a (C.chart.symm (C.chart q)))) = 0 ↔ a q = b q)
    rw [C.chart.left_inv hq]
    have hW := W.inside hw
    have has : a q ∈ (e (a p.val)).source := by
      simpa only [Set.mem_preimage,C.chart.left_inv hq] using hW.1.2
    have hbs : b q ∈ (e (a p.val)).source := by
      simpa only [Set.mem_preimage,C.chart.left_inv hq] using hW.2.2
    constructor
    · intro h
      have he : e (a p.val) (b q) = e (a p.val) (a q) :=
        sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (inv_ne_zero hr.ne'))
      exact ((e (a p.val)).injOn hbs has he).symm
    · intro he
      rw [he,sub_self,smul_zero]

end ActualTransverseChart
#print axioms ActualTransverseChart.stableWindow_exists
#print axioms ActualTransverseChart.regularCoordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
