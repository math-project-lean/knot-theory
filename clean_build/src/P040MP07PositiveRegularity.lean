import P040MP07PositiveTargetChart
import DG11R1025InteriorReadback

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold DG08 DG08.NativeCut CurrentSphereGeometry GC01 GC02 DG01 DG07 P040DG11
open DG10R986 DG10R987 DG10R991 DG10C993 DG10R992

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- The literal first-copy map of the unchanged DG10 cap map. -/
def firstCopySphereMap (f : C(Sphere2,ActualCapInterior x d n hn)) :
    C(Sphere2,doubleTop x d n hn) :=
  ⟨fun z => inclusion (actualBoundary x d n hn) true (f z).val,
    (inclusion_continuous _ true).comp (continuous_subtype_val.comp f.continuous)⟩

theorem actual_parameter_coordinate_differentiable
    (f : C(Sphere2,ActualCapInterior x d n hn)) (s : E4 → Sphere2) (v : E4)
    (hs : ContMDiffAt 𝓘(ℝ,E4) (𝓡 2) ∞ s v)
    (Q : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡 2) IC ∞ (fun z => (f z).val) →
    (f (s v)).val ∈ (extChartAt IC Q).source →
    DifferentiableAt ℝ (fun u => extChartAt IC Q (f (s u)).val) v := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro hf hq
  have hq' : (f (s v)).val ∈ (chartAt (EuclideanHalfSpace 4) Q).source := by
    simpa only [extChartAt_source] using hq
  have hfs : ContMDiffAt 𝓘(ℝ,E4) IC ∞ (fun u => (f (s u)).val) v :=
    (hf (s v)).comp v hs
  have hQ : ContMDiffAt IC 𝓘(ℝ,E4) ∞ (extChartAt IC Q) (f (s v)).val :=
    (contMDiffOn_extChartAt (I:=IC) (x:=Q)).contMDiffAt
      ((chartAt (EuclideanHalfSpace 4) Q).open_source.mem_nhds hq')
  exact ((hQ.comp v hfs).contDiffAt).differentiableAt (by simp)

/-- Native DG10 regularity is transported to the fixed positive double
chart. The actual ordered normal coordinate is second minus first. -/
theorem actual_pair_positive_target_regular
    (f g : C(Sphere2,ActualCapInterior x d n hn))
    (z : Sphere2 × Sphere2) (hz : (f z.1).val = (g z.2).val)
    (e : OpenPartialHomeomorph (Sphere2 × Sphere2) E4) (he : z ∈ e.source)
    (hfor : ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ,E4) ∞ e e.source)
    (hα : ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun u => (e.symm u).1) e.target)
    (hβ : ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun u => (e.symm u).2) e.target) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡 2) IC ∞ (fun z => (f z).val) →
    ContMDiff (𝓡 2) IC ∞ (fun z => (g z).val) →
    ActualPairRegular x d n hn f g →
    let F := firstCopySphereMap x d n hn f
    let G := firstCopySphereMap x d n hn g
    let C := originalPositiveChart x d n hn (F z.1)
    DifferentiableAt ℝ (fun u => C (G (e.symm u).2) - C (F (e.symm u).1)) (e z) ∧
      Bijective (fderiv ℝ (fun u => C (G (e.symm u).2) - C (F (e.symm u).1)) (e z)) := by
  letI := capFilledChartedSpace x d n hn
  intro hf hg hreg
  obtain ⟨Q,hqf,hqg,hbij⟩ := actual_pair_smooth_source_regular x d n hn f g z hz e he
    hfor hα hβ hf hg hreg
  let F := firstCopySphereMap x d n hn f
  let G := firstCopySphereMap x d n hn g
  let p := F z.1
  let a : E4 → doubleTop x d n hn := fun u => F (e.symm u).1
  let b : E4 → doubleTop x d n hn := fun u => G (e.symm u).2
  let fa : E4 → ActualCapInterior x d n hn := fun u => f (e.symm u).1
  let gb : E4 → ActualCapInterior x d n hn := fun u => g (e.symm u).2
  let D := actualDoubleInteriorChart x d n hn true Q
  let D4 := PD05.convertChartModel tangentNormalSplit4.symm D
  let C := originalPositiveChart x d n hn p
  have eread : e.symm (e z) = z := e.left_inv he
  have fa_cont : ContinuousAt fa (e z) :=
    f.continuous.continuousAt.comp (e.continuousAt_symm (e.map_source he)).fst
  have gb_cont : ContinuousAt gb (e z) :=
    g.continuous.continuousAt.comp (e.continuousAt_symm (e.map_source he)).snd
  have a_cont : ContinuousAt a (e z) :=
    F.continuous.continuousAt.comp (e.continuousAt_symm (e.map_source he)).fst
  have b_cont : ContinuousAt b (e z) :=
    G.continuous.continuousAt.comp (e.continuousAt_symm (e.map_source he)).snd
  have hap : a (e z) = p := by simp only [a,p,eread]
  have hab : a (e z) = b (e z) := by
    change inclusion (actualBoundary x d n hn) true (f (e.symm (e z)).1).val =
      inclusion (actualBoundary x d n hn) true (g (e.symm (e z)).2).val
    rw [eread,hz]
  have hqfa : (fa (e z)).val ∈ (extChartAt IC Q).source := by
    simpa only [fa,eread] using hqf
  have hqgb : (gb (e z)).val ∈ (extChartAt IC Q).source := by
    simpa only [gb,eread] using hqg
  have da0 := actual_parameter_coordinate_differentiable x d n hn f
    (fun u => (e.symm u).1) (e z)
    (hα.contMDiffAt (e.open_target.mem_nhds (e.map_source he))) Q hf hqfa
  have db0 := actual_parameter_coordinate_differentiable x d n hn g
    (fun u => (e.symm u).2) (e z)
    (hβ.contMDiffAt (e.open_target.mem_nhds (e.map_source he))) Q hg hqgb
  have eqfa := DG11R1025.interior_curve_readback x d n hn Q fa (e z) fa_cont hqfa
  have eqgb := DG11R1025.interior_curve_readback x d n hn Q gb (e z) gb_cont hqgb
  have da : DifferentiableAt ℝ (fun u => D4 (a u)) (e z) :=
    da0.congr_of_eventuallyEq eqfa
  have db : DifferentiableAt ℝ (fun u => D4 (b u)) (e z) :=
    db0.congr_of_eventuallyEq eqgb
  have hregular : Bijective (fderiv ℝ (fun u => D4 (a u) - D4 (b u)) (e z)) := by
    have eqnormal := eqfa.sub eqgb
    have hder : fderiv ℝ (fun u => D4 (a u) - D4 (b u)) (e z) =
        fderiv ℝ (fun u => extChartAt IC Q (fa u).val - extChartAt IC Q (gb u).val) (e z) :=
      eqnormal.fderiv_eq
    rw [hder]
    exact hbij
  have hpD : p ∈ D.source := by
    rw [actualDoubleInteriorChart_source]
    refine ⟨(f z.1).val,⟨?_,(f z.1).property⟩,rfl⟩
    simpa only [extChartAt_source] using hqf
  have hpD4 : p ∈ D4.source := ⟨hpD,trivial⟩
  have overlaps := actualInterior_positive_overlap x d n hn Q p hpD
  have hout := target_chart_regular D4 C a b (e z) a_cont b_cont hab
    (by rw [hap]; exact hpD4) (by rw [hap]; exact originalPositiveChart_mem x d n hn p)
    da db (by rw [hap]; exact overlaps.1) (by rw [hap]; exact overlaps.2) hregular
  exact hout

#print axioms firstCopySphereMap
#print axioms actual_pair_positive_target_regular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
