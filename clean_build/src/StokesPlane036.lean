import FiniteBranch036
import ProjectedHomotopy036
import DualSpan036
import NeutralStrip036
import SC25RationalImageCycle
import OX07OrdinaryDRReadback
import OX07NativeComparison
import OX07FirstIntegration
import SC25BoundaryClockGerm
import SC25PositiveScalarLocal
import SC25CenteredCubeGeometry
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT03
import CutAtlas036
import KernelCount036
import RestoreCore036
import PointPDE036
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT07
import SmoothHarmonic036
import ChartConeLift036
import FlatTargetPosting036
import FlatPostedDerivative036
import RetainedLift
import FlatSourceMatch036
import FlatClosedSourceFrame036
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import FlatClosedTargetFrame036
import FlatBothSlices036
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Topology MeasureTheory
open scoped ContDiff Topology BigOperators

namespace Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306

private theorem direction_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set Plane) (hW : IsOpen W) (f : Plane → E) (hf : ContDiffOn ℝ ∞ f W)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ W) (l : E →L[ℝ] ℝ) (v : Plane) :
    IntegrableOn (fun z => l (fderiv ℝ f z v)) W volume ∧
      (∫ z in W, l (fderiv ℝ f z v)) = 0 := by
  have hfGlobal : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ W
    · exact hf.contDiffAt (hW.mem_nhds hz)
    · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun hz' => hz (hs hz')))
  let g : Plane → ℝ := l ∘ f
  have hg : ContDiff ℝ ∞ g := l.contDiff.comp hfGlobal
  have hgSupp : tsupport g ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro z hz
    by_contra hn
    exact hz (by
      change l (f z) = 0
      rw [image_eq_zero_of_notMem_tsupport hn, map_zero])
  have hgCompact : HasCompactSupport g :=
    hk.of_isClosed_subset (isClosed_tsupport g) hgSupp
  have hDeriv : (fun z => l (fderiv ℝ f z v)) = fun z => fderiv ℝ g z v := by
    funext z
    have h := (l.hasFDerivAt.comp z (hfGlobal.differentiable (by simp) z).hasFDerivAt).fderiv
    exact congrArg (fun D : Plane →L[ℝ] ℝ => D v) h.symm
  let d : Plane → ℝ := fun z => fderiv ℝ g z v
  have hdSupp : tsupport d ⊆ tsupport g := tsupport_fderiv_apply_subset ℝ v
  have hdContinuous : Continuous d :=
    ((hg.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
  have hdInt : Integrable d volume :=
    hdContinuous.integrable_of_hasCompactSupport
      (hgCompact.of_isClosed_subset (isClosed_tsupport d) hdSupp)
  have hgInt : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgCompact
  have hWhole : (∫ z, d z) = 0 := by
    have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure Plane)) (f := fun _ : Plane => (1 : ℝ)) (g := g) (v := v)
      (by simp) (by simpa only [one_mul] using hdInt) (by simpa only [one_mul] using hgInt)
      (fun _ _ => differentiableAt_const (1 : ℝ))
      (fun z _ => hg.differentiable (by simp) z)
    simpa [d] using hb
  have hOn : (∫ z in W, d z) = ∫ z, d z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      image_eq_zero_of_notMem_tsupport (fun hz' => hz (hs (hgSupp (hdSupp hz')))))
  rw [hDeriv]
  exact ⟨hdInt.integrableOn, hOn.trans hWhole⟩

theorem div_integral_zero (W : Set Plane) (hW : IsOpen W) (f : Plane → Plane)
    (hf : ContDiffOn ℝ ∞ f W) (hk : HasCompactSupport f) (hs : tsupport f ⊆ W) :
    (∫ z in W, (planeMatrix (fderiv ℝ f z)).trace) = 0 := by
  let D (j : Fin 4) (z : Plane) : ℝ := (EuclideanSpace.proj j) (fderiv ℝ f z (unit j))
  have hD (j : Fin 4) : IntegrableOn (D j) W volume ∧ (∫ z in W, D j z) = 0 :=
    direction_integral W hW f hf hk hs (EuclideanSpace.proj j) (unit j)
  change (∫ z in W, ∑ j : Fin 4, D j z) = 0
  rw [integral_finsetSum Finset.univ (fun j _ => (hD j).1)]
  exact Finset.sum_eq_zero (fun j _ => (hD j).2)

theorem three_integral_zero (W : Set Plane) (hW : IsOpen W)
    (a : Plane → Plane [⋀^Fin 3]→L[ℝ] ℂ) (ha : ContDiffOn ℝ ∞ a W)
    (hk : HasCompactSupport a) (hs : tsupport a ⊆ W) :
    (∫ z in W, ((extDerivWithin a W z) unit).re) = 0 := by
  let ev (s : Fin 3 → Plane) : (Plane [⋀^Fin 3]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousAlternatingMap.apply ℝ Plane ℂ s
  let D (j : Fin 4) (s : Fin 3 → Plane) (z : Plane) : ℝ :=
    (Complex.reCLM.comp (ev s)) (fderiv ℝ a z (unit j))
  have hD (j : Fin 4) (s : Fin 3 → Plane) :
      IntegrableOn (D j s) W volume ∧ (∫ z in W, D j s z) = 0 :=
    direction_integral W hW a ha hk hs (Complex.reCLM.comp (ev s)) (unit j)
  have hEval (z : Plane) (hz : z ∈ W) (j : Fin 4) (s : Fin 3 → Plane) :
      (SC03.coeffDerivative 3 a W z (unit j) s).re = D j s z := by
    have hd := (ha.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
    have h := ((ev s).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    unfold SC03.coeffDerivative
    rw [fderivWithin_of_isOpen hW hz]
    exact congrArg (fun L : Plane →L[ℝ] ℂ => (L (unit j)).re) h
  let s₀ : Fin 3 → Plane := ![unit 1, unit 2, unit 3]
  let s₁ : Fin 3 → Plane := ![unit 0, unit 2, unit 3]
  let s₂ : Fin 3 → Plane := ![unit 0, unit 1, unit 3]
  let s₃ : Fin 3 → Plane := ![unit 0, unit 1, unit 2]
  have h₀ := hD 0 s₀
  have h₁ := hD 1 s₁
  have h₂ := hD 2 s₂
  have h₃ := hD 3 s₃
  have hRead (z : Plane) (hz : z ∈ W) :
      ((extDerivWithin a W z) unit).re =
        D 0 s₀ z - D 1 s₁ z + D 2 s₂ z - D 3 s₃ z := by
    have hd := (ha.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
    rw [SC03.extDerivWithin_apply_three_native a W z hd.differentiableWithinAt
      (hW.uniqueDiffOn z hz) unit]
    simp only [Complex.sub_re, Complex.add_re, hEval z hz, s₀, s₁, s₂, s₃]
  calc
    _ = ∫ z in W, D 0 s₀ z - D 1 s₁ z + D 2 s₂ z - D 3 s₃ z :=
      setIntegral_congr_fun hW.measurableSet hRead
    _ = 0 := by
      have ha' : Integrable (fun z => D 0 s₀ z - D 1 s₁ z) (volume.restrict W) := h₀.1.sub h₁.1
      have hb' : Integrable (fun z => D 0 s₀ z - D 1 s₁ z + D 2 s₂ z) (volume.restrict W) := ha'.add h₂.1
      rw [integral_sub hb' h₃.1,integral_add ha' h₂.1, integral_sub h₀.1 h₁.1,
        h₀.2, h₁.2, h₂.2, h₃.2] <;> ring

#print axioms div_integral_zero
#print axioms three_integral_zero
end Knot036.Chart
end
