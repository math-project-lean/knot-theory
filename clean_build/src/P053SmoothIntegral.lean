import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open MeasureTheory Filter Set Function
open scoped Topology ContDiff

namespace P053.SmoothIntegral

universe u v w
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y : Type v} [MeasurableSpace Y] {μ : Measure Y}
variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ F]

local instance finiteDimensionalJets (n : ℕ) :
    FiniteDimensional ℝ (X [×n]→L[ℝ] F) := by
  induction n with
  | zero =>
      exact (continuousMultilinearCurryFin0 ℝ X F).toLinearEquiv.symm.finiteDimensional
  | succ n ih =>
      letI := ih
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => X) F).toLinearEquiv.symm.finiteDimensional

/-- Smooth integration with a separate integrable majorant at each finite
derivative order. No uniform all-orders constant is required. -/
theorem contDiff_integral
    (f : X → Y → F)
    (hs : ∀ y, ContDiff ℝ ∞ (fun x => f x y))
    (hm : ∀ (n : ℕ) (x : X),
      AEStronglyMeasurable (fun y => iteratedFDeriv ℝ n (fun z => f z y) x) μ)
    (hb : ∀ n : ℕ, ∃ b : Y → ℝ, Integrable b μ ∧
      ∀ (x : X) (y : Y), ‖iteratedFDeriv ℝ n (fun z => f z y) x‖ ≤ b y) :
    ContDiff ℝ ∞ (fun x => ∫ y, f x y ∂μ) := by
  have hi (n : ℕ) (x : X) :
      Integrable (fun y => iteratedFDeriv ℝ n (fun z => f z y) x) μ := by
    obtain ⟨b,hbint,hbound⟩ := hb n
    exact hbint.mono' (hm n x) (Eventually.of_forall (hbound x))
  have hp : HasFTaylorSeriesUpTo (∞ : ℕ∞ω) (fun x => ∫ y, f x y ∂μ)
      (fun x n => ∫ y, iteratedFDeriv ℝ n (fun z => f z y) x ∂μ) := by
    constructor
    · intro x
      rw [ContinuousMultilinearMap.curry0_apply,
        ContinuousMultilinearMap.integral_apply (hi 0 x)]
      rfl
    · intro n hn x
      obtain ⟨b,hbint,hbound⟩ := hb (n+1)
      have hm' : AEStronglyMeasurable
          (fun y => fderiv ℝ (iteratedFDeriv ℝ n (fun z => f z y)) x) μ := by
        simpa only [fderiv_iteratedFDeriv,Function.comp_apply] using
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => X) F).continuous.comp_aestronglyMeasurable
            (hm (n+1) x)
      have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun x y => iteratedFDeriv ℝ n (fun z => f z y) x)
        (F' := fun x y => fderiv ℝ (iteratedFDeriv ℝ n (fun z => f z y)) x)
        (s := Set.univ) (x₀ := x) (bound := b) (by simp)
        (Eventually.of_forall (hm n)) (hi n x) hm'
        (by
          filter_upwards [] with y
          intro z hz
          rw [norm_fderiv_iteratedFDeriv]
          exact hbound z y)
        hbint
        (Eventually.of_forall fun y z _ =>
          ((hs y).differentiable_iteratedFDeriv hn z).hasFDerivAt)
      convert hd using 1
      simp only [fderiv_iteratedFDeriv,Function.comp_apply]
      exact (ContinuousLinearMap.integral_comp_comm
        (𝕜 := ℝ) (E := X [×(n+1)]→L[ℝ] F) (Fₗ := X →L[ℝ] X [×n]→L[ℝ] F)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => X) F) :
          (X [×(n+1)]→L[ℝ] F) →L[ℝ] (X →L[ℝ] X [×n]→L[ℝ] F))
        (hi (n+1) x)).symm
    · intro n hn
      obtain ⟨b,hbint,hbound⟩ := hb n
      apply continuous_of_dominated (hm n) (fun x => Eventually.of_forall (hbound x)) hbint
      exact Eventually.of_forall fun y => (hs y).continuous_iteratedFDeriv (by simp)
  exact hp.contDiff

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Joint smoothness is retained by differentiating only the first variable. -/
theorem partial_jet_smooth (f : X → Y → F)
    (hs : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : X × Y => iteratedFDeriv ℝ n (fun z => f z p.2) p.1) := by
  induction n with
  | zero =>
      exact (continuousMultilinearCurryFin0 ℝ X F).symm.toContinuousLinearMap.contDiff.comp hs
  | succ n ih =>
      let g : (X × Y) → X → X [×n]→L[ℝ] F :=
        fun p z => iteratedFDeriv ℝ n (fun t => f t p.2) z
      have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
        ih.comp (contDiff_snd.prodMk contDiff_fst.snd)
      have hd : ContDiff ℝ ∞ (fun p : X × Y => fderiv ℝ (g p) p.1) :=
        hg.fderiv contDiff_fst (by rw [ENat.coe_top_add_one])
      have hc := (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => X) F).symm :
        (X →L[ℝ] X [×n]→L[ℝ] F) →L[ℝ] (X [×(n+1)]→L[ℝ] F)).contDiff.comp hd)
      convert hc using 1
      funext p
      simp only [g,iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
      rfl

end P053.SmoothIntegral
