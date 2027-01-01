import P026MixedOperatorCalculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ArrowInverseConnection
universe u v w
variable {X : Type u} {V : Type v} {W : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Reverse the true base arrow and its actual fibre isometry together. -/
def reversed (f : OpenPartialHomeomorph X X) (F : X → V ≃ₗᵢ[ℝ] W) (z : X) : W ≃ₗᵢ[ℝ] V :=
  (F (f.symm z)).symm

theorem reversed_smooth (f : OpenPartialHomeomorph X X)
    (F : X → V ≃ₗᵢ[ℝ] W)
    (hf : ContDiffOn ℝ ∞ f.symm f.target)
    (hF : ContDiffOn ℝ ∞ (fun y => (F y).symm.toContinuousLinearEquiv.toContinuousLinearMap) f.source) :
    ContDiffOn ℝ ∞ (fun y => (reversed f F y).toContinuousLinearEquiv.toContinuousLinearMap) f.target :=
  hF.comp hf (fun _ hy => f.map_target hy)

theorem reversed_coefficient_change (f : OpenPartialHomeomorph X X)
    (F : X → V ≃ₗᵢ[ℝ] W)
    (A : X → X →L[ℝ] V →L[ℝ] V) (B : X → X →L[ℝ] W →L[ℝ] W)
    (hf : ContDiffOn ℝ ∞ f f.source)
    (hi : ContDiffOn ℝ ∞ f.symm f.target)
    (hF : ContDiffOn ℝ ∞ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) f.source)
    (hI : ContDiffOn ℝ ∞ (fun y => (F y).symm.toContinuousLinearEquiv.toContinuousLinearMap) f.source)
    (hC : ∀ z ∈ f.source, ∀ v a,
      B (f z) (fderiv ℝ f z v) (F z a) = F z (A z v a) -
        fderiv ℝ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) z v a)
    (z : X) (hz : z ∈ f.target) (v : X) (b : W) :
    A (f.symm z) (fderiv ℝ f.symm z v) (reversed f F z b) =
      reversed f F z (B z v b) -
        fderiv ℝ (fun y => (reversed f F y).toContinuousLinearEquiv.toContinuousLinearMap) z v b := by
  let x := f.symm z
  have hx : x ∈ f.source := f.map_target hz
  have hfd := ((hf x hx).contDiffAt (f.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hid := ((hi z hz).contDiffAt (f.open_target.mem_nhds hz)).differentiableAt (by simp)
  let FF := fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap
  let II := fun y => (F y).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hFd : DifferentiableAt ℝ FF x :=
    ((hF x hx).contDiffAt (f.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hId : DifferentiableAt ℝ II x :=
    ((hI x hx).contDiffAt (f.open_source.mem_nhds hx)).differentiableAt (by simp)
  have he : (f ∘ f.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [f.open_target.mem_nhds hz] with y hy using f.right_inv hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hc : fderiv ℝ (f ∘ f.symm) z = (fderiv ℝ f x).comp (fderiv ℝ f.symm z) := by
    exact fderiv_comp z hfd hid
  have hd' : (fderiv ℝ f x).comp (fderiv ℝ f.symm z) = ContinuousLinearMap.id ℝ X := by
    calc
      _ = fderiv ℝ (f ∘ f.symm) z := hc.symm
      _ = fderiv ℝ id z := hd
      _ = _ := fderiv_id
  have hbase : fderiv ℝ f x (fderiv ℝ f.symm z v) = v :=
    congrArg (fun L : X →L[ℝ] X => L v) hd'
  have hP : ∀ w a, fderiv ℝ (fun y => FF y a) x w +
      B (f x) (fderiv ℝ f x w) (FF x a) = FF x (A x w a) := by
    intro w a
    have heval := fderiv_clm_apply hFd (differentiableAt_const a)
    have hev : fderiv ℝ (fun y => FF y a) x w = fderiv ℝ FF x w a := by
      simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply] using congrArg (fun L : X →L[ℝ] W => L w) heval
    have hc' : B (f x) (fderiv ℝ f x w) (FF x a) =
        FF x (A x w a) - fderiv ℝ FF x w a := hC x hx w a
    rw [hev, hc']
    abel
  have hInv := P026MixedOperatorCalculus.inverse_connection_sub f.open_source x hx FF II hFd hId
    (fun y _hy a => (F y).symm_apply_apply a) (fun b => (F x).apply_symm_apply b)
    (fun w => A x w) (fun w => B (f x) (fderiv ℝ f x w)) hP (fderiv ℝ f.symm z v) b
  rw [hbase] at hInv
  have hfx : f x = z := f.right_inv hz
  rw [hfx] at hInv
  have hder : fderiv ℝ (fun y => (reversed f F y).toContinuousLinearEquiv.toContinuousLinearMap) z v b =
      fderiv ℝ II x (fderiv ℝ f.symm z v) b := by
    exact congrArg (fun L : X →L[ℝ] W →L[ℝ] V => L v b)
      (fderiv_comp z hId hid)
  rw [hder]
  exact hInv

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ArrowInverseConnection
