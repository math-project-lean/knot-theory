import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-! Dimension-independent version of the original parallel-column Gram
argument, for the actual three-dimensional pulled boundary connection. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
open Set Function
open scoped Topology InnerProductSpace
namespace P053.ParallelMetricField
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

variable (U : Set E) (hU : IsOpen U) (hconn : IsPreconnected U)
  (Γ : E → E →L[ℝ] V →L[ℝ] V)
  (hΓ : ∀ x ∈ U, ∀ v a b, inner ℝ (Γ x v a) b + inner ℝ a (Γ x v b) = 0)

include hU hconn hΓ in
theorem gram_constant (F G : E → V)
    (hF : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hG : ∀ x ∈ U, DifferentiableAt ℝ G x)
    (hPF : ∀ x ∈ U, ∀ v, fderiv ℝ F x v + Γ x v (F x) = 0)
    (hPG : ∀ x ∈ U, ∀ v, fderiv ℝ G x v + Γ x v (G x) = 0)
    (x y : E) (hx : x ∈ U) (hy : y ∈ U) :
    inner ℝ (F x) (G x) = inner ℝ (F y) (G y) := by
  apply hU.is_const_of_fderiv_eq_zero hconn
    (fun z hz => ((hF z hz).inner ℝ (hG z hz)).differentiableWithinAt) _ hx hy
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  rw [fderiv_inner_apply ℝ (hF z hz) (hG z hz)]
  have hF' := eq_neg_of_add_eq_zero_left (hPF z hz v)
  have hG' := eq_neg_of_add_eq_zero_left (hPG z hz v)
  rw [hF',hG']
  simp only [inner_neg_left,inner_neg_right]
  have hskew := hΓ z hz v (F z) (G z)
  change _ = (0 : ℝ)
  linarith

include hU hconn hΓ in
theorem frame_coordinates_constant
    (F : E → W →L[ℝ] V)
    (J : ∀ x ∈ U, W ≃ₗᵢ[ℝ] V)
    (hJ : ∀ x (hx : x ∈ U) a, J x hx a = F x a)
    (hF : ∀ a x, x ∈ U → DifferentiableAt ℝ (fun z => F z a) x)
    (hPF : ∀ a x, x ∈ U → ∀ v,
      fderiv ℝ (fun z => F z a) x v + Γ x v (F x a) = 0)
    (G : E → V) (hG : ∀ x ∈ U, DifferentiableAt ℝ G x)
    (hPG : ∀ x ∈ U, ∀ v, fderiv ℝ G x v + Γ x v (G x) = 0)
    (x y : E) (hx : x ∈ U) (hy : y ∈ U) :
    (J x hx).symm (G x) = (J y hy).symm (G y) := by
  apply ext_inner_left ℝ
  intro a
  have hx' : F x ((J x hx).symm (G x)) = G x := by
    rw [← hJ x hx]
    exact (J x hx).apply_symm_apply _
  have hy' : F y ((J y hy).symm (G y)) = G y := by
    rw [← hJ y hy]
    exact (J y hy).apply_symm_apply _
  calc
    inner ℝ a ((J x hx).symm (G x)) = inner ℝ (F x a) (G x) := by
      simpa only [hJ,hx'] using
        (J x hx).inner_map_map a ((J x hx).symm (G x)) |>.symm
    _ = inner ℝ (F y a) (G y) :=
      gram_constant U hU hconn Γ hΓ (fun z => F z a) G (hF a) hG (hPF a) hPG x y hx hy
    _ = inner ℝ a ((J y hy).symm (G y)) := by
      simpa only [hJ,hy'] using
        (J y hy).inner_map_map a ((J y hy).symm (G y))

#print axioms gram_constant
#print axioms frame_coordinates_constant
end P053.ParallelMetricField
