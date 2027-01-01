import ColumnDiagonal
import HeatGraph
/-! A chart frame need not be onto. The adjoint column family has only
a quadratic-in-time error from the physical subspace. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap
variable {ι κ H Z : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {T M t : ℝ}

structure OuterPath (j : H →ₗᵢ[ℝ] Z) where
  V : ℝ → Z →L[ℝ] H
  R : ℝ → Z →L[ℝ] H
  L : ℝ → Z →L[ℝ] H
  initial : adjoint (V 0) = j.toContinuousLinearMap
  continuous : ∀ z, ContinuousOn (fun s => V s z) (Ici (0:ℝ))
  derivative : ∀ s : ℝ, 0 < s → ∀ z,
    HasDerivAt (fun u => V u z) (R s z - L s z) s
  symmetric : ∀ s : ℝ, 0 < s → ∀ r : ℝ, 0 < r → ∀ x y,
    ⟪L s x, V r y⟫_ℝ = ⟪V s x, L r y⟫_ℝ

namespace OuterPath
variable {j : H →ₗᵢ[ℝ] Z} (P : OuterPath j)

def innerPath : Approximation H where
  U t := (P.V t).comp j.toContinuousLinearMap
  R t := (P.R t).comp j.toContinuousLinearMap
  L t := (P.L t).comp j.toContinuousLinearMap
  initial x := by
    apply ext_inner_left ℝ
    intro y
    change ⟪y,P.V 0 (j x)⟫_ℝ = _
    rw [← adjoint_inner_left,P.initial]
    exact j.inner_map_map _ _
  continuous x := P.continuous (j x)
  derivative s hs x := P.derivative s hs (j x)

theorem inner_symmetry : P.innerPath.SymmetricSquare :=
  fun s hs r hr x y => P.symmetric s hs r hr (j x) (j y)

theorem inner_norm {s : ℝ} : ‖P.innerPath.U s‖ ≤ ‖P.V s‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) ?_
  intro x
  have h := (P.V s).le_opNorm (j x)
  rw [j.norm_map] at h
  exact h

def path (t s : ℝ) : H →L[ℝ] Z :=
  (adjoint (P.V s)).comp (P.innerPath.U (t-s))

theorem path_read (t s : ℝ) (x : H) (y : Z) :
    ⟪P.path t s x,y⟫_ℝ = ⟪P.innerPath.U (t-s) x,P.V s y⟫_ℝ := by
  rw [path,comp_apply,adjoint_inner_left]

theorem path_continuous (t : ℝ) (x : H) (y : Z) :
    ContinuousOn (fun s => ⟪P.path t s x,y⟫_ℝ) (Icc 0 t) := by
  have ha : ContinuousOn (fun s => P.innerPath.U (t-s) x) (Icc 0 t) :=
    (P.innerPath.continuous x).comp (continuous_const.sub continuous_id).continuousOn
      (fun s hs => sub_nonneg.mpr hs.2)
  simp only [path_read]
  exact ha.inner (P.continuous y |>.mono Icc_subset_Ici_self)

theorem path_derivative (t s : ℝ) (hs : s ∈ Ioo 0 t) (x : H) (y : Z) :
    HasDerivAt (fun u => ⟪P.path t u x,y⟫_ℝ)
      (⟪(adjoint (P.R s)).comp (P.innerPath.U (t-s)) x,y⟫_ℝ -
       ⟪(adjoint (P.V s)).comp (P.innerPath.R (t-s)) x,y⟫_ℝ) s := by
  have hr : 0 < t-s := sub_pos.mpr hs.2
  have hd : HasDerivAt (fun u : ℝ => P.innerPath.U (t-u) x)
      (-(P.innerPath.R (t-s) x - P.innerPath.L (t-s) x)) s := by
    simpa only [Function.comp_def,neg_one_smul] using
      (P.innerPath.derivative (t-s) hr x).scomp s ((hasDerivAt_id' s).const_sub t)
  have hp : ⟪P.innerPath.L (t-s) x,P.V s y⟫_ℝ =
      ⟪P.innerPath.U (t-s) x,P.L s y⟫_ℝ := P.symmetric (t-s) hr s hs.1 (j x) y
  have h := hd.inner ℝ (P.derivative s hs.1 y)
  rw [inner_sub_right,inner_neg_left,inner_sub_left,hp] at h
  simp only [path_read,comp_apply,adjoint_inner_left]
  convert h using 1
  ring

theorem comparison (e : HilbertBasis ι ℝ H) (f : HilbertBasis κ ℝ Z)
    (ha : Bounds P.innerPath e T M)
    (hv : ∀ s ∈ Ioc 0 T, ‖P.V s‖ ≤ M)
    (hr : ∀ s ∈ Ioc 0 T, HSBound e (adjoint (P.R s)) (M*s))
    (ht : t ∈ Ioc 0 T) :
    HSBound e (adjoint (P.V t) - j.toContinuousLinearMap.comp (P.innerPath.U t))
      (2 * (M*M*t) * t) := by
  have hM := ha.nonneg
  have ht₀ := ht.1
  have hpath : P.path t t - P.path t 0 =
      adjoint (P.V t) - j.toContinuousLinearMap.comp (P.innerPath.U t) := by
    ext x
    simp only [path,sub_apply,comp_apply,sub_self,sub_zero,P.innerPath.initial,P.initial]
  rw [← hpath]
  refine hs_constant_endpoint e t (M*M*t) ht₀ (by positivity) (P.path t)
    (fun s => (adjoint (P.R s)).comp (P.innerPath.U (t-s)))
    (fun s => (adjoint (P.V s)).comp (P.innerPath.R (t-s)))
    (P.path_continuous t) (P.path_derivative t) ?_ ?_
  · intro s hs
    have hs' : s ∈ Ioc 0 T := ⟨hs.1,hs.2.le.trans ht.2⟩
    have ht' : t-s ∈ Ioc 0 T := ⟨sub_pos.mpr hs.2,(sub_le_self _ hs.1.le).trans ht.2⟩
    refine ((hr s hs').comp_right f e (P.innerPath.U (t-s))).mono ?_
    rw [mul_assoc M M]
    exact mul_le_mul (ha.norm _ ht') (mul_le_mul_of_nonneg_left hs.2.le hM)
      (mul_nonneg hM hs.1.le) hM
  · intro s hs
    have hs' : s ∈ Ioc 0 T := ⟨hs.1,hs.2.le.trans ht.2⟩
    have ht' : t-s ∈ Ioc 0 T := ⟨sub_pos.mpr hs.2,(sub_le_self _ hs.1.le).trans ht.2⟩
    refine ((ha.residual _ ht').comp_left (adjoint (P.V s))).mono ?_
    rw [LinearIsometryEquiv.norm_map,mul_assoc M M]
    exact mul_le_mul (hv _ hs') (mul_le_mul_of_nonneg_left (sub_le_self _ hs.1.le) hM)
      (mul_nonneg hM ht'.1.le) hM

#print axioms innerPath
#print axioms inner_symmetry
#print axioms inner_norm
#print axioms path_read
#print axioms path_continuous
#print axioms path_derivative
#print axioms comparison
end OuterPath
end Knot036.ShortIndex
end
