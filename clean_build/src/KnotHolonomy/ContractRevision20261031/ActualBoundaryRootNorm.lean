import KnotHolonomy.ContractRevision20261031.ActualBoundaryLocalConstant
import KnotHolonomy.ContractRevision20261029.ActualLocalWeakProductRule

/-!
The exact two-real-coordinate norm calculation required for the original
abelian root equation. Only two finite Sobolev gains are used to justify
local L2 of the norm square. The original root coordinates are never
assumed bounded, C1, or smooth. SOURCE DRAFT until kernel-on verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryRootNorm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualLocalWeakProductRule
open ActualBoundaryLocalConstant

theorem localH2_square_locallyL2 (U : Set (Model 3)) (hU : IsOpen U)
    (f : Model 3 → ℝ) (hf : nativeLocalFourierSobolev U f 2) :
    LocallyL2 U (fun x => f x ^ 2) := by
  intro C hC hCU
  letI : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  obtain ⟨g, hg, hfg, B, hB⟩ := nativeLocalFourierSobolev_compact_continuous_representative
    U hU f 2 (by norm_num) hf C hC hCU
  have hg2 : MemLp (fun x => g x ^ 2) 2 (volume.restrict C) := by
    apply MemLp.of_bound (hg.pow 2).aestronglyMeasurable (B^2)
    filter_upwards with x
    change |g x ^ 2| ≤ B^2
    rw [abs_of_nonneg (sq_nonneg (g x)), ← sq_abs (g x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  have he : (fun x => f x^2) =ᵐ[volume.restrict C] (fun x => g x^2) := by
    filter_upwards [hfg] with x hx
    exact congrArg (fun r : ℝ => r^2) hx
  exact (memLp_congr_ae he).mpr hg2

/-- Constant root norm from the same weak unitary transport equations.
This does not yet assert that the constant is zero or identify monodromy. -/
theorem local_unitary_root_normSquare_constant
    (U : Set (Model 3)) (hU : IsOpen U) (hconn : IsPreconnected U)
    (u v : Model 3 → ℝ) (a : Fin 3 → Model 3 → ℝ)
    (hu : LocallyL2 U u) (hv : LocallyL2 U v)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hwu : ∀ i : Fin 3, ∀ test : Model 3 → ℝ,
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ x, (2*a i x*v x)*test x) =
        -(∫ x, u x * fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i)))
    (hwv : ∀ i : Fin 3, ∀ test : Model 3 → ℝ,
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ x, ((-2)*a i x*u x)*test x) =
        -(∫ x, v x * fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i))) :
    ∃ c : ℝ, (fun x => u x^2+v x^2) =ᵐ[volume.restrict U] (fun _ => c) := by
  let du : Fin 3 → Model 3 → ℝ := fun i x => 2*a i x*v x
  let dv : Fin 3 → Model 3 → ℝ := fun i x => (-2)*a i x*u x
  have hdu (s : ℝ) (hvs : nativeLocalFourierSobolev U v s) (i : Fin 3) :
      nativeLocalFourierSobolev U (du i) s :=
    nativeLocalFourierSobolev_mul_contDiffOn hU hvs (contDiffOn_const.mul (ha i))
  have hdv (s : ℝ) (hus : nativeLocalFourierSobolev U u s) (i : Fin 3) :
      nativeLocalFourierSobolev U (dv i) s :=
    nativeLocalFourierSobolev_mul_contDiffOn hU hus (contDiffOn_const.mul (ha i))
  have gain (s : ℝ) (hus : nativeLocalFourierSobolev U u s)
      (hvs : nativeLocalFourierSobolev U v s) :
      nativeLocalFourierSobolev U u (s+1) ∧ nativeLocalFourierSobolev U v (s+1) :=
    ⟨nativeLocalFourierSobolev_gain_of_weakPartials U u du s hus (hdu s hvs) hwu,
      nativeLocalFourierSobolev_gain_of_weakPartials U v dv s hvs (hdv s hus) hwv⟩
  have hu0 := nativeLocalFourierSobolev_order_zero U u hu
  have hv0 := nativeLocalFourierSobolev_order_zero U v hv
  have h1 := gain 0 hu0 hv0
  have h2 := gain (0+1) h1.1 h1.2
  have hu2 : nativeLocalFourierSobolev U u 2 := by convert h2.1 using 1 <;> norm_num
  have hv2 : nativeLocalFourierSobolev U v 2 := by convert h2.2 using 1 <;> norm_num
  have hq : LocallyL2 U (fun x => u x^2+v x^2) :=
    fun C hC hCU => (localH2_square_locallyL2 U hU u hu2 C hC hCU).add
      (localH2_square_locallyL2 U hU v hv2 C hC hCU)
  apply localL2_zeroWeakPartials_ae_constant U hU hconn _ hq
  intro i test ht hc hsub
  have hp := actualLocalWeak_product_rule U hU u (du i) u du i hu (hdu 0 hv0 i).1 hu
    (fun j => (hdu 0 hv0 j).1) (hwu i) hwu test ht hc hsub
  have hq' := actualLocalWeak_product_rule U hU v (dv i) v dv i hv (hdv 0 hu0 i).1 hv
    (fun j => (hdv 0 hu0 j).1) (hwv i) hwv test ht hc hsub
  have hz : (∫ x, test x*(du i x*u x+u x*du i x)) +
      (∫ x, test x*(dv i x*v x+v x*dv i x)) = 0 := by
    rw [← integral_add hp.1 hq'.1]
    have he : (fun x => test x*(du i x*u x+u x*du i x) +
        test x*(dv i x*v x+v x*dv i x)) = (fun _ => (0 : ℝ)) := by
      funext x
      dsimp only [du, dv]
      ring
    rw [he, integral_zero]
  rw [hp.2.2, hq'.2.2] at hz
  have hsum : (∫ x, fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i)*(u x*u x)) +
      (∫ x, fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i)*(v x*v x)) = 0 := by
    linarith only [hz]
  calc
    (∫ x, (u x^2+v x^2)*fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
        (∫ x, fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i)*(u x*u x)) +
        (∫ x, fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i)*(v x*v x)) := by
      rw [← integral_add hp.2.1 hq'.2.1]
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = 0 := hsum

#print axioms localH2_square_locallyL2
#print axioms local_unitary_root_normSquare_constant
end KnotHolonomy.ContractRevision20261031.ActualBoundaryRootNorm
end
