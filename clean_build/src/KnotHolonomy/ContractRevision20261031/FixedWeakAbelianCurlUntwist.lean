import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
One real two-component weak-curl calculation in fixed dimension three.
Only the compact test is differentiated. Local smoothness of the phase
suffices because every test is supported in that same open set. Both
integrability conclusions are obtained from the original four tested
integrands. No weak derivative, Sobolev regularity or curve trace of the
unknown is added.
SOURCE_ONLY until matching native and recursive-axiom receipts pass.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261031.FixedWeakAbelianCurlUntwist

abbrev Coordinates := EuclideanSpace ℝ (Fin 3)
abbrev direction (i : Fin 3) : Coordinates := EuclideanSpace.basisFun (Fin 3) ℝ i

def ordinaryCurlTest (u : Fin 3 → Coordinates → ℝ) (i j : Fin 3)
    (phi : Coordinates → ℝ) (x : Coordinates) : ℝ :=
  fderiv ℝ phi x (direction j)*u i x - fderiv ℝ phi x (direction i)*u j x

def rootRealCurlTest (a u v : Fin 3 → Coordinates → ℝ) (i j : Fin 3)
    (phi : Coordinates → ℝ) (x : Coordinates) : ℝ :=
  ordinaryCurlTest u i j phi x + phi x*((2*a j x)*v i x-(2*a i x)*v j x)

def rootImagCurlTest (a u v : Fin 3 → Coordinates → ℝ) (i j : Fin 3)
    (phi : Coordinates → ℝ) (x : Coordinates) : ℝ :=
  ordinaryCurlTest v i j phi x + phi x*(-(2*a j x)*u i x-(-(2*a i x)*u j x))

def rotatedRootReal (psi : Coordinates → ℝ) (u v : Fin 3 → Coordinates → ℝ)
    (i : Fin 3) (x : Coordinates) : ℝ :=
  Real.cos (2*psi x)*u i x-Real.sin (2*psi x)*v i x

def rotatedRootImag (psi : Coordinates → ℝ) (u v : Fin 3 → Coordinates → ℝ)
    (i : Fin 3) (x : Coordinates) : ℝ :=
  Real.sin (2*psi x)*u i x+Real.cos (2*psi x)*v i x

private theorem local_multiplier_compact_test
    (U : Set Coordinates) (hU : IsOpen U) (m : Coordinates → ℝ)
    (hm : ContDiffOn ℝ ∞ m U) (phi : Coordinates → ℝ)
    (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi) (hsub : tsupport phi ⊆ U) :
    ContDiff ℝ ∞ (fun x => m x*phi x) ∧
      HasCompactSupport (fun x => m x*phi x) ∧ tsupport (fun x => m x*phi x) ⊆ U := by
  have hs : tsupport (fun x => m x*phi x) ⊆ tsupport phi := tsupport_mul_subset_right
  refine ⟨?_,hc.mul_left,hs.trans hsub⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (hm.contDiffAt (hU.mem_nhds hx)).mul hphi.contDiffAt
  · have hn : x ∉ tsupport phi := fun h => hx (hsub h)
    have he : (fun x => m x*phi x) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      change phi y = 0 at hy
      rw [hy,mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem phase_product_derivatives
    (psi phi : Coordinates → ℝ) (x : Coordinates)
    (hpsi : DifferentiableAt ℝ psi x) (hphi : DifferentiableAt ℝ phi x)
    (w : Coordinates) :
    fderiv ℝ (fun y => Real.cos (2*psi y)*phi y) x w =
        Real.cos (2*psi x)*fderiv ℝ phi x w -
          (2*fderiv ℝ psi x w)*Real.sin (2*psi x)*phi x ∧
    fderiv ℝ (fun y => Real.sin (2*psi y)*phi y) x w =
        Real.sin (2*psi x)*fderiv ℝ phi x w +
          (2*fderiv ℝ psi x w)*Real.cos (2*psi x)*phi x := by
  have hc := ((hpsi.hasFDerivAt.const_mul 2).cos.mul hphi.hasFDerivAt).fderiv
  have hs := ((hpsi.hasFDerivAt.const_mul 2).sin.mul hphi.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => Real.cos (2*psi y)*phi y) x =
    Real.cos (2*psi x) • fderiv ℝ phi x +
      phi x • (-Real.sin (2*psi x)) • (2 : ℝ) • fderiv ℝ psi x at hc
  change fderiv ℝ (fun y => Real.sin (2*psi y)*phi y) x =
    Real.sin (2*psi x) • fderiv ℝ phi x +
      phi x • Real.cos (2*psi x) • (2 : ℝ) • fderiv ℝ psi x at hs
  constructor
  · rw [hc]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  · rw [hs]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

/-- Testing with cos(2psi)phi and sin(2psi)phi removes exactly the
physical factor-2 skew connection. This is one compact-test direction,
not a general gauge-equivalence or domain theorem. -/
theorem weak_root_curl_untwist
    (U : Set Coordinates) (hU : IsOpen U)
    (a u v : Fin 3 → Coordinates → ℝ) (psi : Coordinates → ℝ)
    (hpsi : ContDiffOn ℝ ∞ psi U)
    (hgrad : ∀ x ∈ U, ∀ d : Fin 3, fderiv ℝ psi x (direction d) = a d x)
    (i j : Fin 3)
    (hweak : ∀ (phi : Coordinates → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ U →
      (Integrable (rootRealCurlTest a u v i j phi) ∧
        (∫ x : Coordinates, rootRealCurlTest a u v i j phi x) = 0) ∧
      (Integrable (rootImagCurlTest a u v i j phi) ∧
        (∫ x : Coordinates, rootImagCurlTest a u v i j phi x) = 0))
    (phi : Coordinates → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hsub : tsupport phi ⊆ U) :
    (Integrable (ordinaryCurlTest (rotatedRootReal psi u v) i j phi) ∧
      (∫ x : Coordinates, ordinaryCurlTest (rotatedRootReal psi u v) i j phi x) = 0) ∧
    (Integrable (ordinaryCurlTest (rotatedRootImag psi u v) i j phi) ∧
      (∫ x : Coordinates, ordinaryCurlTest (rotatedRootImag psi u v) i j phi x) = 0) := by
  let phic : Coordinates → ℝ := fun x => Real.cos (2*psi x)*phi x
  let phis : Coordinates → ℝ := fun x => Real.sin (2*psi x)*phi x
  have hcdata := local_multiplier_compact_test U hU (fun x => Real.cos (2*psi x))
    ((contDiffOn_const.mul hpsi).cos) phi hphi hc hsub
  have hsdata := local_multiplier_compact_test U hU (fun x => Real.sin (2*psi x))
    ((contDiffOn_const.mul hpsi).sin) phi hphi hc hsub
  have hcw := hweak phic hcdata.1 hcdata.2.1 hcdata.2.2
  have hsw := hweak phis hsdata.1 hsdata.2.1 hsdata.2.2
  have he (x : Coordinates) :
      ordinaryCurlTest (rotatedRootReal psi u v) i j phi x =
        rootRealCurlTest a u v i j phic x-rootImagCurlTest a u v i j phis x ∧
      ordinaryCurlTest (rotatedRootImag psi u v) i j phi x =
        rootRealCurlTest a u v i j phis x+rootImagCurlTest a u v i j phic x := by
    by_cases hx : x ∈ U
    · have hd := phase_product_derivatives psi phi x
        ((hpsi.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
        (hphi.differentiable (by simp) x)
      dsimp only [ordinaryCurlTest,rotatedRootReal,rotatedRootImag,rootRealCurlTest,rootImagCurlTest]
      rw [show phic = (fun y => Real.cos (2*psi y)*phi y) from rfl,
        show phis = (fun y => Real.sin (2*psi y)*phi y) from rfl,
        (hd (direction i)).1,(hd (direction j)).1,
        (hd (direction i)).2,(hd (direction j)).2,hgrad x hx i,hgrad x hx j]
      constructor <;> ring
    · have hn : x ∉ tsupport phi := fun h => hx (hsub h)
      have hnc : x ∉ tsupport phic := fun h => hx (hcdata.2.2 h)
      have hns : x ∉ tsupport phis := fun h => hx (hsdata.2.2 h)
      simp only [ordinaryCurlTest,rootRealCurlTest,rootImagCurlTest,
        fderiv_of_notMem_tsupport ℝ hn,fderiv_of_notMem_tsupport ℝ hnc,
        fderiv_of_notMem_tsupport ℝ hns,ContinuousLinearMap.zero_apply,
        image_eq_zero_of_notMem_tsupport hnc,image_eq_zero_of_notMem_tsupport hns,
        zero_mul,sub_zero,add_zero,and_self]
  have her : ordinaryCurlTest (rotatedRootReal psi u v) i j phi =
      fun x => rootRealCurlTest a u v i j phic x-rootImagCurlTest a u v i j phis x :=
    funext (fun x => (he x).1)
  have hei : ordinaryCurlTest (rotatedRootImag psi u v) i j phi =
      fun x => rootRealCurlTest a u v i j phis x+rootImagCurlTest a u v i j phic x :=
    funext (fun x => (he x).2)
  constructor
  · rw [her]
    exact ⟨hcw.1.1.sub hsw.2.1,by rw [integral_sub hcw.1.1 hsw.2.1,hcw.1.2,hsw.2.2,sub_self]⟩
  · rw [hei]
    exact ⟨hsw.1.1.add hcw.2.1,by rw [integral_add hsw.1.1 hcw.2.1,hsw.1.2,hcw.2.2,zero_add]⟩

#print axioms local_multiplier_compact_test
#print axioms phase_product_derivatives
#print axioms weak_root_curl_untwist
end KnotHolonomy.ContractRevision20261031.FixedWeakAbelianCurlUntwist
end
