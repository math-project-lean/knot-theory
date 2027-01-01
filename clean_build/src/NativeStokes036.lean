import DualSpan036
import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import SlidePoint036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import SurfaceJoin036
import SectionPath036
import ClassEquivalence036
import NativeChain036
import SurfaceRep036
import RawSquare036
import RawTest036
import TopPatch036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CrossInduction036
import CastTwo036
import FrameMarked036
import UnitCup036
import ChartRay036
import ExceptionalMatrix036
import RealTopCup036
import RationalAW036
import BallAngles036
import RatKronecker036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology CategoryTheory Convexity MeasureTheory
open scoped Topology Simplicial ContDiff BigOperators
namespace Knot036.Forms
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open OX07 SC24 SC22R1 SC20Actual SC22

private theorem pullback_deriv_read {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}
    (I : OX04Input N) {k : ℕ} (a : InvariantForm N k) (b : InvariantForm N (k + 1))
    (h : ∀ i z, z ∈ N.domain i →
      extDerivWithin (a.coefficient i) (N.domain i) z = b.coefficient i z)
    (m : ℕ) (s : (nativeSSet N) _⦋m⦌) (z : IF01.Coordinates m)
    (hz : z ∈ interior (IF01.coordinateSimplex m)) :
    extDerivWithin (pullbackCoefficient N I m k s a) (interior (IF01.coordinateSimplex m)) z =
      pullbackCoefficient N I m (k + 1) s b z := by
  obtain ⟨i, U, hU, hzU, f, hf, hm, he⟩ :=
    actual_native_affine_lift N m s z (interior_subset hz)
  have hlocal : pullbackCoefficient N I m k s a =ᶠ[𝓝 z] liftRead a i f := by
    filter_upwards [isOpen_interior.mem_nhds hz, hU.mem_nhds hzU] with y hy hyU
    exact pullbackCoefficient_readback N I m k s a i U hU f hf hm he
      y (interior_subset hy) hyU
  have hzD : f z ∈ N.domain i := hm hzU
  have hcoef := h i (f z) hzD
  rw [d_open (N.domain_open i) hzD] at hcoef
  have hdiff :=
    ((a.smooth i).contDiffAt ((N.domain_open i).mem_nhds hzD)).differentiableAt (by simp)
  rw [d_open isOpen_interior hz, hlocal.extDeriv_eq]
  unfold liftRead
  rw [extDeriv_pullback hdiff (hf.contDiffAt (hU.mem_nhds hzU)) (by simp), hcoef]
  exact (pullbackCoefficient_readback N I m (k + 1) s b i U hU f hf hm he
    z (interior_subset hz) hzU).symm

private theorem simplex_stokes (k : ℕ)
    (alpha : IF01.Coordinates (k + 1) → IF01.Coordinates (k + 1) [⋀^Fin k]→L[ℝ] ℂ)
    (beta : IF01.Coordinates (k + 1) → IF01.Coordinates (k + 1) [⋀^Fin (k + 1)]→L[ℝ] ℂ)
    (ha : ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex (k + 1)))
    (hb : ContDiffOn ℝ ∞ beta (IF01.coordinateSimplex (k + 1)))
    (hD : ∀ z ∈ interior (IF01.coordinateSimplex (k + 1)),
      extDerivWithin alpha (interior (IF01.coordinateSimplex (k + 1))) z = beta z) :
    IF03.boundaryIntegral k alpha = coefficientIntegral (k + 1) beta := by
  let e : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hepos (j : ℕ) : 0 < e j := by
    dsimp [e]
    positivity
  have hele (j : ℕ) : e j ≤ 1 := by
    dsimp [e]
    apply (div_le_one (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have he (j : ℕ) : e j ∈ Icc (0 : ℝ) 1 := ⟨(hepos j).le, hele j⟩
  have he0 : Tendsto e atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let v : Fin (k + 1) → IF01.Coordinates (k + 1) := Pi.basisFun ℝ (Fin (k + 1))
  have hshrink :
      (fun j => ∫ y in IF01.coordinateSimplex (k + 1),
        shrunkCoefficient (k + 1) (k + 1) beta (e j) y v) =
      (fun j => IF03.boundaryIntegral k (shrunkCoefficient (k + 1) k alpha (e j))) := by
    funext j
    obtain ⟨hOpen, hInside⟩ :=
      affine_inner_shrink_open_neighborhood (k + 1) (hepos j) (hele j)
    exact original_IF03_local_stokes k (shrunkCoefficient (k + 1) k alpha (e j))
      (shrunkCoefficient (k + 1) (k + 1) beta (e j)) _ hOpen hInside
      (shrunk_coefficient_smooth (k + 1) k alpha ha (e j))
      (fun z hz => shrunk_coefficient_D (k + 1) k alpha beta ha hD (e j) z (hInside hz))
  have hBody := SC22R1.actual_body_integral_limit (k + 1) (k + 1) beta hb v e he he0
  have hBoundary := SC22R1.actual_boundary_integral_limit k alpha ha e he he0
  rw [hshrink] at hBody
  exact tendsto_nhds_unique hBoundary hBody

theorem native_stokes {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}
    (I : OX04Input N) {k : ℕ} (a : InvariantForm N k) (b : InvariantForm N (k + 1))
    (h : ∀ i z, z ∈ N.domain i →
      extDerivWithin (a.coefficient i) (N.domain i) z = b.coefficient i z) :
    cochainD (nativeSSet N) k (integration N I k a) = integration N I (k + 1) b := by
  apply SC28ComplexPairing.cochain_ext_simplex _ (k + 1)
  intro s
  change simplexValue (nativeSSet N) (k + 1)
    (((nativeSSet N).chainComplex rationalCoeff).d (k + 1) k ≫ integration N I k a) s =
      simplexValue (nativeSSet N) (k + 1) (integration N I (k + 1) b) s
  conv_rhs => rw [integration_generator]
  rw [SC28ComplexPairing.simplexValue_boundary]
  have hs := simplex_stokes k (pullbackCoefficient N I (k + 1) k s a)
    (pullbackCoefficient N I (k + 1) (k + 1) s b)
    (pullbackCoefficient_smooth N I (k + 1) k s a)
    (pullbackCoefficient_smooth N I (k + 1) (k + 1) s b)
    (pullback_deriv_read I a b h (k + 1) s)
  rw [SC22R1.original_boundaryIntegral_eq] at hs
  refine Eq.trans ?_ hs
  apply Finset.sum_congr rfl
  intro i _
  rw [integration_generator]
  congr 1
  exact coefficientIntegral_congr k _ _ (pullbackCoefficient_face N I k k i s a)

#print axioms native_stokes
end Knot036.Forms
end
