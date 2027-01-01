import RotatedSector
import PhysicalIndexBalance

noncomputable section
namespace Knot036.Gaussian
open Real MeasureTheory
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261109
open SourceCliffordTrace SourceIdentityHeatCurvature SourceActualDeckCharacter
open SourceActualDeckCurvature SourceAdjointTrace SourceFiniteFourier SourceHeatFourierBridge
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open SourceEndpointContracts (SourceWorkingDisk)
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open P044NativeSurface

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
set_option maxRecDepth 9900
set_option linter.unusedSectionVars false
universe u

theorem map_trace_real {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).trace = (M.trace : ℂ) := by
  simp [Matrix.trace]

theorem map_trace_mul_real {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℝ) :
    (M.map Complex.ofReal * N.map Complex.ofReal).trace = ((M*N).trace : ℂ) := by
  rw [← map_trace_real]
  have h : (M*N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [h]

theorem read_deckAngle (n k : ℕ) :
    SourceActualDeckCharacter.angle n (k : ℤ) = deckAngle n k := by
  simp [SourceActualDeckCharacter.angle, deckAngle]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)
  (s p : Completion.Surface d.disk)
  (hp : Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target)
  (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (ell : ℕ)
  (hcomp : (n : ℝ) * (x.omega : ℝ) = (ell : ℝ))

local notation "L" => nativeIsotropyRealMatrix S.bundle (S.atlas.charts s)
local notation "F₀" => adjointMatrix (nativeHilbertEquiv (surfaceCoefficient x d n S hS s p v))
local notation "z₀" => nativeOriginalSurfaceCurvature x d n S hS p v

include hcomp in
theorem chart_ell : (S.atlas.charts s).ell = ell := by
  have h := (S.atlas.charts s).original_cover_integrality
  exact Nat.cast_injective (R := ℝ) (h.symm.trans hcomp)

include hcomp in
theorem actual_deck_trace (k : ℕ) :
    (L k).trace - (Fintype.card (Fin 3) : ℝ) = 2 * cos (↑(2 * ell : ℕ) * deckAngle n k) - 2 := by
  have h := actual_virtual_character S.bundle (S.atlas.charts s) (k : ℤ)
  rw [nativeIsotropyComplex, map_trace_real, virtualCharacter_eq,read_deckAngle,
    chart_ell x d n S s ell hcomp] at h
  have hr := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, zero_mul, sub_zero] at hr
  rw [Fintype.card_fin, Nat.cast_ofNat]
  linarith only [hr]

include hp hcomp in
theorem actual_deck_curvature (k : ℕ) :
    Matrix.trace ((L k) * (F₀)) =
      8 * π * sin (↑(2 * ell : ℕ) * deckAngle n k) * ((z₀).im / (2*π)) := by
  have h := surface_root_character x d n S hS s p hp v (k : ℤ)
  rw [nativeIsotropyComplex,adjointComplex,map_trace_mul_real,virtualCurvatureCharacter_eq,
    read_deckAngle,chart_ell x d n S s ell hcomp] at h
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat] at hr
  rw [hr]
  field_simp [Real.pi_ne_zero]
  <;> ring

include hp hcomp in
theorem actual_rotated_sector (k : ℕ) (hn : 0 < n) (hk : k ∈ nonIdentity n)
    (R : CurvatureArray) (Z : Matrix (Fin 3) (Fin 3) ℝ)
    (F : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ)
    (hF : F 0 = (F₀)) (hsym : ∀ i j, R i j = R j i) (hB : R 0 3 + R 1 4 + R 2 5 = 0)
    (tx ny : ℝ) (hx : R 0 0 = -2 * π * tx) (hy : R 0 3 = -2 * π * ny) :
    (∫ z, normalTerm (deckAngle n k)
      (spinTerm R (cos (deckAngle n k)) (sin (deckAngle n k)) (L k) F)
      (triangleTerm R (cos (deckAngle n k)) (sin (deckAngle n k)) (L k) Z) z) =
      sectorDensity (2 * ell) (deckAngle n k) tx ny ((z₀).im / (2*π)) := by
  refine rotated_sector _ _ _ _ _ (deckAngle_half_sin_ne_zero hn hk) R (L k) Z F hsym hB
    hx hy (actual_deck_trace x d n S s ell hcomp k) ?_
  rw [hF]
  exact actual_deck_curvature x d n S hS s p hp v ell hcomp k

#print axioms chart_ell
#print axioms actual_deck_trace
#print axioms actual_deck_curvature
#print axioms actual_rotated_sector
end Knot036.Gaussian
end
