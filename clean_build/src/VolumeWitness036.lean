import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import SlidePoint036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import SurfaceJoin036
import TwoLinear036
import SectionPath036
import ClassEquivalence036
import PointSplit036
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
import UnitCup036
import ChartRay036
import BallAngles036

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff Matrix BigOperators
namespace Knot036.Box
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open KnotHolonomy.ContractRevision20261109 SourcePositiveMetricGram SourceMetricDensityPullback
open DifferentialGeometry.Topology
open scoped Manifold

private theorem det_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set X) (A : X → Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ j k, ContDiffOn ℝ ∞ (fun x => A x j k) U) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  have hProduct (s : Finset (Fin 4)) :
      ContDiffOn ℝ ∞ (fun x => ∏ j ∈ s, A x (σ j) j) U := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : X => (1 : ℝ)) U)
    | insert j s hj ih =>
        simp only [Finset.prod_insert hj]
        exact (h (σ j) j).mul ih
  exact contDiffOn_const.mul (hProduct Finset.univ)

private def det_form {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (b : Module.Basis (Fin 4) ℝ X) : X [⋀^Fin 4]→L[ℝ] ℝ := by
  have hContinuous : Continuous (b.det : (Fin 4 → X) → ℝ) := by
    have hEntry (j k : Fin 4) :
        ContDiffOn ℝ ∞ (fun w : Fin 4 → X => b.toMatrix w j k) univ := by
      let c : X →L[ℝ] ℝ := (b.coord j).toContinuousLinearMap
      exact (c.contDiff.comp (contDiff_apply ℝ X k)).contDiffOn
    have hDet := det_smooth univ b.toMatrix hEntry
    change Continuous (fun w : Fin 4 → X => b.det w)
    simp only [Module.Basis.det_apply]
    exact continuousOn_univ.mp hDet.continuousOn
  refine ⟨⟨b.det.toMultilinearMap, hContinuous⟩, ?_⟩
  intro w j k hw hjk
  exact b.det.map_eq_zero_of_eq w hw hjk

private def complex_det_form {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (b : Module.Basis (Fin 4) ℝ X) : X [⋀^Fin 4]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap (det_form b)

private theorem weighted_det_pullback {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (b : Module.Basis (Fin 4) ℝ X)
    (A C : X →L[ℝ] X →L[ℝ] ℝ) (T : X →L[ℝ] X)
    (hT : 0 < T.toLinearMap.det) (hCov : ∀ v w, C (T v) (T w) = A v w) :
    (metricDensity b C • complex_det_form b).compContinuousLinearMap T =
      metricDensity b A • complex_det_form b := by
  have hPull : metricLinearPullback T C = A :=
    ContinuousLinearMap.ext (fun v => ContinuousLinearMap.ext (hCov v))
  have hMat : metricBasisMatrix b T = LinearMap.toMatrix b b T.toLinearMap := by
    ext j k
    rw [LinearMap.toMatrix_apply] <;> rfl
  have hDensity := metricDensity_linearPullback b T C
  rw [hPull, hMat, LinearMap.det_toMatrix, abs_of_pos hT] at hDensity
  apply ContinuousAlternatingMap.ext
  intro w
  change metricDensity b C • Complex.ofRealCLM (b.det (T ∘ w)) =
    metricDensity b A • Complex.ofRealCLM (b.det w)
  have hDet : b.det (T ∘ w) = T.toLinearMap.det * b.det w :=
    b.det_comp T.toLinearMap w
  calc
    _ = Complex.ofRealCLM (metricDensity b C * b.det (T ∘ w)) :=
      (Complex.ofRealCLM.map_smul (metricDensity b C) (b.det (T ∘ w))).symm
    _ = Complex.ofRealCLM (metricDensity b A * b.det w) := by
      apply congrArg (fun t : ℝ => Complex.ofRealCLM t)
      rw [hDet, hDensity]
      ring
    _ = _ := Complex.ofRealCLM.map_smul (metricDensity b A) (b.det w)

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}

private theorem density_smooth (b : Module.Basis (Fin 4) ℝ N.Model)
    (G : NativeMetricData N) (i : N.Chart) :
    ContDiffOn ℝ ∞ (fun z => metricDensity b (G.tensor i z)) (N.domain i) := by
  have hGram (j k : Fin 4) :
      ContDiffOn ℝ ∞ (fun z => metricGram b (G.tensor i z) j k) (N.domain i) :=
    ((G.smooth i).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hDet := det_smooth (N.domain i) (fun z => metricGram b (G.tensor i z)) hGram
  exact hDet.sqrt (fun z hz =>
    (metricGram_det_pos b (G.tensor i z) (G.symmetric i z hz) (G.positive i z hz)).ne')

theorem volume_witness (B : NativeAtlasLaws N) (E : E4 ≃L[ℝ] N.Model) (G : NativeMetricData N) :
    ∃ v : InvariantForm N 4, ∀ i z, z ∈ N.domain i → 0 < value (N := N) E v i z := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let b := e.map E.toLinearEquiv
  let f (i : N.Chart) (z : N.Model) := metricDensity b (G.tensor i z) • complex_det_form b
  have hSmooth (i : N.Chart) : ContDiffOn ℝ ∞ (f i) (N.domain i) :=
    (density_smooth b G i).smul contDiffOn_const
  let v : InvariantForm N 4 := .mk f hSmooth
    (fun i k z hz => weighted_det_pullback b (G.tensor i z) (G.tensor i (N.deck i k z))
      (N.deckDerivative i k z).toContinuousLinearMap (B.deck_orientation i k z hz)
      (G.deck_covariant i k z hz))
    (fun a z hz => weighted_det_pullback b (G.tensor (N.sourceChart a) z)
      (G.tensor (N.targetChart a) (N.arrow a z)) (N.derivative a z).toContinuousLinearMap
      (B.arrow_orientation a z hz) (G.arrow_covariant a z hz))
  have hBasis : (fun j => E (SC25.coordinatesToE4 ((Pi.basisFun ℝ (Fin 4)) j))) = ⇑b := by
    funext j
    rw [SC25.coordinatesToE4_basis]
    change E (SC09.filledFrame j) = (e.map E.toLinearEquiv) j
    rw [Module.Basis.map_apply]
    simp only [e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, SC09.filledFrame] <;> rfl
  refine ⟨v, ?_⟩
  intro i z hz
  change 0 < Complex.reCLM (metricDensity b (G.tensor i z) • Complex.ofRealCLM
    (b.det (fun j => E (SC25.coordinatesToE4 ((Pi.basisFun ℝ (Fin 4)) j)))))
  rw [hBasis, Module.Basis.det_self, map_smul]
  have hPos : 0 < metricDensity b (G.tensor i z) :=
    Real.sqrt_pos.mpr (metricGram_det_pos b (G.tensor i z)
      (G.symmetric i z hz) (G.positive i z hz))
  simpa only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re, smul_eq_mul,
    mul_one] using hPos

#print axioms volume_witness

end Knot036.Box
end
