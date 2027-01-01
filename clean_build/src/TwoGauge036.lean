import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import TwoLinear036
import ClosedCoreDiagonal
import TwoLog036

universe uRaw36


noncomputable section

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold

namespace Knot036.Two

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP01 Geometry.GP02 Geometry.GP03
open DG01 DG01.RationalCap DG07
open P040Sigma P040SigmaModel

attribute [local instance] GP031045V2.quotientTopology


variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local instance : NormedAddCommGroup (PD04.V 2) := inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 2)))
local instance : InnerProductSpace ℝ (PD04.V 2) := inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 2)))
local instance : NormedSpace ℝ (PD04.V 2) := inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin 2)))
local instance : FiniteDimensional ℝ (PD04.V 2) := inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
local instance : CompleteSpace (PD04.V 2) := inferInstanceAs (CompleteSpace (EuclideanSpace ℝ (Fin 2)))
local notation "Srg" => Geometry.GP03.OriginalSigma x d raw.completion
local notation "SgT" => ↥(P040Sigma.sigmaTop x d n raw)
local instance : TopologicalSpace (Srg) :=
  inferInstanceAs (TopologicalSpace ↥(Geometry.GP03.quotientPhysicalDivisor x d raw.completion))
local instance : ChartedSpace (PD04.V 2) (Srg) := Geometry.GP03.originalSigmaChartedSpace x d raw.completion
local instance : IsManifold 𝓘(ℝ,PD04.V 2) ∞ (Srg) :=
  Geometry.GP03.originalSigmaIsManifold x d raw.completion (actualGP01 x d n raw)
local instance : CompactSpace (Srg) := Geometry.GP03.originalSigma_compact x d raw.completion
local instance : T2Space (Srg) := Geometry.GP03.originalSigmaHausdorff x d raw.completion
local instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (SgT) :=
  Geometry.GP03.originalSigmaChartedSpace x d raw.completion
local instance : IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) ∞ (SgT) :=
  Geometry.GP03.originalSigmaIsManifold x d raw.completion (actualGP01 x d n raw)
local instance : CompactSpace (SgT) := Geometry.GP03.originalSigma_compact x d raw.completion
local instance : T2Space (SgT) := Geometry.GP03.originalSigmaHausdorff x d raw.completion



local notation "E2" => (EuclideanSpace ℝ (Fin 2))
local notation "I2" => 𝓘(ℝ,E2)
local notation "Y" => P040Sigma.sigmaTop x d n raw
local instance : ChartedSpace E2 (Srg) := originalSigmaChartedSpace x d raw.completion
local instance : IsManifold I2 ∞ (Srg) := originalSigmaIsManifold x d raw.completion (actualGP01 x d n raw)
local instance : IsManifold I2 1 (Srg) := (show IsManifold I2 ∞ (Srg) from inferInstance).of_le (by simp)
local instance : IsManifold I2 1 (SgT) := (show IsManifold I2 ∞ (SgT) from inferInstance).of_le (by simp)

local instance : TopologicalSpace (PD04.V 2) := inferInstanceAs (TopologicalSpace E2)
local instance : IsManifold 𝓘(ℝ,PD04.V 2) 1 (Srg) :=
  (show IsManifold 𝓘(ℝ,PD04.V 2) ∞ (Srg) from inferInstance).of_le (by simp)
local instance : TopologicalSpace ↥(originalSigmaExponentialPair x d n raw).V :=
  inferInstanceAs (TopologicalSpace ↥(show Set (TangentBundle I2 (Srg)) from (originalSigmaExponentialPair x d n raw).V))

local instance : TopologicalSpace (TangentBundle 𝓘(ℝ,PD04.V 2) (Srg)) :=
  inferInstanceAs (TopologicalSpace (TangentBundle I2 (Srg)))
local instance : ChartedSpace E2 (PD04.V 2) := inferInstanceAs (ChartedSpace E2 E2)
local instance (v : Srg) : Zero (TangentSpace 𝓘(ℝ,PD04.V 2) v) := inferInstanceAs (Zero E2)
variable (e : P040Sigma.sigmaTop x d n raw →
  OpenPartialHomeomorph (P040Sigma.sigmaTop x d n raw) (PD04.V 2))
variable (ec : ∀ p : P040Sigma.sigmaTop x d n raw, p ∈ (e p).source)
variable (G : P040SigmaModel.NormalFiberGeometry
  (P040Sigma.sigmaTop x d n raw) e (P040Sigma.originalSigmaTube x d n raw))

include ec in
theorem originalSigmaNormalPoint_hasMFDerivAt (p : (Y)) (L : E2 ≃L[ℝ] E2)
    (hL : HasMFDerivAt 𝓘(ℝ,E2) I2 (e p).symm (e p p) L.toContinuousLinearMap) :
    HasMFDerivAt 𝓘(ℝ,E2) I2
      (P040SigmaModel.normalPoint (Y) e p (G.radius p)) 0
      (L.toContinuousLinearMap.comp (G.radius p • ContinuousLinearMap.id ℝ E2)) := by
  let c : E2 → E2 := P040SigmaModel.normalCoordinate (Y) e p (G.radius p)
  have c0 : c 0 = e p p := by
    have hε : (show E2 → E2 from P040SigmaModel.clamped2.toFun) 0 = (0:E2) := by
      k036_done (P040SigmaModel.clamped2_eq_zero_iff 0).mpr rfl
    let u : E2 := e p p
    change u + G.radius p • (show E2 → E2 from P040SigmaModel.clamped2.toFun) 0 = u
    rw [hε, smul_zero, add_zero]
  have hEq : (show E2 → E2 from P040SigmaModel.clamped2.toFun) =ᶠ[𝓝 (0 : E2)] id := by
    first
    | exact P040SigmaModel.clamped2_eventually_id
    | exact P040SigmaModel.clamped2_eventually_id.symm
  have hClamp : HasFDerivAt (show E2 → E2 from P040SigmaModel.clamped2.toFun)
      (ContinuousLinearMap.id ℝ E2) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : E2)).congr_of_eventuallyEq hEq
  have hc : HasFDerivAt c (G.radius p • ContinuousLinearMap.id ℝ E2) 0 :=
    (hClamp.const_smul (G.radius p)).const_add (e p p)
  have hh : HasMFDerivAt 𝓘(ℝ,E2) I2 (e p).symm (c 0) L.toContinuousLinearMap := by
    rw [c0]
    exact hL
  exact hh.comp 0 hc.hasMFDerivAt

noncomputable def originalSigmaCorrectedNormalLog (p : (Y)) (L : E2 ≃L[ℝ] E2) : C(E2,E2) where
  toFun v := L.symm (originalSigmaNormalLog x d n raw e G p v)
  continuous_toFun := L.symm.continuous.comp (originalSigmaNormalLog x d n raw e G p).continuous

include ec in
theorem originalSigmaCorrectedNormalLog_zero (p : (Y)) (L : E2 ≃L[ℝ] E2) :
    originalSigmaCorrectedNormalLog x d n raw e G p L 0 = 0 := by
  change L.symm (originalSigmaNormalLog x d n raw e G p 0) = 0
  rw [originalSigmaNormalLog_zero x d n raw e ec G p, map_zero]

theorem originalSigmaCorrectedNormalLog_avoids (p : (Y)) (L : E2 ≃L[ℝ] E2) :
    MapsTo (originalSigmaCorrectedNormalLog x d n raw e G p L)
      ({(0 : E2)}ᶜ) ({(0 : E2)}ᶜ) := by
  intro v hv hf
  apply originalSigmaNormalLog_avoids x d n raw e G p hv
  exact L.symm.injective (hf.trans (map_zero _).symm)

noncomputable def originalSigmaCorrectedNormalLogPair (p : (Y)) (L : E2 ≃L[ℝ] E2) :
    P040SigmaModel.planeModelPair ⟶ P040SigmaModel.planeModelPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (originalSigmaCorrectedNormalLog x d n raw e G p L))
    (originalSigmaCorrectedNormalLog_avoids x d n raw e G p L)

include ec in
theorem originalSigmaCorrectedNormalLogPair_cohomology (p : (Y)) (L : E2 ≃L[ℝ] E2)
    (hL : HasMFDerivAt 𝓘(ℝ,E2) I2 (e p).symm (e p p) L.toContinuousLinearMap) :
    TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
      (originalSigmaCorrectedNormalLogPair x d n raw e G p L) 2 = 𝟙 _ := by
  let A : E2 →L[ℝ] E2 := G.radius p • ContinuousLinearMap.id ℝ E2
  have hApos : 0 < A.det := by
    change 0 < LinearMap.det (G.radius p • (ContinuousLinearMap.id ℝ E2).toLinearMap)
    rw [LinearMap.det_smul]
    simpa using pow_pos (G.radius_pos p) (Module.finrank ℝ E2)
  let A' : E2 ≃L[ℝ] E2 := A.toContinuousLinearEquivOfDetNeZero (ne_of_gt hApos)
  have hA' : A'.toContinuousLinearMap = A :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero A (ne_of_gt hApos)
  have hγ := originalSigmaNormalPoint_hasMFDerivAt x d n raw e ec G p L hL
  have hl := originalSigmaNormalLog_hasFDerivAt x d n raw e ec G p
    (L.toContinuousLinearMap.comp A) hγ
  have hd : HasFDerivAt (originalSigmaCorrectedNormalLog x d n raw e G p L)
      A'.toContinuousLinearMap 0 := by
    have h : HasFDerivAt (fun v : E2 => L.symm (originalSigmaNormalLog x d n raw e G p v))
        (L.symm.toContinuousLinearMap.comp (L.toContinuousLinearMap.comp A)) (0 : E2) :=
      HasFDerivAt.comp (𝕜 := ℝ) (E := E2) (F := E2) (G := E2) (0 : E2)
        L.symm.toContinuousLinearMap.hasFDerivAt hl
    have heq : L.symm.toContinuousLinearMap.comp (L.toContinuousLinearMap.comp A) = A := by
      apply ContinuousLinearMap.ext
      intro v
      exact L.symm_apply_apply (A v)
    rw [heq, ← hA'] at h
    exact h
  exact (Knot036.Two.rationalCohomologyMap_eq_derivative
    (originalSigmaCorrectedNormalLog x d n raw e G p L) A'
    (originalSigmaCorrectedNormalLog_zero x d n raw e ec G p L) hd
    (originalSigmaCorrectedNormalLog_avoids x d n raw e G p L) 2).trans
      (SourcePositiveLinearCohomology.positive_equiv_relativeCohomology _
        (by simpa [hA'] using hApos) 2)

theorem originalSigmaNormalLog_corrected_pair (p : (Y)) (L : E2 ≃L[ℝ] E2) :
    originalSigmaNormalLogPair x d n raw e G p ≫ L.symm.complZeroPairIso.hom =
      originalSigmaCorrectedNormalLogPair x d n raw e G p L := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro v
  rfl

include ec in
theorem originalSigmaNormalFiber_class_of_positiveChart (p : (Y)) (L : E2 ≃L[ℝ] E2)
    (hL : HasMFDerivAt 𝓘(ℝ,E2) I2 (e p).symm (e p p) L.toContinuousLinearMap)
    (positive : 0 < (P040Sigma.originalSigmaOrientation x d n raw).topForm p
      (fun i => L (EuclideanSpace.basisFun (Fin 2) ℝ i))) :
    (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
      (P040SigmaModel.normalFiberPair (Y) e G p) 2).hom
        (originalSigmaTubeThomClass x d n raw) = P040SigmaModel.planeNormalizedClass := by
  rw [originalSigmaNormalFiber_class_log]
  rw [originalSigmaTangentClass_positive_coordinates x d n raw p L positive]
  have h := congrArg
    (fun f => TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff) f 2)
    (originalSigmaNormalLog_corrected_pair x d n raw e G p L)
  rw [TopPair.singularCohomologyMap_comp,
    originalSigmaCorrectedNormalLogPair_cohomology x d n raw e ec G p L hL] at h
  exact ConcreteCategory.congr_hom h P040SigmaModel.planeNormalizedClass

#print axioms originalSigmaNormalPoint_hasMFDerivAt
#print axioms originalSigmaCorrectedNormalLog
#print axioms originalSigmaCorrectedNormalLog_zero
#print axioms originalSigmaCorrectedNormalLog_avoids
#print axioms originalSigmaCorrectedNormalLogPair
#print axioms originalSigmaCorrectedNormalLogPair_cohomology
#print axioms originalSigmaNormalLog_corrected_pair
#print axioms originalSigmaNormalFiber_class_of_positiveChart

end Knot036.Two
end
