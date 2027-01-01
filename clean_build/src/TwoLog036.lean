import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import OrdinarySlots
import TwoThom036
import BallAngles036

universe uRaw36


/-! The rank-two normal fibre and logarithm of the actual original Sigma tube. -/
noncomputable section

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold

namespace Knot036.Two

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceOpenCollarGluing
open Geometry.GP01 Geometry.GP02 Geometry.GP03
open GC02 GC03 GC04 GC05 GC06 GC07 DG01 DG01.RationalCap DG02 DG07 P040DG03
open P040Sigma
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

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

noncomputable def originalSigmaNormalNativePoint (p : (Y)) :
    C(E2, (originalSigmaExponentialPair x d n raw).W) where
  toFun v := (nativeTubeHomeomorph (originalSigmaExponentialPair x d n raw)).symm
    ((show C(E2,↥(originalSigmaTube x d n raw)) from P040SigmaModel.normalFiber (Y) e G p) v)
  continuous_toFun :=
    (nativeTubeHomeomorph (originalSigmaExponentialPair x d n raw)).symm.continuous.comp
      (P040SigmaModel.normalFiber (Y) e G p).continuous

theorem originalSigmaNormalNativePoint_val (p : (Y)) (v : E2) :
    (originalSigmaNormalNativePoint x d n raw e G p v).val.val =
    ((show C(E2,↥(originalSigmaTube x d n raw)) from P040SigmaModel.normalFiber (Y) e G p) v).val := by
  exact congrArg Subtype.val
    ((nativeTubeHomeomorph (originalSigmaExponentialPair x d n raw)).apply_symm_apply _)

noncomputable def originalSigmaNormalLogValue (p : (Y)) (v : E2) :
    TangentSpace I2 p :=
  ((originalSigmaExponentialPair x d n raw).pair (originalSigmaNormalNativePoint x d n raw e G p v)).val.snd

theorem originalSigmaNormalLog_base (p : (Y)) (v : E2) :
    ((originalSigmaExponentialPair x d n raw).pair (originalSigmaNormalNativePoint x d n raw e G p v)).val.proj = p := by
  have h := congrArg (fun a : TangentBundle I2 (Y) => a.proj)
    ((originalSigmaExponentialPair x d n raw).native_log (originalSigmaNormalNativePoint x d n raw e G p v))
  change _ = (originalSigmaNormalNativePoint x d n raw e G p v).val.val.1 at h
  rw [originalSigmaNormalNativePoint_val] at h
  exact h

theorem originalSigmaNormalLog_total (p : (Y)) (v : E2) :
    (TotalSpace.mk p (originalSigmaNormalLogValue x d n raw e G p v) : TangentBundle I2 (Y)) =
    ((originalSigmaExponentialPair x d n raw).pair (originalSigmaNormalNativePoint x d n raw e G p v)).val := by
  apply TotalSpace.ext
  · exact (originalSigmaNormalLog_base x d n raw e G p v).symm
  · exact heq_of_eq rfl

noncomputable def originalSigmaNormalLog (p : (Y)) : C(E2, TangentSpace I2 p) where
  toFun := originalSigmaNormalLogValue x d n raw e G p
  continuous_toFun := by
    apply (FiberBundle.totalSpaceMk_isInducing E2 (TangentSpace I2) p).continuous_iff.mpr
    have h := continuous_subtype_val.comp
      ((originalSigmaExponentialPair x d n raw).pair.continuous.comp
        (originalSigmaNormalNativePoint x d n raw e G p).continuous)
    exact h.congr (fun v => (originalSigmaNormalLog_total x d n raw e G p v).symm)

include ec in
theorem originalSigmaNormalLog_zero (p : (Y)) :
    originalSigmaNormalLog x d n raw e G p 0 = 0 := by
  change ((originalSigmaExponentialPair x d n raw).pair
    (originalSigmaNormalNativePoint x d n raw e G p 0)).val.snd = 0
  apply (DG03.global_zero_iff (originalSigmaExponentialPair x d n raw)
    (originalSigmaMetric x d n raw).metric_smooth
    (originalSigmaMetric x d n raw).metric_symm
    (originalSigmaMetric x d n raw).metric_pos _).mpr
  rw [originalSigmaNormalNativePoint_val]
  have he := P040SigmaModel.normalFiber_zero (Y) e ec G p
  k036_done (congrArg Prod.snd he).trans (congrArg Prod.fst he).symm

theorem originalSigmaNormalLog_avoids (p : (Y)) :
    MapsTo (originalSigmaNormalLog x d n raw e G p) ({(0:E2)}ᶜ)
      ({(0:TangentSpace I2 p)}ᶜ) := by
  intro v hv hzero
  have h := (DG03.global_zero_iff (originalSigmaExponentialPair x d n raw)
    (originalSigmaMetric x d n raw).metric_smooth
    (originalSigmaMetric x d n raw).metric_symm
    (originalSigmaMetric x d n raw).metric_pos
    (originalSigmaNormalNativePoint x d n raw e G p v)).mp hzero
  rw [originalSigmaNormalNativePoint_val] at h
  exact P040SigmaModel.normalFiber_off_zero _ _ G p hv h.symm

noncomputable def originalSigmaNormalLogPair (p : (Y)) :
    P040SigmaModel.planeModelPair ⟶
      TopPair.ofSubset (X:=TopCat.of (TangentSpace I2 p)) ({0}ᶜ) :=
  TopPair.ofSubsetMap (TopCat.ofHom (originalSigmaNormalLog x d n raw e G p))
    (originalSigmaNormalLog_avoids x d n raw e G p)

theorem originalSigmaNormalFiber_log_pair (p : (Y)) :
    P040SigmaModel.normalFiberPair (Y) e G p ≫ originalSigmaTubeToTangentPair x d n raw =
      originalSigmaNormalLogPair x d n raw e G p ≫
        TauCeti.fiberThomPairMap E2 (TangentSpace I2) p := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro v
  exact (originalSigmaNormalLog_total x d n raw e G p v).symm

theorem originalSigmaNormalFiber_class_log (p : (Y)) :
    (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
      (P040SigmaModel.normalFiberPair (Y) e G p) 2).hom
      (originalSigmaTubeThomClass x d n raw) =
    (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
      (originalSigmaNormalLogPair x d n raw e G p) 2).hom
      ((TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
        (TauCeti.fiberThomPairMap E2 (TangentSpace I2) p) 2).hom
          (originalSigmaTangentClass x d n raw)) := by
  have h := congrArg
    (fun f => TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff) f 2)
    (originalSigmaNormalFiber_log_pair x d n raw e G p)
  rw [TopPair.singularCohomologyMap_comp,TopPair.singularCohomologyMap_comp] at h
  exact ConcreteCategory.congr_hom h (originalSigmaTangentClass x d n raw)

include ec in
theorem originalSigmaNormalLog_hasFDerivAt (p : Srg)
    (L : E2 →L[ℝ] E2)
    (hγ : HasMFDerivAt 𝓘(ℝ,E2) I2
      (P040SigmaModel.normalPoint (Y) e p (G.radius p)) 0 L) :
    HasFDerivAt (originalSigmaNormalLog x d n raw e G p) L 0 := by
  let D := originalSigmaExponentialPair x d n raw
  let γ : E2 → (Srg) := P040SigmaModel.normalPoint (Y) e p (G.radius p)
  let l : C(E2, E2) := originalSigmaNormalLog x d n raw e G p
  have γ0 : γ 0 = p := congrArg Prod.snd (P040SigmaModel.normalFiber_zero (Y) e ec G p)
  have l0 : l 0 = 0 := originalSigmaNormalLog_zero x d n raw e ec G p
  obtain ⟨w,ep,hE⟩ := actual_exp_normal_derivative D
    (originalSigmaMetric x d n raw).metric_smooth
    (originalSigmaMetric x d n raw).metric_symm
    (originalSigmaMetric x d n raw).metric_pos ⟨p,mem_univ _⟩
  let eW : OpenPartialHomeomorph (Srg) (Fin 2 → ℝ) := w.chart
  let A : E2 →L[ℝ] (Fin 2 → ℝ) := mfderiv I2 𝓘(ℝ,(Fin 2 → ℝ)) eW p
  let K : (Fin 2 → ℝ) →L[ℝ] E2 := mfderiv 𝓘(ℝ,(Fin 2 → ℝ)) I2 eW.symm (eW p)
  have hA : MDifferentiableAt I2 𝓘(ℝ,Fin 2 → ℝ) eW p := (w.smooth.contMDiffAt (eW.open_source.mem_nhds ep)).mdifferentiableAt (by simp)
  have hK : MDifferentiableAt 𝓘(ℝ,Fin 2 → ℝ) I2 eW.symm (eW p) := (w.inverse.contMDiffAt (eW.open_target.mem_nhds (eW.map_source ep))).mdifferentiableAt (by simp)
  have hKA : Function.LeftInverse K A := by
    have h := mfderiv_comp p hK hA
    have eq : (eW.symm ∘ (eW : (Srg) → (Fin 2 → ℝ))) =ᶠ[𝓝 p] id :=
      eW.eventually_left_inverse ep
    rw [eq.mfderiv_eq,mfderiv_id] at h
    intro v
    exact (congrArg (fun F => F v) h).symm
  let t : E2 → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := fun v => (eW p,A (l v))
  have tc : Continuous t := continuous_const.prodMk (A.continuous.comp l.continuous)
  have t0 : t 0 = (eW p,0) := by simp only [t,l0,map_zero]
  have tchart (v : E2) : t v =
      intrinsicTangentChart w ((D.pair (originalSigmaNormalNativePoint x d n raw e G p v)).val) := by
    rw [←originalSigmaNormalLog_total]
    rfl
  let expCoord : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := fun z => (eW.prod eW) (D.exp ((intrinsicTangentChart w).symm z))
  have hcomp : expCoord ∘ t =ᶠ[𝓝 (0:E2)] (fun v => (eW p,eW (γ v))) := by
    filter_upwards [] with v
    change expCoord (t v) = _
    dsimp only [expCoord]
    rw [tchart]
    have hs : (D.pair (originalSigmaNormalNativePoint x d n raw e G p v)).val ∈
        (intrinsicTangentChart w).source := by
      have hp : (D.pair (originalSigmaNormalNativePoint x d n raw e G p v)).val.proj ∈ eW.source := by
        rw [originalSigmaNormalLog_base]
        exact ep
      simpa [intrinsicTangentChart] using hp
    rw [(intrinsicTangentChart w).left_inv hs,D.exp_eq,D.pair.symm_apply_apply,
      originalSigmaNormalNativePoint_val]
    rfl
  have hcoord : HasFDerivAt (fun v => eW (γ v)) (A.comp L) 0 := by
    have hh : HasMFDerivAt I2 𝓘(ℝ,(Fin 2 → ℝ)) eW (γ 0) A := by
      rw [γ0]
      exact hA.hasMFDerivAt
    exact (hh.comp 0 hγ).hasFDerivAt
  have hboth : HasFDerivAt (fun v => (eW p,eW (γ v)))
      ((0:E2 →L[ℝ] (Fin 2 → ℝ)).prod (A.comp L)) 0 :=
    (hasFDerivAt_const (eW p) (0:E2)).prodMk hcoord
  have hE' : HasFDerivAt expCoord (diagonalLinear 2).toContinuousLinearMap (t 0) := by
    rw [t0]
    exact hE
  have ht := HasFDerivAt.of_comp_of_leftInverse
    (f'symm := (diagonalLinear 2).symm.toContinuousLinearMap) tc.continuousAt hE' hboth hcomp (diagonalLinear 2).symm_apply_apply
  have hsnd := (hasFDerivAt_snd (𝕜:=ℝ)).comp 0 ht
  have hsnd' : HasFDerivAt (fun v => A (l v)) (A.comp L) 0 := by
    have heq : (ContinuousLinearMap.snd ℝ ((Fin 2 → ℝ)) ((Fin 2 → ℝ))).comp
        ((diagonalLinear 2).symm.toContinuousLinearMap.comp
          ((0:E2 →L[ℝ] (Fin 2 → ℝ)).prod (A.comp L))) = A.comp L := by
      apply ContinuousLinearMap.ext
      intro v
      change A (L v) - 0 = A (L v)
      simp
    rw [heq] at hsnd
    exact hsnd
  exact HasFDerivAt.of_comp_of_isEmbedding l.continuous.continuousAt A.hasFDerivAt
    (Topology.IsEmbedding.of_leftInverse hKA K.continuous A.continuous) hsnd' Filter.EventuallyEq.rfl

#print axioms originalSigmaNormalNativePoint
#print axioms originalSigmaNormalNativePoint_val
#print axioms originalSigmaNormalLogValue
#print axioms originalSigmaNormalLog_base
#print axioms originalSigmaNormalLog_total
#print axioms originalSigmaNormalLog
#print axioms originalSigmaNormalLog_zero
#print axioms originalSigmaNormalLog_avoids
#print axioms originalSigmaNormalLogPair
#print axioms originalSigmaNormalFiber_log_pair
#print axioms originalSigmaNormalFiber_class_log
#print axioms originalSigmaNormalLog_hasFDerivAt

end Knot036.Two

end
