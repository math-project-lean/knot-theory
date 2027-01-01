import P030OutgoingActualTensorSlots
import KnotHolonomy.ContractRevision20261111.SourceActualOrdinaryCapHodge001

/-! The exact historical ordinary outgoing point and both tangent
slots of its same-witness metric; validation is recorded separately.
No negative-Hodge algebra, no assumption of a norm on the raw quotient. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff Matrix BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext P026GG29Ordinary P026Hodge
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapDivisor001
open SourceActualCapOrdinaryMetric001 SourceActualCapProjectionMetric001
open SourceActualTwoCapPieceDiffeomorph001
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMetricMeasure013 SourceActualCapSelectedOverlapHodge001
open SourceActualOrdinaryCapHodge001
open ASDNormalConventions ASDCharacteristicNumbers

attribute [local instance]
  KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas.actualBallChartedSpace

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)

local instance p030OutgoingOldSamePointMetricInst1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p030OutgoingOldSamePointMetricInst2 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p030OutgoingOldSamePointMetricInst3 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

/-- Literal identity of the two old ambient functions, before taking their
derivative. The ordinary argument is not a model vector or a cap axis point. -/
theorem outgoingOldOrdinaryAmbientFunction :
    (fun p : outgoingComplementOpen x d => p.val.val) =
      (fun c : ClosedBall4 => c.val) ∘ actualOutgoingClosedBallPoint x d := by
  funext p
  rfl

section SameMetric
variable (Q : C0 x d n S hn anchor)
  (σ : Measure (CapFilledCarrier x d n)) (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
  (V : TopologicalSpace.Opens ClosedBall4)
  (phys : ActualOutgoingPhysicalTuple x d n S hn anchor Q.g σ Q.nu W V)
  (p : outgoingComplementOpen x d)

/-- True old metric at the very same regular cap point, in the ambient
slots of the same CP033 model. Its tensor is the historical selected
ordinary smooth metric, not a definition generated from the new Hodge. -/
theorem outgoingOldSamePointMetric_ambient_slots
    (T : E4 ≃L[ℝ] E4)
    (hT : T.toContinuousLinearMap = mfderiv (𝓡∂ 4) (𝓡 4)
      (fun c : ClosedBall4 => c.val) (actualOutgoingClosedBallPoint x d p))
    (v w : TangentSpace (𝓡 4) p) :
    let B := capDownstairsMetric x d n hn Q.g (actualOutgoingClosedBallPoint x d p)
    let M := B.bilinearComp T.symm.toContinuousLinearMap T.symm.toContinuousLinearMap
    (sameWitnessOutgoingMetric x d n S hn anchor Q.g σ Q.nu W V phys).tensor p v w =
      M (actualOutgoingOrdinaryAmbientDerivative x d p v)
        (actualOutgoingOrdinaryAmbientDerivative x d p w) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let b := actualOutgoingClosedBallPoint x d p
  let K : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡∂ 4) (actualOutgoingClosedBallPoint x d) p
  let E := actualOutgoingOrdinaryAmbientDerivative x d p
  let B := capDownstairsMetric x d n hn Q.g b
  have hValSmooth : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (fun c : ClosedBall4 => c.val) :=
    KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothInclusion.actualBallSubtype_contMDiff
  have hOuter : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (fun c : ClosedBall4 => c.val) b :=
    hValSmooth.contMDiffAt.mdifferentiableAt (by simp)
  have hInner : MDifferentiableAt (𝓡 4) (𝓡∂ 4) (actualOutgoingClosedBallPoint x d) p :=
    (actualOutgoingClosedBallPoint_smooth x d).contMDiffAt.mdifferentiableAt (by simp)
  have hE : E.toContinuousLinearMap = T.toContinuousLinearMap.comp K := by
    calc
      E.toContinuousLinearMap =
        mfderiv (𝓡 4) (𝓡 4) (fun r : outgoingComplementOpen x d => r.val.val) p :=
          actualOutgoingOrdinaryAmbientDerivative_coe x d p
      _ = (mfderiv (𝓡∂ 4) (𝓡 4) (fun c : ClosedBall4 => c.val) b).comp K := by
        rw [outgoingOldOrdinaryAmbientFunction x d]
        exact mfderiv_comp p hOuter hInner
      _ = T.toContinuousLinearMap.comp K :=
        congrArg (fun L : E4 →L[ℝ] E4 => L.comp K) hT.symm
  have hK (a : TangentSpace (𝓡 4) p) : T.symm (E a) = K a := by
    have ha : E a = T (K a) :=
      congrArg (fun f : E4 →L[ℝ] E4 => f a) hE
    rw [ha, ContinuousLinearEquiv.symm_apply_apply]
  change actualOutgoingMetricTensor x d n hn Q.g p v w =
    B (T.symm (E v)) (T.symm (E w))
  rw [hK v, hK w]
  exact actualOutgoingMetricTensor_apply x d n hn Q.g p v w
end SameMetric

section SamePatch
variable (Q : C0 x d n S hn anchor)
  (P : Patch Q.D7) (q : actual962FullPiece x d n)
  (hq : Q.D7.charts.finite.index P.index = .inl q)
  (z : E4) (hzP : z ∈ P.map.source)

include hq hzP

/-- Lift the exact existing CP034 posting through the true old inclusion.
Regularity of its derivative follows from the inverse of the actual piece
partial diffeomorphism, not from differentiability of the raw set quotient. -/
theorem outgoingPostedOldSamePointGerm :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ l : E4 → outgoingComplementOpen x d,
      let p := l z
      let E := actualOutgoingOrdinaryAmbientDerivative x d p
      let K := mfderiv (𝓡 4) (𝓡 4) l z
      (P.map : E4 → ActualTwoCapComplement x d S.completion) =ᶠ[𝓝 z]
        outgoingComplementInclusion x d S.completion ∘ l ∧
      ((fun t => (actualOutgoingClosedBallPoint x d (l t)).val) =ᶠ[𝓝 z]
        outgoingCapAmbient x d n S hn q) ∧
      MDifferentiableAt (𝓡 4) (𝓡 4) l z ∧
      fderiv ℝ (outgoingCapAmbient x d n S hn q) z = E.toContinuousLinearMap.comp K := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let pMap : E4 → ActualTwoCapComplement x d S.completion := P.map
  let y := P.map z
  obtain ⟨l, hI, hOldX⟩ :=
    outgoingPostedCoordinates_original_germ x d n S hn anchor Q P q hq z hzP
  let p := l z
  let C := outgoingPieceDiffeomorph x d S.completion p
  have hC (p' : outgoingComplementOpen x d) : C p' =
      outgoingComplementInclusion x d S.completion p' :=
    outgoingPieceDiffeomorph_apply x d S.completion p p'
  have hpy : y = C p := (hI.self_of_nhds).trans (hC p).symm
  have hy : y ∈ C.target := hpy.symm ▸
    C.map_source (outgoingPieceDiffeomorph_mem_source x d S.completion p p)
  have hl' : (C.symm ∘ pMap) =ᶠ[𝓝 z] l := by
    filter_upwards [hI] with t ht
    change C.symm (P.map t) = l t
    have htC : P.map t = C (l t) := ht.trans (hC (l t)).symm
    exact (congrArg (fun y => C.symm y) htC).trans <|
      C.left_inv (outgoingPieceDiffeomorph_mem_source x d S.completion p (l t))
  have hP : MDifferentiableAt (𝓡 4) (𝓡 4) pMap z :=
    (P.map.contMDiffOn_toFun.contMDiffAt (P.map.open_source.mem_nhds hzP)).mdifferentiableAt (by simp)
  have hInv : MDifferentiableAt (𝓡 4) (𝓡 4) C.symm y :=
    (C.contMDiffOn_invFun.contMDiffAt (C.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt (𝓡 4) (𝓡 4) l z :=
    (hInv.comp z hP).congr_of_eventuallyEq hl'.symm
  have hVal : (fun t => (actualOutgoingClosedBallPoint x d (l t)).val) =ᶠ[𝓝 z]
      outgoingCapAmbient x d n S hn q := by
    filter_upwards [hOldX.comp_tendsto hP.continuousAt.tendsto,
      P.map.open_source.mem_nhds hzP] with t ht hs
    change (actualOutgoingClosedBallPoint x d (l (P.map.symm (P.map t)))).val =
      outgoingCapAmbient x d n S hn q (P.map.symm (P.map t)) at ht
    exact Eq.mp (congrArg (fun v : E4 =>
      (actualOutgoingClosedBallPoint x d (l v)).val = outgoingCapAmbient x d n S hn q v)
      (P.map.left_inv hs)) ht
  let B : outgoingComplementOpen x d → E4 := fun p' => p'.val.val
  have hB : MDifferentiableAt (𝓡 4) (𝓡 4) B p :=
    (actualOutgoingAmbientPoint_smooth x d).contMDiffAt.mdifferentiableAt (by simp)
  have hG : B ∘ l =ᶠ[𝓝 z] outgoingCapAmbient x d n S hn q := by
    rw [show B = (fun c : ClosedBall4 => c.val) ∘ actualOutgoingClosedBallPoint x d from
      outgoingOldOrdinaryAmbientFunction x d]
    exact hVal
  have hChain := (hB.hasMFDerivAt.comp z hl.hasMFDerivAt).hasFDerivAt
  letI : T2Space E4 := (inferInstance : T2Space (EuclideanSpace ℝ (Fin 4)))
  have hDeriv : fderiv ℝ (B ∘ l) z =
      (actualOutgoingOrdinaryAmbientDerivative x d p).toContinuousLinearMap.comp
        (mfderiv (𝓡 4) (𝓡 4) l z) := by
    rw [actualOutgoingOrdinaryAmbientDerivative_coe x d p]
    exact hChain.fderiv
  exact ⟨l, hI, hVal, hl, (hG.fderiv_eq (𝕜 := ℝ)).symm.trans hDeriv⟩

end SamePatch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
