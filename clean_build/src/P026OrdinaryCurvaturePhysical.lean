import P026OrdinaryCurvatureCoordinates
import P026OrdinaryGlobalFrameLaws

/-! The curvature already constructed from the original ordinary
coefficients equals the literal pullback of any curvature representing
the SAME original rank-two connection. The construction itself takes no
curvature witness and no solution as an argument. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OrdinaryCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeGlobalChartFields NativeCoverDirectionAlgebra NativeCoverCartanCalculus
open NativeCoverCoefficientCurvature NativeAdjointCartanCurvature NativeWeakCurvatureConstruction
open NativeTwoSlotAlgebra NativeAdjointCurvatureRecovery
open P026Ordinary P026Connection P026Curvature
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809

local instance physicalEndGroup : NormedAddCommGroup ModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance physicalEndSpace : NormedSpace ℝ ModelEnd := ContinuousLinearMap.toNormedSpace
local instance physicalCoeffGroup : NormedAddCommGroup (Model 4 →L[ℝ] ModelEnd) := ContinuousLinearMap.toNormedAddCommGroup
local instance physicalCoeffSpace : NormedSpace ℝ (Model 4 →L[ℝ] ModelEnd) := ContinuousLinearMap.toNormedSpace

universe u

section OriginalFrame
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

theorem actualOriginalFrame_inverse_bracket (q : Complement G) (a b : Fiber E q) :
    (actualOriginalFrame E q).symm (actualCommutator (E.Fiber q) a b) =
      actualCommutator SU2Model ((actualOriginalFrame E q).symm a)
        ((actualOriginalFrame E q).symm b) := by
  apply (actualOriginalFrame E q).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change actualCommutator (E.Fiber q) a b =
    actualOriginalFrame E q (GG28Construction.nativeBracket _ _)
  rw [actualOriginalFrame_bracket, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
end OriginalFrame

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
  (v : (retained949RegularChart x d n S q).domain)
  (Fref : ASDClosedGraph.TwoForm S.bundle)
  (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)

include hFref

/-- Same native Cartan law, same global frame, and same physical chart map. -/
theorem actualCurvature_physical_action (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T)
    (z : Model 4) (hz : z ∈ ordinarySource x d S β q v) (a b : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    coverOperatorCurvature (actualCoefficients x d S β q v) z a b
      (actualOrdinaryLift x d S q v T z) =
    actualCommutator SU2Model
      ((actualOriginalFrame S.bundle (ordinaryPoint x d S q v z)).symm
        (Fref (ordinaryPoint x d S q v z)
          ![mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z a,
            mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z b]))
      (actualOrdinaryLift x d S q v T z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let p := ordinaryPoint x d S q v z
  let Φ := actualOriginalFrame S.bundle p
  obtain ⟨X, hXs, hXgerm⟩ := exists_globalFixedChartFields (n := 4) p
  have hX (i : Fin 4) : ASDConfiguration.SmoothVectorField (X i) := hXs i
  have hXp : ∀ i, X i p = nativeFixedChartField p i p := mem_of_mem_nhds hXgerm
  let Ti (i : Fin 4) : Section S.bundle := fun r => S.nativeAdjoint.val T r (X i r)
  have hTi (i : Fin 4) : SmoothSection S.bundle S.adjoint (Ti i) :=
    originalAdjointCovariantContraction_smooth S.bundle S.adjoint S.reference S.nativeAdjoint
      T hT (X i) (hX i)
  let f := actualOrdinaryLift x d S q v T
  let g (i : Fin 4) := actualOrdinaryLift x d S q v (Ti i)
  let y := actualCoordinates x d S q v p
  let av (i : Fin 4) := gradientCoefficient y a i z
  let bv (i : Fin 4) := gradientCoefficient y b i z
  let Z (k i : Fin 4) := actualOrdinaryLift x d S q v
    (fun r => S.nativeAdjoint.val (Ti i) r (X k r)) z
  have hf : ContDiffAt ℝ ∞ f z := (actualOrdinaryLift_smooth x d S β q v T hT).contDiffAt
    ((ordinarySource x d S β q v).isOpen.mem_nhds hz)
  have hg (i : Fin 4) : ContDiffAt ℝ ∞ (g i) z :=
    (actualOrdinaryLift_smooth x d S β q v (Ti i) (hTi i)).contDiffAt
      ((ordinarySource x d S β q v).isOpen.mem_nhds hz)
  have hy : ContDiffAt ℝ ∞ y z :=
    actualCoordinates_contDiffAt x d S β q v p z hz (mem_extChartAt_source p)
  have hB : DifferentiableAt ℝ (actualCoefficients x d S β q v) z :=
    ((actualCoefficients_smooth x d S β q v).contDiffAt
      ((ordinarySource x d S β q v).isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hpull (ξ : Model 4) : coverDirection (actualCoefficients x d S β q v) f ξ =ᶠ[𝓝 z]
      (fun r => ∑ i : Fin 4, gradientCoefficient y ξ i r • g i r) :=
    actualDirection_gradient_germ x d S β q v T hT z hz X ξ hXgerm
  have hgrad := coverOperatorCurvature_of_gradient_relation
    (actualCoefficients x d S β q v) f g y z a b hf hg hy hB hpull
  have hD (i : Fin 4) (ξ : Model 4) :
      coverDirection (actualCoefficients x d S β q v) (g i) ξ z =
        ∑ k : Fin 4, gradientCoefficient y ξ k z • Z k i :=
    actualDirection_coordinate_sum x d S β q v (Ti i) (hTi i) p X z hz ξ
      (mem_extChartAt_source p) hXp
  let L : Fiber S.bundle p →L[ℝ] AdjointModel :=
    ((commutatorContinuous SU2Model).flip (Φ.symm (T p))).comp
      Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hZ (k i : Fin 4) : Z k i - Z i k = L (Fref p ![X k p, X i p]) := by
    have hn := nativeAdjointCartan_eq_actual_commutator S.bundle S.adjoint S.reference
      S.nativeAdjoint Fref hFref T hT (X k) (X i) (hX k) (hX i) p
    have hbr := globalFixedChartFields_bracket_zero p X hXgerm k i
    simp only [nativeAdjointCartan, hbr, map_zero, sub_zero] at hn
    change Φ.symm (S.nativeAdjoint.val (Ti i) p (X k p)) -
      Φ.symm (S.nativeAdjoint.val (Ti k) p (X i p)) = _
    rw [← map_sub, hn]
    change (actualOriginalFrame S.bundle p).symm (actualCommutator _ _ _) = _
    rw [actualOriginalFrame_inverse_bracket]
    rfl
  have hct (ξ : Model 4) : mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z ξ =
      ∑ i : Fin 4, gradientCoefficient y ξ i z • X i p := by
    rw [actualTangent_coordinate_sum x d S β q v p z hz ξ (mem_extChartAt_source p)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hXp i]
    rfl
  have hFsum : Fref p
      ![mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z a,
        mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z b] =
      ∑ k : Fin 4, ∑ i : Fin 4, (av k * bv i) • Fref p ![X k p, X i p] := by
    rw [hct a, hct b]
    exact twoSlot_sum (TangentSpace (𝓡 4) p) (Fiber S.bundle p)
      (Fref p).toContinuousMultilinearMap.toMultilinearMap av bv (fun i => X i p)
  calc
    coverOperatorCurvature (actualCoefficients x d S β q v) z a b (f z) =
        ∑ i : Fin 4, (bv i • (∑ k : Fin 4, av k • Z k i) -
          av i • (∑ k : Fin 4, bv k • Z k i)) := by
      rw [hgrad]
      apply Finset.sum_congr rfl
      intro i _
      rw [hD i a, hD i b]
    _ = ∑ k : Fin 4, ∑ i : Fin 4, (av k * bv i) • (Z k i - Z i k) :=
      sum_antisymmetric_reindex (W := AdjointModel) av bv Z
    _ = L (∑ k : Fin 4, ∑ i : Fin 4, (av k * bv i) • Fref p ![X k p, X i p]) := by
      simp only [map_sum, map_smul, hZ]
    _ = L (Fref p
        ![mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z a,
          mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z b]) :=
      congrArg L hFsum.symm
    _ = _ := rfl

theorem actualCurvature_physical_operator
    (z : Model 4) (hz : z ∈ ordinarySource x d S β q v) (a b : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    coverOperatorCurvature (actualCoefficients x d S β q v) z a b =
      commutatorContinuous SU2Model
        ((actualOriginalFrame S.bundle (ordinaryPoint x d S q v z)).symm
          (Fref (ordinaryPoint x d S q v z)
            ![mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z a,
              mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z b])) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply ContinuousLinearMap.ext
  intro A
  let T := originalFrameSection S.bundle (actualAmbientSection S.bundle)
    (actualAmbientSection_smooth S.bundle) A
  have hT := actualOriginalFrame_smooth S.bundle S.adjoint A
  have hval : actualOrdinaryLift x d S q v T z = A := by
    change (actualOriginalFrame S.bundle (ordinaryPoint x d S q v z)).symm
      (originalFrameSection S.bundle (actualAmbientSection S.bundle)
        (actualAmbientSection_smooth S.bundle) A (ordinaryPoint x d S q v z)) = A
    rw [actualOriginalFrame_section, LinearIsometryEquiv.symm_apply_apply]
  have h := actualCurvature_physical_action x d S β q v Fref hFref T hT z hz a b
  rw [hval] at h
  exact h

/-- The same smooth alternating R, now read in the literal original fibre
and both true physical tangent slots. -/
theorem actualCurvature_physical
    (z : Model 4) (hz : z ∈ ordinarySource x d S β q v) (w : Fin 2 → Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    actualCurvature x d S β q v z w =
      (actualOriginalFrame S.bundle (ordinaryPoint x d S q v z)).symm
        (Fref (ordinaryPoint x d S q v z)
          (fun i => mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z (w i))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  change curvatureRecovery (coverOperatorCurvature (actualCoefficients x d S β q v)
    z (w 0) (w 1)) = _
  rw [actualCurvature_physical_operator x d S β q v Fref hFref z hz (w 0) (w 1),
    curvatureRecovery_adjoint]
  congr 2
  funext i
  fin_cases i <;> rfl

#print axioms actualCurvature_physical_action
#print axioms actualCurvature_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OrdinaryCurvature
