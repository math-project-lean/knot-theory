import TE09OrientationDensity
import TE09NormalLiftAlgebra
import TE09PhysicalNormal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold IsManifold Module
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

namespace P018.TE09

section GeneralDensity
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

/-- The original ambient top form pulled back by the actual inverse-chart derivative. -/
def inverseChartTopForm (O : SmoothOrientation (n := n) M) (a : M) (u : Model n) :
    ContinuousAlternatingMap ℝ (Model n) ℝ (Fin n) :=
  (O.topForm ((extChartAt (𝓡 n) a).symm u)).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm u).comp
      (NormedSpace.fromTangentSpace u).symm.toContinuousLinearMap)

theorem inverseChartTopForm_basis (O : SmoothOrientation (n := n) M) (a : M) (u : Model n) :
    inverseChartTopForm O a u (EuclideanSpace.basisFun (Fin n) ℝ) =
      orientationDensity O a u := rfl

/-- An arbitrary block of ambient vectors transforms the original chart density by its determinant. -/
theorem inverseChart_topForm_linear_change (O : SmoothOrientation (n := n) M)
    (a : M) (u : Model n) (L : Model n →L[ℝ] Model n) :
    O.topForm ((extChartAt (𝓡 n) a).symm u)
      (fun k => mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm u
        ((NormedSpace.fromTangentSpace u).symm
          (L (EuclideanSpace.basisFun (Fin n) ℝ k)))) =
      L.det * orientationDensity O a u := by
  exact continuousAlternatingMap_on_linear_basis (inverseChartTopForm O a u)
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L

theorem inverseChart_topForm_block (O : SmoothOrientation (n := n) M)
    (a : M) (u : Model n) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] Model n) (R : Model n →L[ℝ] F) :
    O.topForm ((extChartAt (𝓡 n) a).symm u)
      (fun k => mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm u
        ((NormedSpace.fromTangentSpace u).symm
          (B (R (EuclideanSpace.basisFun (Fin n) ℝ k))))) =
      (B.comp R).det * orientationDensity O a u :=
  inverseChart_topForm_linear_change O a u (B.comp R)

theorem continuousOn_density_det_product (O : SmoothOrientation (n := n) M)
    (a : M) {U : Set (Model n)} (hU : U ⊆ (extChartAt (𝓡 n) a).target)
    {L : Model n → Model n →L[ℝ] Model n} (hL : ContinuousOn L U) :
    ContinuousOn (fun u => (L u).det * orientationDensity O a u) U :=
  (ContinuousLinearMap.continuous_det.comp_continuousOn hL).mul
    ((orientationDensity_continuousOn O a).mono hU)

end GeneralDensity

end P018.TE09

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09NormalDensity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
open Geometry.GP01
open GP031045V2 GP031044Record GP031046 GP031047 GP031048 GP031049 GP031050 GP031051
open GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open SourceActualTwoCapDivisor001 GP031045ReadbackV2 GP031052
open Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover Incoming809
open GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open GP031062 GP031063 Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031059 GP031065 GP031061
open GP031067Consumer GP041070 GP041071 GP041073 TE09PhysicalNormal

local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4

def standardPairBasis : Basis (Fin 4) ℝ (V2 × V2) :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex finSumFinEquiv

/-- The ordered two tangent coordinates followed by two normal coordinates. -/
def pairStandard : V4 ≃L[ℝ] (V2 × V2) :=
  ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv standardPairBasis
    (Equiv.refl (Fin 4))).toContinuousLinearEquiv

@[simp] theorem pairStandard_basis (k : Fin 4) :
    pairStandard (EuclideanSpace.basisFun (Fin 4) ℝ k) = standardPairBasis k := by
  exact Basis.equiv_apply _ _ _ _

theorem mapped_pairBasis {E Q : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup Q] [Module ℝ Q] (B : V2 ≃ₗ[ℝ] E) (C : V2 ≃ₗ[ℝ] Q) (k : Fin 4) :
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map B).prod
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map C)).reindex finSumFinEquiv k =
      (B (standardPairBasis k).1, C (standardPairBasis k).2) := by
  simp only [standardPairBasis, Basis.reindex_apply]
  cases (finSumFinEquiv : (Fin 2 ⊕ Fin 2) ≃ Fin 4).symm k <;> simp

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (D7 : GG07Data x d n S hn)

local instance : ChartedSpace V2 (OriginalSigma x d S.completion) :=
  originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

def actualSurfaceOrientation (P : GP03Data x d n S hn D7) :
    SmoothOrientation (n := 2) (OriginalSigma x d S.completion) :=
  (samePhysicalNormalAreaAllFrames x d n S hn D7 P).choose

def actualAmbientOrientation (P : GP03Data x d n S hn D7) :
    SmoothOrientation (n := 4) (ActualTwoCapAttachment x d S.completion) :=
  (samePhysicalNormalAreaAllFrames x d n S hn D7 P).choose_spec.choose

theorem actualSurfaceOrientation_ray (P : GP03Data x d n S hn D7) :
    ∀ y w, 0 < (actualSurfaceOrientation x d n S hn D7 P).topForm y w ↔
      actualSigmaRay x d S.completion (actual_same_completion x d n S) y w :=
  (samePhysicalNormalAreaAllFrames x d n S hn D7 P).choose_spec.choose_spec.1

theorem actualAmbientOrientation_ray (P : GP03Data x d n S hn D7) :
    ∀ y w, 0 < (actualAmbientOrientation x d n S hn D7 P).topForm y w ↔
      positiveQuotientFrame x d S.completion y w :=
  (samePhysicalNormalAreaAllFrames x d n S hn D7 P).choose_spec.choose_spec.2.1

def actualNormalForm (P : GP03Data x d n S hn D7) (y : OriginalSigma x d S.completion) :
    (physicalNormalFiber x d n S y) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  ((samePhysicalNormalAreaAllFrames x d n S hn D7 P).choose_spec.choose_spec.2.2 y).choose

theorem actualNormalForm_ne_zero (P : GP03Data x d n S hn D7)
    (y : OriginalSigma x d S.completion) : actualNormalForm x d n S hn D7 P y ≠ 0 :=
  ((samePhysicalNormalAreaAllFrames x d n S hn D7 P).choose_spec.choose_spec.2.2 y).choose_spec.1

theorem actualNormalForm_calibration (P : GP03Data x d n S hn D7)
    (y : OriginalSigma x d S.completion) (b : Basis (Fin 2) ℝ V2)
    (c : Basis (Fin 2) ℝ (physicalNormalFiber x d n S y)) :
    (actualSurfaceOrientation x d n S hn D7 P).topForm y b *
      actualNormalForm x d n S hn D7 P y c =
        (actualAmbientOrientation x d n S hn D7 P).topForm y.val
          (adaptedBasis x d n S hn D7 P y b c) :=
  ((samePhysicalNormalAreaAllFrames x d n S hn D7 P).choose_spec.choose_spec.2.2 y).choose_spec.2 b c

namespace ActualNormalPatch
variable {x d n S hn D7} {P : GP03Data x d n S hn D7}
  {y₀ : OriginalSigma x d S.completion}

def tangentBasis (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) : Basis (Fin 2) ℝ V2 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
    (invertibleEquiv (actualBaseChange x d n S y₀ y)
      (actualBaseChange_invertible x d n S hn D7 P y₀ y hy.1.1)).symm.toLinearEquiv

theorem tangentBasis_apply (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) (k : Fin 2) :
    tangentBasis p y hy k = (actualBaseChange x d n S y₀ y).inverse
      (EuclideanSpace.basisFun (Fin 2) ℝ k) := by
  exact invertibleEquiv_symm_apply _ _ _

def normalBasis (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) : Basis (Fin 2) ℝ (physicalNormalFiber x d n S y) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map (p.frame y).symm

def ambientLift (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) : physicalNormalFiber x d n S y →ₗ[ℝ] V4 :=
  ((actualAmbientChange x d n S y₀ y).inverse.comp
    (actualConstantComplement x d n S hn D7 P y₀)).toLinearMap.comp (p.frame y).toLinearMap

theorem ambientLift_section (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source)
    (q : physicalNormalFiber x d n S y) :
    physicalNormalProjection x d n S y (ambientLift p y q) = q := by
  change physicalNormalProjection x d n S y
    ((actualAmbientChange x d n S y₀ y).inverse
      (actualConstantComplement x d n S hn D7 P y₀ (p.frame y q))) = q
  rw [← p.frame_symm y hy]
  exact (p.frame y).symm_apply_apply q

theorem block_raw_decomposition
    (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) (v w : V2) :
    (show V4 from mfderiv I2 I4
      (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion)
      y ((actualBaseChange x d n S y₀ y).inverse v)) +
        (actualAmbientChange x d n S y₀ y).inverse
          (actualConstantComplement x d n S hn D7 P y₀ w) =
      (actualAmbientChange x d n S y₀ y).inverse (p.block y (v, w)) := by
  have hR := actualAmbientChange_invertible x d n S hn D7 P y₀ y hy.1.2
  have hS := actualBaseChange_invertible x d n S hn D7 P y₀ y hy.1.1
  apply hR.injective
  rw [map_add, hR.self_apply_inverse, hR.self_apply_inverse]
  rw [← p.block_first y hy, hS.self_apply_inverse]
  simp [TE09PhysicalNormal.ActualNormalPatch.block, blockMap_apply]

theorem lifted_basis_topForm
    (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source)
    (form : V4 [⋀^Fin 4]→ₗ[ℝ] ℝ) :
    form (adaptedBasis x d n S hn D7 P y (tangentBasis p y hy) (normalBasis p y)) =
      form (fun k => (actualAmbientChange x d n S y₀ y).inverse
        (p.block y (pairStandard (EuclideanSpace.basisFun (Fin 4) ℝ k)))) := by
  have h := P018.TE09.topForm_lift_replacement_of_projection
    (tangentNormalSplitting x d n S hn D7 P y)
    (physicalNormalProjection x d n S y) (ambientLift p y)
    (fun v => normalProjection_splitting x d n S hn D7 P y v.1 v.2)
    (ambientLift_section p y hy) (tangentBasis p y hy) (normalBasis p y)
    finSumFinEquiv form
  unfold adaptedBasis
  rw [← h]
  congr 1
  funext k
  rw [pairStandard_basis]
  change tangentNormalSplitting x d n S hn D7 P y
    ((((tangentBasis p y hy).prod (normalBasis p y)).reindex finSumFinEquiv k).1, 0) +
      ambientLift p y ((((tangentBasis p y hy).prod (normalBasis p y)).reindex finSumFinEquiv k).2) = _
  rw [tangentNormalSplitting_apply]
  simp only [map_zero, add_zero]
  unfold tangentBasis normalBasis
  rw [mapped_pairBasis]
  simp only [ambientLift, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  convert! block_raw_decomposition p y hy (standardPairBasis k).1 (standardPairBasis k).2 using 1
  exact congrArg (fun v : V2 =>
    (show V2 →L[ℝ] V4 from mfderiv I2 I4
      (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion) y) v +
      (actualAmbientChange x d n S y₀ y).inverse
        (actualConstantComplement x d n S hn D7 P y₀ (standardPairBasis k).2))
    (invertibleEquiv_symm_apply (actualBaseChange x d n S y₀ y)
      (actualBaseChange_invertible x d n S hn D7 P y₀ y hy.1.1) (standardPairBasis k).1)

theorem tangentBasis_density
    (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source)
    (OS : SmoothOrientation (n := 2) (OriginalSigma x d S.completion)) :
    OS.topForm y (tangentBasis p y hy) =
      P018.TE09.orientationDensity OS y₀ (extChartAt I2 y₀ y) := by
  letI := P.closedSurface.2.1
  unfold P018.TE09.orientationDensity
  rw [(extChartAt I2 y₀).left_inv (by simpa only [extChartAt_source] using hy.1.1)]
  congr 1
  funext k
  rw [tangentBasis_apply]
  have hi := chartDifferential_inverse (F := V2) y₀ y hy.1.1
  change (actualBaseChange x d n S y₀ y).inverse = _ at hi
  rw [hi]
  rfl

theorem block_topForm_density
    (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source)
    (OX : SmoothOrientation (n := 4) (ActualTwoCapAttachment x d S.completion)) :
    OX.topForm y.val
      (fun k => (actualAmbientChange x d n S y₀ y).inverse
        (p.block y (pairStandard (EuclideanSpace.basisFun (Fin 4) ℝ k)))) =
      ((p.block y).comp pairStandard.toContinuousLinearMap).det *
        P018.TE09.orientationDensity OX y₀.val (extChartAt I4 y₀.val y.val) := by
  letI := actualOrdinaryIsManifold x d S.completion (actual_same_completion x d n S)
  have h := P018.TE09.inverseChart_topForm_block OX y₀.val
    (extChartAt I4 y₀.val y.val) (p.block y) pairStandard.toContinuousLinearMap
  rw [(extChartAt I4 y₀.val).left_inv
    (by simpa only [Set.mem_preimage, extChartAt_source] using hy.1.2)] at h
  have hi := chartDifferential_inverse (F := V4) y₀.val y.val hy.1.2
  change (actualAmbientChange x d n S y₀ y).inverse = _ at hi
  rw [hi]
  exact h

def densityRatio (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) : ℝ :=
  (((p.block y).comp pairStandard.toContinuousLinearMap).det *
    P018.TE09.orientationDensity (actualAmbientOrientation x d n S hn D7 P)
      y₀.val (extChartAt I4 y₀.val y.val)) /
    P018.TE09.orientationDensity (actualSurfaceOrientation x d n S hn D7 P)
      y₀ (extChartAt I2 y₀ y)

/-- The original physical normal form equals the actual determinant-density ratio in this frame. -/
theorem normalForm_densityRatio
    (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) :
    actualNormalForm x d n S hn D7 P y (normalBasis p y) = densityRatio p y := by
  letI := P.closedSurface.2.1
  have h := actualNormalForm_calibration x d n S hn D7 P y
    (tangentBasis p y hy) (normalBasis p y)
  rw [tangentBasis_density p y hy] at h
  have ha := lifted_basis_topForm p y hy
    ((actualAmbientOrientation x d n S hn D7 P).topForm y.val).toAlternatingMap
  have hright : (actualAmbientOrientation x d n S hn D7 P).topForm y.val
      (adaptedBasis x d n S hn D7 P y (tangentBasis p y hy) (normalBasis p y)) =
        ((p.block y).comp pairStandard.toContinuousLinearMap).det *
          P018.TE09.orientationDensity (actualAmbientOrientation x d n S hn D7 P)
            y₀.val (extChartAt I4 y₀.val y.val) := by
    exact ha.trans (block_topForm_density p y hy _)
  apply (eq_div_iff (P018.TE09.orientationDensity_ne_zero
    (actualSurfaceOrientation x d n S hn D7 P) y₀
    ((extChartAt I2 y₀).map_source (by simpa using hy.1.1)))).mpr
  exact (mul_comm _ _).trans (h.trans hright)

theorem block_continuousOn
    (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀) :
    ContinuousOn p.block p.source := by
  letI := P.closedSurface.2.1
  have h := blockMap_contDiffOn
    ((actualFixedDerivative_smooth x d n S hn D7 P y₀).mono p.domain_subset)
    (actualConstantComplement x d n S hn D7 P y₀)
  exact h.continuousOn.comp
    ((continuousOn_extChartAt (I := I2) y₀).mono (fun _ hy =>
      by simpa only [extChartAt_source] using hy.1.1))
    (fun _ hy => hy.2.2)

theorem densityRatio_continuousOn
    (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀) :
    ContinuousOn (densityRatio p) p.source := by
  letI := P.closedSurface.2.1
  letI := actualOrdinaryIsManifold x d S.completion (actual_same_completion x d n S)
  have hbase : ContinuousOn (extChartAt I2 y₀) p.source :=
    (continuousOn_extChartAt (I := I2) y₀).mono (fun _ hy =>
      by simpa only [extChartAt_source] using hy.1.1)
  have hamb : ContinuousOn (fun y : OriginalSigma x d S.completion =>
      extChartAt I4 y₀.val y.val) p.source :=
    (continuousOn_extChartAt (I := I4) y₀.val).comp
      P.closedSurface.2.2.1.continuous.continuousOn (fun _ hy =>
        by simpa only [Set.mem_preimage, extChartAt_source] using hy.1.2)
  have hs := (P018.TE09.orientationDensity_continuousOn
    (actualSurfaceOrientation x d n S hn D7 P) y₀).comp hbase (fun y hy =>
      (extChartAt I2 y₀).map_source (by simpa only [extChartAt_source] using hy.1.1))
  have hx := (P018.TE09.orientationDensity_continuousOn
    (actualAmbientOrientation x d n S hn D7 P) y₀.val).comp hamb (fun y hy =>
      (extChartAt I4 y₀.val).map_source
        (by simpa only [Set.mem_preimage, extChartAt_source] using hy.1.2))
  have hL : ContinuousOn (fun y => (p.block y).comp pairStandard.toContinuousLinearMap)
      p.source := (block_continuousOn p).clm_comp continuousOn_const
  have hdet := ContinuousLinearMap.continuous_det.comp_continuousOn hL
  exact (hdet.mul hx).div hs (fun y hy =>
    P018.TE09.orientationDensity_ne_zero (actualSurfaceOrientation x d n S hn D7 P) y₀
      ((extChartAt I2 y₀).map_source (by simpa only [extChartAt_source] using hy.1.1)))

theorem normalForm_volume_continuousOn
    (p : TE09PhysicalNormal.ActualNormalPatch x d n S hn D7 P y₀) :
    ContinuousOn (fun y => actualNormalForm x d n S hn D7 P y (normalBasis p y)) p.source := by
  apply (densityRatio_continuousOn p).congr
  intro y hy
  exact normalForm_densityRatio p y hy

end ActualNormalPatch

theorem actualFrameCover_volume_continuous (P : GP03Data x d n S hn D7) :
    ∀ i, ContinuousOn
      ((TE09PhysicalNormal.actualFrameCover x d n S hn D7 P).volume
        (actualNormalForm x d n S hn D7 P) i)
      ((TE09PhysicalNormal.actualFrameCover x d n S hn D7 P).source i) := by
  intro i
  exact ActualNormalPatch.normalForm_volume_continuousOn (actualNormalPatch x d n S hn D7 P i)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09NormalDensity

#print axioms P018.TE09.inverseChart_topForm_block
#print axioms P018.TE09.continuousOn_density_det_product
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09NormalDensity.actualNormalForm_calibration
