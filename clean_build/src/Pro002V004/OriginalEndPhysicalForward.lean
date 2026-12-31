import Pro002V004.OriginalNativeLCDirectionValue
import Pro002V004.OriginalEndGivenPacketTimeParallel
import Pro002Resume.OriginalEndJointRankOneCoefficients
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Pro002Resume.OriginalEndRaisedTrace
import KnotHolonomy.Dots.Development.SphereIntegration.NativeD1CoordinateFrame
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeHodgeTwo
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Pro002Resume.OriginalEndRawChartPacket
import Pro002Resume.OriginalEndSpatialDivergenceRow
import Pro002Resume.OriginalEndMapDerivative
import KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFirstJetColorNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeVanishingJets
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeHessianCoordinateExpression

/- The existing LC and given product-packet modules are imported without
duplicating their declarations. The following not-yet-validated units are
compiled together; their original namespace names are retained. -/

/- V004 draft unit: OriginalEndJointCoefficientDerivatives -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalEndJointNativeDirections
open Pro002Resume.OriginalEndJointRankOneCoefficients
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002V004.OriginalEndJointCoefficientDerivatives

/-- Differentiating a smooth vector-valued map along a genuine smooth
native vector field preserves smoothness. The target tangent bundle has
its canonical vector-space trivialization. -/
private theorem native_smooth_directional_derivative_is_smooth
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ,F) ∞ f)
    (X : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I I.tangent ∞
      (fun p => (⟨p,X p⟩ : TangentBundle I M))) :
    ContMDiff I 𝓘(ℝ,F) ∞ (fun p => mvfderiv I f p (X p)) := by
  have hT : ContMDiff I 𝓘(ℝ,F).tangent ∞
      (fun p => tangentMap I 𝓘(ℝ,F) f (⟨p,X p⟩ : TangentBundle I M)) :=
    (hf.contMDiff_tangentMap (m := ∞) (by simp)).comp hX
  intro p
  have hCoords := (Bundle.contMDiffAt_totalSpace (IB := 𝓘(ℝ,F))
    (F := F) (E := TangentSpace 𝓘(ℝ,F))).mp (hT p)
  have hD : ContMDiffAt I 𝓘(ℝ,F) ∞
      (fun q => mfderiv I 𝓘(ℝ,F) f q (X q)) p := by
    simpa only [trivializationAt_model_space_apply,tangentMap] using hCoords.2
  change ContMDiffAt I 𝓘(ℝ,F) ∞
    (fun q => mfderiv I 𝓘(ℝ,F) f q (X q)) p
  exact hD

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}

/-- The actual joint derivative of the original four coefficient reads
in each original time/cone direction. This definition does not use a
native first-jet smoothness hypothesis. -/
def actualEndRankOneDirectionalDerivative
    (E : ASDSectors.FramedSU2Bundle disk G) (side : Bool) (nu : ℝ)
    (z₀ : Circle) (T : ASDAdjoint.CovariantTensor E 1) (j : Fin 4)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime) :
    KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm :=
  mvfderiv Completion.ambientEndModel (actualEndRankOneCoefficients E side nu z₀ T)
    p (actualBoundaryCylinderDirection side nu z₀ p j)

/-- All sixteen literal directional coefficient derivatives are jointly
smooth on the original positive end cylinder. The four actual vector
fields are supplied by their existing original smoothness theorem. -/
theorem original_rank_one_directional_coefficients_are_jointly_smooth
    (E : ASDSectors.FramedSU2Bundle disk G) (J : ASDAdjoint.Geometry E)
    (side : Bool) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ j : Fin 4,
        ContMDiff Completion.ambientEndModel 𝓘(ℝ,KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm) ∞
          (actualEndRankOneDirectionalDerivative E side nu z₀ T j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT j
  exact native_smooth_directional_derivative_is_smooth Completion.ambientEndModel
    (actualEndRankOneCoefficients E side nu z₀ T)
    (original_rank_one_end_coefficients_are_jointly_smooth E J side hnu z₀ T hT)
    (fun p => actualBoundaryCylinderDirection side nu z₀ p j)
    (actual_boundary_cylinder_direction_is_jointly_native_smooth
      (K := K) side hnu z₀ j)

/-- Joint Borel measurability of the same actual derivatives follows from
the proved native smoothness, with no preferred-frame premise. -/
theorem original_rank_one_directional_coefficients_are_jointly_measurable
    (E : ASDSectors.FramedSU2Bundle disk G) (J : ASDAdjoint.Geometry E)
    (side : Bool) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ j : Fin 4,
        Measurable (actualEndRankOneDirectionalDerivative E side nu z₀ T j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT j
  exact (original_rank_one_directional_coefficients_are_jointly_smooth
    E J side hnu z₀ T hT j).continuous.measurable

/-- The same derivative function on the original far-end interval is
measurable by its literal positive-time inclusion. -/
theorem original_far_end_directional_coefficients_are_jointly_measurable
    (E : ASDSectors.FramedSU2Bundle disk G) (J : ASDAdjoint.Geometry E)
    (side : Bool) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let B := KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)
    let Time := ↥(Set.Ioi (1 : ℝ))
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ j : Fin 4,
        Measurable (fun p : B × Time =>
          actualEndRankOneDirectionalDerivative E side nu z₀ T j
            (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro B Time T hT j
  have hc : Continuous (fun p : B × Time =>
      (p.1,(⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩ :
        ↥Completion.PositiveTime))) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  exact (original_rank_one_directional_coefficients_are_jointly_measurable
    E J side hnu z₀ T hT j).comp hc.measurable

end Pro002V004.OriginalEndJointCoefficientDerivatives

end -- noncomputable section for OriginalEndJointCoefficientDerivatives

/- V004 draft unit: OriginalEndJointPartialDerivatives -/
noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

namespace Pro002V004.OriginalEndJointPartialDerivatives

variable {B F : Type*} [TopologicalSpace B] [ChartedSpace (Model 3) B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal spatial slice derivative is the same joint derivative in
direction `(v,0)`. This is a chain rule in the unchanged product model. -/
theorem same_joint_spatial_derivative_is_the_fixed_time_slice_derivative
    (f : B × ↥Completion.PositiveTime → F) (b : B) (t : ↥Completion.PositiveTime)
    (hf : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,F) f (b,t))
    (v : TangentSpace (𝓡 3) b) :
    mvfderiv (𝓡 3) (fun x => f (x,t)) b v =
      mvfderiv Completion.ambientEndModel f (b,t) (v,0) := by
  have hPair : MDifferentiableAt (𝓡 3) Completion.ambientEndModel
      (fun x : B => (x,t)) b :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  change mvfderiv (𝓡 3) (f ∘ fun x : B => (x,t)) b v = _
  rw [mvfderiv_comp_apply b hf hPair,mfderiv_prod_left]
  rfl

/-- The literal fixed-boundary temporal derivative is the same joint
derivative in direction `(0,z)`. It applies to both the boundary open
submanifold and the original ambient sphere cylinder. -/
theorem same_joint_time_derivative_is_the_fixed_boundary_slice_derivative
    (f : B × ↥Completion.PositiveTime → F) (b : B) (t : ↥Completion.PositiveTime)
    (hf : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,F) f (b,t))
    (z : ℝ) :
    mvfderiv 𝓘(ℝ,ℝ) (fun s : ↥Completion.PositiveTime => f (b,s)) t z =
      mvfderiv Completion.ambientEndModel f (b,t) (0,z) := by
  have hPair : MDifferentiableAt 𝓘(ℝ,ℝ) Completion.ambientEndModel
      (fun s : ↥Completion.PositiveTime => (b,s)) t :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  change mvfderiv 𝓘(ℝ,ℝ) (f ∘ fun s : ↥Completion.PositiveTime => (b,s)) t z = _
  rw [mvfderiv_comp_apply t hf hPair,mfderiv_prod_right]
  rfl

end Pro002V004.OriginalEndJointPartialDerivatives

end -- noncomputable section for OriginalEndJointPartialDerivatives

/- V004 draft unit: OriginalEndNativeCurlContraction -/
noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open Pro002Resume.OriginalEndRaisedTrace
open scoped BigOperators Manifold ContDiff Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open private bframe from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

namespace Pro002V004.OriginalEndNativeCurlContraction

/-- The same rank-two continuous tensor, with its two slots curried.
This is only a change of bundling; neither slot is symmetrized. -/
def sameTwoTensorBilinear
    {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V]
    (C : MultilinearMap ℝ (fun _ : Fin 2 => E) V) :
    E →ₗ[ℝ] E →ₗ[ℝ] V :=
  ((MultilinearMap.ofSubsingletonₗ ℝ ℝ E V (0 : Fin 1)).symm.toLinearMap).comp
    C.curryLeft

@[simp] theorem sameTwoTensorBilinear_apply
    {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V]
    (C : MultilinearMap ℝ (fun _ : Fin 2 => E) V) (u v : E) :
    sameTwoTensorBilinear C u v = C ![u,v] := by
  change C (Fin.cons u (fun _ : Fin 1 => v)) = C ![u,v]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Expansion in the actual original inverse-coordinate frame. It uses
the exact coordinate reconstruction, with no uniform coordinate bound. -/
private theorem original_coordinate_bilinear_expansion
    (K : Representative) (z₀ : Circle)
    (p : KnotHolonomy.Family.KnotComplement.Complement K)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : TangentSpace (𝓡 3) p →ₗ[ℝ] TangentSpace (𝓡 3) p →ₗ[ℝ] V)
    (u v : TangentSpace (𝓡 3) p) :
    L u v = ∑ i : Fin 3, ∑ j : Fin 3,
      (SphereIntegration.nativeCoordinateCovector K z₀ p i u *
        SphereIntegration.nativeCoordinateCovector K z₀ p j v) •
          L (bframe K z₀ p i) (bframe K z₀ p j) := by
  classical
  calc
    L u v = L
        (∑ i : Fin 3, SphereIntegration.nativeCoordinateCovector K z₀ p i u •
          bframe K z₀ p i)
        (∑ j : Fin 3, SphereIntegration.nativeCoordinateCovector K z₀ p j v •
          bframe K z₀ p j) := by
      rw [original_coordinate_covectors_reconstruct_the_same_vector,
        original_coordinate_covectors_reconstruct_the_same_vector]
    _ = _ := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,
        LinearMap.smul_apply,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm]

private theorem original_coordinate_bilinear_ext
    (K : Representative) (z₀ : Circle)
    (p : KnotHolonomy.Family.KnotComplement.Complement K)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L M : TangentSpace (𝓡 3) p →ₗ[ℝ] TangentSpace (𝓡 3) p →ₗ[ℝ] V)
    (h : ∀ i j : Fin 3,
      L (bframe K z₀ p i) (bframe K z₀ p j) =
        M (bframe K z₀ p i) (bframe K z₀ p j)) : L = M := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [original_coordinate_bilinear_expansion K z₀ p L u v,
    original_coordinate_bilinear_expansion K z₀ p M u v]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h i j]

/-- Symmetric original Levi-Civita corrections cancel in the literal
native exterior derivative. The conclusion is on every pair of actual
boundary tangent vectors, not only coordinate components. -/
theorem original_native_D1_is_the_same_antisymmetric_first_tensor
    (K : Representative) (z₀ : Circle)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (cov : CovariantDerivative (𝓡 3) V
      (Trivial (KnotHolonomy.Family.KnotComplement.Complement K) V))
    (α : SphereIntegration.ConeSmoothOneForm K V)
    (p : KnotHolonomy.Family.KnotComplement.Complement K)
    (C : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 3) p) V)
    (Γ : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hΓ : ∀ i j k, Γ i j k = Γ j i k)
    (hRows : ∀ i j : Fin 3,
      cov (fun q => α q (bframe K z₀ q j)) p (bframe K z₀ p i) -
        ∑ k : Fin 3, Γ i j k • α p (bframe K z₀ p k) =
          C ![bframe K z₀ p i,bframe K z₀ p j])
    (u v : TangentSpace (𝓡 3) p) :
    GaugeGeometry.nativeSmoothD1 cov α p u v = C ![u,v] - C ![v,u] := by
  let L := sameTwoTensorBilinear C.toMultilinearMap
  have hBasis (i j : Fin 3) :
      GaugeGeometry.nativeSmoothD1 cov α p
          (bframe K z₀ p i) (bframe K z₀ p j) =
        (L - L.flip) (bframe K z₀ p i) (bframe K z₀ p j) := by
    rw [SphereIntegration.nativeSmoothD1_coordinateFrame K z₀ cov α p i j]
    have hCorr : (∑ k : Fin 3, Γ i j k • α p (bframe K z₀ p k)) =
        ∑ k : Fin 3, Γ j i k • α p (bframe K z₀ p k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hΓ i j k]
    simp only [LinearMap.sub_apply,LinearMap.flip_apply,
      L,sameTwoTensorBilinear_apply]
    change cov (fun q => α q (bframe K z₀ q j)) p (bframe K z₀ p i) -
        cov (fun q => α q (bframe K z₀ q i)) p (bframe K z₀ p j) =
      C ![bframe K z₀ p i,bframe K z₀ p j] - C ![bframe K z₀ p j,bframe K z₀ p i]
    rw [← hRows i j,← hRows j i,hCorr]
    abel
  have hBilinear : (GaugeGeometry.nativeSmoothD1 cov α p).toLinearMap₁₂ = L - L.flip :=
    original_coordinate_bilinear_ext K z₀ p _ _ hBasis
  change (GaugeGeometry.nativeSmoothD1 cov α p).toLinearMap₁₂ u v = _
  rw [hBilinear]
  simp only [LinearMap.sub_apply,LinearMap.flip_apply,
    L,sameTwoTensorBilinear_apply]
  rfl

/-- The original cone Hodge read has the literal cyclic two-term first
jet row, with the parent's original ordering and sign. -/
theorem original_native_hodge_D1_has_the_same_cyclic_first_tensor_rows
    (K : Representative) {ν : ℝ} (hν : ν ≠ 0) (z₀ : Circle)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (cov : CovariantDerivative (𝓡 3) V
      (Trivial (KnotHolonomy.Family.KnotComplement.Complement K) V))
    (α : SphereIntegration.ConeSmoothOneForm K V)
    (p : KnotHolonomy.Family.KnotComplement.Complement K)
    (C : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 3) p) V)
    (Γ : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hΓ : ∀ i j k, Γ i j k = Γ j i k)
    (hRows : ∀ i j : Fin 3,
      cov (fun q => α q (bframe K z₀ q j)) p (bframe K z₀ p i) -
        ∑ k : Fin 3, Γ i j k • α p (bframe K z₀ p k) =
          C ![bframe K z₀ p i,bframe K z₀ p j])
    (i : Fin 3) :
    SphereIntegration.patchedConeHodgeTwo K ν z₀ p
        (GaugeGeometry.nativeSmoothD1 cov α p)
        (SphereIntegration.patchedConeFrame K ν z₀ p i) =
      C ![SphereIntegration.patchedConeFrame K ν z₀ p (SphereIntegration.coneHodgeFirst i),
          SphereIntegration.patchedConeFrame K ν z₀ p (SphereIntegration.coneHodgeSecond i)] -
      C ![SphereIntegration.patchedConeFrame K ν z₀ p (SphereIntegration.coneHodgeSecond i),
          SphereIntegration.patchedConeFrame K ν z₀ p (SphereIntegration.coneHodgeFirst i)] := by
  rw [SphereIntegration.patchedConeHodgeTwo_frame K hν z₀ p _ i]
  exact original_native_D1_is_the_same_antisymmetric_first_tensor
    K z₀ cov α p C Γ hΓ hRows _ _

end Pro002V004.OriginalEndNativeCurlContraction

end -- noncomputable section for OriginalEndNativeCurlContraction

/- V004 draft unit: OriginalEndActualTimeParallel -/
noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndSmoothChartFields
open Pro002Resume.OriginalEndRawChartPacket Pro002V004.OriginalEndGivenPacketTimeParallel
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

namespace Pro002V004.OriginalEndActualTimeParallel
universe u

/-- Under the unchanged original Raw geometry, the actual time direction
is parallel in both orders in a smooth local spanning family. Its literal
original time read holds jointly near the boundary-time point. No collar
return, preferred frame, or source-domain premise is added. -/
theorem original_end_time_is_parallel_in_its_actual_product_coordinate_fields
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime) (ht : 1 < tm.val)
    (y : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let P := ASDGeometry.Complement S.completion
  letI : IsManifold (𝓡 4) ∞ P := ASDGeometry.complementManifold S.completion
  let B := KnotHolonomy.Family.KnotComplement.Complement
    (ASDGeometry.endKnot (K := K) side)
  let q := actualEndSlice S.completion side tm y
  ∃ (U : Set P) (Y : EC → CovariantSobolev.VectorField (n := 4) (M := P)),
    IsOpen U ∧ q ∈ U ∧
    (∀ v, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,Y v p⟩ : TangentBundle (𝓡 4) P)) U) ∧
    Surjective (fun v => Y v q) ∧
    (∀ᶠ w : B × ↥Completion.PositiveTime in 𝓝 (y,tm),
      Y (0,1) (actualEndMap S.completion side w) =
        ASDGeometry.endVector S.completion side (w.1.val,w.2)
          (actual_boundary_cylinder_is_off_surface S.completion side w) (0,1)) ∧
    (∀ v, CovariantSobolev.leviCivitaFormula S.metricData.metric
      (Y (0,1)) (Y v) q = 0) ∧
    (∀ v, CovariantSobolev.leviCivitaFormula S.metricData.metric
      (Y v) (Y (0,1)) q = 0) := by
  obtain ⟨C⟩ := original_Raw_supplies_its_actual_product_chart_packet
    S hGeom side z₀ tm ht y
  obtain ⟨U,Y,hU,hq,hSmooth,hSpan,hJoint,hLC,hLC',_hSame⟩ :=
    given_original_product_packet_has_its_actual_parallel_time
      S.completion ν S.metricData hGeom.metric side z₀ tm C y
  exact ⟨U,Y,hU,hq,hSmooth,hSpan,hJoint,hLC,hLC'⟩

end Pro002V004.OriginalEndActualTimeParallel

end -- noncomputable section for OriginalEndActualTimeParallel

/- V004 draft unit: OriginalEndGlobalParallelTimeTests -/
noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndSmoothChartFields
open Pro002V004.OriginalEndActualTimeParallel
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002V004.OriginalEndGlobalParallelTimeTests
universe u

/-- Original local product fields have globally smooth native test germs.
Their same actual time germ and both Levi-Civita zero rows are retained,
so the original global one-form derivative evaluation theorem applies. -/
theorem original_actual_parallel_time_has_global_smooth_native_tests
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime) (ht : 1 < tm.val)
    (y : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let P := ASDGeometry.Complement S.completion
  letI : IsManifold (𝓡 4) ∞ P := ASDGeometry.complementManifold S.completion
  let B := KnotHolonomy.Family.KnotComplement.Complement
    (ASDGeometry.endKnot (K := K) side)
  let q := actualEndSlice S.completion side tm y
  ∃ X : EC → CovariantSobolev.VectorField (n := 4) (M := P),
    (∀ v, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,X v p⟩ : TangentBundle (𝓡 4) P))) ∧
    Surjective (fun v => X v q) ∧
    (∀ᶠ w : B × ↥Completion.PositiveTime in 𝓝 (y,tm),
      X (0,1) (actualEndMap S.completion side w) =
        ASDGeometry.endVector S.completion side (w.1.val,w.2)
          (actual_boundary_cylinder_is_off_surface S.completion side w) (0,1)) ∧
    (∀ v, CovariantSobolev.leviCivitaFormula S.metricData.metric
      (X (0,1)) (X v) q = 0) ∧
    (∀ v, CovariantSobolev.leviCivitaFormula S.metricData.metric
      (X v) (X (0,1)) q = 0) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let P := ASDGeometry.Complement S.completion
  letI : IsManifold (𝓡 4) ∞ P := ASDGeometry.complementManifold S.completion
  let B := KnotHolonomy.Family.KnotComplement.Complement
    (ASDGeometry.endKnot (K := K) side)
  let q := actualEndSlice S.completion side tm y
  obtain ⟨U,Y,hU,hq,hY,hSpan,hJoint,hLC,hLC'⟩ :=
    original_end_time_is_parallel_in_its_actual_product_coordinate_fields
      S hGeom side z₀ tm ht y
  have hExt (v : EC) :
      ∃ X : CovariantSobolev.VectorField (n := 4) (M := P),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) P)) ∧ X =ᶠ[𝓝 q] Y v :=
    original_local_smooth_section_has_global_germ (F := Model 4)
      U hU q hq (Y v) (hY v)
  choose X hSmooth hGerm using hExt
  refine ⟨X,hSmooth,?_,?_,?_,?_⟩
  · intro w
    obtain ⟨v,hv⟩ := hSpan w
    exact ⟨v,(hGerm v).self_of_nhds.trans hv⟩
  · have hc : Tendsto (actualEndMap S.completion side)
        (𝓝 (y,tm)) (𝓝 q) :=
      (actualEndMap_smooth S.completion side).continuous.continuousAt.tendsto
    exact ((hGerm (0,1)).comp_tendsto hc).trans hJoint
  · intro v
    exact (original_native_levi_civita_eq_of_field_germs S.completion S.metricData.metric q
      (X v) (Y v) (X (0,1)) (Y (0,1)) (hGerm v) (hGerm (0,1))).trans (hLC v)
  · intro v
    exact (original_native_levi_civita_eq_of_field_germs S.completion S.metricData.metric q
      (X (0,1)) (Y (0,1)) (X v) (Y v) (hGerm (0,1)) (hGerm v)).trans (hLC' v)

end Pro002V004.OriginalEndGlobalParallelTimeTests

end -- noncomputable section for OriginalEndGlobalParallelTimeTests

/- V004 draft unit: OriginalEndGlobalProductGerms -/
noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndSmoothChartFields
open Pro002Resume.OriginalEndProductChartPacket
open Pro002V004.OriginalEndGivenPacketTimeParallel
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002V004.OriginalEndGlobalProductGerms
universe u

/-- The actual product packet supplies globally smooth native tests with
all coordinate-field germs retained. Keeping these germs, rather than only
their point values, allows the original time derivative of every coefficient
to be evaluated on the same native first tensor. -/
theorem given_original_product_packet_has_global_native_coordinate_test_germs
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (ν : ℕ) (D : ASDGeometry.MetricData G)
    (hMetricData : ASDGeometry.MetricConditions G ν D)
    (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime)
    (C : ActualProductChartPacket G side z₀ tm)
    (y : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  letI : IsManifold (𝓡 4) ∞ P := ASDGeometry.complementManifold G
  let q := actualEndSlice G side tm y
  ∃ X : EC → CovariantSobolev.VectorField (n := 4) (M := P),
    (∀ v, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,X v p⟩ : TangentBundle (𝓡 4) P))) ∧
    (∀ v, X v =ᶠ[𝓝 q] chartNativeField C.chart v) ∧
    Surjective (fun v => X v q) ∧
    (∀ v, CovariantSobolev.leviCivitaFormula D.metric
      (X (0,1)) (X v) q = 0) ∧
    (∀ v, CovariantSobolev.leviCivitaFormula D.metric
      (X v) (X (0,1)) q = 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  letI : IsManifold (𝓡 4) ∞ P := ASDGeometry.complementManifold G
  let q := actualEndSlice G side tm y
  obtain ⟨U,Y,hU,hq,hY,hSpan,_hJoint,hLC,hLC',hYeq⟩ :=
    given_original_product_packet_has_its_actual_parallel_time
      G ν D hMetricData side z₀ tm C y
  have hExt (v : EC) :
      ∃ X : CovariantSobolev.VectorField (n := 4) (M := P),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) P)) ∧ X =ᶠ[𝓝 q] Y v :=
    original_local_smooth_section_has_global_germ (F := Model 4)
      U hU q hq (Y v) (hY v)
  choose X hSmooth hGerm using hExt
  refine ⟨X,hSmooth,?_,?_,?_,?_⟩
  · intro v
    simpa only [hYeq] using hGerm v
  · intro w
    obtain ⟨v,hv⟩ := hSpan w
    exact ⟨v,(hGerm v).self_of_nhds.trans hv⟩
  · intro v
    exact (original_native_levi_civita_eq_of_field_germs G D.metric q
      (X v) (Y v) (X (0,1)) (Y (0,1)) (hGerm v) (hGerm (0,1))).trans (hLC v)
  · intro v
    exact (original_native_levi_civita_eq_of_field_germs G D.metric q
      (X (0,1)) (Y (0,1)) (X v) (Y v) (hGerm (0,1)) (hGerm v)).trans (hLC' v)

end Pro002V004.OriginalEndGlobalProductGerms

end -- noncomputable section for OriginalEndGlobalProductGerms

/- V004 draft unit: OriginalEndTemporalComponentSpatialRow -/
noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndFirstDerivativeEnergy
open Pro002Resume.OriginalEndRankOneFirstJet
open Pro002Resume.OriginalEndSpatialSectionDerivative
open Pro002V004.OriginalEndGlobalParallelTimeTests
open scoped Topology Manifold ContDiff Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open private boundary_connection_respects_the_same_section_germ from
  Pro002Resume.OriginalEndSpatialDivergenceRow

namespace Pro002V004.OriginalEndTemporalComponentSpatialRow
universe u

/-- The actual temporal component's boundary covariant derivative is the
same original native first jet with spatial first slot and temporal second
slot. The zero LC correction comes from the original product geometry.
The original extended Hessian subsequently uses the negative of this row. -/
theorem original_temporal_component_spatial_derivative_is_the_same_first_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime),
      1 < tm.val →
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let q := actualEndSlice S.completion side tm
      let D := GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3)
        (S.boundary side).val (S.boundary side).property.1
      ∀ (φ : SphereIntegration.ConeSmoothSection Kb SU2HilbertTrace.HilbertSU2),
        (∀ b, φ b = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient S.bundle side (q b)
            (a (q b) (fun _ => ASDGeometry.endVector S.completion side (b.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (0,1))))) →
        ∀ (y : B) (v : TangentSpace (𝓡 3) y),
          let R := fun z : ASDAdjoint.Fiber S.bundle (q y) =>
            AdjointModelIdentification.modelIdentification.val
              (originalActualAdjointEndCoefficientLinear S.bundle side (q y) z)
          D φ y v = R (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val a 1 (q y)
            ![ASDGeometry.endVector S.completion side (y.val,tm)
                (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (v,0),
              ASDGeometry.endVector S.completion side (y.val,tm)
                (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (0,1)]) := by
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro _P a ha side z₀ tm ht Kb B q D φ hφ y v R
  obtain ⟨X,hSmooth,hSpan,hJoint,hLC,hLC'⟩ :=
    original_actual_parallel_time_has_global_smooth_native_tests S hGeom side z₀ tm ht y
  obtain ⟨c,hc⟩ := hSpan (ASDGeometry.endVector S.completion side (y.val,tm)
    (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (v,0))
  have hTimePoint : X (0,1) (q y) = ASDGeometry.endVector S.completion side (y.val,tm)
      (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (0,1) :=
    hJoint.self_of_nhds
  let σ : ASDAdjoint.Section S.bundle := fun p => a p (fun _ => X (0,1) p)
  have hσ : ASDAdjoint.SmoothSection S.bundle S.adjoint σ :=
    original_smooth_one_form_evaluated_on_global_vector S.bundle S.adjoint a ha
      (X (0,1)) (hSmooth (0,1))
  let σb : B → SU2HilbertTrace.HilbertSU2 := fun b =>
    AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficient S.bundle side (q b) (σ (q b)))
  have hSlice : Tendsto (fun b : B => (b,tm)) (𝓝 y) (𝓝 (y,tm)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hTimeSlice := hSlice.eventually hJoint
  have hGerm : σb =ᶠ[𝓝 y] (fun b => φ b) := by
    filter_upwards [hTimeSlice] with b hb
    change X (0,1) (q b) = _ at hb
    dsimp only [σb,σ]
    rw [hb]
    exact (hφ b).symm
  have hBoundary : boundaryCovariantRead S side σ (y.val,tm)
      (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (v,0) =
      D σb y v := by
    have hn :=
      OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection.the_native_adjoint_reference_derivative_is_the_literal_boundary_hilbert_connection_on_the_same_end
        S hGeom side σ hσ (y.val,tm) ht
        (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (v,0)
    exact hn.2.symm.trans
      (same_original_native_section_spatial_derivative_is_its_boundary_connection
        S hGeom side tm ht σ hσ y v)
  have hBoundaryGerm : D σb y v = D φ y v :=
    boundary_connection_respects_the_same_section_germ Kb
      (S.boundary side).val (S.boundary side).property.1 σb (fun b => φ b) y hGerm v
  let L : TangentSpace (𝓡 4) (q y) →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
    AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((originalActualAdjointEndCoefficientLinear S.bundle side (q y)).comp
        ((ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 4) (q y))
          (ASDAdjoint.Fiber S.bundle (q y)) (0 : Fin 1)).symm (a (q y))))
  have hCorrection : R (a (q y) (fun _ =>
      CovariantSobolev.leviCivitaFormula S.metricData.metric (X (0,1)) (X c) (q y))) = 0 := by
    change L (CovariantSobolev.leviCivitaFormula S.metricData.metric
      (X (0,1)) (X c) (q y)) = 0
    rw [hLC c,map_zero]
  have hj := (actual_rank_one_first_jet_has_its_same_end_covariant_formula
    S hGeom a ha (X c) (X (0,1)) (hSmooth c) (hSmooth (0,1)) side (y.val,tm) ht
    (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (v,0) hc).1
  change R (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val a 1 (q y) ![X c (q y),X (0,1) (q y)]) =
    boundaryCovariantRead S side σ (y.val,tm)
      (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (v,0) -
    R (a (q y) (fun _ => CovariantSobolev.leviCivitaFormula S.metricData.metric
      (X (0,1)) (X c) (q y))) at hj
  have hcPoint : X c (q y) = ASDGeometry.endVector S.completion side (y.val,tm)
      (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (v,0) := hc
  rw [hBoundary,hBoundaryGerm,hCorrection,sub_zero,hcPoint,hTimePoint] at hj
  exact hj.symm

end Pro002V004.OriginalEndTemporalComponentSpatialRow

end -- noncomputable section for OriginalEndTemporalComponentSpatialRow

/- V004 draft unit: OriginalEndSpatialCurlRow -/
noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndSpatialDivergenceRow
open Pro002V004.OriginalEndNativeCurlContraction
open scoped Topology Manifold ContDiff BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open private bframe from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

namespace Pro002V004.OriginalEndSpatialCurlRow
universe u

/-- The literal spatial exterior derivative and original cyclic Hodge
rows of a smooth rank-one end slice are the antisymmetric colors of its
same native first jet. The only read premise is supplied by the verified
original smooth extended slice. No frame or jet measurability is assumed. -/
theorem original_native_spatial_D1_and_hodge_are_the_same_first_jet_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : (ν : ℝ) ≠ 0) :
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime),
      1 < tm.val →
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let q := actualEndSlice S.completion side tm
      let D := GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3)
        (S.boundary side).val (S.boundary side).property.1
      let hD := GaugeGeometry.hilbertNativeAdjointConnection_contMDiff (𝓡 3)
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      ∀ (α : SphereIntegration.ConeSmoothOneForm Kb SU2HilbertTrace.HilbertSU2),
        (∀ b v, α b v = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient S.bundle side (q b)
            (a (q b) (fun _ => ASDGeometry.endVector S.completion side (b.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (v,0))))) →
        ∀ y : B,
          let V := fun v : TangentSpace (𝓡 3) y =>
            ASDGeometry.endVector S.completion side (y.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (v,0)
          let R := fun z : ASDAdjoint.Fiber S.bundle (q y) =>
            AdjointModelIdentification.modelIdentification.val
              (originalActualAdjointEndCoefficientLinear S.bundle side (q y) z)
          let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val a 1 (q y)
          (∀ u v : TangentSpace (𝓡 3) y,
            GaugeGeometry.nativeSmoothD1 D α y u v =
              R (J ![V u,V v]) - R (J ![V v,V u])) ∧
          (∀ i : Fin 3,
            SphereIntegration.nativeSmoothHodgeD1 Kb hν z₀ D hD α y
                (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ y i) =
              R (J ![V (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ y
                            (SphereIntegration.coneHodgeFirst i)),
                      V (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ y
                            (SphereIntegration.coneHodgeSecond i))]) -
              R (J ![V (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ y
                            (SphereIntegration.coneHodgeSecond i)),
                      V (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ y
                            (SphereIntegration.coneHodgeFirst i))])) := by
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro _P a ha side z₀ tm ht Kb B q D hD α hα y V R J
  obtain ⟨Γ,hSym,_hMetric,hRow⟩ :=
    original_spatial_first_jet_has_its_same_corrected_boundary_rows
      S hGeom a ha side z₀ tm ht α hα y
  let L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 4) (q y) :=
    mfderiv (𝓡 3) (𝓡 4) (actualEndSlice S.completion side tm) y
  have hL (v : TangentSpace (𝓡 3) y) : L v = V v :=
    actualEndSlice_derivative_is_original_endVector S.completion side tm y v
  let Rlin : ASDAdjoint.Fiber S.bundle (q y) →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
    (AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (originalActualAdjointEndCoefficientLinear S.bundle side (q y))
  let JT := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint a ha 1
  have hJT (w) : JT (q y) w = J w :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint a ha 1 (q y)) w
  let C : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 3) y) SU2HilbertTrace.HilbertSU2 :=
    Rlin.compContinuousMultilinearMap
      ((JT (q y)).compContinuousLinearMap (fun _ : Fin 2 => L))
  have hC (u v : TangentSpace (𝓡 3) y) :
      C ![u,v] = R (J ![V u,V v]) := by
    change R (JT (q y) (fun i : Fin 2 => L (![u,v] i))) = _
    rw [hJT]
    have hArgs : (fun i : Fin 2 => L (![u,v] i)) = ![V u,V v] := by
      funext i
      fin_cases i
      · exact hL u
      · exact hL v
    rw [hArgs]
  have hRows : ∀ i j : Fin 3,
      D (fun b => α b (bframe Kb z₀ b j)) y (bframe Kb z₀ y i) -
        ∑ k : Fin 3, Γ i j k • α y (bframe Kb z₀ y k) =
          C ![bframe Kb z₀ y i,bframe Kb z₀ y j] := by
    intro i j
    exact (hRow i j).trans (hC (bframe Kb z₀ y i) (bframe Kb z₀ y j)).symm
  have hD1 (u v : TangentSpace (𝓡 3) y) :
      GaugeGeometry.nativeSmoothD1 D α y u v =
        R (J ![V u,V v]) - R (J ![V v,V u]) := by
    have h := original_native_D1_is_the_same_antisymmetric_first_tensor
      Kb z₀ D α y C Γ hSym hRows u v
    simpa only [hC] using h
  refine ⟨hD1,?_⟩
  intro i
  change SphereIntegration.patchedConeHodgeTwo Kb (ν : ℝ) z₀ y
      (GaugeGeometry.nativeSmoothD1 D α y)
      (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ y i) = _
  rw [SphereIntegration.patchedConeHodgeTwo_frame Kb hν z₀ y _ i]
  exact hD1 _ _

end Pro002V004.OriginalEndSpatialCurlRow

end -- noncomputable section for OriginalEndSpatialCurlRow

/- V004 draft unit: OriginalEndHessianFirstJetNorm -/
noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndSpatialDivergenceRow Pro002Resume.OriginalEndRaisedTrace
open Pro002V004.OriginalEndSpatialCurlRow Pro002V004.OriginalEndTemporalComponentSpatialRow
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFirstJetColorNorm
open OriginalASDRegularSourcePRO002RealizationFiniteJetBound
open OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open scoped Topology Manifold ContDiff BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open private bframe raisedEntries from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

namespace Pro002V004.OriginalEndHessianFirstJetNorm
universe u

/-- The actual smooth boundary Hessian has a uniform bound by the same
original rank-two CFC jet. Both read premises are the literal conclusions
of the original smooth extended end-slice supplier. The cone frame is used
only through its actual product metric and the original Hodge convention. -/
theorem original_smooth_end_hessian_is_bounded_by_the_same_native_first_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) :
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime),
      1 < tm.val →
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let q := actualEndSlice S.completion side tm
      ∀ (f : FixedCone.SmoothExtended Kb),
        (∀ b, f.1 b = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient S.bundle side (q b)
            (a (q b) (fun _ => ASDGeometry.endVector S.completion side (b.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (0,1))))) →
        (∀ b v, f.2 b v = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient S.bundle side (q b)
            (a (q b) (fun _ => ASDGeometry.endVector S.completion side (b.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (v,0))))) →
        ∀ y : B,
          let H := SphereIntegration.nativeConeExtendedHessian Kb hν.ne' z₀
            (S.boundary side).val (S.boundary side).property.1
              (S.boundary side).property.2
          ‖FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
              (FixedCone.smoothNativeField Kb (H f)) y‖ ≤
            12 * ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
              S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
              (fun _ => 1) a 1 (q y)‖ := by
  classical
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro _P a ha side z₀ tm ht Kb B q f hφ hα y H
  let JT := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint a ha 1
  let J := JT (q y)
  have hJ (w) : J w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val a 1 (q y) w :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint a ha 1 (q y)) w
  let p := (y.val,tm)
  let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
  let frame := actualEndMetricFrame S side p hp z₀
  let R := fun z : ASDAdjoint.Fiber S.bundle (q y) =>
    AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side (q y) z)
  let read := CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) (p := 2) ASDAdjoint.AdjointModel
    S.metricData.metric (q y) ASDDomains.coefficientBasis J
  have hRead : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) a 1 (q y) = read := by
    ext idx
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis (q y)
      (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val a 1 (q y) (fun j =>
          CovariantSobolev.metricFrame S.metricData.metric (q y) (idx.1 j))) idx.2 =
      CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
        ASDDomains.coefficientBasis (q y)
        (J (fun j => CovariantSobolev.metricFrame S.metricData.metric (q y) (idx.1 j))) idx.2
    rw [one_mul]
    exact congrArg (fun v : ASDAdjoint.Fiber S.bundle (q y) =>
      CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
        ASDDomains.coefficientBasis (q y) v idx.2) (hJ _).symm
  rw [hRead]
  let e := SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ y
  let V := fun v : TangentSpace (𝓡 3) y =>
    ASDGeometry.endVector S.completion side p hp (v,0)
  let D := GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1
  let hD := GaugeGeometry.hilbertNativeAdjointConnection_contMDiff (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  have hFrame (i : Fin 3) : frame i.succ = V (e i) := rfl
  have hZero : frame 0 = ASDGeometry.endVector S.completion side p hp (0,1) := rfl
  have hNorm := same_original_first_jet_colors_and_spatial_trace_use_the_native_norm
    S hGeom hν side p ht hp z₀ J
  change (∀ i j : Fin 4, ‖R (J ![frame i,frame j])‖ ≤ ‖read‖) ∧
    ‖∑ l : Fin 3, R (J ![frame l.succ,frame l.succ])‖ ≤ 3 * ‖read‖ at hNorm
  let L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 4) (q y) :=
    mfderiv (𝓡 3) (𝓡 4) (actualEndSlice S.completion side tm) y
  have hL (v : TangentSpace (𝓡 3) y) : L v = V v :=
    actualEndSlice_derivative_is_original_endVector S.completion side tm y v
  let Rlin : ASDAdjoint.Fiber S.bundle (q y) →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
    (AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (originalActualAdjointEndCoefficientLinear S.bundle side (q y))
  let C : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 3) y) SU2HilbertTrace.HilbertSU2 :=
    Rlin.compContinuousMultilinearMap
      (J.compContinuousLinearMap (fun _ : Fin 2 => L))
  have hC (u v : TangentSpace (𝓡 3) y) : C ![u,v] = R (J ![V u,V v]) := by
    change R (J (fun i : Fin 2 => L (![u,v] i))) = _
    have hArgs : (fun i : Fin 2 => L (![u,v] i)) = ![V u,V v] := by
      funext i
      fin_cases i
      · exact hL u
      · exact hL v
    rw [hArgs]
  have hDiv : SphereIntegration.coneSmoothCoordinateDivergence Kb hν.ne' z₀ D hD f.2 y =
      ∑ l : Fin 3, R (J ![frame l.succ,frame l.succ]) := by
    rw [original_spatial_divergence_is_the_same_first_jet_contraction
      S hGeom hν.ne' a ha side z₀ tm ht f.2 hα y]
    calc
      _ = ∑ i : Fin 3, ∑ j : Fin 3, raisedEntries Kb (ν : ℝ) z₀ y i j •
          C ![bframe Kb z₀ y i,bframe Kb z₀ y j] := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hC,hJ]
      _ = ∑ l : Fin 3, C ![e l,e l] :=
        original_raised_coordinate_contraction_is_the_same_cone_frame_trace
          Kb hν.ne' z₀ y C.toMultilinearMap
      _ = _ := by simp only [hC,hFrame]
  have hDφ (i : Fin 3) : D f.1 y (e i) = R (J ![frame i.succ,frame 0]) := by
    have h := original_temporal_component_spatial_derivative_is_the_same_first_jet
      S hGeom a ha side z₀ tm ht f.1 hφ y (e i)
    simpa only [hFrame,hZero,hJ] using h
  have hCurl := (original_native_spatial_D1_and_hodge_are_the_same_first_jet_rows
    S hGeom hν.ne' a ha side z₀ tm ht f.2 hα y).2
  have hCurlRead (i : Fin 3) :
      SphereIntegration.nativeSmoothHodgeD1 Kb hν.ne' z₀ D hD f.2 y (e i) =
        R (J ![V (e (SphereIntegration.coneHodgeFirst i)),V (e (SphereIntegration.coneHodgeSecond i))]) -
        R (J ![V (e (SphereIntegration.coneHodgeSecond i)),V (e (SphereIntegration.coneHodgeFirst i))]) := by
    rw [hJ,hJ]
    exact hCurl i
  have hSpatial (i : Fin 3) :
      ‖(H f).2 y (e i)‖ ≤ 3 * ‖read‖ := by
    change ‖-D f.1 y (e i) + SphereIntegration.nativeSmoothHodgeD1 Kb hν.ne' z₀ D hD f.2 y (e i)‖ ≤ _
    rw [hDφ,hCurlRead]
    have hA := hNorm.1 i.succ 0
    have hB := hNorm.1 (SphereIntegration.coneHodgeFirst i).succ
      (SphereIntegration.coneHodgeSecond i).succ
    have hC' := hNorm.1 (SphereIntegration.coneHodgeSecond i).succ
      (SphereIntegration.coneHodgeFirst i).succ
    simp only [hFrame] at hB hC'
    exact (norm_add_le _ _).trans (by
      rw [norm_neg]
      have hSub := norm_sub_le
        (R (J ![V (e (SphereIntegration.coneHodgeFirst i)),V (e (SphereIntegration.coneHodgeSecond i))]))
        (R (J ![V (e (SphereIntegration.coneHodgeSecond i)),V (e (SphereIntegration.coneHodgeFirst i))]))
      linarith)
  have hScalar : ‖(H f).1 y‖ ≤ 3 * ‖read‖ := by
    change ‖SphereIntegration.coneSmoothCoordinateDivergence Kb hν.ne' z₀ D hD f.2 y‖ ≤ _
    rw [hDiv]
    exact hNorm.2
  let out := FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
    (FixedCone.smoothNativeField Kb (H f)) y
  have hComponent : ∀ i : Fin 4, ‖out i‖ ≤ 3 * ‖read‖ := by
    intro i
    fin_cases i
    · exact hScalar
    · exact hSpatial 0
    · exact hSpatial 1
    · exact hSpatial 2
  calc
    ‖out‖ ≤ ∑ i : Fin 4, ‖out i‖ := same_finite_native_tuple_norm_le_sum out
    _ ≤ ∑ _i : Fin 4, 3 * ‖read‖ := Finset.sum_le_sum fun i _ => hComponent i
    _ = 12 * ‖read‖ := by simp; ring

end Pro002V004.OriginalEndHessianFirstJetNorm

end -- noncomputable section for OriginalEndHessianFirstJetNorm

/- V004 draft unit: OriginalEndJointHessianMeasurability -/
noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndJointNativeDirections
open Pro002V004.OriginalEndJointCoefficientDerivatives
open Pro002V004.OriginalEndJointPartialDerivatives
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace Pro002V004.OriginalEndJointHessianMeasurability
universe u

/-- The same smooth original end slices have a jointly measurable actual
boundary Hessian. The proof uses the proved physical first-order formula,
three literal cone-direction derivatives and the original smooth zeroth
coefficient. The selected smooth slices need no measurability as a family. -/
theorem original_smooth_end_slices_have_the_same_jointly_measurable_hessian
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : (ν : ℝ) ≠ 0)
    (side : Bool) (z₀ : Circle) :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let Kb := ASDGeometry.endKnot (K := K) side
  let B := KnotHolonomy.Family.KnotComplement.Complement Kb
  ∀ (T : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (bf : ↥Completion.PositiveTime → FixedCone.SmoothExtended Kb),
      (∀ t b, FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
        (FixedCone.smoothNativeField Kb (bf t)) b =
          actualEndRankOneCoefficients S.bundle side (ν : ℝ) z₀ T (b,t)) →
      Measurable (fun p : B × ↥Completion.PositiveTime =>
        FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
          (FixedCone.smoothNativeField Kb
            (SphereIntegration.nativeConeExtendedHessian Kb hν z₀
              (S.boundary side).val (S.boundary side).property.1
                (S.boundary side).property.2 (bf p.2))) p.1) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro Kb B T hT bf hbf
  let c := actualEndRankOneCoefficients S.bundle side (ν : ℝ) z₀ T
  let D := actualEndRankOneDirectionalDerivative S.bundle side (ν : ℝ) z₀ T
  let Z := FixedConeBridge.nativeHessianZerothCoefficient Kb hν z₀
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  let g := fun p : B × ↥Completion.PositiveTime =>
    (∑ j : Fin 3, SpatialHessian.clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
      (D j.succ p)) + Z p.1 (c p)
  have hc := original_rank_one_end_coefficients_are_jointly_smooth
    S.bundle S.adjoint side hν z₀ T hT
  have hD (j : Fin 3) : Continuous (D j.succ) :=
    (original_rank_one_directional_coefficients_are_jointly_smooth
      S.bundle S.adjoint side hν z₀ T hT j.succ).continuous
  have hZ : Continuous (fun p : B × ↥Completion.PositiveTime => Z p.1) :=
    (FixedConeBridge.nativeHessianZerothCoefficient_contMDiff Kb hν z₀
      (S.boundary side).val (S.boundary side).property.1
        (S.boundary side).property.2).continuous.comp continuous_fst
  have hg : Continuous g :=
    (continuous_finset_sum Finset.univ (fun j _ =>
      (SpatialHessian.clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)).continuous.comp
        (hD j))).add (hZ.clm_apply hc.continuous)
  have hSlice (t : ↥Completion.PositiveTime) :
      FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
        (FixedCone.smoothNativeField Kb (bf t)) = fun b => c (b,t) :=
    funext (hbf t)
  have hOut (p : B × ↥Completion.PositiveTime) :
      FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
        (FixedCone.smoothNativeField Kb
          (SphereIntegration.nativeConeExtendedHessian Kb hν z₀
            (S.boundary side).val (S.boundary side).property.1
              (S.boundary side).property.2 (bf p.2))) p.1 = g p := by
    rw [FixedConeBridge.nativeHessian_physical_coordinates Kb hν z₀
      (S.boundary side).val (S.boundary side).property.1
        (S.boundary side).property.2 (bf p.2) p.1,hSlice p.2]
    change (∑ j : Fin 3, SpatialHessian.clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
      (mvfderiv (𝓡 3) (fun b => c (b,p.2)) p.1
        (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ p.1 j))) + Z p.1 (c p) = _
    apply congrArg (fun x => x + Z p.1 (c p))
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (SpatialHessian.clifford (EuclideanSpace.basisFun (Fin 3) ℝ j))
    exact same_joint_spatial_derivative_is_the_fixed_time_slice_derivative c p.1 p.2
      ((hc p).mdifferentiableAt (by simp))
      (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ p.1 j)
  have hFun := funext hOut
  rw [hFun]
  exact hg.measurable

end Pro002V004.OriginalEndJointHessianMeasurability

end -- noncomputable section for OriginalEndJointHessianMeasurability
