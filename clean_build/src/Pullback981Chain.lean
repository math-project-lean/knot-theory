import Source981Determinant
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Reentry981
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG01 GG25Canonical

theorem pullback910_ordered_factor
 (A:Model 4 [⋀^Fin 4]→L[ℝ] ℝ) (L:Model 4→L[ℝ] Model 4) :
 A (fun i=>L (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
 L.det * A (EuclideanSpace.basisFun (Fin 4) ℝ) := by
 let b:Module.Basis (Fin 4) ℝ (Model 4):=(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
 have h:=congrArg (fun F:Model 4 [⋀^Fin 4]→ₗ[ℝ] ℝ =>
   F (fun i=>L (b i))) (A.toAlternatingMap.eq_smul_basis_det b)
 simp only [AlternatingMap.smul_apply,ContinuousAlternatingMap.coe_toAlternatingMap,smul_eq_mul,
   Module.Basis.det_apply] at h
 have mat : b.toMatrix (fun i=>L (b i))=LinearMap.toMatrix b b L.toLinearMap := by
   ext i j
   simp [Module.Basis.toMatrix_apply,LinearMap.toMatrix_apply]
 rw [mat] at h
 rw [LinearMap.det_toMatrix] at h
 exact h.trans (mul_comm _ _)

variable {K:Representative} {d:ImmersedDisk K} (G:Geometry d)

theorem pullback910_original_uniformizing_ordered (n:ℕ) (C:AdaptedNormalChart G)
 (z:Model 4) (src:z∈uniformizingSource G n C) (off:normalProjection z≠0) :
 letI:=G.ambientCharts
 letI:=G.ambientManifold
 G.ambientOrientation.topForm (uniformizingMap G n C z)
   (fun i=>mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (uniformizingMap G n C) z
     ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) =
 (n:ℝ)*normalAmbientOrientationCoefficient G C (normalUniformizingCoordinates n z) := by
 letI:=G.ambientCharts
 letI:=G.ambientManifold
 let N:=normalUniformizingCoordinates n
 have hn:MDifferentiableAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) N z :=
   (contMDiffAt_iff_contDiffAt.mpr (normalUniformizingCoordinates_contDiffAt n off)).mdifferentiableAt (by simp)
 have hc:= (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds src)).mdifferentiableAt (by simp)
 have chain:=mfderiv_comp z hc hn
 rw [mfderiv_eq_fderiv] at chain
 let A := (G.ambientOrientation.topForm (C.chart (N z))).compContinuousLinearMap
   (nativeOrientationParameterTangent C.chart (N z))
 have hdet:(fderiv ℝ N z).det=(n:ℝ) := by
   have ht : (originalSplitE4.symm z).2≠0 := off
   have h:=source910_original_normal_det n (originalSplitE4.symm z) ht
   simpa only [originalSplitE4.apply_symm_apply] using h
 change G.ambientOrientation.topForm (C.chart (N z))
   (fun i=>mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (C.chart ∘ N) z
     ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) = _
 rw [chain]
 change A (fun i=>fderiv ℝ N z (EuclideanSpace.basisFun (Fin 4) ℝ i))=_
 rw [pullback910_ordered_factor,hdet]
 rfl
#print axioms pullback910_ordered_factor
#print axioms pullback910_original_uniformizing_ordered
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Reentry981
