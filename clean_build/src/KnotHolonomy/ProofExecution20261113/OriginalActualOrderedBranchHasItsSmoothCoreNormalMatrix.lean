import KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchIsTransverseThroughItsCenter
import KnotHolonomy.ProofExecution20261113.OriginalCorePhysicalNormalCoordinatesVarySmoothly
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientLocalRegularity
open CompletionOrientedNormalFrame OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle

open OriginalCorePhysicalNormalCoordinatesVarySmoothly OriginalOrderedBranchIsTransverseThroughItsCenter OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform

namespace KnotHolonomy.ProofExecution20261113.OriginalActualOrderedBranchHasItsSmoothCoreNormalMatrix

private theorem nonzeroDet (B : ℂ →L[ℝ] ℂ) (h : ∀ z, B z = 0 ↔ z = 0) :
    B.det ≠ 0 := by
  have hi : Injective B.toLinearMap := by
    intro z w he
    apply sub_eq_zero.mp
    apply (h _).mp
    rw [map_sub, sub_eq_zero]
    exact he
  let e := LinearEquiv.ofBijective B.toLinearMap ⟨hi, LinearMap.surjective_of_injective hi⟩
  have hn := Units.ne_zero (LinearEquiv.det e)
  rw [LinearEquiv.coe_det] at hn
  change LinearMap.det B.toLinearMap ≠ 0
  exact hn

theorem the_ordered_branch_has_its_actual_smooth_core_normal_matrix :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let c := sourceSheetComplexChart d y b
    let p := c.symm
    let g := orderedBranchInverse d y b
    let v := fun u z : ℂ => mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (u,0) (0,z)
    let a := Completion.surfaceCore d (p 0)
    ∃ B : ℂ → ℂ →L[ℝ] ℂ,
      (∀ u z, B u z = Complex.orthonormalBasisOneI.repr.symm
        (normalCoordinates d a (Completion.surfaceCore d (p u))
          (coreNormalTransport d (p u) ((compactTangentImage d (p u)).mkQ (v u z))))) ∧
      (B 0).det ≠ 0 ∧
      ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ c.target ∧ p u ∈ goodCorePatch d a ∧
        g (u,0) = globalProperTransform d (p u) ∧ ContDiffAt ℝ ∞ B u ∧ (B u).det ≠ 0 ∧
        ∀ z, normalVector d a (Completion.surfaceCore d (p u))
          (Complex.orthonormalBasisOneI.repr (B u z)) =
            coreNormalTransport d (p u) ((compactTangentImage d (p u)).mkQ (v u z)) ∧
          (B u z = 0 ↔ z = 0) := by
  intro K d y b G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro c p g v a
  obtain ⟨h0,hp,ht,hv⟩ := the_ordered_branch_is_transverse_through_its_center d y b
  obtain ⟨hcoord,hsm⟩ := the_core_physical_coordinates_recover_the_normal_and_vary_smoothly d a
  let C := corePhysicalCoordinates d a
  let R := Complex.orthonormalBasisOneI.repr
  let B : ℂ → ℂ →L[ℝ] ℂ := fun u =>
    R.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((C (p u)).comp ((mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (u,0)).comp
        (ContinuousLinearMap.inr ℝ ℂ ℂ)))
  have hb (u z : ℂ) : B u z = R.symm (C (p u) (v u z)) := rfl
  let U := c.target ∩ (p ⁻¹' goodCorePatch d a)
  have hgood : IsOpen (goodCorePatch d a) :=
    (surfaceChart d a).open_target.preimage G.surfaceCore_smooth.continuous
  have hopen : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hn := c.open_target.mem_nhds hu.1
    exact inter_mem hn ((hp.contMDiffAt hn).continuousAt.preimage_mem_nhds (hgood.mem_nhds hu.2))
  have hU : (0 : ℂ) ∈ U := ⟨h0,(surfaceChart_spec d a).2.1⟩
  have hzero (u : ℂ) (hu : u ∈ U) (z : ℂ) : B u z = 0 ↔ z = 0 := by
    rw [hb, map_eq_zero_iff _ R.symm.injective]
    exact ((hcoord (p u) hu.2 (v u z)).2.2).trans ((ht u hu.1).2.2.2.1 z)
  have hs : ContDiffOn ℝ ∞ B U := by
    apply contDiffOn_clm_apply.mpr
    intro z
    have hc : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,Model 2) ∞
        (fun u => C (p u) (v u z)) U :=
      hsm 𝓘(ℝ,ℂ) U p (fun u => v u z) (fun _ hu => hu.2)
        (hp.mono inter_subset_left) ((hv z).mono inter_subset_left)
    exact R.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hc.contDiffOn
  refine ⟨B,fun _ _ => rfl,nonzeroDet _ (hzero 0 hU),?_⟩
  filter_upwards [hopen.mem_nhds hU] with u hu
  refine ⟨hu.1,hu.2,(ht u hu.1).1,hs.contDiffAt (hopen.mem_nhds hu),nonzeroDet _ (hzero u hu),?_⟩
  intro z
  refine ⟨?_,hzero u hu z⟩
  change normalVector d a (Completion.surfaceCore d (p u)) (R (B u z)) = _
  rw [hb,LinearIsometryEquiv.apply_symm_apply]
  exact (hcoord (p u) hu.2 (v u z)).2.1

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let c := sourceSheetComplexChart d y b
    let p := c.symm
    let g := orderedBranchInverse d y b
    let v := fun u z : ℂ => mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (u,0) (0,z)
    let a := Completion.surfaceCore d (p 0)
    ∃ B : ℂ → ℂ →L[ℝ] ℂ,
      (∀ u z, B u z = Complex.orthonormalBasisOneI.repr.symm
        (normalCoordinates d a (Completion.surfaceCore d (p u))
          (coreNormalTransport d (p u) ((compactTangentImage d (p u)).mkQ (v u z))))) ∧
      (B 0).det ≠ 0 ∧
      ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ c.target ∧ p u ∈ goodCorePatch d a ∧
        g (u,0) = globalProperTransform d (p u) ∧ ContDiffAt ℝ ∞ B u ∧ (B u).det ≠ 0 ∧
        ∀ z, normalVector d a (Completion.surfaceCore d (p u))
          (Complex.orthonormalBasisOneI.repr (B u z)) =
            coreNormalTransport d (p u) ((compactTangentImage d (p u)).mkQ (v u z)) ∧
          (B u z = 0 ↔ z = 0) := the_ordered_branch_has_its_actual_smooth_core_normal_matrix

end KnotHolonomy.ProofExecution20261113.OriginalActualOrderedBranchHasItsSmoothCoreNormalMatrix
