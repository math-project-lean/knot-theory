import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframe
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement

namespace KnotHolonomy.ProofExecution20261113.OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms

theorem the_original_cone_frame_detects_every_matrix_entry_and_both_full_native_curvature_slots :
  ∀ (K : Representative) (ν : ℕ), 0 < ν →
    (∀ M N : Fin 3 → Matrix2, traceRows M = traceRows N ↔ M = N) ∧
    (∀ (A : SmoothConnection K) (p : Complement K),
      formRows ν A p = 0 ↔ A.val p = 0) ∧
    (∀ (A B : SmoothConnection K) (p : Complement K),
      formRows ν A p = formRows ν B p ↔ A.val p = B.val p) ∧
    (∀ (A : SmoothConnection K) (p : Complement K),
      spatialRows ν A p = 0 ↔
        KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.curvature A p = 0) ∧
    (∀ A : SmoothConnection K, (∀ p, spatialRows ν A p = 0) ↔
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat A) := by
  classical
  intro K ν hν
  have hn : (ν : ℝ) ≠ 0 := (Nat.cast_pos.mpr hν).ne'
  have hinj : Function.Injective traceRows := by
    intro M N h
    funext i
    apply Matrix.ext
    intro j k
    have he := congrArg (fun t : Triples => t (i, j, k)) h
    change (Real.sqrt 2)⁻¹ • M i j k = (Real.sqrt 2)⁻¹ • N i j k at he
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have hm := congrArg (fun c : ℂ => Real.sqrt 2 • c) he
    simpa only [smul_smul, mul_inv_cancel₀ hs, one_smul] using hm
  have hzero : traceRows 0 = 0 := by
    ext a : 1
    change (Real.sqrt 2)⁻¹ • (0 : ℂ) = 0
    exact smul_zero _
  have htest (p : Complement K) (T : TangentSpace (𝓡 3) p →L[ℝ] Matrix2)
      (ht : ∀ i, T (patchedConeFrame K (ν : ℝ) 1 p i) = 0) : T = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    rw [← patchedConeFrame_expansion K hn 1 p u]
    simp only [map_sum, map_smul, ht, smul_zero, Finset.sum_const_zero, zero_apply]
  have hcurv (A : SmoothConnection K) (p : Complement K) :
      spatialRows ν A p = 0 ↔
        KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.curvature A p = 0 := by
    let e := patchedConeFrame K (ν : ℝ) 1 p
    let F := complementCurvature K A.val p
    change traceRows (fun i => F (e (coneHodgeFirst i)) (e (coneHodgeSecond i))) = 0 ↔ F = 0
    constructor
    · intro h
      have hcyc := hinj (h.trans hzero.symm)
      have h12 : F (e 1) (e 2) = 0 := congrFun hcyc 0
      have h20 : F (e 2) (e 0) = 0 := congrFun hcyc 1
      have h01 : F (e 0) (e 1) = 0 := congrFun hcyc 2
      have hself (u : TangentSpace (𝓡 3) p) : F u u = 0 :=
        complementCurvature_self K A.val p u
      have hrev (i j : Fin 3) (hij : F (e i) (e j) = 0) : F (e j) (e i) = 0 := by
        have hs := hself (e i + e j)
        rw [map_add F (e i) (e j), _root_.add_apply, map_add, map_add, hself, hself, hij,
          zero_add, zero_add, add_zero] at hs
        exact hs
      have hall (i j : Fin 3) : F (e i) (e j) = 0 := by
        fin_cases i <;> fin_cases j
        · exact hself _
        · exact h01
        · exact hrev 2 0 h20
        · exact hrev 0 1 h01
        · exact hself _
        · exact h12
        · exact h20
        · exact hrev 1 2 h12
        · exact hself _
      have hrow (i : Fin 3) : F (e i) = 0 := htest p _ (hall i)
      apply ContinuousLinearMap.ext
      intro u
      rw [← patchedConeFrame_expansion K hn 1 p u, map_sum]
      change (∑ i : Fin 3, F (patchedConeCoframe K (ν : ℝ) 1 p i u • e i)) = 0
      simp only [map_smul, hrow, smul_zero, Finset.sum_const_zero]
    · intro h
      rw [h]
      exact hzero
  refine ⟨fun _ _ => hinj.eq_iff, ?_, ?_, hcurv, ?_⟩
  · intro A p
    constructor
    · intro h
      exact htest p (A.val p) (congrFun (hinj (h.trans hzero.symm)))
    · intro h
      unfold formRows
      rw [h]
      exact hzero
  · intro A B p
    constructor
    · intro h
      apply sub_eq_zero.mp
      apply htest p
      intro i
      rw [_root_.sub_apply]
      exact sub_eq_zero.mpr (congrFun (hinj h) i)
    · intro h
      unfold formRows
      rw [h]
  · intro A
    constructor
    · intro h p u v
      exact congrArg (fun F : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] Matrix2 =>
        F u v) ((hcurv A p).mp (h p))
    · intro h p
      apply (hcurv A p).mpr
      exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => h p u v

end KnotHolonomy.ProofExecution20261113.OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms
