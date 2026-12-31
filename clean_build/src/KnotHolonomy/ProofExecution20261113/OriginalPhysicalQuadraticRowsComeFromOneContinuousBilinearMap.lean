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
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalQuadraticRowsComeFromOneContinuousBilinearMap

private def pack : (Fin 3 → Matrix2) →ₗ[ℝ] Triples where
  toFun := traceRows
  map_add' a b := by
    apply PiLp.ext
    intro p
    exact smul_add ((Real.sqrt 2)⁻¹) (a p.1 p.2.1 p.2.2) (b p.1 p.2.1 p.2.2)
  map_smul' c a := by
    apply PiLp.ext
    intro p
    exact smul_comm ((Real.sqrt 2)⁻¹) c (a p.1 p.2.1 p.2.2)

private def unpack : Triples →ₗ[ℝ] (Fin 3 → Matrix2) where
  toFun x i := Matrix.of fun j k => Real.sqrt 2 • x (i,j,k)
  map_add' x y := by
    funext i
    apply Matrix.ext
    intro j k
    exact smul_add (Real.sqrt 2) (x (i,j,k)) (y (i,j,k))
  map_smul' c x := by
    funext i
    apply Matrix.ext
    intro j k
    exact smul_comm (Real.sqrt 2) c (x (i,j,k))

private theorem unpack_trace (a : Fin 3 → Matrix2) : unpack (traceRows a) = a := by
  funext i
  apply Matrix.ext
  intro j k
  change Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • a i j k) = a i j k
  rw [smul_smul, mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul]

private def cyclic (x y : Triples) : Fin 3 → Matrix2 := fun i =>
  unpack x (coneHodgeFirst i) * unpack y (coneHodgeSecond i) -
  unpack y (coneHodgeSecond i) * unpack x (coneHodgeFirst i)

private def rightRow (x : Triples) : Triples →ₗ[ℝ] Triples where
  toFun y := pack (cyclic x y)
  map_add' y z := by
    rw [← map_add]
    apply congrArg pack
    funext i
    simp only [cyclic, map_add, Pi.add_apply, mul_add, add_mul]
    abel
  map_smul' c y := by
    change pack (cyclic x (c • y)) = c • pack (cyclic x y)
    rw [← map_smul]
    apply congrArg pack
    funext i
    simp only [cyclic, map_smul, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

private def leftRow : Triples →ₗ[ℝ] Triples →L[ℝ] Triples where
  toFun x := (rightRow x).toContinuousLinearMap
  map_add' x y := by
    apply ContinuousLinearMap.ext
    intro z
    change pack (cyclic (x + y) z) = pack (cyclic x z) + pack (cyclic y z)
    rw [← map_add]
    apply congrArg pack
    funext i
    simp only [cyclic, map_add, Pi.add_apply, mul_add, add_mul]
    abel
  map_smul' c x := by
    apply ContinuousLinearMap.ext
    intro z
    change pack (cyclic (c • x) z) = c • pack (cyclic x z)
    rw [← map_smul]
    apply congrArg pack
    funext i
    simp only [cyclic, map_smul, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem one_fixed_continuous_bilinear_map_on_physical_rows_reads_the_actual_commutator :
  ∃ Q : Triples →L[ℝ] Triples →L[ℝ] Triples,
    (∀ a b : Fin 3 → Matrix2, Q (traceRows a) (traceRows b) =
      traceRows (fun i =>
        a (coneHodgeFirst i) * b (coneHodgeSecond i) -
        b (coneHodgeSecond i) * a (coneHodgeFirst i))) ∧
    ∀ (K : Representative) (ν : ℕ) (A B : SmoothConnection K)
      (p : KnotHolonomy.Family.KnotComplement.Complement K),
      let α := formRows ν A p - formRows ν B p
      Q α α = quadraticRows ν A B p := by
  let Q := leftRow.toContinuousLinearMap
  have hQ (a b : Fin 3 → Matrix2) : Q (traceRows a) (traceRows b) =
      traceRows (fun i =>
        a (coneHodgeFirst i) * b (coneHodgeSecond i) -
        b (coneHodgeSecond i) * a (coneHodgeFirst i)) := by
    change traceRows (cyclic (traceRows a) (traceRows b)) = _
    unfold cyclic
    rw [unpack_trace, unpack_trace]
  refine ⟨Q, hQ, ?_⟩
  intro K ν A B p α
  let e := patchedConeFrame K (ν : ℝ) 1 p
  let a := fun i => A.val p (e i)
  let b := fun i => B.val p (e i)
  have hα : α = traceRows (a - b) := (map_sub pack a b).symm
  rw [hα]
  exact hQ (a - b) (a - b)

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalQuadraticRowsComeFromOneContinuousBilinearMap
