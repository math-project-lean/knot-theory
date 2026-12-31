import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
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
open private endMatrix from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

namespace KnotHolonomy.ProofExecution20261113.OriginalEndMatrixPreservesBothTheBracketAndTheRealThreeRowPairing

universe u

open private endUnitary endUnitary_apply endMatrix_action endMatrix_entry from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private frobenius_sum from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa

private theorem trace_sum (M : Fin 3 → Matrix2) :
    2 * ‖traceRows M‖ ^ 2 = ∑ l : Fin 3, ∑ i : Fin 2, ∑ j : Fin 2, ‖M l i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change 2 * ‖(Real.sqrt 2)⁻¹ • M l i j‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

private theorem pair_rows {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (M : Y →L[ℝ] Matrix2)
    (hn : ∀ x, (∑ i : Fin 2, ∑ j : Fin 2, ‖M x i j‖ ^ 2) = 2 * ‖x‖ ^ 2)
    (a b : Fin 3 → Y) :
    inner ℝ (traceRows (fun i => M (a i))) (traceRows (fun i => M (b i))) =
      ∑ i, inner ℝ (a i) (b i) := by
  let R := fun c : Fin 3 → Y => traceRows (fun i => M (c i))
  have hr (c : Fin 3 → Y) : ‖R c‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
    unfold R
    rw [trace_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hn (c i)
  have hadd : R (fun i => a i + b i) = R a + R b := by
    apply WithLp.ofLp_injective 2
    funext l
    change (Real.sqrt 2)⁻¹ • M (a l.1 + b l.1) l.2.1 l.2.2 =
      (Real.sqrt 2)⁻¹ • M (a l.1) l.2.1 l.2.2 + (Real.sqrt 2)⁻¹ • M (b l.1) l.2.1 l.2.2
    rw [map_add, Matrix.add_apply, smul_add]
  have h := hr (fun i => a i + b i)
  rw [hadd, norm_add_sq_real, hr a, hr b] at h
  simp only [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  change inner ℝ (R a) (R b) = _
  linarith only [h]

theorem the_original_unitary_end_matrix_reads_commutators_and_the_actual_real_triple_pairing :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber q) := fun q => E.hermitianFiber q
    letI : ∀ q : ASDGeometry.Complement G, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : ASDGeometry.Complement G, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G side p hp
      let M := endMatrix E side p hp
      (∀ a b : ASDAdjoint.Fiber E q,
        M (originalAdjointCommutator (E.Fiber q) a b) = M a * M b - M b * M a) ∧
      (∀ a b : Fin 3 → ASDAdjoint.Fiber E q,
        inner ℝ (traceRows (fun i => M (a i))) (traceRows (fun i => M (b i))) =
          ∑ i, inner ℝ (a i) (b i)) := by
  intro K disk ν omega S G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => E.hermitianFiber q
  let _ : ∀ q : ASDGeometry.Complement G, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : ASDGeometry.Complement G, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  intro side p hp q M
  let U := endUnitary E side p hp
  let v := fun j : Fin 2 => U.symm (EuclideanSpace.basisFun (Fin 2) ℂ j)
  let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
  have hentry (a : ASDAdjoint.Fiber E q) (i j : Fin 2) :
      M a i j = U (op a (v j)) i := by
    rw [endMatrix_entry E side p hp a i j, endUnitary_apply E side p hp]
  constructor
  · have hmul (a b : ASDAdjoint.Fiber E q) (i j : Fin 2) :
        (M a * M b) i j = U (op a (op b (v j))) i := by
      have h := congrArg (fun w : SU2Model => w i)
        (endMatrix_action E side p hp a (op b (v j)))
      rw [endUnitary_apply E side p hp, endUnitary_apply E side p hp] at h
      rw [Matrix.mul_apply]
      simp only [hentry b]
      exact h
    intro a b
    ext i j
    rw [Matrix.sub_apply, hmul a b, hmul b a, hentry]
    change U (op a (op b (v j)) - op b (op a (v j))) i = _
    rw [map_sub]
    rfl
  · let o : OrthonormalBasis (Fin 2) ℂ (E.Fiber q) := ⟨U⟩
    have ho (j : Fin 2) : o j = v j := by
      unfold v
      rw [EuclideanSpace.basisFun_apply]
      change o j = o.repr.symm (EuclideanSpace.single j 1)
      rw [← o.repr_self, LinearIsometryEquiv.symm_apply_apply]
    apply pair_rows M
    intro a
    refine Eq.trans ?_ (frobenius_sum o a)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [ho j, hentry a i j]

end KnotHolonomy.ProofExecution20261113.OriginalEndMatrixPreservesBothTheBracketAndTheRealThreeRowPairing
