import KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeJetMatrix
import KnotHolonomy.ContractRevision20261029.ActualPhysicalMaximalWeakPairing

/-! Exact finite contraction of the original physical transpose. The
scalar coordinate sign is kept on the literal rough unknown. The test
jet is the actual covariant first jet; no derivative of the unknown is
introduced. These are pointwise identities, before any axis regularity
or coordinate-divergence conclusion. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeFluxPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeEndTranslation
open NativeEndParameterGeometry NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open ActualPhysicalEndTranspose ActualPhysicalEndWeakTest
open ActualEndSignedL2Readback ActualPhysicalTransposeJetMatrix
open ActualPhysicalMaximalWeakPairing

theorem actualProductTransposeJetRows_pairing
    (sigma : ℝ) (hsigma : sigma*sigma=1)
    (v : RealForm) (J : Fin 4 → Fin 4 → HilbertSU2) :
    inner ℝ v (WithLp.toLp 2 (actualProductTransposeJetRows sigma J)) =
      -(∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
        actualPhysicalCoulombCoefficient sigma r i d *
          inner ℝ (actualScalarSignCoordinates sigma v i) (J d r)) := by
  rw [← actualScalarSignCoordinates_inner sigma hsigma v
    (WithLp.toLp 2 (actualProductTransposeJetRows sigma J)),PiLp.inner_apply]
  calc
    _ = ∑ i : Fin 4, -(∑ r : Fin 4, ∑ d : Fin 4,
        actualPhysicalCoulombCoefficient sigma r i d *
          inner ℝ (actualScalarSignCoordinates sigma v i) (J d r)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hm := actualProductTransposeJetRows_matrix sigma hsigma J i
      have hsign : actualScalarSignCoordinates sigma
          (WithLp.toLp 2 (actualProductTransposeJetRows sigma J)) i =
          (if i = 0 then sigma else 1) • actualProductTransposeJetRows sigma J i := by
        fin_cases i
        · rfl
        all_goals exact (one_smul ℝ _).symm
      rw [hsign,hm]
      simp only [inner_neg_right,inner_sum,real_inner_smul_right]
    _ = _ := by
      rw [Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.sum_comm]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
  (a : CovariantTensor S.bundle 1)
  (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    SmoothTensor AdjointModel a)
  (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
  (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)

theorem actualPhysicalTranspose_pairing_finite
    (v : RealForm) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    inner ℝ v (actualPhysicalEndTestTranspose S hS z₀ side anchor a ha C hC hCend hsupp p) =
      -(∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
        actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
          inner ℝ (actualScalarSignCoordinates (if side then 1 else -1) v i)
            (actualEndFirstJetArray S z₀ side a p d r)) := by
  rw [actualPhysicalTranspose_jet_matrix S hS z₀ side a anchor ha C hC hCend hsupp p ht]
  exact actualProductTransposeJetRows_pairing _ (by cases side <;> norm_num) v _

theorem actualPhysicalTransposePairing_atPoint_finite
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi
      (nativeProductEndPoint S.completion side p) =
      -(∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
        actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
          inner ℝ (actualScalarSignCoordinates (if side then 1 else -1)
            (actualConeProductField _ u chi (p.1,p.2.val)) i)
            (actualEndFirstJetArray S z₀ side a p d r)) := by
  rw [actualPhysicalTransposePairing_atPoint S hS z₀ side anchor a ha C hC hCend hsupp u chi p ht]
  exact actualPhysicalTranspose_pairing_finite S hS z₀ side anchor a ha C hC hCend hsupp _ p ht

#print axioms actualProductTransposeJetRows_pairing
#print axioms actualPhysicalTranspose_pairing_finite
#print axioms actualPhysicalTransposePairing_atPoint_finite
end KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeFluxPairing
end
