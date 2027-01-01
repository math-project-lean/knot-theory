import KnotHolonomy.ContractRevision20261020.NativeMatrixCartanCalculus
import KnotHolonomy.ContractRevision20261020.NativeEndFrameRegularity

/-! A faithful fixed linear coordinate map for the SAME original
rank-two section. It lets the already verified matrix Cartan calculation
act on a section without choosing another connection or bundle frame. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeEndMatrixColumn
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

def firstColumnLinear : SU2Model →ₗ[ℝ] Matrix2 where
  toFun v := fun i j => if j = 0 then v i else 0
  map_add' v w := by ext i j; by_cases hj : j = 0 <;> simp [hj]
  map_smul' t v := by ext i j; by_cases hj : j = 0 <;> simp [hj]

def firstColumn : SU2Model →L[ℝ] Matrix2 := firstColumnLinear.toContinuousLinearMap

theorem firstColumn_apply (v : SU2Model) (i j : Fin 2) :
    firstColumn v i j = if j = 0 then v i else 0 := rfl

theorem firstColumn_injective : Injective firstColumn := by
  intro v w h
  ext i
  have hi := congrArg (fun A : Matrix2 => A i 0) h
  simpa [firstColumn_apply] using hi

theorem firstColumn_matrix_mul (A : Matrix2) (v : SU2Model) :
    firstColumn (WithLp.toLp 2 (fun i => ∑ j : Fin 2, A i j * v j)) =
      A * firstColumn v := by
  ext i j
  by_cases hj : j = 0
  · subst j
    simp [firstColumn_apply, Matrix.mul_apply]
  · simp [firstColumn_apply, Matrix.mul_apply, hj]

theorem firstColumn_fderiv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P → SU2Model) (z v : P) (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (firstColumn ∘ f) z v = firstColumn (fderiv ℝ f z v) := by
  rw [(firstColumn.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
  rfl

theorem firstColumn_mvfderiv
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M]
    (f : M → SU2Model) (q : M) (X : TangentSpace (𝓡 n) q)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ,SU2Model) f q) :
    mvfderiv (𝓡 n) (firstColumn ∘ f) q X = firstColumn (mvfderiv (𝓡 n) f q X) := by
  have hc : ContMDiffAt 𝓘(ℝ,SU2Model) 𝓘(ℝ,Matrix2) ∞ firstColumn (f q) :=
    firstColumn.contDiff.contMDiff.contMDiffAt
  have h := mvfderiv_comp_apply q (hc.mdifferentiableAt (by simp)) hf X
  rw [mvfderiv_eq_fderiv] at h
  simpa only [mvfderiv, ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] using h

#print axioms firstColumn_injective
#print axioms firstColumn_matrix_mul

end KnotHolonomy.ContractRevision20261020.NativeEndMatrixColumn
