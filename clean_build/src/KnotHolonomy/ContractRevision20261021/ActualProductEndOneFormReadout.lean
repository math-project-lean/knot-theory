import KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization

/-!
The SAME physical cotangent-adjoint value is read in the actual product
tangent basis and the retained actual Hilbert fiber frame. The inverse is
literal basis reconstruction in that same fiber, not a newly chosen field.

The equivalence below is LINEAR. The operator norm of a ContinuousLinearMap
is not its tensor Hilbert-Schmidt norm. The separate norm formulas use the
original tensor Hilbert-Schmidt expression and the revised pointwise scalar
norm. They do not claim global measurability, product measure, completed-space
isometry, or graph conjugacy. SOURCE-ONLY; no native validation yet.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2HilbertTrace SU2OneForm
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeMetricCoordinates
open NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (z₀ : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
  (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
  (E : FramedSU2Bundle.{u} d G)

/-- The actual four coefficients of this one physical cotangent value. -/
def actualOneFormCoordinates
    (L : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) →L[ℝ]
      Fiber E (ASDGeometry.endPoint G side p hp)) : RealForm :=
  WithLp.toLp 2 (fun i => nativeProductEndHilbertFrame E side p hp
    (L (actualProductEndFrame G nu z₀ side p hp i)))

/-- This is the ordered rank-one Hilbert-Schmidt norm, not the CLM norm. -/
theorem actualOneFormCoordinates_norm_sq
    (L : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) →L[ℝ]
      Fiber E (ASDGeometry.endPoint G side p hp)) :
    ‖actualOneFormCoordinates G nu z₀ side p hp E L‖^2 =
      ∑ i : Fin 4, ‖L (actualProductEndFrame G nu z₀ side p hp i)‖^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [actualOneFormCoordinates, PiLp.toLp_apply,
    real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]

variable (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
  (ht : 1 < p.2.val)

/-- Same-fiber reconstruction from the actual product tangent basis. -/
def actualOneFormReconstruct (w : RealForm) :
    TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) →L[ℝ]
      Fiber E (ASDGeometry.endPoint G side p hp) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact ((actualProductEndTangentBasis G nu z₀ side p hp D hD ht).constr ℝ
    (fun i => (nativeProductEndHilbertFrame E side p hp).symm (w i))).toContinuousLinearMap

theorem actualOneFormReconstruct_atFrame (w : RealForm) (i : Fin 4) :
    actualOneFormReconstruct G nu z₀ side p hp E D hD ht w
        (actualProductEndFrame G nu z₀ side p hp i) =
      (nativeProductEndHilbertFrame E side p hp).symm (w i) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  change ((actualProductEndTangentBasis G nu z₀ side p hp D hD ht).constr ℝ
    (fun j => (nativeProductEndHilbertFrame E side p hp).symm (w j)))
      (actualProductEndFrame G nu z₀ side p hp i) = _
  rw [← actualProductEndTangentBasis_apply G nu z₀ side p hp D hD ht i]
  exact Module.Basis.constr_basis _ _ _ _

theorem actualOneFormCoordinates_reconstruct (w : RealForm) :
    actualOneFormCoordinates G nu z₀ side p hp E
      (actualOneFormReconstruct G nu z₀ side p hp E D hD ht w) = w := by
  apply PiLp.ext
  intro i
  change nativeProductEndHilbertFrame E side p hp
    (actualOneFormReconstruct G nu z₀ side p hp E D hD ht w
      (actualProductEndFrame G nu z₀ side p hp i)) = w i
  rw [actualOneFormReconstruct_atFrame, LinearIsometryEquiv.apply_symm_apply]

theorem actualOneFormReconstruct_coordinates
    (L : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) →L[ℝ]
      Fiber E (ASDGeometry.endPoint G side p hp)) :
    actualOneFormReconstruct G nu z₀ side p hp E D hD ht
      (actualOneFormCoordinates G nu z₀ side p hp E L) = L := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let b := actualProductEndTangentBasis G nu z₀ side p hp D hD ht
  have he : (actualOneFormReconstruct G nu z₀ side p hp E D hD ht
      (actualOneFormCoordinates G nu z₀ side p hp E L)).toLinearMap = L.toLinearMap := by
    apply b.ext
    intro i
    change actualOneFormReconstruct G nu z₀ side p hp E D hD ht
      (actualOneFormCoordinates G nu z₀ side p hp E L) (b i) = L (b i)
    dsimp only [b]
    rw [actualProductEndTangentBasis_apply, actualOneFormReconstruct_atFrame]
    exact (nativeProductEndHilbertFrame E side p hp).symm_apply_apply _
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun A => A v) he

/-- Only the actual pointwise linear equivalence is asserted. -/
def actualOneFormCoordinatesLinearEquiv :
    (TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) →L[ℝ]
      Fiber E (ASDGeometry.endPoint G side p hp)) ≃ₗ[ℝ] RealForm where
  toFun := actualOneFormCoordinates G nu z₀ side p hp E
  invFun := actualOneFormReconstruct G nu z₀ side p hp E D hD ht
  left_inv := actualOneFormReconstruct_coordinates G nu z₀ side p hp E D hD ht
  right_inv := actualOneFormCoordinates_reconstruct G nu z₀ side p hp E D hD ht
  map_add' L M := by
    apply PiLp.ext
    intro i
    simp [actualOneFormCoordinates, map_add]
  map_smul' c L := by
    apply PiLp.ext
    intro i
    simp [actualOneFormCoordinates, map_smul]

private theorem sum_finOne {A : Type*} [AddCommMonoid A]
    (f : (Fin 1 → Fin 4) → A) :
    (∑ i, f i) = ∑ k : Fin 4, f (fun _ => k) := by
  exact (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 4)).symm f).symm

variable {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)

/-- The revised scalar norm of this same rank-one tensor is its original
ordered norm in the actual product frame. Both fiber and tangent changes
are pointwise identities; no old vector MemLp is imported. -/
theorem actualOneForm_revised_norm_sq_productEnd
    (hS : S.GeometryConditions) (a : CovariantTensor S.bundle 1)
    (z₀ : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) a
      (ASDGeometry.endPoint S.completion side p hp)‖^2 =
      ∑ i : Fin 4, ‖oneFormLinear a (ASDGeometry.endPoint S.completion side p hp)
        (actualProductEndFrame S.completion nu z₀ side p hp i)‖^2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  rw [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original]
  have he := actualWeightedTensor_norm_sq_in_basis AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis a (ASDGeometry.endPoint S.completion side p hp)
    (actualProductEndTangentBasis S.completion nu z₀ side p hp S.metricData hS.metric ht)
  rw [actualProductEndTangentBasis_gram, inv_one] at he
  simpa [sum_finOne, Fin.prod_univ_one, Matrix.one_apply,
    actualProductEndTangentBasis_apply, oneFormLinear_apply, real_inner_self_eq_norm_sq] using he

#print axioms actualOneFormCoordinates_norm_sq
#print axioms actualOneFormReconstruct_atFrame
#print axioms actualOneFormCoordinates_reconstruct
#print axioms actualOneFormReconstruct_coordinates
#print axioms actualOneFormCoordinatesLinearEquiv
#print axioms actualOneForm_revised_norm_sq_productEnd
end KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
