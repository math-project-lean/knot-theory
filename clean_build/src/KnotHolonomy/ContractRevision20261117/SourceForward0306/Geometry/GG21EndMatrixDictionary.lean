import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndColumnDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalCoefficient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndMatrixDictionary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeEndFrameRegularity NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeCovariantCalculus NativeCurvatureUniqueness PositiveWeightSupply
open KnotHolonomy.Analysis.SU2AngularConnection
open GG21EndAdjoint GG21EndAlong GG21EndPhysical GG21EndColumnDerivative GG21PhysicalCoefficient

private def e (j : Fin 2) : SU2Model := EuclideanSpace.basisFun (Fin 2) ℂ j
private def entries (L : SU2Model →L[ℂ] SU2Model) : Matrix2 := fun i j=>L (e j) i
private theorem operator_commutator (L : SU2Model →L[ℂ] SU2Model) (B : Matrix2) (i j : Fin 2) :
    (∑k : Fin 2,B i k*L (e j) k) -
      L (WithLp.toLp 2 (fun k=>∑l : Fin 2,B k l*e j l)) i =
      (B*entries L-entries L*B) i j := by
  have hv : WithLp.toLp 2 (fun k=>∑l : Fin 2,B k l*e j l) = ∑k : Fin 2,B k j • e k := by
    ext k
    fin_cases k <;> simp [e,Fin.sum_univ_two]
  rw [hv,map_sum]
  simp [entries,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,map_smul]
  ring

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def endMatrix (side : Bool) (q : ASDGeometry.Complement S.completion) (A : Fiber S.bundle q) : Matrix2 :=
  fun i j=>nativeEndAdjointValue S.bundle side q A (e j) i

theorem endMatrix_originalFrame (side : Bool) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) (A : Fiber S.bundle q) :
    endMatrix S side q A = modelMatrix (originalAdjointEndFrame S.bundle side q hq A) := by
  funext i j
  exact (originalAdjointEndFrame_column S.bundle side q hq A (e j)).symm
    |> congrArg (fun v=>v i)

theorem originalEndTestMatrix_hasDerivAt (hS : S.GeometryConditions) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (gamma : ℝ → ASDGeometry.Complement S.completion) (t : ℝ)
    (hq : (gamma t).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (gamma t).val) (i j : Fin 2) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma t →
    let X := mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1
    let B := (S.boundary side).val (endBoundary S.completion side anchor (gamma t))
      (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) (gamma t) X)
    HasDerivAt (fun s=>endMatrix S side (gamma s) (T (gamma s)) i j)
      ((endMatrix S side (gamma t) (S.nativeAdjoint.val T (gamma t) X) -
        (B*endMatrix S side (gamma t) (T (gamma t)) -
          endMatrix S side (gamma t) (T (gamma t))*B)) i j) t := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hg
  dsimp only
  let X := mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1
  let B := (S.boundary side).val (endBoundary S.completion side anchor (gamma t))
      (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) (gamma t) X)
  let L := AdjointFiber.toEnd _ (originalAdjointEndFrame S.bundle side (gamma t) hq (T (gamma t)))
  have hcomm := operator_commutator L B i j
  change _ = (B*modelMatrix (originalAdjointEndFrame S.bundle side (gamma t) hq (T (gamma t))) -
    modelMatrix (originalAdjointEndFrame S.bundle side (gamma t) hq (T (gamma t)))*B) i j at hcomm
  rw [← endMatrix_originalFrame] at hcomm
  simp only [L,originalAdjointEndFrame_column] at hcomm
  have he := congrArg (fun v : SU2Model=>v i)
    (originalEndAdjoint_along_curve S hS side anchor T hT gamma t hq ht (e j) hg)
  rw [originalEndColumn_curve_deriv S side T hT (e j) gamma t hq hg] at he
  have hd := originalEndEntry_hasDerivAt S side T hT (e j) gamma t hq i hg
  convert hd using 1
  · rfl
  · change ((endMatrix S side (gamma t) (S.nativeAdjoint.val T (gamma t) X) -
        (B*endMatrix S side (gamma t) (T (gamma t))-endMatrix S side (gamma t) (T (gamma t))*B)) i j) = _
    change nativeEndAdjointValue S.bundle side (gamma t) (S.nativeAdjoint.val T (gamma t) X) (e j) i =
      (mvfderiv (𝓡 4) (nativeEndAdjointColumn S.bundle side T (e j)) (gamma t) X) i + (∑k : Fin 2,B i k*nativeEndAdjointValue S.bundle side (gamma t) (T (gamma t)) (e j) k) -
      nativeEndAdjointValue S.bundle side (gamma t) (T (gamma t))
        (WithLp.toLp 2 (fun k=>∑l : Fin 2,B k l*e j l)) i at he
    dsimp only [Matrix.sub_apply] at hcomm
    dsimp only [Matrix.sub_apply,endMatrix]
    linear_combination he + hcomm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndMatrixDictionary
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndMatrixDictionary.originalEndTestMatrix_hasDerivAt
