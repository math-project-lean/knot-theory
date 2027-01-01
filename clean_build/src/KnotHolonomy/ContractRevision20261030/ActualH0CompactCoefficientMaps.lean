import KnotHolonomy.ContractRevision20261030.FiniteLocalSameValueRellich
import KnotHolonomy.ContractRevision20261030.ActualCanonicalCoverScalarTests

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Finite gluing of local compact readouts of the SAME original H0 tensor.
The intermediate local-map premises are discharged by the actual primal
or adjoint local PDE callers; they are not final contract inputs. This
file only glues compact maps and reconstructs the original cover tensor.
The original geometry, metric coefficients, and physical H0 carrier are
unchanged, and no full H1 estimate or Sobolev density theorem is needed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualH0CompactCoefficientMaps
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeRellich NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualCanonicalCoverLinear ActualCanonicalCoverTensorRellich
open KnotHolonomy.ContractRevision20261030
open ActualCanonicalChartL2Map ActualCanonicalCoverScalarTests FiniteLocalSameValueRellich

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance coverTensorNormedGroup (p : ℕ) : NormedAddCommGroup (CoverTensor p) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance coverTensorNormedSpace (p : ℕ) : NormedSpace ℝ (CoverTensor p) :=
  ContinuousMultilinearMap.normedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (p : ℕ) (V : X →L[ℝ] OriginalTensorSobolevModule S p 0)

def ActualH0OrdinaryLocalCompact : Prop :=
  ∀ (q : ASDGeometry.Complement S.completion) (z0 : Model 4),
    z0 ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
      ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧
        Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
        ∀ (index : Fin p → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
          (C : Set (Model 4)), IsCompact C → C ⊆ Q →
            ∃ J : X →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume C),
              IsCompactOperator J ∧ ∀ x,
                (J x : C → ℂ) =ᵐ[nativeCompactSubsetVolume C] (fun z =>
                  (actualCanonicalChartScalar S hS q p 0 0 index out (V x) z.val : ℂ))

def ActualH0NormalLocalCompact : Prop :=
  ∀ (s : Completion.Surface d) (z0 : Model 4),
    z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧
        Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart ∧
        ∀ (index : Fin p → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
          (C : Set (Model 4)), IsCompact C → C ⊆ Q →
            ∃ J : X →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume C),
              IsCompactOperator J ∧ ∀ x,
                (J x : C → ℂ) =ᵐ[nativeCompactSubsetVolume C] (fun z =>
                  (canonicalCoverScalarCoefficient S hS s p 0 (V x) 0 index out z.val : ℂ))

theorem actualH0OrdinaryScalar_isCompact
    (hlocal : ActualH0OrdinaryLocalCompact S hS p V)
    (q : ASDGeometry.Complement S.completion)
    (index : Fin p → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    IsCompactOperator ((actualCanonicalChartL2Map S hS q p 0 0 index out P hP hPU).comp V) := by
  apply isCompactOperator_of_local_sameValue
    (chartDomain AdjointModel (V := Fiber S.bundle) q)
    (fun x => actualCanonicalChartScalar S hS q p 0 0 index out (V x))
    (fun C hC hCU x => actualCanonicalChartScalar_memLp S hS q p 0 0 index out C hC hCU (V x))
    ?_ P hP hPU _
    (fun x => actualCanonicalChartL2Map_ae S hS q p 0 0 index out P hP hPU (V x))
  intro z hz
  obtain ⟨Q,hQ,hzQ,hQU,hcompact⟩ := hlocal q z hz
  exact ⟨Q,hQ,hzQ,hQU,fun C hC hCQ => hcompact index out C hC hCQ⟩

theorem actualH0NormalScalar_isCompact
    (hlocal : ActualH0NormalLocalCompact S hS p V)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (index : Fin p → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    IsCompactOperator ((actualCoverScalarL2Map S hS q0 s P hP hPU p
      (nativeModelScalarTensorProjection KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis index out)).comp V) := by
  let R := nativeModelScalarTensorProjection KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis index out
  apply isCompactOperator_of_local_sameValue
    (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (fun x => canonicalCoverScalarCoefficient S hS s p 0 (V x) 0 index out)
    (fun C hC hCU x => R.comp_memLp' (canonicalCoverTensor_memLp S hS q0 s C hC hCU p 0 (V x) 0))
    ?_ P hP hPU _
    (fun x => actualCoverScalarL2Map_ae S hS q0 s P hP hPU p R (V x))
  intro z hz
  obtain ⟨Q,hQ,hzQ,hQU,hcompact⟩ := hlocal s z hz
  exact ⟨Q,hQ,hzQ,hQU,fun C hC hCQ => hcompact index out C hC hCQ⟩

/-- Finite algebraic reconstruction makes the existing bounded whole
cover readout compact; its canonical H0 value and original measure stay
literal. The axis is included in the compact full-cover set `P`. -/
theorem actualH0CoverTensor_isCompact
    (hlocal : ActualH0NormalLocalCompact S hS p V)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    IsCompactOperator ((actualCoverJetMap S hS q0 s P hP hPU p 0 0).comp V) := by
  classical
  obtain ⟨A,hA⟩ := actualCoverTensor_finite_reconstruction p
  let L (i : CoverTensorIndex p) : X →L[ℝ] Lp ℝ 2 (volume.restrict P) :=
    (actualCoverScalarL2Map S hS q0 s P hP hPU p
      (nativeModelScalarTensorProjection KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis i.1 i.2)).comp V
  have hLc (i : CoverTensorIndex p) : IsCompactOperator (L i) :=
    actualH0NormalScalar_isCompact S hS p V hlocal q0 s i.1 i.2 P hP hPU
  let R (i : CoverTensorIndex p) : ℝ →L[ℝ] CoverTensor p :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (A (Pi.single i 1))
  let M (i : CoverTensorIndex p) : X →L[ℝ] Lp (CoverTensor p) 2 (volume.restrict P) :=
    (R i).compLpL 2 (volume.restrict P) ∘L L i
  have hMc (i : CoverTensorIndex p) : IsCompactOperator (M i) :=
    (hLc i).clm_comp ((R i).compLpL 2 (volume.restrict P))
  have hsumCompact : IsCompactOperator
      (∑ i, M i : X →L[ℝ] Lp (CoverTensor p) 2 (volume.restrict P)) :=
    (compactOperator (RingHom.id ℝ) X (Lp (CoverTensor p) 2 (volume.restrict P))).sum_mem
      (fun i _ => hMc i)
  have he : (∑ i, M i) = (actualCoverJetMap S hS q0 s P hP hPU p 0 0).comp V := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    have hM (i : CoverTensorIndex p) :
        (M i x : Model 4 → CoverTensor p) =ᵐ[volume.restrict P]
          (fun z => actualCoverTensorCoordinates p
            (canonicalCoverTensor S hS s p 0 (V x) 0 z) i • A (Pi.single i 1)) := by
      filter_upwards [(R i).coeFn_compLpL (L i x),
        actualCoverScalarL2Map_ae S hS q0 s P hP hPU p
          (nativeModelScalarTensorProjection KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis i.1 i.2) (V x)]
        with z hz hzi
      change ((R i).compLpL 2 (volume.restrict P) (L i x) : Model 4 → CoverTensor p) z = _
      exact hz.trans (congrArg (R i) hzi)
    have hall := ae_all_iff.mpr hM
    have hsum := Lp.coeFn_finsetSum Finset.univ (fun i : CoverTensorIndex p => M i x)
    filter_upwards [hall,hsum,actualCoverJetMap_ae S hS q0 s P hP hPU p 0 0 (V x)]
      with z hz hsumz hcover
    change ((∑ i : CoverTensorIndex p, M i) x : Model 4 → CoverTensor p) z = _
    rw [sum_apply,hsumz]
    simp only [Finset.sum_apply]
    simp_rw [hz]
    exact (hA (canonicalCoverTensor S hS s p 0 (V x) 0 z)).trans hcover.symm
  rw [he] at hsumCompact
  exact hsumCompact

#print axioms actualH0OrdinaryScalar_isCompact
#print axioms actualH0NormalScalar_isCompact
#print axioms actualH0CoverTensor_isCompact
end KnotHolonomy.ContractRevision20261030.ActualH0CompactCoefficientMaps
end
