import KnotHolonomy.ContractRevision20261020.NativeEndFrameRegularity
import KnotHolonomy.ContractRevision20261020.NativeAdjointChartIsometry
import KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification

/-! The retained outer/inner rank-two end frames induce the actual
adjoint Hilbert dictionary used by the original boundary Hessian.
Every matrix entry is unitary conjugation of the original endomorphism;
its trace-Hilbert norm and its commutator are preserved exactly. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeAdjointChartIsometry NativeAdjointModelIdentification NativeWeakCurvatureConstruction

section Conjugation
universe v w
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]

/-- Literal unitary conjugation stays in the same skew-traceless fiber. -/
def nativeUnitaryAdjointConjugate (U : V ≃ₗᵢ[ℂ] W) (A : AdjointFiber V) :
    AdjointFiber W :=
  ⟨U.conjStarAlgEquiv (AdjointFiber.toEnd V A), by
    constructor
    · apply (skewAdjoint.mem_iff).mpr
      change star (U.conjStarAlgEquiv (AdjointFiber.toEnd V A)) =
        -U.conjStarAlgEquiv (AdjointFiber.toEnd V A)
      rw [← map_star]
      have hA : star (AdjointFiber.toEnd V A) = -(AdjointFiber.toEnd V A) :=
        (skewAdjoint.mem_iff).mp A.property.1
      rw [hA,map_neg]
    · change LinearMap.trace ℂ W
        (U.conjStarAlgEquiv (AdjointFiber.toEnd V A)).toLinearMap = 0
      have hconj : (U.conjStarAlgEquiv (AdjointFiber.toEnd V A)).toLinearMap =
          U.toLinearEquiv.conj (AdjointFiber.toEnd V A).toLinearMap := by
        ext x
        rfl
      rw [hconj,LinearMap.trace_conj']
      exact A.property.2⟩

theorem nativeUnitaryAdjointConjugate_apply (U : V ≃ₗᵢ[ℂ] W)
    (A : AdjointFiber V) (x : W) :
    AdjointFiber.toEnd W (nativeUnitaryAdjointConjugate U A) x =
      U (AdjointFiber.toEnd V A (U.symm x)) := rfl

def nativeUnitaryAdjointEquiv (U : V ≃ₗᵢ[ℂ] W) : AdjointFiber V ≃ₗ[ℝ] AdjointFiber W where
  toFun := nativeUnitaryAdjointConjugate U
  invFun := nativeUnitaryAdjointConjugate U.symm
  map_add' A B := by
    apply Subtype.ext
    change U.conjStarAlgEquiv (AdjointFiber.toEnd V A + AdjointFiber.toEnd V B) = _
    exact map_add U.conjStarAlgEquiv _ _
  map_smul' r A := by
    apply Subtype.ext
    change U.conjStarAlgEquiv (r • AdjointFiber.toEnd V A) =
      r • U.conjStarAlgEquiv (AdjointFiber.toEnd V A)
    exact (U.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv.restrictScalars ℝ).map_smul r _
  left_inv A := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change U.symm (U (AdjointFiber.toEnd V A (U.symm (U x)))) = AdjointFiber.toEnd V A x
    simp only [LinearIsometryEquiv.symm_apply_apply]
  right_inv A := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change U (U.symm (AdjointFiber.toEnd W A (U (U.symm x)))) = AdjointFiber.toEnd W A x
    simp only [LinearIsometryEquiv.apply_symm_apply]

theorem nativeUnitaryAdjointConjugate_norm (U : V ≃ₗᵢ[ℂ] W) (A : AdjointFiber V) :
    ‖nativeUnitaryAdjointConjugate U A‖ = ‖A‖ := by
  apply norm_eq_of_conjugation V W U.toLinearEquiv A (nativeUnitaryAdjointConjugate U A)
  ext x
  rfl

def nativeUnitaryAdjointIsometry (U : V ≃ₗᵢ[ℂ] W) : AdjointFiber V ≃ₗᵢ[ℝ] AdjointFiber W where
  toLinearEquiv := nativeUnitaryAdjointEquiv U
  norm_map' := nativeUnitaryAdjointConjugate_norm U

theorem nativeUnitaryAdjointConjugate_commutator (U : V ≃ₗᵢ[ℂ] W)
    (A B : AdjointFiber V) :
    nativeUnitaryAdjointConjugate U (actualCommutator V A B) =
      actualCommutator W (nativeUnitaryAdjointConjugate U A)
        (nativeUnitaryAdjointConjugate U B) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change U (AdjointFiber.toEnd V (actualCommutator V A B) (U.symm x)) =
    AdjointFiber.toEnd W (actualCommutator W (nativeUnitaryAdjointConjugate U A)
      (nativeUnitaryAdjointConjugate U B)) x
  simp only [actualCommutator_apply,nativeUnitaryAdjointConjugate_apply,map_sub,
    LinearIsometryEquiv.symm_apply_apply]

end Conjugation

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ImmersedCobordism
open NativeEndFrameRegularity

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

/-- The original outer/inner frame, restricted to this actual product-end
point; no frame is selected from a separate existence statement. -/
def nativeProductEndRankTwoEquiv (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    E.Fiber (ASDGeometry.endPoint G side p hp) ≃L[ℂ] SU2Model := by
  letI := G.ambientCharts
  letI := E.bundle.normedFiber; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  cases side with
  | false =>
      exact E.inner.continuousLinearEquivAt ℂ
        (Completion.innerEndMap d (p.1,Completion.positiveTimeToEndTime p.2))
        (E.inner_end ⟨(p.1,Completion.positiveTimeToEndTime p.2),rfl⟩)
  | true =>
      exact E.outer.continuousLinearEquivAt ℂ
        (Completion.outerEnd d (p.1,Completion.positiveTimeToEndTime p.2))
        (E.outer_end ⟨(p.1,Completion.positiveTimeToEndTime p.2),rfl⟩)

theorem nativeProductEndRankTwoEquiv_apply (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (v : E.Fiber (ASDGeometry.endPoint G side p hp)) :
    nativeProductEndRankTwoEquiv E side p hp v =
      ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp) v := by
  cases side <;> rfl

theorem nativeProductEndRankTwoEquiv_symm_inner (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (v w : SU2Model) :
    inner ℂ ((nativeProductEndRankTwoEquiv E side p hp).symm v)
      ((nativeProductEndRankTwoEquiv E side p hp).symm w) = inner ℂ v w := by
  letI := G.ambientCharts
  letI := E.bundle.normedFiber; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  cases side with
  | false =>
      have hb := E.inner_end ⟨(p.1,Completion.positiveTimeToEndTime p.2),rfl⟩
      have h := E.inner_unitary (p.1,Completion.positiveTimeToEndTime p.2) v w
      rw [Trivialization.symmL_apply E.inner hb,
        Trivialization.symmL_apply E.inner hb] at h
      exact h
  | true =>
      have hb := E.outer_end ⟨(p.1,Completion.positiveTimeToEndTime p.2),rfl⟩
      have h := E.outer_unitary (p.1,Completion.positiveTimeToEndTime p.2) v w
      rw [Trivialization.symmL_apply E.outer hb,
        Trivialization.symmL_apply E.outer hb] at h
      exact h

theorem nativeProductEndRankTwoEquiv_norm (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (v : E.Fiber (ASDGeometry.endPoint G side p hp)) :
    ‖nativeProductEndRankTwoEquiv E side p hp v‖ = ‖v‖ := by
  let U := nativeProductEndRankTwoEquiv E side p hp
  have h := nativeProductEndRankTwoEquiv_symm_inner E side p hp (U v) (U v)
  change inner ℂ (U.symm (U v)) (U.symm (U v)) = inner ℂ (U v) (U v) at h
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  have hn : ‖v‖ ^ 2 = ‖U v‖ ^ 2 := by
    calc
      ‖v‖ ^ 2 = RCLike.re (inner ℂ v v) := norm_sq_eq_re_inner (𝕜 := ℂ) v
      _ = RCLike.re (inner ℂ (U v) (U v)) := congrArg Complex.re h
      _ = ‖U v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (U v)).symm
  nlinarith [norm_nonneg (U v),norm_nonneg v]

def nativeProductEndUnitaryFrame (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    E.Fiber (ASDGeometry.endPoint G side p hp) ≃ₗᵢ[ℂ] SU2Model where
  toLinearEquiv := (nativeProductEndRankTwoEquiv E side p hp).toLinearEquiv
  norm_map' := nativeProductEndRankTwoEquiv_norm E side p hp

def nativeProductEndAdjointFrame (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    Fiber E (ASDGeometry.endPoint G side p hp) ≃ₗᵢ[ℝ] AdjointModel :=
  nativeUnitaryAdjointIsometry (nativeProductEndUnitaryFrame E side p hp)

def nativeProductEndHilbertFrame (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    Fiber E (ASDGeometry.endPoint G side p hp) ≃ₗᵢ[ℝ] SU2HilbertTrace.HilbertSU2 :=
  (nativeProductEndAdjointFrame E side p hp).trans nativeHilbertIsometry

/-- The original end coefficient intertwines the actual endomorphism
action with the identical model endomorphism, on every rank-two vector. -/
theorem nativeProductEndAdjointFrame_action (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (A : Fiber E (ASDGeometry.endPoint G side p hp))
    (v : E.Fiber (ASDGeometry.endPoint G side p hp)) :
    ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp)
        (AdjointFiber.toEnd _ A v) =
      AdjointFiber.toEnd SU2Model (nativeProductEndAdjointFrame E side p hp A)
        (ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp) v) := by
  rw [← nativeProductEndRankTwoEquiv_apply E side p hp,
    ← nativeProductEndRankTwoEquiv_apply E side p hp]
  change nativeProductEndUnitaryFrame E side p hp (AdjointFiber.toEnd _ A v) =
    nativeProductEndUnitaryFrame E side p hp
      (AdjointFiber.toEnd _ A ((nativeProductEndUnitaryFrame E side p hp).symm
        (nativeProductEndUnitaryFrame E side p hp v)))
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- The native 3D Hilbert coefficient retains every matrix entry of the
SAME end-frame conjugation of the actual 4D adjoint endomorphism. -/
theorem nativeProductEndHilbertFrame_matrix (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (A : Fiber E (ASDGeometry.endPoint G side p hp)) :
    SU2HilbertTrace.toMatrix (nativeProductEndHilbertFrame E side p hp A) =
      modelMatrix (nativeProductEndAdjointFrame E side p hp A) :=
  toMatrix_nativeHilbertEquiv (nativeProductEndAdjointFrame E side p hp A)

theorem nativeProductEndAdjointFrame_commutator (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (A B : Fiber E (ASDGeometry.endPoint G side p hp)) :
    nativeProductEndAdjointFrame E side p hp
      (actualCommutator (E.Fiber (ASDGeometry.endPoint G side p hp)) A B) =
      actualCommutator SU2Model (nativeProductEndAdjointFrame E side p hp A)
        (nativeProductEndAdjointFrame E side p hp B) :=
  nativeUnitaryAdjointConjugate_commutator (nativeProductEndUnitaryFrame E side p hp) A B

#print axioms nativeProductEndUnitaryFrame
#print axioms nativeProductEndAdjointFrame_action
#print axioms nativeProductEndHilbertFrame_matrix
#print axioms nativeProductEndAdjointFrame_commutator

end KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
