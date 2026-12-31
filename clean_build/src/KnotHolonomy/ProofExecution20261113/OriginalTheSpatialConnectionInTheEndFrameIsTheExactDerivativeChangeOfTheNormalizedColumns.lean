import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput EndRestrictionRelation)
open private endUnitary endUnitary_apply endSlice end_slice_smooth end_slice_derivative sliceParameter
  slice_off_axis slice_parameter_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private boundary_inclusion_derivative_is_invertible from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
open private endPointExt endPointExt_eq endOffAxis_open endPointExt_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
set_option synthInstance.maxHeartbeats 1900000
set_option maxRecDepth 58000
set_option maxHeartbeats 97000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSpatialConnectionInTheEndFrameIsTheExactDerivativeChangeOfTheNormalizedColumns

universe u

variable {K : Representative} {disk : ImmersedDisk K}

private theorem slice_read_smooth {G : Completion.Geometry disk} (E : FramedSU2Bundle.{u} disk G)
    (side : Bool) (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (p : UnitS3 × Completion.PositiveTime) (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
    ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2Model) ∞ (ASDReference.endSection E side s) p := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := E.bundle.normedFiber
  let := E.bundle.hermitianFiber
  let := E.bundle.realNormedFiber
  let := E.bundle.scalarTower
  let := E.bundle.totalTopology
  let := E.bundle.fiberBundle
  let := E.bundle.realVectorBundle
  let := E.bundle.complexVectorBundle
  let := E.bundle.smoothVectorBundle
  let := E.fiberBundle
  let := E.realVectorBundle
  let := E.complexVectorBundle
  let := originalFiberSmooth E
  let e := if side then E.outer else E.inner
  let ep := e.pullback (FramedLine.complementInclusion G)
  have hMem : MemTrivializationAtlas e := by dsimp only [e]; split <;> infer_instance
  let : MemTrivializationAtlas ep := ⟨⟨e, hMem, rfl⟩⟩
  let : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
  let q := ASDGeometry.endPoint G side p hp
  have hBase : endPointExt G side q p ∈ ep.baseSet := by
    rw [endPointExt_eq G side q p hp]
    change ASDGeometry.openEndMap (d := disk) side p ∈ e.baseSet
    cases side
    · exact E.inner_end ⟨(p.1, Completion.positiveTimeToEndTime p.2), rfl⟩
    · exact E.outer_end ⟨(p.1, Completion.positiveTimeToEndTime p.2), rfl⟩
  have hFrame := (ep.contMDiffAt_section_iff (IB := 𝓡 4) hBase).mp (hs (endPointExt G side q p))
  apply (hFrame.comp p (endPointExt_smooth G side q p hp)).congr_of_eventuallyEq
  filter_upwards [(endOffAxis_open G side).mem_nhds hp] with j hj
  have hRead : ASDReference.endSection E side s j =
      ASDReference.endCoefficient E side (endPointExt G side q j) (s (endPointExt G side q j)) := by
    unfold ASDReference.endSection
    rw [dite_eq_left hj, endPointExt_eq G side q j hj]
  have hCoords (r : ASDGeometry.Complement G) (t : E.Fiber r) :
      ASDReference.endCoefficient E side r t = (ep ⟨r,t⟩).2 := by cases side <;> rfl
  exact hRead.trans (hCoords _ _)

private theorem slice_velocity (G : Completion.Geometry disk) (side : Bool)
    (r : Completion.PositiveTime)
    (β : ℝ → Complement (ASDGeometry.endKnot (K := K) side)) (t : ℝ)
    (hβ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ β t) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let z := sliceParameter side r (β t)
    let hz := slice_off_axis G side r (β t)
    let u := realCurveTangent (𝓡 3) β t
    let w := mfderiv (𝓡 3) Completion.ambientEndModel (sliceParameter side r) (β t) u
    w.2 = 0 ∧ ASDGeometry.endSpatialVector G side z hz w = u ∧
      ASDGeometry.endVector G side z hz w =
        realCurveTangent (𝓡 4) (endSlice G side r ∘ β) t := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro z hz u w
  have hinc := (contMDiff_subtype_val (I := 𝓡 3)
    (U := complementOpen (ASDGeometry.endKnot (K := K) side))
    (n := ∞) (β t)).mdifferentiableAt (by simp)
  have htime : w.2 = 0 := by
    unfold w sliceParameter
    rw [mfderiv_prodMk hinc (mdifferentiableAt_const (c := r)), mfderiv_const]
    rfl
  have hspace : ASDGeometry.endSpatialVector G side z hz w = u := by
    unfold w sliceParameter
    rw [mfderiv_prodMk hinc (mdifferentiableAt_const (c := r))]
    exact (boundary_inclusion_derivative_is_invertible (β t)).inverse_apply_self u
  refine ⟨htime, hspace, ?_⟩
  have hq := (end_slice_smooth G side r (β t)).mdifferentiableAt (by simp)
  have hb := hβ.mdifferentiableAt (by simp)
  exact (end_slice_derivative G side r (β t) u).symm.trans
    (mfderiv_comp_apply t hq hb ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)).symm

private theorem read_derivative (side : Bool) (r : Completion.PositiveTime)
    (β : ℝ → Complement (ASDGeometry.endKnot (K := K) side)) (t : ℝ)
    (hβ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ β t)
    (F : UnitS3 × Completion.PositiveTime → SU2Model)
    (hF : ContMDiffAt Completion.ambientEndModel 𝓘(ℝ, SU2Model) ∞ F
      (sliceParameter side r (β t))) :
    let z := sliceParameter side r (β t)
    let w := mfderiv (𝓡 3) Completion.ambientEndModel (sliceParameter side r)
      (β t) (realCurveTangent (𝓡 3) β t)
    HasDerivAt (F ∘ (sliceParameter side r ∘ β))
      (mvfderiv Completion.ambientEndModel F z w) t := by
  intro z w
  let σ := sliceParameter (K := K) side r
  let η := σ ∘ β
  let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1
  have hdσ : MDifferentiableAt (𝓡 3) Completion.ambientEndModel σ (β t) :=
    (slice_parameter_smooth side r (β t)).mdifferentiableAt (by simp)
  have hdb := hβ.mdifferentiableAt (by simp)
  have hdη := hdσ.comp t hdb
  have hdF := hF.mdifferentiableAt (by simp)
  have hw : mfderiv 𝓘(ℝ, ℝ) Completion.ambientEndModel η t e = w :=
    mfderiv_comp_apply t hdσ hdb e
  have he : mvfderiv 𝓘(ℝ, ℝ) (F ∘ η) t e =
      mvfderiv Completion.ambientEndModel F z w := by
    rw [mvfderiv_comp_apply t hdF hdη e, hw]
    rfl
  rw [← he, mvfderiv_eq_fderiv]
  exact (mdifferentiableAt_iff_differentiableAt.mp
    (hdF.comp t hdη)).hasFDerivAt.hasDerivAt

private theorem matrix_unitary (U : SU2Model ≃ₗᵢ[ℂ] SU2Model) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let D := op.symm (U : SU2Model →L[ℂ] SU2Model)
    D * star D = 1 ∧ star D * D = 1 := by
  intro op D
  have hD : op D = (U : SU2Model →L[ℂ] SU2Model) := op.apply_symm_apply _
  have hstar : op (star D) = (U.symm : SU2Model →L[ℂ] SU2Model) := by
    calc
      op (star D) = star (op D) := map_star op D
      _ = star (U : SU2Model →L[ℂ] SU2Model) := congrArg star hD
      _ = (U.symm : SU2Model →L[ℂ] SU2Model) := U.star_eq_symm
  constructor
  · apply op.injective
    rw [map_mul, map_one]
    apply ContinuousLinearMap.ext
    intro x
    change op D (op (star D) x) = x
    rw [hstar, hD]
    exact U.apply_symm_apply x
  · apply op.injective
    rw [map_mul, map_one]
    apply ContinuousLinearMap.ext
    intro x
    change op (star D) (op D x) = x
    rw [hD, hstar]
    exact U.symm_apply_apply x

private theorem basis_entry (D : Matrix2) (i j : Fin 2) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (op D (EuclideanSpace.basisFun (Fin 2) ℂ j)) i = D i j := by
  intro op
  rw [EuclideanSpace.basisFun_apply]
  change (∑ k : Fin 2, D i k * (EuclideanSpace.single j (1 : ℂ)) k) = D i j
  simp

theorem the_actual_spatial_restriction_and_the_normalized_core_columns_differ_by_one_unitary_derivative :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (side : Bool) (r : Completion.PositiveTime) (ht : 1 < r.val),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let q := endSlice S.completion side r
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (a : P S) (χ : P S → ℝ) (β : ℝ → Z) (t : ℝ),
      let γ := q ∘ β
      let p := γ t
      let v := realCurveTangent (𝓡 4) γ t
      let u := realCurveTangent (𝓡 3) β t
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χ j)) →
      χ =ᶠ[𝓝 p] (fun _ => 1) →
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ β t →
      ∃ (D : ℝ → Matrix2) (dD : Matrix2),
        (∀ s, D s * star (D s) = 1 ∧ star (D s) * D s = 1) ∧
        (∀ s w, op (D s) (restrictedFrame E a (γ s) w) =
          ASDReference.endCoefficient E side (γ s) w) ∧
        HasDerivAt D dD t ∧
        ∀ (A : ASDConfiguration.SmoothSU2Connection E)
          (R : EndRestrictionOutput S A.val.val),
          (R.connection side r ht).val (β t) u =
            (D t * cutColumnMatrix E a χ A p v - dD) * star (D t) := by
  intro Knot disk ν omega S side r ht
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E Z q op a χ β t γ p v u hs hχ hβ
  let G := S.completion
  let σ := sliceParameter (K := Knot) side r
  let η := σ ∘ β
  have hz (s : ℝ) : ASDGeometry.openEndMap (d := disk) side (η s) ∉
      range (Completion.surfaceMap disk) := slice_off_axis G side r (β s)
  let U (s : ℝ) : SU2Model ≃ₗᵢ[ℂ] SU2Model :=
    (restrictedFrame E a (γ s)).symm.trans (endUnitary E side (η s) (hz s))
  let D (s : ℝ) : Matrix2 := op.symm (U s : SU2Model →L[ℂ] SU2Model)
  have hunit (s : ℝ) : D s * star (D s) = 1 ∧ star (D s) * D s = 1 :=
    matrix_unitary (U s)
  have hread (s : ℝ) (w : E.Fiber (γ s)) :
      op (D s) (restrictedFrame E a (γ s) w) =
        ASDReference.endCoefficient E side (γ s) w := by
    have hop : op (D s) = (U s : SU2Model →L[ℂ] SU2Model) := op.apply_symm_apply _
    rw [hop]
    change endUnitary E side (η s) (hz s)
      ((restrictedFrame E a (γ s)).symm (restrictedFrame E a (γ s) w)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact (endUnitary_apply E side (η s) (hz s) w).symm
  let F (j : Fin 2) := ASDReference.endSection E side (cutColumn E a χ j)
  have hγ : ContinuousAt γ t :=
    ((end_slice_smooth G side r (β t)).comp t hβ).continuousAt
  have hone : ∀ᶠ s in 𝓝 t, χ (γ s) = 1 := hγ.eventually hχ
  have hcolumn (s : ℝ) (h : χ (γ s) = 1) (i j : Fin 2) :
      F j (η s) i = D s i j := by
    have hc : F j (η s) = ASDReference.endCoefficient E side (γ s)
        (cutColumn E a χ j (γ s)) := by
      unfold F ASDReference.endSection
      rw [dite_eq_left (hz s)]
      rfl
    have hb : restrictedFrame E a (γ s) (cutColumn E a χ j (γ s)) =
        EuclideanSpace.basisFun (Fin 2) ℂ j := by
      simp [cutColumn, h]
    rw [hc, ← hread, hb]
    exact basis_entry (D s) i j
  let w := mfderiv (𝓡 3) Completion.ambientEndModel σ (β t) u
  let dF (j : Fin 2) := mvfderiv Completion.ambientEndModel (F j) (η t) w
  let dD : Matrix2 := fun i j => dF j i
  have hder (j : Fin 2) : HasDerivAt (F j ∘ η) (dF j) t := by
    have hF := slice_read_smooth E side (cutColumn E a χ j) (hs j) (η t) (hz t)
    exact read_derivative side r β t hβ (F j) hF
  have hD : HasDerivAt D dD t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    let L : SU2Model →L[ℝ] ℂ := PiLp.proj 2 (fun _ : Fin 2 => ℂ) i
    have hp : HasDerivAt (L ∘ (F j ∘ η)) (dD i j) t :=
      L.hasFDerivAt.comp_hasDerivAt t (hder j)
    apply hp.congr_of_eventuallyEq
    filter_upwards [hone] with s h
    exact (hcolumn s h i j).symm
  refine ⟨D, dD, hunit, hread, hD, ?_⟩
  intro A R
  let B := (R.connection side r ht).val (β t) u
  let C := cutColumnMatrix E a χ A p v
  obtain ⟨htime, hspatial, hambient⟩ := slice_velocity G side r β t hβ
  have hB : (R.connection side r ht).val
      (ASDGeometry.endBoundaryPoint G side (η t) (hz t))
      (ASDGeometry.endSpatialVector G side (η t) (hz t) w) = B := by
    change ASDGeometry.endSpatialVector G side (η t) (hz t) w = u at hspatial
    rw [hspatial]
    rfl
  have hv : ASDGeometry.endVector G side (η t) (hz t) w = v := hambient
  have hmatrix : D t * C = dD + B * D t := by
    ext i j
    let y := A.val.val (cutColumn E a χ j) p v
    have he := R.equation side r ht (cutColumn E a χ j) (hs j)
      (η t) rfl (hz t) w htime
    rw [hv, hB] at he
    have hentry := congrArg (fun z : SU2Model => z i) he
    change ASDReference.endCoefficient E side p y i =
      dF j i + ∑ k : Fin 2, B i k * F j (η t) k at hentry
    have hleft : (D t * C) i j =
        ASDReference.endCoefficient E side p y i := by
      change (D t * C) i j = ASDReference.endCoefficient E side (γ t) y i
      rw [← hread t y]
      rfl
    rw [hleft, hentry, Matrix.add_apply, Matrix.mul_apply]
    apply congrArg (fun x : ℂ => dF j i + x)
    apply Finset.sum_congr rfl
    intro k _
    rw [hcolumn t hone.self_of_nhds k j]
  change B = (D t * C - dD) * star (D t)
  rw [hmatrix, add_sub_cancel_left, mul_assoc, (hunit t).1, mul_one]

end KnotHolonomy.ProofExecution20261113.OriginalTheSpatialConnectionInTheEndFrameIsTheExactDerivativeChangeOfTheNormalizedColumns
