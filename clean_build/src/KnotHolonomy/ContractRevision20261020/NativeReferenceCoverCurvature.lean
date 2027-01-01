import KnotHolonomy.ContractRevision20261020.NativeCoverGradientRelation
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldCommutator
import KnotHolonomy.ContractRevision20261020.NativeTwoSlotAlgebra

/-! Native curvature naturality for the same original reference. The
operator curvature of the ACTUAL supplied cover coefficient B is proved
to be the adjoint action of the SAME Fref on the literal coverTangent.
The canonical recovered smooth cover tensor therefore extends that Fref.
No separate cover curvature witness is assigned. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeReferenceCoverCurvature
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeWeakCurvatureConstruction NativeCurvatureUniqueness NativeCovariantCalculus
open NativeCoverCoefficientCurvature NativeCoverCartanCalculus NativeCoverDirectionAlgebra
open NativeCoverGradientRelation NativeCoverCoordinateDifferential NativeOrbifoldBaseDifferential
open NativeGlobalChartFields NativeAdjointCartanCurvature NativeOrbifoldLiftRegularity
open NativeOrbifoldCommutator NativeTwoSlotAlgebra
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
  (C : OrbifoldChart E ν omega) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : CoverCoefficients)
  (hB : CoverConnectionCondition E C J Aref.val.val Dref B)
  (Fref : ASDClosedGraph.TwoForm E)
  (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref)

include hB hFref

/-- Equality on every genuine smooth original section, derived through
one common native coordinate family and the actual original Cartan law. -/
theorem referenceCoverCurvature_action (T : Section E) (hT : SmoothSection E J T)
    (z : OffAxisSource (G := G) ν C.chart) (v w : Model 4) :
    coverOperatorCurvature B z.val v w (localLift E C T z.val) =
      actualCommutator SU2Model
        (C.fiberIsometry z (Fref (coverPoint ν C.chart z)
          ![coverTangent ν C.chart z v, coverTangent ν C.chart z w]))
        (localLift E C T z.val) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let q := coverPoint ν C.chart z
  obtain ⟨X, hXs, hXgerm⟩ := exists_globalFixedChartFields (n := 4) q
  have hX (i : Fin 4) : ASDConfiguration.SmoothVectorField (X i) := hXs i
  have hXq : ∀ i, X i q = nativeFixedChartField q i q := mem_of_mem_nhds hXgerm
  let Ti (i : Fin 4) : Section E := fun p => Dref.val T p (X i p)
  have hTi (i : Fin 4) : SmoothSection E J (Ti i) :=
    originalAdjointCovariantContraction_smooth E J Aref Dref T hT (X i) (hX i)
  let f := localLift E C T
  let g (i : Fin 4) := localLift E C (Ti i)
  let y := coverCoordinates E C q
  let a (i : Fin 4) := gradientCoefficient y v i z.val
  let b (i : Fin 4) := gradientCoefficient y w i z.val
  let Z (k i : Fin 4) := localLift E C
    (fun p => Dref.val (Ti i) p (X k p)) z.val
  have hf : ContDiffAt ℝ ∞ f z.val :=
    (localLift_contDiffOn E J C T hT).contDiffAt (C.offAxis_open.mem_nhds z.property)
  have hg (i : Fin 4) : ContDiffAt ℝ ∞ (g i) z.val :=
    (localLift_contDiffOn E J C (Ti i) (hTi i)).contDiffAt
      (C.offAxis_open.mem_nhds z.property)
  have hy : ContDiffAt ℝ ∞ y z.val :=
    coverCoordinates_contDiffAt E C q z (mem_extChartAt_source q)
  have hBs : DifferentiableAt ℝ B z.val :=
    (hB.1.contDiffAt (C.uniformizing_open.mem_nhds z.property.1)).differentiableAt (by simp)
  have hpull (ξ : Model 4) : coverDirection B f ξ =ᶠ[𝓝 z.val]
      (fun p => ∑ i : Fin 4, gradientCoefficient y ξ i p • g i p) :=
    coverDirection_localLift_gradient_germ E C J Aref Dref B hB T hT z X hXgerm ξ
  have hgrad := coverOperatorCurvature_of_gradient_relation B f g y z.val v w hf hg hy hBs hpull
  have hD (i : Fin 4) (ξ : Model 4) :
      coverDirection B (g i) ξ z.val =
        ∑ k : Fin 4, gradientCoefficient y ξ k z.val • Z k i :=
    coverDirection_localLift_coordinate_sum E C J Aref Dref B hB (Ti i) (hTi i)
      q X z (mem_extChartAt_source q) hXq ξ
  let L : Fiber E q →L[ℝ] AdjointModel :=
    ((commutatorContinuous SU2Model).flip (C.fiberIsometry z (T q))).comp
      (C.fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap
  have hZ (k i : Fin 4) : Z k i - Z i k = L (Fref q ![X k q,X i q]) := by
    have hnative := nativeAdjointCartan_eq_actual_commutator E J Aref Dref
      Fref hFref T hT (X k) (X i) (hX k) (hX i) q
    have hbr := globalFixedChartFields_bracket_zero q X hXgerm k i
    simp only [nativeAdjointCartan, hbr, map_zero, sub_zero] at hnative
    dsimp only [Z]
    simp only [localLift, dif_pos z.property]
    change C.fiberIsometry z (Dref.val (Ti i) q (X k q)) -
      C.fiberIsometry z (Dref.val (Ti k) q (X i q)) = _
    rw [← map_sub, hnative, orbifold_actualCommutator E C z]
    rfl
  have hct (ξ : Model 4) : coverTangent ν C.chart z ξ =
      ∑ i : Fin 4, gradientCoefficient y ξ i z.val • X i q := by
    rw [coverTangent_eq_coordinate_sum E C q z (mem_extChartAt_source q) ξ]
    apply Finset.sum_congr rfl
    intro i _
    rw [hXq i]
    rfl
  have hFsum : Fref q ![coverTangent ν C.chart z v, coverTangent ν C.chart z w] =
      ∑ k : Fin 4, ∑ i : Fin 4, (a k * b i) • Fref q ![X k q,X i q] := by
    rw [hct v, hct w]
    exact twoSlot_sum (TangentSpace (𝓡 4) q) (Fiber E q)
      (Fref q).toContinuousMultilinearMap.toMultilinearMap a b (fun i => X i q)
  calc
    coverOperatorCurvature B z.val v w (localLift E C T z.val) =
        ∑ i : Fin 4, (b i • (∑ k : Fin 4, a k • Z k i) -
          a i • (∑ k : Fin 4, b k • Z k i)) := by
      rw [hgrad]
      apply Finset.sum_congr rfl
      intro i _
      rw [hD i v, hD i w]
    _ = ∑ k : Fin 4, ∑ i : Fin 4, (a k * b i) • (Z k i-Z i k) :=
      sum_antisymmetric_reindex (W := AdjointModel) a b Z
    _ = L (∑ k : Fin 4, ∑ i : Fin 4, (a k * b i) • Fref q ![X k q,X i q]) := by
      simp only [map_sum, map_smul, hZ]
    _ = L (Fref q ![coverTangent ν C.chart z v, coverTangent ν C.chart z w]) :=
      congrArg L hFsum.symm
    _ = actualCommutator SU2Model
        (C.fiberIsometry z (Fref q ![coverTangent ν C.chart z v, coverTangent ν C.chart z w]))
        (localLift E C T z.val) := by
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        localLift, dif_pos z.property]
      rfl

/-- Actual smooth original sections attain every native fiber value, so
the preceding equality is equality of the actual curvature operators. -/
theorem referenceCoverCurvature_operator (z : OffAxisSource (G := G) ν C.chart)
    (v w : Model 4) :
    coverOperatorCurvature B z.val v w = commutatorContinuous SU2Model
      (C.fiberIsometry z (Fref (coverPoint ν C.chart z)
        ![coverTangent ν C.chart z v, coverTangent ν C.chart z w])) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  apply ContinuousLinearMap.ext
  intro A
  obtain ⟨T,hT,hTq⟩ := smoothSection_value_exists (𝓡 4) AdjointModel (Fiber E)
    (coverPoint ν C.chart z) ((C.fiberIsometry z).symm A)
  have hval : localLift E C T z.val = A := by
    simp only [localLift, dif_pos z.property, hTq, LinearIsometryEquiv.apply_symm_apply]
  have h := referenceCoverCurvature_action E C J Aref Dref B hB Fref hFref T hT z v w
  rw [hval] at h
  exact h

/-- The smooth tensor built from the actual B extends the literal
pullback of this SAME Fref on every actual off-axis point. -/
theorem recoveredReferenceCoverTensor_eq (z : OffAxisSource (G := G) ν C.chart)
    (v : Fin 2 → Model 4) :
    recoveredCoverTensor B z.val v = C.fiberIsometry z
      (Fref (coverPoint ν C.chart z) (fun i => coverTangent ν C.chart z (v i))) := by
  apply recoveredCoverTensor_eq_same_curvature E C B Fref z v
  have h := referenceCoverCurvature_operator E C J Aref Dref B hB Fref hFref z (v 0) (v 1)
  have ht : ![coverTangent ν C.chart z (v 0), coverTangent ν C.chart z (v 1)] =
      (fun i => coverTangent ν C.chart z (v i)) := by
    funext i
    fin_cases i <;> rfl
  rw [ht] at h
  exact h

#print axioms referenceCoverCurvature_operator
#print axioms recoveredReferenceCoverTensor_eq

end KnotHolonomy.ContractRevision20261020.NativeReferenceCoverCurvature
