import KnotHolonomy.ContractRevision20261020.NativeModelCurvatureCyclic
import KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverCurvatureFourier

/-! Fourier regularity of the SAME full-cover cyclic lower Bianchi
term. The literal cubic cancellation is used first; the remaining
reference and first-jet factors have exactly the original jet budget. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCovariantCalculus NativeModelScalarCoordinates NativeCoverCoefficientCurvature

theorem nativeModelCurvatureLower_cyclic_localFourier {t : ℕ}
    (b : Module.Basis (Fin t) ℝ AdjointModel) (U : Set (Model 4)) (hU : IsOpen U)
    (B : CoverCoefficients) (hB : ContDiffOn ℝ ∞ B U)
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da Fref : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (s : ℝ)
    (hF : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b (nativeModelWeakCurvature a da Fref) index out) s)
    (hR : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a Fref) index out) s)
    (hD : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a da) index out) s)
    (i j k : Fin 4) (out : Fin t) :
    nativeLocalFourierSobolev U
      (fun z => nativeModelCurvatureLowerCoefficient b B a (nativeModelWeakCurvature a da Fref) i j k out z-
        nativeModelCurvatureLowerCoefficient b B a (nativeModelWeakCurvature a da Fref) j i k out z+
        nativeModelCurvatureLowerCoefficient b B a (nativeModelWeakCurvature a da Fref) k i j out z) s := by
  let F := nativeModelWeakCurvature a da Fref
  let c : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun direction v w z =>
    ∑ input : Fin t, nativeModelConnectionScalarCoefficient b B direction out input z*
      nativeModelScalarTensorCoefficient b F ![v,w] input z
  let rcoef : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun t v w =>
    nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a Fref) ![t,v,w] out
  let dcoef : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun t v w =>
    nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a da) ![t,v,w] out
  have hc (direction v w : Fin 4) : nativeLocalFourierSobolev U (c direction v w) s := by
    apply nativeLocalFourierSobolev_finsetSum Finset.univ U s
    intro input
    exact nativeLocalFourierSobolev_mul_contDiffOn hU (hF ![v,w] input)
      (nativeModelConnectionScalarCoefficient_contDiffOn b B U hB direction out input)
  have hr (t v w : Fin 4) : nativeLocalFourierSobolev U (rcoef t v w) s := hR ![t,v,w] out
  have hd (t v w : Fin 4) : nativeLocalFourierSobolev U (dcoef t v w) s := hD ![t,v,w] out
  have hcc := nativeLocalFourierSobolev_add
    (nativeLocalFourierSobolev_sub (hc i j k) (hc j i k)) (hc k i j)
  have hrc := nativeLocalFourierSobolev_add
    (nativeLocalFourierSobolev_sub (hr i j k) (hr j i k)) (hr k i j)
  have hdc := nativeLocalFourierSobolev_add
    (nativeLocalFourierSobolev_sub
      (nativeLocalFourierSobolev_sub (hd i j k) (hd i k j))
      (nativeLocalFourierSobolev_sub (hd j i k) (hd j k i)))
    (nativeLocalFourierSobolev_sub (hd k i j) (hd k j i))
  have hsum := nativeLocalFourierSobolev_add (nativeLocalFourierSobolev_add hcc hrc) hdc
  apply nativeLocalFourierSobolev_of_ae_eq hsum
  apply Eventually.of_forall
  intro z
  have hl1 := nativeModelCurvatureLowerCoefficient_eq b B a F i j k out z
  have hl2 := nativeModelCurvatureLowerCoefficient_eq b B a F j i k out z
  have hl3 := nativeModelCurvatureLowerCoefficient_eq b B a F k i j out z
  have hcancel := nativeModelWeakCurvature_cyclicBracket_coefficient b a da Fref i j k out z
  dsimp only [Pi.add_apply,Pi.sub_apply,c,rcoef,dcoef]
  dsimp only at hcancel
  rw [hl1,hl2,hl3]
  dsimp only [F] at *
  linarith

end KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial

namespace KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeModelScalarCoordinates
open NativeModelCurvaturePolynomial NativeCoverCoefficientCurvature NativeCanonicalCoverWeakPartials

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeCanonicalCoverForcingMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeCanonicalCoverForcingBorel :
    BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The forcing term uses the same full-cover canonical F and the
same original zero tensor; every H² input is derived from the original
solution and its original geometry. -/
theorem nativeCanonicalCoverCurvature_bianchiSource_localFourier_two
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (m : ℕ) (hm : 4 ≤ m)
    (u : ASDClosedGraph.OriginalSolution S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m)
    (i j k : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    nativeLocalFourierSobolev
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (nativeModelCurvatureBianchiSource ASDDomains.coefficientBasis
        (referenceCoverCoefficients S hS s)
        (nativeCanonicalCoverJet S s 1 (m-1) u.val.val 0)
        (nativeCanonicalCoverCurvature S hS s m (by omega) u) i j k out) 2 := by
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  let a := nativeCanonicalCoverJet S s 1 (m-1) u.val.val 0
  let da := nativeCanonicalCoverJet S s 1 (m-1) u.val.val ⟨1,by omega⟩
  let Fref := recoveredCoverTensor (referenceCoverCoefficients S hS s)
  have hF := nativeCanonicalCoverCurvature_localFourier_two S hS q₀ s m hm u
  have ha : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis a index out) 2 := by
    intro index out
    exact originalSobolev_canonicalCoverScalar_localFourierSobolev S hS q₀ s 1 (m-1) u.val
      2 0 (by simp; omega) index out
  have hR : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis
        (nativeModelTensorCommutator a Fref) index out) 2 := by
    apply nativeModelTensorCommutator_localFourier ASDDomains.coefficientBasis U hU a Fref 2
    intro index out index' out'
    have hc := nativeModelScalarTensorCoefficient_contDiffOn ASDDomains.coefficientBasis U Fref
      (referenceCoverTensor_contDiffOn S hS s) index' out'
    have h := nativeLocalFourierSobolev_mul_contDiffOn hU (ha index out) hc
    apply nativeLocalFourierSobolev_of_ae_eq h
    exact Eventually.of_forall (fun z => mul_comm _ _)
  have hD : ∀ index out, nativeLocalFourierSobolev U
      (nativeModelScalarTensorCoefficient ASDDomains.coefficientBasis
        (nativeModelTensorCommutator a da) index out) 2 := by
    apply nativeModelTensorCommutator_localFourier ASDDomains.coefficientBasis U hU a da 2
    intro index out index' out'
    exact originalSobolev_canonicalCoverScalar_product_localFourierSobolev S hS q₀ s
      1 (m-1) (by omega) u.val 2 0 ⟨1,by omega⟩ (by dsimp; omega) index out index' out'
  exact nativeLocalFourierSobolev_neg
    (nativeModelCurvatureLower_cyclic_localFourier ASDDomains.coefficientBasis U hU
      (referenceCoverCoefficients S hS s) (referenceCoverCoefficients_condition S hS s).1
      a da Fref 2 hF hR hD i j k out)

end KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverCurvature
