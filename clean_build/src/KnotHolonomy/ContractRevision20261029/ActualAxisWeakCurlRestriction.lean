import KnotHolonomy.ContractRevision20261029.ActualConnectionWeakCurl
import KnotHolonomy.ContractRevision20261029.ContinuousWeakCurlSlice
import KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit

/-! A genuine two-dimensional weak curl identity on the original axis.
All coefficients are the continuous representatives derived from the
same original weak connection and same actual physical curvature. The
only test condition is support inside the original axis chart. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualAxisWeakCurlRestriction

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
open KnotHolonomy.ContractRevision20261029.ActualConnectionWeakCurl
open KnotHolonomy.ContractRevision20261029.ContinuousWeakCurlSlice

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance : MeasurableSpace (Complement S.completion) := borel (Complement S.completion)
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩

/-- The actual weak curvature equation restricts to the original
two-dimensional axis, including at its codimension-two exceptional set.
`actualConnectionContinuousCurl` uses the SAME `actualNormalCurvature`;
its displayed reference and bracket corrections are retained exactly.
-/
theorem actualAxisContinuousCurl_test_identity
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 2)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (φ : Model 2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ)
    (hsub : ∀ x ∈ tsupport φ,
      axisCoordinates x ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    (∫ x, actualConnectionContinuousCurl S hS s u (Fin.castAdd 2 i) (Fin.castAdd 2 j)
        out (axisCoordinates x) * φ x +
      actualConnectionCoverContinuousCoefficient S hS s u.val (fun _ => Fin.castAdd 2 j)
        out (axisCoordinates x) * fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 2) ℝ i) -
      actualConnectionCoverContinuousCoefficient S hS s u.val (fun _ => Fin.castAdd 2 i)
        out (axisCoordinates x) * fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 2) ℝ j)) = 0 := by
  let U := uniformizingSource S.completion nu (S.atlas.charts s).chart
  let V := normalFirstSplit.symm ⁻¹' U
  let A (i : Fin 2) : Model 2 × Model 2 → ℝ := fun p =>
    actualConnectionCoverContinuousCoefficient S hS s u.val (fun _ => Fin.castAdd 2 i)
      out (normalFirstSplit.symm p)
  let C : Model 2 × Model 2 → ℝ := fun p =>
    actualConnectionContinuousCurl S hS s u (Fin.castAdd 2 i) (Fin.castAdd 2 j)
      out (normalFirstSplit.symm p)
  have hV : IsOpen V :=
    (uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart).preimage
      normalFirstSplit.symm.continuous
  have hA (i : Fin 2) : ContinuousOn (A i) V :=
    (actualConnectionCoverContinuousCoefficient_spec S hS s u.val
      (fun _ => Fin.castAdd 2 i) out).1.comp normalFirstSplit.symm.continuous.continuousOn
        (fun _ hx => hx)
  have hC : ContinuousOn C V :=
    (actualConnectionContinuousCurl_continuousOn S hS s u (Fin.castAdd 2 i)
      (Fin.castAdd 2 j) out).comp normalFirstSplit.symm.continuous.continuousOn (fun _ hx => hx)
  have hweak : ∀ η : Model 2 × Model 2 → ℝ,
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V →
      (∫ p : Model 2 × Model 2, C p * η p +
        A j p * fderiv ℝ η p (0, EuclideanSpace.basisFun (Fin 2) ℝ i) -
        A i p * fderiv ℝ η p (0, EuclideanSpace.basisFun (Fin 2) ℝ j)) = 0 := by
    intro η hη hηcompact hηV
    let test : Model 4 → ℝ := fun z => η (normalFirstSplit z)
    have htest : ContDiff ℝ ∞ test := hη.comp normalFirstSplit.contDiff
    have htcompact : HasCompactSupport test :=
      hηcompact.comp_homeomorph normalFirstSplit.toHomeomorph
    have htsub : tsupport test ⊆ U := by
      intro z hz
      have h := hηV (tsupport_comp_subset_preimage η normalFirstSplit.continuous hz)
      simpa only [V, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using h
    have horiginal := actualConnectionContinuousCurl_test_identity S hS s u
      (Fin.castAdd 2 i) (Fin.castAdd 2 j) out test htest htcompact htsub
    rw [← normalFirstSplit_measurePreserving.integral_comp
      normalFirstSplit.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    convert horiginal using 1
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [A,C]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rw [normalFirstSplit_test_fderiv η hη z i, normalFirstSplit_test_fderiv η hη z j]
  have haxis (x : Model 2) : normalFirstSplit.symm (0,x) = axisCoordinates x := by
    rw [normalFirstSplit_symm_apply, map_zero, add_zero]
  have h := tangential_weak_curl_restrict_open V hV (A i) (A j) C (hA i) (hA j) hC
    (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j)
    hweak φ hφ hcompact 0 (fun x hx => by
      change normalFirstSplit.symm (0,x) ∈ U
      rw [haxis]
      exact hsub x hx)
  simpa only [A,C,haxis] using h

#print axioms normalFirstSplit_measurePreserving
#print axioms actualAxisContinuousCurl_test_identity

end KnotHolonomy.ContractRevision20261029.ActualAxisWeakCurlRestriction
end
