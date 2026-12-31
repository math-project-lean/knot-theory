import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation

open private nativeHodgeLinear preferredOrientationSign native_hodge_on_metricFrame wedgeCoeff unitVec from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

open private alternating_pair_expansion pairSign from
  KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

def nativePairCoefficient (v : NativeTwoValue) (l : Fin 6)
    (c : Fin ASDDomains.coefficientDimension) : ℝ :=
  v (![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l], c)

/-- Evaluate the same native CFC readout in one literal alternating pair.
The finite vector identity is propositional, not a change of frame. -/
theorem nativePairCoefficient_nativeTwoRead
    (q : ASDGeometry.Complement S.completion) (F : NativeTwoForm S q)
    (l : Fin 6) (c : Fin ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    nativePairCoefficient (nativeTwoRead S q F) l c =
      CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
        ASDDomains.coefficientBasis q
        (F ![CovariantSobolev.metricFrame S.metricData.metric q (ASDGeometry.pairFirst l),
          CovariantSobolev.metricFrame S.metricData.metric q (ASDGeometry.pairSecond l)]) c := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis q
        (F (fun j => CovariantSobolev.metricFrame S.metricData.metric q
          (![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] j))) c = _
  have hpair : (fun j : Fin 2 => CovariantSobolev.metricFrame S.metricData.metric q
      (![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] j)) =
      ![CovariantSobolev.metricFrame S.metricData.metric q (ASDGeometry.pairFirst l),
        CovariantSobolev.metricFrame S.metricData.metric q (ASDGeometry.pairSecond l)] := by
    funext j
    fin_cases j <;> rfl
  rw [hpair]

private theorem pair_unit_wedge (l k : Fin 6) :
    wedgeCoeff (unitVec (ASDGeometry.pairFirst l))
      (unitVec (ASDGeometry.pairSecond l)) k = if k = l then 1 else 0 := by
  fin_cases l <;> fin_cases k <;>
    norm_num [wedgeCoeff, unitVec, ASDGeometry.pairFirst, ASDGeometry.pairSecond]

/-- The same signed physical Hodge operator squares to identity for every
real normed coefficient space, including the original adjoint fiber. -/
theorem original_native_hodge_twice (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
      (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] A),
      ASDGeometry.hodgeAt S.completion S.metricData.metric q
        (ASDGeometry.hodgeAt S.completion S.metricData.metric q T) = T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro A _ _ T
  let G := S.completion
  let g := S.metricData.metric
  let e := CovariantSobolev.metricFrame g q
  let pair := fun k : Fin 6 => ![e (ASDGeometry.pairFirst k), e (ASDGeometry.pairSecond k)]
  let s := preferredOrientationSign G q
  let star := ASDGeometry.hodgeAt G g q (F := A)
  have hstar (B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] A) (l : Fin 6) :
      star B (pair l) = s • B (pair (ASDGeometry.complementaryPair l)) := by
    have h := native_hodge_on_metricFrame G g q B (ASDGeometry.pairFirst l)
      (ASDGeometry.pairSecond l)
    change star B (pair l) = s •
      (∑ k : Fin 6, wedgeCoeff (unitVec (ASDGeometry.pairFirst l))
        (unitVec (ASDGeometry.pairSecond l)) k • B (pair (ASDGeometry.complementaryPair k))) at h
    simpa only [pair_unit_wedge, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using h
  have hpair (l : Fin 6) : star (star T) (pair l) = T (pair l) := by
    have hc : ASDGeometry.complementaryPair (ASDGeometry.complementaryPair l) = l := by
      fin_cases l <;> decide
    rw [hstar, hstar, hc, smul_smul]
    have hs : s * s = 1 := by
      dsimp [s, preferredOrientationSign]
      split <;> norm_num
    rw [hs, one_smul]
  have hb (i j : Fin 4) : star (star T) ![e i, e j] = T ![e i, e j] := by
    rw [alternating_pair_expansion (star (star T)) e i j, alternating_pair_expansion T e i j]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun z : A => pairSign i j k • z) (hpair k)
  let bas : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
    (CFCMetricReadout.originalMetricONB g q).toBasis.map
      (PhysicalTangentMetric.PhysicalTangent.toNative g q)
  have hbas (i : Fin 4) : bas i = e i := by
    simp [bas, e, CFCMetricReadout.originalMetricONB_full_value]
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 2 => bas)
  intro a
  have ha : (fun j : Fin 2 => bas (a j)) = ![e (a 0), e (a 1)] := by
    funext j
    fin_cases j <;> exact hbas _
  simp only [ha]
  exact hb (a 0) (a 1)

/-- The original self-dual projection has its readout in the same native fiber. -/
theorem original_selfdual_projection_value_mem_native_fiber
    (q : ASDGeometry.Complement S.completion) (F : NativeTwoForm S q) :
    nativeTwoRead S q ((1 / 2 : ℝ) •
      (F + ASDGeometry.hodgeAt S.completion S.metricData.metric q F)) ∈
      nativeSelfDualValues S q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let H := nativeHodgeLinear S.completion S.metricData.metric q (ASDAdjoint.Fiber S.bundle q)
  have hH : H (H F) = F := original_native_hodge_twice S q (ASDAdjoint.Fiber S.bundle q) F
  refine ⟨(1 / 2 : ℝ) • (F + H F), ?_, rfl⟩
  change H ((1 / 2 : ℝ) • (F + H F)) - (1 / 2 : ℝ) • (F + H F) = 0
  apply sub_eq_zero.mpr
  rw [map_smul, map_add, hH, add_comm]

/-- The original physical self-dual zero row satisfies the literal complementary
pair relation with the original preferred orientation sign. -/
theorem original_selfdual_zero_value_has_same_orientation_pair_relation
    (q : ASDGeometry.Complement S.completion) (v : NativeTwoValue)
    (hv : v ∈ nativeSelfDualValues S q) (l : Fin 6)
    (c : Fin ASDDomains.coefficientDimension) :
    nativePairCoefficient v l c = preferredOrientationSign S.completion q *
      nativePairCoefficient v (ASDGeometry.complementaryPair l) c := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨F, hF, rfl⟩ := hv
  change ASDGeometry.hodgeAt S.completion S.metricData.metric q F - F = 0 at hF
  have hstar : ASDGeometry.hodgeAt S.completion S.metricData.metric q F = F :=
    sub_eq_zero.mp hF
  have hp := native_hodge_on_metricFrame S.completion S.metricData.metric q F
    (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)
  rw [hstar] at hp
  simp only [pair_unit_wedge] at hp
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hp
  rw [nativePairCoefficient_nativeTwoRead, nativePairCoefficient_nativeTwoRead]
  rw [hp]
  let I := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  change (I (preferredOrientationSign S.completion q •
      F ![CovariantSobolev.metricFrame S.metricData.metric q
        (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)),
        CovariantSobolev.metricFrame S.metricData.metric q
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))])) c =
    preferredOrientationSign S.completion q *
      (I (F ![CovariantSobolev.metricFrame S.metricData.metric q
        (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)),
        CovariantSobolev.metricFrame S.metricData.metric q
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))])) c
  rw [map_smul]
  rfl


end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
