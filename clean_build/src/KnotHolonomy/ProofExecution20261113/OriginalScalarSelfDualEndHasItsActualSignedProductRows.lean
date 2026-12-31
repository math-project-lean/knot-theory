import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualEndHodgeRows
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndHasItsActualTailEnergy

noncomputable section

open Set Manifold Bundle
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Manifold BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndHasItsActualSignedProductRows

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2340 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega), S.GeometryConditions →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G side p hp
      let g := S.metricData.metric
      let e := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame S side p hp 1
      let σ := ASDGeometry.endTimeSign side
      let sign := if 0 < ASDGeometry.orientationForm G q e then (1 : ℝ) else -1
      sign = σ ∧
      ∀ (β : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
        ASDGeometry.hodgeAt G g q β = β →
        let ξ := fun (i j : Fin 4) => β ![e i, e j]
        let a := fun i : Fin 3 => ξ 0 i.succ
        (∀ i j, ξ j i = -ξ i j) ∧
        ξ 2 3 = σ * a 0 ∧ ξ 3 1 = σ * a 1 ∧ ξ 1 2 = σ * a 2 ∧
        (∑ l : Fin 6, (ξ (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)) ^ 2) =
          2 * (∑ i : Fin 3, a i ^ 2) ∧
        ∀ (J : Fin 4 → Fin 4 → Fin 4 → ℝ),
          (∀ k i j, J k j i = -J k i j) →
          (∀ (k : Fin 4) (l : Fin 6),
            J k (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) =
              σ * J k (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l))
                (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))) →
          let aDt := fun i : Fin 3 => J 0 0 i.succ
          let yJet := fun j i : Fin 3 => J j.succ 0 i.succ
          let rot : Fin 3 → ℝ := ![yJet 1 2 - yJet 2 1, yJet 2 0 - yJet 0 2, yJet 0 1 - yJet 1 0]
          let div := -(∑ i : Fin 3, yJet i i)
          let δ := fun i : Fin 4 => -(∑ j : Fin 4, J j j i)
          δ 0 = -div ∧
          (∀ i : Fin 3, δ i.succ = -(aDt i - σ * rot i)) ∧
          (∑ i : Fin 4, δ i ^ 2) = (∑ i : Fin 3, (aDt i - σ * rot i) ^ 2) + div ^ 2

open ASDGeometry (pairFirst pairSecond complementaryPair)
open OriginalASDRegularSourcePRO002NativeEndMetricFrame (actualEndMetricFrame)
open OriginalASDRegularSourcePRO002NativeEndSpatialTangent
  (same_original_boundary_inclusion_derivative_is_identity)

/-- Reversing the temporal axis in each tensor slot turns the signed
complementary rows into the positive product rows of the actual tail theorem. -/
private theorem signed_product_jet_rows
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ξ : Fin 4 → Fin 4 → ℝ)
    (hSkew : ∀ i j, ξ j i = -ξ i j)
    (hRows : ∀ l : Fin 6, ξ (pairFirst l) (pairSecond l) =
      σ * ξ (pairFirst (complementaryPair l)) (pairSecond (complementaryPair l)))
    (J : Fin 4 → Fin 4 → Fin 4 → ℝ) (hJSkew : ∀ k i j, J k j i = -J k i j)
    (hJRows : ∀ (k : Fin 4) (l : Fin 6), J k (pairFirst l) (pairSecond l) =
      σ * J k (pairFirst (complementaryPair l)) (pairSecond (complementaryPair l))) :
    let aDt := fun i : Fin 3 => J 0 0 i.succ
    let yJet := fun j i : Fin 3 => J j.succ 0 i.succ
    let rot : Fin 3 → ℝ := ![yJet 1 2 - yJet 2 1, yJet 2 0 - yJet 0 2, yJet 0 1 - yJet 1 0]
    let div := -(∑ i : Fin 3, yJet i i)
    let δ := fun i : Fin 4 => -(∑ j : Fin 4, J j j i)
    δ 0 = -div ∧
    (∀ i : Fin 3, δ i.succ = -(aDt i - σ * rot i)) ∧
    (∑ i : Fin 4, δ i ^ 2) = (∑ i : Fin 3, (aDt i - σ * rot i) ^ 2) + div ^ 2 := by
  classical
  intro aDt yJet rot div δ
  have hσMul : σ * σ = 1 := by rcases hσ with h | h <;> norm_num [h]
  have hσPow : σ ^ 2 = 1 := by simpa only [pow_two] using hσMul
  have hσNe : σ ≠ 0 := by rcases hσ with h | h <;> norm_num [h]
  let w : Fin 4 → ℝ := fun i => if i = 0 then σ else 1
  have hWeight (i : Fin 4) : w i * w i = 1 := by
    by_cases hi : i = 0 <;> simp [w, hi, hσMul]
  have hPairs (l : Fin 6) :
      w (pairFirst l) * w (pairSecond l) * σ =
      w (pairFirst (complementaryPair l)) * w (pairSecond (complementaryPair l)) := by
    fin_cases l <;> simp [w, pairFirst, pairSecond, complementaryPair, hσMul]
  let ξ' := fun i j => w i * w j * ξ i j
  let J' := fun k i j => w k * (w i * w j * J k i j)
  have hSkew' (i j : Fin 4) : ξ' j i = -ξ' i j := by
    dsimp only [ξ']
    rw [hSkew i j]
    ring
  have hRows' (l : Fin 6) : ξ' (pairFirst l) (pairSecond l) =
      ξ' (pairFirst (complementaryPair l)) (pairSecond (complementaryPair l)) := by
    dsimp only [ξ']
    rw [hRows l, ← mul_assoc, hPairs l]
  have hJSkew' (k i j : Fin 4) : J' k j i = -J' k i j := by
    dsimp only [J']
    rw [hJSkew k i j]
    ring
  have hJRows' (k : Fin 4) (l : Fin 6) : J' k (pairFirst l) (pairSecond l) =
      J' k (pairFirst (complementaryPair l)) (pairSecond (complementaryPair l)) := by
    let c := complementaryPair l
    change w k * (w (pairFirst l) * w (pairSecond l) * J k (pairFirst l) (pairSecond l)) =
      w k * (w (pairFirst c) * w (pairSecond c) * J k (pairFirst c) (pairSecond c))
    apply congrArg (w k * ·)
    rw [hJRows k l, ← mul_assoc, hPairs l]
  let aDt' := fun i : Fin 3 => J' 0 0 i.succ
  let yJet' := fun j i : Fin 3 => J' j.succ 0 i.succ
  let rot' : Fin 3 → ℝ :=
    ![yJet' 1 2 - yJet' 2 1, yJet' 2 0 - yJet' 0 2, yJet' 0 1 - yJet' 1 0]
  let div' := -(∑ i : Fin 3, yJet' i i)
  let δ' := fun i : Fin 4 => -(∑ j : Fin 4, J' j j i)
  have hDrift (i : Fin 3) : aDt' i = aDt i := by
    change w 0 * (w 0 * w i.succ * J 0 0 i.succ) = J 0 0 i.succ
    rw [show w i.succ = 1 by simp [w, Fin.succ_ne_zero], mul_one, ← mul_assoc, hWeight, one_mul]
  have hY (j i : Fin 3) : yJet' j i = σ * yJet j i := by
    simp [yJet', yJet, J', w, Fin.succ_ne_zero]
  have hRot (i : Fin 3) : rot' i = σ * rot i := by
    fin_cases i <;> simp [rot', rot, hY, mul_sub]
  have hDiv : div' = σ * div := by
    dsimp only [div', div]
    simp_rw [hY]
    rw [← Finset.mul_sum]
    ring
  have hDelta (i : Fin 4) : δ' i = w i * δ i := by
    have hDiagonalWeight (j : Fin 4) : J' j j i = w i * J j j i := calc
      _ = (w j * w j) * (w i * J j j i) := by dsimp only [J']; ring
      _ = _ := by rw [hWeight, one_mul]
    dsimp only [δ', δ]
    simp_rw [hDiagonalWeight]
    rw [← Finset.mul_sum]
    ring
  obtain ⟨hNormal, hTangent, _, hEnergy⟩ :=
    OriginalScalarSelfDualEndHasItsActualTailEnergy.the_same_self_dual_product_jet_has_its_actual_codifferential_rows
      ξ' J' hSkew' hRows' hJSkew' hJRows'
  have hNormal' : δ 0 = -div := by
    change δ' 0 = -div' at hNormal
    rw [hDelta, hDiv] at hNormal
    apply mul_left_cancel₀ hσNe
    simpa [w, mul_neg] using hNormal
  have hTangent' (i : Fin 3) : δ i.succ = -(aDt i - σ * rot i) := by
    have hi := hTangent i
    change δ' i.succ = -(aDt' i - rot' i) at hi
    rw [hDelta, hDrift, hRot] at hi
    simpa [w, Fin.succ_ne_zero] using hi
  refine ⟨hNormal', hTangent', ?_⟩
  have hDeltaSquare (i : Fin 4) : δ' i ^ 2 = δ i ^ 2 := by
    rw [hDelta, mul_pow, pow_two (w i), hWeight, one_mul]
  change (∑ i : Fin 4, δ' i ^ 2) = (∑ i : Fin 3, (aDt' i - rot' i) ^ 2) + div' ^ 2 at hEnergy
  simp_rw [hDeltaSquare, hDrift, hRot] at hEnergy
  rwa [hDiv, mul_pow, hσPow, one_mul] at hEnergy

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_scalar_self_dual_end_has_its_actual_signed_product_rows :
    ExpectedWholeB2340.{u} := by
  classical
  intro K disk n omega S hGeom G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro side p ht hp q g e σ sign
  obtain ⟨E, hColumns, _, hPositive⟩ :=
    OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame.the_original_perturbed_ends_have_their_actual_signed_physical_frame
      S hGeom side p ht hp
  have hTime : E (EuclideanSpace.single 0 1) = σ • e 0 := by
    rw [hColumns]
    change ASDGeometry.endVector G side p hp (0, σ) =
      σ • ASDGeometry.endVector G side p hp (0, 1)
    have hInput : (0, σ) = σ • ((0, (1 : ℝ)) : TangentSpace Completion.ambientEndModel p) := by
      change (0, σ) = ((σ • (0 : Model 3)), σ • (1 : ℝ))
      simp
    rw [hInput]
    simp only [ASDGeometry.endVector, map_smul]
  have hSpatial (i : Fin 3) : E (EuclideanSpace.single i.succ 1) = e i.succ := by
    rw [hColumns]
    let Kb := ASDGeometry.endKnot (K := K) side
    let b := ASDGeometry.endBoundaryPoint G side p hp
    let v := SphereIntegration.patchedConeFrame Kb (n : ℝ) 1 b i
    change ASDGeometry.endVector G side p hp
      (mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b v, 0) =
      ASDGeometry.endVector G side p hp (v, 0)
    exact congrArg
      (fun L : Model 3 →L[ℝ] Model 3 => ASDGeometry.endVector G side p hp (L v, 0))
      (same_original_boundary_inclusion_derivative_is_identity Kb b)
  have hFrame : (fun i => (E (EuclideanSpace.single i (1 : ℝ)) : Model 4)) =
      Function.update e 0 (σ • e 0) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hTime.trans (Function.update_self 0 (σ • e 0) e).symm
    · exact (hSpatial j).trans
        (Function.update_of_ne (Fin.succ_ne_zero j) (σ • e 0) e).symm
  change 0 < ASDGeometry.orientationForm G q
    (fun i => E (EuclideanSpace.single i (1 : ℝ))) at hPositive
  rw [hFrame, ContinuousAlternatingMap.map_update_smul, Function.update_eq_self,
    smul_eq_mul] at hPositive
  have hσ : σ = 1 ∨ σ = -1 := by
    cases side <;> simp [σ, ASDGeometry.endTimeSign]
  have hSign : sign = σ := by
    change (if 0 < ASDGeometry.orientationForm G q e then (1 : ℝ) else -1) = σ
    rcases hσ with h | h
    · have hVolume : 0 < ASDGeometry.orientationForm G q e := by
        simpa only [h, one_mul] using hPositive
      simp [h, hVolume]
    · have hVolume : ASDGeometry.orientationForm G q e < 0 := by
        simpa only [h, neg_one_mul, neg_pos] using hPositive
      simp [h, not_lt_of_ge hVolume.le]
  refine ⟨hSign, ?_⟩
  intro β hβ ξ a
  have hN : 0 < (n : ℝ) := by exact_mod_cast hGeom.metric.1
  have hRows (l : Fin 6) : ξ (pairFirst l) (pairSecond l) =
      σ * ξ (pairFirst (complementaryPair l)) (pairSecond (complementaryPair l)) := by
    have h :=
      (OriginalASDMeasuredPRO002ActualEndHodgeRows.same_actual_end_metric_frame_has_its_physical_signed_hodge_rows
        S hGeom hN side p ht hp 1).2.2 (F := ℝ) β l
    change ASDGeometry.hodgeAt G g q β ![e (pairFirst l), e (pairSecond l)] =
      sign • β ![e (pairFirst (complementaryPair l)), e (pairSecond (complementaryPair l))] at h
    rw [hβ, hSign, smul_eq_mul] at h
    exact h
  have hSkew (i j : Fin 4) : ξ j i = -ξ i j := by
    change β ![e j, e i] = -β ![e i, e j]
    have hSwap : (![e i, e j] : Fin 2 → TangentSpace (𝓡 4) q) ∘ Equiv.swap 0 1 =
        ![e j, e i] := by
      funext l
      fin_cases l <;> rfl
    rw [← hSwap]
    exact β.map_swap (v := ![e i, e j]) (i := 0) (j := 1) (by decide)
  have h23 : ξ 2 3 = σ * a 0 := hRows 3
  have h31 : ξ 3 1 = σ * a 1 := hRows 4
  have h12 : ξ 1 2 = σ * a 2 := hRows 5
  have hσSq : σ ^ 2 = 1 := by rcases hσ with h | h <;> norm_num [h]
  have hNorm : (∑ l : Fin 6, (ξ (pairFirst l) (pairSecond l)) ^ 2) =
      2 * (∑ i : Fin 3, a i ^ 2) := by
    rw [Fin.sum_univ_six, Fin.sum_univ_three]
    change a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + ξ 2 3 ^ 2 + ξ 3 1 ^ 2 + ξ 1 2 ^ 2 = _
    rw [h23, h31, h12]
    simp only [mul_pow, hσSq, one_mul]
    ring
  exact ⟨hSkew, h23, h31, h12, hNorm, signed_product_jet_rows σ hσ ξ hSkew hRows⟩

end KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndHasItsActualSignedProductRows
