import FamilyCompactJetSupport
import FamilyLocalPairing
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2 P038.FamilyCovariantEnergy P038.FamilyJets
namespace P038.FamilyCovariantIntegral
universe u v

private theorem positive_compact_bounds {D : ℕ} {K : Set (NativeE D)} (hK : IsCompact K)
    (ρ : NativeE D → ℝ) (hρ : ContinuousOn ρ K) (hpos : ∀ x ∈ K, 0 < ρ x) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x ∈ K, a ≤ ρ x ∧ ρ x ≤ b := by
  by_cases hne : K.Nonempty
  · obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn hne hρ
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hρ
    refine ⟨ρ a,max 1 B,hpos a ha,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    intro x hx
    exact ⟨hmin hx,(le_abs_self _).trans ((hB x hx).trans (le_max_right _ _))⟩
  · exact ⟨1,1,zero_lt_one,zero_lt_one,fun x hx => (hne ⟨x,hx⟩).elim⟩

variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (Adj : ∀ i, V i ≃ₗᵢ[ℝ] NativeE 3) (C : LocalConnectionCoefficients A V)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (g : NativeMetricData A) (i : A.Chart) (q m : ℕ)
  (Rq : NativeLinearTransport A (fun i => NativeOrdered A.dimension q (V i)))
  (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)

include hC hΓ hK hKU in
theorem ordinary_continuous_compact
    (s : NativeCompactTestStages.nativeChartStage Rq i K) :
    Continuous (ordinaryEnergy Adj C i q m Rq s.val) ∧
      HasCompactSupport (ordinaryEnergy Adj C i q m Rq s.val) := by
  have hsm (a : Fin q → Fin A.dimension) :
      ContDiff ℝ ∞ (P038.FamilyCovariantExpansion.nativeBasis Adj C i q Rq s.val 0 a) := by
    apply NativeCompactTestStages.contDiff_of_compact_inside (A.domain_open i) hK hKU
    · exact P038.FamilyCovariantComparison.basisCoefficient_smooth Adj C hC hΓ s.val 0 i a
    · intro x hx
      change Adj i (s.val.val i x _) = 0
      rw [s.property.1 x hx]
      simp
  constructor
  · unfold ordinaryEnergy
    apply continuous_finsetSum
    intro p hp
    have hd : Continuous (iteratedFDeriv ℝ p.1.val
        (P038.FamilyCovariantExpansion.nativeBasis Adj C i q Rq s.val 0 p.2.1)) :=
      (hsm p.2.1).continuous_iteratedFDeriv (by simp)
    exact (((orderedEvaluation (reverseBasisTuple A.dimension p.1.val p.2.2)).continuous.comp hd).norm).pow 2
  · exact HasCompactSupport.intro hK
      (fun x hx => P038.FamilyCompactJetSupport.ordinary_energy_zero_outside (Adj:=Adj) C i K hK.isClosed s.val s.property.1 m x hx)

include hC hΓ hK hKU in
theorem original_local_integral_two_sided
    (χ ρ : A.Model → ℝ)
    (hχc : Continuous χ) (hχcompact : HasCompactSupport χ) (hχU : tsupport χ ⊆ A.domain i)
    (hχone : ∀ x ∈ K, χ x = 1)
    (hρ : ContinuousOn ρ (A.domain i)) (hρpos : ∀ x ∈ A.domain i, 0 < ρ x) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧
      ∀ s : NativeCompactTestStages.nativeChartStage Rq i K,
        (∫ x, ordinaryEnergy Adj C i q m Rq s.val x) ≤
          F * familyLocalPairing C g m i χ ρ volume s.val s.val ∧
        familyLocalPairing C g m i χ ρ volume s.val s.val ≤
          G * (∫ x, ordinaryEnergy Adj C i q m Rq s.val x) := by
  classical
  obtain ⟨F,G,hF,hG,hcomp⟩ := compact_two_sided Adj C hC hΓ g i q m Rq K hK hKU
  obtain ⟨a,b,ha,hb,hdens⟩ := positive_compact_bounds hK ρ (hρ.mono hKU) (fun x hx => hρpos x (hKU hx))
  let δ : ℝ := (A.order i : ℝ)⁻¹
  have horder : 0 < (A.order i : ℝ) := by exact_mod_cast A.order_pos i
  have hδ : 0 < δ := inv_pos.mpr horder
  refine ⟨F/(δ*a),δ*b*G,by positivity,by positivity,?_⟩
  intro s
  let E : A.Model → ℝ := ordinaryEnergy Adj C i q m Rq s.val
  let P : A.Model → ℝ := familyJetPairing C g s.val s.val m i
  have hE : Integrable E volume :=
    (ordinary_continuous_compact Adj C hC hΓ i q m Rq K hK hKU s).1.integrable_of_hasCompactSupport
      (ordinary_continuous_compact Adj C hC hΓ i q m Rq K hK hKU s).2
  have hρP : Integrable (fun x => ρ x * P x) volume := by
    have h := familyLocalPairing_integrand_integrable C g m i χ ρ volume hC hΓ
      hχc hχcompact hχU hρ s.val s.val
    rw [P038.FamilyCompactJetSupport.localized_integrand C g i K hK.isClosed s.val s.property.1 m χ ρ hKU hχone] at h
    exact h
  have hPnonneg (x : A.Model) (hx : x ∈ K) : 0 ≤ P x := by
    change 0 ≤ ∑ n ∈ Finset.range (m+1), _
    apply Finset.sum_nonneg
    intro n hn
    exact (orderedCoefficientEnergy_nonneg (Geometry.GG37.nativeMetricFrame A g i x)
      (familyJet C s.val n i x)).trans_eq
        (nativeOrderedEnergy_eq_intrinsic g i x (hKU hx) _)
  have hpoint1 (x : A.Model) : E x ≤ (F/a) * (ρ x * P x) := by
    by_cases hx : x ∈ K
    · calc
        _ ≤ F * P x := (hcomp s.val x hx).1
        _ = (F/a) * (a * P x) := by field_simp
        _ ≤ (F/a) * (ρ x * P x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdens x hx).1 (hPnonneg x hx)) (by positivity)
    · have he := P038.FamilyCompactJetSupport.ordinary_energy_zero_outside (Adj:=Adj) C i K hK.isClosed s.val s.property.1 m x hx
      have hp := P038.FamilyCompactJetSupport.covariant_energy_zero_outside C g i K hK.isClosed s.val s.property.1 m x hx
      change E x ≤ (F/a) * (ρ x * P x)
      dsimp [E,P]
      rw [he,hp]
      simp
  have hpoint2 (x : A.Model) : ρ x * P x ≤ (b*G) * E x := by
    by_cases hx : x ∈ K
    · calc
        _ ≤ b * P x := mul_le_mul_of_nonneg_right (hdens x hx).2 (hPnonneg x hx)
        _ ≤ b * (G * E x) := mul_le_mul_of_nonneg_left (hcomp s.val x hx).2 hb.le
        _ = _ := (mul_assoc _ _ _).symm
    · have he := P038.FamilyCompactJetSupport.ordinary_energy_zero_outside (Adj:=Adj) C i K hK.isClosed s.val s.property.1 m x hx
      have hp := P038.FamilyCompactJetSupport.covariant_energy_zero_outside C g i K hK.isClosed s.val s.property.1 m x hx
      dsimp [E,P]
      rw [he,hp]
      simp
  have hform : familyLocalPairing C g m i χ ρ volume s.val s.val = δ * ∫ x, ρ x * P x := by
    unfold familyLocalPairing
    rw [P038.FamilyCompactJetSupport.localized_integrand C g i K hK.isClosed s.val s.property.1 m χ ρ hKU hχone]
  constructor
  · have hi := integral_mono hE (hρP.const_mul (F/a)) hpoint1
    rw [integral_const_mul] at hi
    rw [hform]
    calc
      _ ≤ (F/a) * ∫ x, ρ x * P x := hi
      _ = (F/(δ*a)) * (δ * ∫ x, ρ x * P x) := by field_simp
  · have hi := integral_mono hρP (hE.const_mul (b*G)) hpoint2
    rw [integral_const_mul] at hi
    rw [hform]
    exact (mul_le_mul_of_nonneg_left hi hδ.le).trans_eq (by ring)

end P038.FamilyCovariantIntegral
