import GeometryRawChartCore
import GeometryCovariantIntegral
import GeometryLocalizedCompletion
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
namespace P038.RawChartNorms
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (Adj : NativeAdjointData A V) (C : LocalConnectionCoefficients A V)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (g : NativeMetricData A) (i : A.Chart) (q r m : ℕ)
  (Rq : NativeOrderedTensorData A V Adj q)
  (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (L : NativeOrdered A.dimension q (V i) ≃L[ℝ] NativeE r)
  (χ ρ : A.Model → ℝ)
  (hχc : Continuous χ) (hχcompact : HasCompactSupport χ) (hχU : tsupport χ ⊆ A.domain i)
  (hχnonneg : ∀ x, 0 ≤ χ x)
  (hρ : ContinuousOn ρ (A.domain i)) (hρpos : ∀ x ∈ A.domain i, 0 < ρ x)

/-- The literal original finiteNativeJetPreInner on its original core,
specialized to one actual chart. Its own chart-order divisor is retained. -/
def physicalForm : PreInnerProductSpace.Core ℝ
    (NativeCompactCore.Core A (fun j => NativeOrdered A.dimension q (V j)) Rq.toNativeLinearTransport) :=
  finiteNativeJetPreInner (Rq:=Rq) C g m (fun _ : Unit => i) (fun _ => χ) (fun _ => ρ)
    (fun _ => volume) hC hΓ (fun _ => hχc) (fun _ => hχcompact) (fun _ => hχU)
    (fun _ => hρ) (fun _ => hχnonneg) (fun _ x hx => (hρpos x hx).le)

def physicalInsertion : P038.RawChartCore.Stage Rq i K →ₗ[ℝ]
    completedCore (physicalForm Adj C hC hΓ g i q m Rq χ ρ hχc hχcompact hχU hχnonneg hρ hρpos) :=
  (coreInsertion (physicalForm Adj C hC hΓ g i q m Rq χ ρ hχc hχcompact hχU hχnonneg hρ hρpos)).comp
    (P038.RawChartCore.Stage Rq i K).subtype

theorem physicalInsertion_norm_sq (s : P038.RawChartCore.Stage Rq i K) :
    ‖physicalInsertion Adj C hC hΓ g i q m Rq K χ ρ hχc hχcompact hχU hχnonneg hρ hρpos s‖^2 =
      localJetPairing C g m i χ ρ volume s.val s.val := by
  change ‖coreInsertion _ s.val‖^2 = _
  rw [coreInsertion_norm_sq]
  change (∑ _ : Unit, localJetPairing C g m i χ ρ volume s.val s.val) = _
  simp

include hK in
private theorem flat_energy_zero (s : P038.RawChartCore.Stage Rq i K) (x : A.Model) (hx : x ∉ K) :
    P038.FlatJetEnergy.energy A.dimension r m (P038.RawChartCore.field Rq i K L s) x = 0 := by
  have heq : P038.RawChartCore.field Rq i K L s =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact P038.RawChartCore.field_zero_outside Rq i K L s y hy
  unfold P038.FlatJetEnergy.energy
  apply Finset.sum_eq_zero
  intro a ha
  rw [(heq.iteratedFDeriv (𝕜:=ℝ) a.1.val).eq_of_nhds]
  simp

include hC hΓ hK hKU in
theorem core_two_sided (hχone : ∀ x ∈ K, χ x = 1) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧
      ∀ s : P038.RawChartCore.Stage Rq i K,
        ‖P038.RawChartCore.graph Rq i K hK hKU L m s‖ ≤ F *
          ‖physicalInsertion Adj C hC hΓ g i q m Rq K χ ρ hχc hχcompact hχU hχnonneg hρ hρpos s‖ ∧
        ‖physicalInsertion Adj C hC hΓ g i q m Rq K χ ρ hχc hχcompact hχU hχnonneg hρ hρpos s‖ ≤ G *
          ‖P038.RawChartCore.graph Rq i K hK hKU L m s‖ := by
  classical
  obtain ⟨F0,G0,hF0,hG0,hfixed⟩ := P038.TensorJetEnergy.native_fixed_jet_two_sided Adj C i q Rq L
  obtain ⟨F1,G1,hF1,hG1,hint⟩ := P038.CovariantIntegral.original_local_integral_two_sided
    Adj C hC hΓ g i q m Rq K hK hKU χ ρ hχc hχcompact hχU hχone hρ hρpos
  let F := Real.sqrt (F0*F1)
  let G := Real.sqrt (G1*G0*(m+1 : ℕ))
  have hFp : 0 < F := Real.sqrt_pos.2 (mul_pos hF0 hF1)
  have hGp : 0 < G := Real.sqrt_pos.2 (by positivity)
  refine ⟨F,G,hFp,hGp,?_⟩
  intro s
  let E := P038.CovariantEnergy.ordinaryEnergy Adj C i q m Rq s.val
  let Eflat := P038.FlatJetEnergy.energy A.dimension r m (P038.RawChartCore.field Rq i K L s)
  have hE : Integrable E volume :=
    (P038.CovariantIntegral.ordinary_continuous_compact Adj C hC hΓ i q m Rq K hK hKU s).1.integrable_of_hasCompactSupport
      (P038.CovariantIntegral.ordinary_continuous_compact Adj C hC hΓ i q m Rq K hK hKU s).2
  have hEf : Integrable Eflat volume := P038.RawChartCore.graph_energy_integrable Rq i K hK hKU L m s
  have hpoint (x : A.Model) : Eflat x ≤ F0 * E x ∧ E x ≤ G0 * Eflat x := by
    by_cases hx : x ∈ K
    · exact hfixed m s.val x (hKU hx)
    · have hf0 := flat_energy_zero Adj i q r m Rq K hK L s x hx
      have he0 := P038.CompactJetSupport.ordinary_energy_zero_outside C i K hK.isClosed s.val s.property.1 m x hx
      change Eflat x ≤ F0 * E x ∧ E x ≤ G0 * Eflat x
      dsimp [Eflat,E]
      rw [hf0,he0]
      simp
  have hforward := integral_mono hEf (hE.const_mul F0) (fun x => (hpoint x).1)
  have hreverse := integral_mono hE (hEf.const_mul G0) (fun x => (hpoint x).2)
  rw [integral_const_mul] at hforward hreverse
  have hnorm := P038.RawChartCore.graph_energy_bounds Rq i K hK hKU L m s
  have hphys := physicalInsertion_norm_sq Adj C hC hΓ g i q m Rq K χ ρ hχc hχcompact hχU hχnonneg hρ hρpos s
  have hsquare1 : ‖P038.RawChartCore.graph Rq i K hK hKU L m s‖^2 ≤
      (F0*F1)*‖physicalInsertion Adj C hC hΓ g i q m Rq K χ ρ hχc hχcompact hχU hχnonneg hρ hρpos s‖^2 := by
    rw [hphys]
    exact hnorm.1.trans (hforward.trans ((mul_le_mul_of_nonneg_left (hint s).1 hF0.le).trans_eq (mul_assoc _ _ _).symm))
  have hsquare2 : ‖physicalInsertion Adj C hC hΓ g i q m Rq K χ ρ hχc hχcompact hχU hχnonneg hρ hρpos s‖^2 ≤
      (G1*G0*(m+1:ℕ))*‖P038.RawChartCore.graph Rq i K hK hKU L m s‖^2 := by
    rw [hphys]
    calc
      _ ≤ G1 * ∫ x, E x := (hint s).2
      _ ≤ G1 * (G0 * ∫ x, Eflat x) := mul_le_mul_of_nonneg_left hreverse hG1.le
      _ ≤ G1 * (G0 * ((m+1:ℕ)*‖P038.RawChartCore.graph Rq i K hK hKU L m s‖^2)) := by gcongr; exact hnorm.2
      _ = _ := by ring
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hFp.le (norm_nonneg _))).1
    dsimp [F]
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ F0*F1)]
    exact hsquare1
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hGp.le (norm_nonneg _))).1
    dsimp [G]
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ G1*G0*(m+1:ℕ))]
    exact hsquare2

end P038.RawChartNorms
