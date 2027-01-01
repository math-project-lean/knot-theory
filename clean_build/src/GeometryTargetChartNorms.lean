import GeometryTargetChartCore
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
open NativeFiniteJets NativeTargetJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
namespace P038.TargetChartNorms
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (Adj : NativeAdjointData A V)
  (R0 : NativeOrderedTensorData A V Adj 0) (Ra : NativeAlternatingTensorData A V Adj 2)
  (R2 : NativeOrderedTensorData A V Adj 2) (H : NativeHodgeTwoData A V)
  (C : LocalConnectionCoefficients A V)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (g : NativeMetricData A) (i : A.Chart) (r m : ℕ)
  (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (L : P038.TargetCoefficientEnergy.Fibre A.dimension (V i) ≃L[ℝ] NativeE r)
  (χ ρ : A.Model → ℝ)
  (hχc : Continuous χ) (hχcompact : HasCompactSupport χ) (hχU : tsupport χ ⊆ A.domain i)
  (hχnonneg : ∀ x, 0 ≤ χ x) (hχone : ∀ x ∈ K, χ x = 1)
  (hρ : ContinuousOn ρ (A.domain i)) (hρpos : ∀ x ∈ A.domain i, 0 < ρ x)

local notation "Stage" => P038.TargetChartCore.Stage R0 Ra R2 H i K
local notation "s0" => P038.TargetChartCore.scalarStage R0 Ra R2 H i K
local notation "s2" => P038.TargetChartCore.tensorStage R0 Ra R2 H i K

def physicalEnergy (s : Stage) : ℝ :=
  localJetPairing C g m i χ ρ volume (s0 s).val (s0 s).val +
  localJetPairing C g m i χ ρ volume (s2 s).val (s2 s).val

include hK in
private theorem flat_energy_zero (s : Stage) (x : A.Model) (hx : x ∉ K) :
    P038.FlatJetEnergy.energy A.dimension r m (P038.TargetChartCore.field R0 Ra R2 H i K L s) x = 0 := by
  have heq : P038.TargetChartCore.field R0 Ra R2 H i K L s =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact P038.TargetChartCore.field_zero_outside R0 Ra R2 H i K L s y hy
  unfold P038.FlatJetEnergy.energy
  apply Finset.sum_eq_zero
  intro a ha
  rw [(heq.iteratedFDeriv (𝕜:=ℝ) a.1.val).eq_of_nhds]
  simp

include hC hΓ hK hKU hχc hχcompact hχU hχnonneg hχone hρ hρpos in
/-- The actual scalar/genuine-SD target stage with its literal ordered norm.
No unrestricted tensor stage or replacement norm enters this estimate. -/
theorem core_energy_two_sided : ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ s : Stage,
    ‖P038.TargetChartCore.graph R0 Ra R2 H i K hK hKU L m s‖^2 ≤
      F * physicalEnergy Adj R0 Ra R2 H C g i m K χ ρ s ∧
    physicalEnergy Adj R0 Ra R2 H C g i m K χ ρ s ≤
      G * ‖P038.TargetChartCore.graph R0 Ra R2 H i K hK hKU L m s‖^2 := by
  classical
  let col := (Geometry.GG37.nativeColour A V Adj i).toContinuousLinearEquiv
  obtain ⟨F0,G0,hF0,hG0,hfixed⟩ := P038.TargetCoefficientEnergy.fixed_jet_two_sided col L
  obtain ⟨F10,G10,hF10,hG10,hint0⟩ := P038.CovariantIntegral.original_local_integral_two_sided
    Adj C hC hΓ g i 0 m R0 K hK hKU χ ρ hχc hχcompact hχU hχone hρ hρpos
  obtain ⟨F12,G12,hF12,hG12,hint2⟩ := P038.CovariantIntegral.original_local_integral_two_sided
    Adj C hC hΓ g i 2 m R2 K hK hKU χ ρ hχc hχcompact hχU hχone hρ hρpos
  let F1 := max F10 F12
  let G1 := max G10 G12
  have hF1 : 0 < F1 := hF10.trans_le (le_max_left _ _)
  have hG1 : 0 < G1 := hG10.trans_le (le_max_left _ _)
  refine ⟨F0*F1,G1*G0*(m+1:ℕ),mul_pos hF0 hF1,by positivity,?_⟩
  intro s
  let E0 := P038.CovariantEnergy.ordinaryEnergy Adj C i 0 m R0 (s0 s).val
  let E2 := P038.CovariantEnergy.ordinaryEnergy Adj C i 2 m R2 (s2 s).val
  let Eflat := P038.FlatJetEnergy.energy A.dimension r m (P038.TargetChartCore.field R0 Ra R2 H i K L s)
  have hE0 : Integrable E0 volume :=
    (P038.CovariantIntegral.ordinary_continuous_compact Adj C hC hΓ i 0 m R0 K hK hKU (s0 s)).1.integrable_of_hasCompactSupport
      (P038.CovariantIntegral.ordinary_continuous_compact Adj C hC hΓ i 0 m R0 K hK hKU (s0 s)).2
  have hE2 : Integrable E2 volume :=
    (P038.CovariantIntegral.ordinary_continuous_compact Adj C hC hΓ i 2 m R2 K hK hKU (s2 s)).1.integrable_of_hasCompactSupport
      (P038.CovariantIntegral.ordinary_continuous_compact Adj C hC hΓ i 2 m R2 K hK hKU (s2 s)).2
  have hEf : Integrable Eflat volume := P038.TargetChartCore.graph_energy_integrable R0 Ra R2 H i K hK hKU L m s
  have hpoint (x : A.Model) : Eflat x ≤ F0*(E0 x+E2 x) ∧ E0 x+E2 x ≤ G0*Eflat x := by
    by_cases hx : x ∈ K
    · have hf := hfixed m (P038.TargetChartCore.nativeField R0 Ra R2 H i K s) x
        ((P038.TargetChartCore.nativeField_smooth_on R0 Ra R2 H i K s).contDiffAt ((A.domain_open i).mem_nhds (hKU hx)))
      change Eflat x ≤ F0 * (P038.TensorJetEnergy.coefficientEnergy col m ((s0 s).val.val i) x +
        P038.TensorJetEnergy.coefficientEnergy col m ((s2 s).val.val i) x) ∧
        P038.TensorJetEnergy.coefficientEnergy col m ((s0 s).val.val i) x +
        P038.TensorJetEnergy.coefficientEnergy col m ((s2 s).val.val i) x ≤ G0*Eflat x at hf
      rwa [P038.TensorJetEnergy.native_coefficient_energy Adj C i 0 R0,
        P038.TensorJetEnergy.native_coefficient_energy Adj C i 2 R2] at hf
    · have hf0 := flat_energy_zero Adj R0 Ra R2 H i r m K hK L s x hx
      have h00 := P038.CompactJetSupport.ordinary_energy_zero_outside C i K hK.isClosed (s0 s).val (s0 s).property.1 m x hx
      have h20 := P038.CompactJetSupport.ordinary_energy_zero_outside C i K hK.isClosed (s2 s).val (s2 s).property.1 m x hx
      dsimp [Eflat,E0,E2]
      rw [hf0,h00,h20]
      simp
  have hfwd := integral_mono hEf ((hE0.add hE2).const_mul F0) (fun x => (hpoint x).1)
  have hrev := integral_mono (hE0.add hE2) (hEf.const_mul G0) (fun x => (hpoint x).2)
  simp only [Pi.add_apply] at hfwd hrev
  rw [integral_const_mul,integral_add hE0 hE2] at hfwd
  rw [integral_add hE0 hE2,integral_const_mul] at hrev
  have hp0 : 0 ≤ localJetPairing C g m i χ ρ volume (s0 s).val (s0 s).val :=
    localJetPairing_nonneg C g m i χ ρ volume hχnonneg (fun x hx => (hρpos x hx).le) _
  have hp2 : 0 ≤ localJetPairing C g m i χ ρ volume (s2 s).val (s2 s).val :=
    localJetPairing_nonneg C g m i χ ρ volume hχnonneg (fun x hx => (hρpos x hx).le) _
  have he0 : 0 ≤ ∫ x, E0 x := integral_nonneg (fun x => P038.CovariantEnergy.ordinaryEnergy_nonneg Adj C i 0 m R0 _ x)
  have he2 : 0 ≤ ∫ x, E2 x := integral_nonneg (fun x => P038.CovariantEnergy.ordinaryEnergy_nonneg Adj C i 2 m R2 _ x)
  have hfphysical : (∫ x, E0 x) + (∫ x, E2 x) ≤ F1 * physicalEnergy Adj R0 Ra R2 H C g i m K χ ρ s := by
    have ha := (hint0 (s0 s)).1
    have hb := (hint2 (s2 s)).1
    dsimp [physicalEnergy]
    calc
      _ ≤ F10 * localJetPairing C g m i χ ρ volume (s0 s).val (s0 s).val +
          F12 * localJetPairing C g m i χ ρ volume (s2 s).val (s2 s).val := add_le_add ha hb
      _ ≤ F1 * localJetPairing C g m i χ ρ volume (s0 s).val (s0 s).val +
          F1 * localJetPairing C g m i χ ρ volume (s2 s).val (s2 s).val :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hp0)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hp2)
      _ = _ := (mul_add _ _ _).symm
  have hrphysical : physicalEnergy Adj R0 Ra R2 H C g i m K χ ρ s ≤ G1 * ((∫ x, E0 x) + ∫ x, E2 x) := by
    calc
      _ ≤ G10 * (∫ x, E0 x) + G12 * (∫ x, E2 x) := add_le_add (hint0 (s0 s)).2 (hint2 (s2 s)).2
      _ ≤ G1 * (∫ x, E0 x) + G1 * (∫ x, E2 x) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) he0)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) he2)
      _ = _ := (mul_add _ _ _).symm
  have hn := P038.TargetChartCore.graph_energy_bounds R0 Ra R2 H i K hK hKU L m s
  constructor
  · exact hn.1.trans (hfwd.trans ((mul_le_mul_of_nonneg_left hfphysical hF0.le).trans_eq (mul_assoc _ _ _).symm))
  · calc
      _ ≤ G1*((∫ x, E0 x)+∫ x, E2 x) := hrphysical
      _ ≤ G1*(G0*∫ x, Eflat x) := mul_le_mul_of_nonneg_left hrev hG1.le
      _ ≤ G1*(G0*((m+1:ℕ)*‖P038.TargetChartCore.graph R0 Ra R2 H i K hK hKU L m s‖^2)) := by
        gcongr; exact hn.2
      _ = _ := by ring
end P038.TargetChartNorms
