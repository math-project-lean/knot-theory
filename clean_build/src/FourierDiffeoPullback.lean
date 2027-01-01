import FourierDiffeoJetBound
import FourierDiffeoIntegral
import OriginalReconstructionExtension
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 550000
open Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeWeakJetFaithfulness
namespace P038.DiffeoPullback
variable {d r t : ℕ} {U K : Set (NativeE d)}
  (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
  (A : NativeE d → NativeE r →L[ℝ] NativeE t) (g : NativeE d → NativeE d)
  (hA : ContDiffOn ℝ ∞ A U) (hg : ContDiffOn ℝ ∞ g U)
  (hAzero : ∀ x ∉ K, A x = 0)

include hAzero in
theorem field_zero (f : NativeE d → NativeE r) (x : NativeE d) (hx : x ∉ K) :
    A x (f (g x)) = 0 := by rw [hAzero x hx]; rfl

include hK hKU hU hA hg hAzero in
theorem field_smooth (f : SchwartzMap (NativeE d) (NativeE r)) :
    ContDiff ℝ ∞ (fun x => A x (f (g x))) :=
  NativeCompactTestStages.contDiff_of_compact_inside hU hK hKU (fun x => A x (f (g x)))
    (hA.clm_apply (f.smooth'.comp_contDiffOn hg)) (field_zero A g hAzero f)

def schwartz : SchwartzMap (NativeE d) (NativeE r) →ₗ[ℝ] SchwartzMap (NativeE d) (NativeE t) where
  toFun f := (HasCompactSupport.intro hK (field_zero A g hAzero f)).toSchwartzMap
    (field_smooth hU hK hKU A g hA hg hAzero f)
  map_add' f h := by apply SchwartzMap.ext; intro x; exact (A x).map_add _ _
  map_smul' c f := by apply SchwartzMap.ext; intro x; exact (A x).map_smul _ _

def core (m : ℕ) : SchwartzGraphCore d r m →ₗ[ℝ] SchwartzGraphCompletion d t m :=
  UniformSpace.Completion.toComplL.toLinearMap.comp
    (show SchwartzGraphCore d r m →ₗ[ℝ] SchwartzGraphCore d t m from
      schwartz hU hK hKU A g hA hg hAzero)

theorem flat_energy_continuous (m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r)) :
    Continuous (FlatJetEnergy.energy d r m (fun y => f y)) := by
  unfold FlatJetEnergy.energy
  apply continuous_finsetSum
  intro a ha
  exact (((orderedEvaluation (reverseBasisTuple d a.1.val a.2)).continuous.comp
    (f.smooth'.continuous_iteratedFDeriv (by simp))).norm).pow 2

include hK hAzero in
theorem flat_energy_zero (m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r))
    (x : NativeE d) (hx : x ∉ K) :
    FlatJetEnergy.energy d t m (fun y => A y (f (g y))) x = 0 := by
  have heq : (fun y => A y (f (g y))) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact field_zero A g hAzero f y hy
  unfold FlatJetEnergy.energy
  apply Finset.sum_eq_zero
  intro a ha
  rw [(heq.iteratedFDeriv (𝕜:=ℝ) a.1.val).eq_of_nhds]
  simp

variable (hginj : Set.InjOn g K) (hdet : ∀ x ∈ U, (fderiv ℝ g x).det ≠ 0)

include hginj hdet in
/-- A compactly supported smooth matrix times a smooth local diffeomorphism
acts boundedly on each SAME original finite-order graph completion. -/
theorem core_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : SchwartzGraphCore d r m,
      ‖core hU hK hKU A g hA hg hAzero m f‖ ≤ C * ‖(f : SchwartzGraphCompletion d r m)‖ := by
  obtain ⟨C₀,hC₀,hpoint⟩ := DiffeoJetBound.compact_energy_bound (m:=m) hU hK hKU A g hA hg
  obtain ⟨J,hJ,hchange⟩ := DiffeoIntegral.compact_pullback_bound hU hK hKU g hg hginj hdet
  let B : ℝ := (Fintype.card (JetIndex d m):ℝ)*C₀*OperatorJetEnergy.energyConstant d r m
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₀.le)
    (OperatorJetEnergy.energyConstant_pos d r m).le
  refine ⟨Real.sqrt (B*J*(m+1:ℕ)),Real.sqrt_nonneg _,?_⟩
  intro f
  let φ := schwartzReadout d r m f
  let ψ := schwartz hU hK hKU A g hA hg hAzero φ
  let Ei := FlatJetEnergy.energy d r m (fun y => φ y)
  let Eo := FlatJetEnergy.energy d t m (fun y => ψ y)
  have hi : Integrable Ei volume := FlatJetEnergy.schwartz_energy_integrable d r m φ
  have ho : Integrable Eo volume := FlatJetEnergy.schwartz_energy_integrable d t m ψ
  have hgEi : IntegrableOn (fun x => Ei (g x)) K volume :=
    ((flat_energy_continuous m φ).comp_continuousOn (hg.continuousOn.mono hKU)).integrableOn_compact hK
  have hpoint' (x : NativeE d) (hx : x ∈ K) : Eo x ≤ B * Ei (g x) := by
    have hp := hpoint (fun y => φ y) φ.smooth' x hx
    calc
      _ ≤ (Fintype.card (JetIndex d m):ℝ) * OperatorJetEnergy.energy d t m (fun y => A y (φ (g y))) x :=
        OperatorJetEnergy.flat_le_energy d t m _ x
      _ ≤ (Fintype.card (JetIndex d m):ℝ) * (C₀ * OperatorJetEnergy.energy d r m (fun y => φ y) (g x)) :=
        mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ ≤ (Fintype.card (JetIndex d m):ℝ) * (C₀ * (OperatorJetEnergy.energyConstant d r m * Ei (g x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (OperatorJetEnergy.energy_le_flat d r m (fun y => φ y) (g x)) hC₀.le) (Nat.cast_nonneg _)
      _ = _ := by dsimp [B]; ring
  have hmono := setIntegral_mono_on ho.integrableOn (hgEi.const_mul B) hK.measurableSet hpoint'
  rw [integral_const_mul] at hmono
  have hoK : (∫ x in K, Eo x) = ∫ x, Eo x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (flat_energy_zero hK A g hAzero m φ)
  rw [hoK] at hmono
  have hchange' := hchange Ei (flat_energy_continuous m φ) (FlatJetEnergy.energy_nonneg d r m _) hi
  have hin := (FlatJetEnergy.original_core_bounds d r m f).2
  have hout := (FlatJetEnergy.original_core_bounds d t m (show SchwartzGraphCore d t m from ψ)).1
  have hsquare : ‖core hU hK hKU A g hA hg hAzero m f‖^2 ≤
      (B*J*(m+1:ℕ)) * ‖(f : SchwartzGraphCompletion d r m)‖^2 := by
    calc
      _ ≤ ∫ x, Eo x := hout
      _ ≤ B * ∫ x, Ei (g x) ∂volume.restrict K := hmono
      _ ≤ B * (J * ∫ x, Ei x) := mul_le_mul_of_nonneg_left hchange' hB
      _ ≤ B * (J * ((m+1:ℕ)*‖(f : SchwartzGraphCompletion d r m)‖^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin hJ.le) hB
      _ = _ := by ring
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ B*J*(m+1:ℕ))]
  exact hsquare

def complete (m : ℕ) : SchwartzGraphCompletion d r m →L[ℝ] SchwartzGraphCompletion d t m :=
  OriginalReconstructionExtension.complete (core hU hK hKU A g hA hg hAzero m)

include hginj hdet in
theorem complete_core (m : ℕ) (f : SchwartzGraphCore d r m) :
    complete hU hK hKU A g hA hg hAzero m (f : SchwartzGraphCompletion d r m) =
      core hU hK hKU A g hA hg hAzero m f := by
  obtain ⟨C,hC,hbound⟩ := core_bound hU hK hKU A g hA hg hAzero hginj hdet m
  exact OriginalReconstructionExtension.complete_core _ C hbound f
end P038.DiffeoPullback
