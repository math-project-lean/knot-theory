import RellichFiniteSynthesis
import FourierCompletionEnergy

/-! Lower estimates through the actual localized finite weak slots. The
support condition is proved for the original compact Schwartz insertion
and then can be passed through the unchanged physical stage completion. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter MeasureTheory
open scoped Topology ENNReal BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
open KnotHolonomy.ContractRevision20261020.NativeRellich
open KnotHolonomy.Dots.Development.SingularAnalysis
open P038.FourierWeakJetCharacterization P038.FourierCompletionEnergy
namespace P038.RellichLocalJetNorm

theorem coordinate_value {r : ℕ} (j : Fin r) (v : NativeE r) : coordinate j v = (v j : ℂ) := by
  change (((EuclideanSpace.basisFun (Fin r) ℝ).toBasis.repr v j : ℝ) : ℂ) = _
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,real_inner_comm]
  congr 1
  simp [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.basisFun_apply,dotProduct]

theorem coordinate_normSum {r : ℕ} (v : NativeE r) : ∑ j : Fin r, ‖coordinate j v‖^2 = ‖v‖^2 := by
  simp_rw [coordinate_value,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact (EuclideanSpace.real_norm_sq_eq v).symm

theorem coordinateLp_normSum {d r : ℕ} (u : ChartL2 d r) :
    (∑ j : Fin r, ‖(coordinate j).compLpL 2 volume u‖^2) = ‖u‖^2 := by
  simp_rw [FourierCoefficientMap.lp_norm_sq_eq_integral volume]
  rw [← integral_finset_sum]
  · apply integral_congr_ae
    filter_upwards [ae_all_iff.2 (fun j : Fin r => (coordinate j).coeFn_compLpL u)] with x hx
    simp_rw [hx]
    exact coordinate_normSum (u x)
  · intro j hj
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)

theorem restriction_norm_sq {d : ℕ} (K : Set (NativeE d)) (hK : IsCompact K)
    (u : ScalarSpectrum d) :
    ‖nativeLpSubsetRestriction K hK.measurableSet u‖^2 = ∫ x in K, ‖u x‖^2 := by
  rw [FourierCoefficientMap.lp_norm_sq_eq_integral (nativeCompactSubsetVolume K)]
  calc
    _ = ∫ x : K, ‖u x.val‖^2 ∂nativeCompactSubsetVolume K := by
      apply integral_congr_ae
      filter_upwards [nativeLpSubsetRestriction_ae K hK.measurableSet u] with x hx
      rw [hx]
    _ = _ := by
      change (∫ x : K, ‖u x.val‖^2 ∂Measure.comap Subtype.val (volume : Measure (NativeE d))) =
        ∫ x in K, ‖u x‖^2
      exact integral_subtype_comap hK.measurableSet (fun x : NativeE d => ‖u x‖^2)

theorem restriction_norm_sq_of_support {d : ℕ} (K : Set (NativeE d)) (hK : IsCompact K)
    (u : ScalarSpectrum d) (hs : ∀ᵐ x ∂volume, x ∉ K → u x = 0) :
    ‖nativeLpSubsetRestriction K hK.measurableSet u‖^2 = ‖u‖^2 := by
  rw [restriction_norm_sq K hK u,FourierCoefficientMap.lp_norm_sq_eq_integral volume]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hs] with x hx hKx
  rw [hx hKx,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

def localFiniteJet (d r m : ℕ) (K : Set (NativeE d)) (hK : IsCompact K) :
    SchwartzGraphCompletion d r m →L[ℝ]
      ((JetIndex d m × Fin r) → Lp ℂ 2 (nativeCompactSubsetVolume K)) :=
  ContinuousLinearMap.pi fun p => (nativeLpSubsetRestriction K hK.measurableSet).comp
    (((coordinate p.2).compLpL 2 volume).comp (completedWeakSlot d r m p.1))

theorem localFiniteJet_energy {d r m : ℕ} (K : Set (NativeE d)) (hK : IsCompact K)
    (u : SchwartzGraphCompletion d r m)
    (hs : ∀ a : JetIndex d m, ∀ᵐ x ∂volume, x ∉ K → completedWeakSlot d r m a u x = 0) :
    (∑ p : JetIndex d m × Fin r, ‖localFiniteJet d r m K hK u p‖^2) =
      ∑ a : JetIndex d m, ‖completedWeakSlot d r m a u‖^2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  have h (j : Fin r) : ‖localFiniteJet d r m K hK u (a,j)‖^2 =
      ‖(coordinate j).compLpL 2 volume (completedWeakSlot d r m a u)‖^2 := by
    apply restriction_norm_sq_of_support K hK
    filter_upwards [hs a,(coordinate j).coeFn_compLpL (completedWeakSlot d r m a u)] with x hx hcoord hKx
    change (coordinate j).compLpL 2 volume (completedWeakSlot d r m a u) x = 0
    rw [hcoord,hx hKx,map_zero]
  simp_rw [h]
  exact coordinateLp_normSum _

def localJetConstant (d r m : ℕ) : ℝ := Real.sqrt (Fintype.card (JetIndex d m × Fin r) : ℝ)

theorem original_norm_le_localFiniteJet {d r m : ℕ} (K : Set (NativeE d)) (hK : IsCompact K)
    (u : SchwartzGraphCompletion d r m)
    (hs : ∀ a : JetIndex d m, ∀ᵐ x ∂volume, x ∉ K → completedWeakSlot d r m a u x = 0) :
    ‖u‖ ≤ localJetConstant d r m * ‖localFiniteJet d r m K hK u‖ := by
  have hlow := (completedWeakJet_energy_bounds d r m u).1
  change ‖u‖^2 ≤ ∑ a : JetIndex d m, ‖completedWeakSlot d r m a u‖^2 at hlow
  rw [← localFiniteJet_energy K hK u hs] at hlow
  have hhigh : (∑ p : JetIndex d m × Fin r, ‖localFiniteJet d r m K hK u p‖^2) ≤
      (Fintype.card (JetIndex d m × Fin r) : ℝ) * ‖localFiniteJet d r m K hK u‖^2 := by
    calc
      _ ≤ ∑ p : JetIndex d m × Fin r, ‖localFiniteJet d r m K hK u‖^2 := by
        apply Finset.sum_le_sum
        intro p hp
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ p) 2
      _ = _ := by simp
  have hp : 0 ≤ localJetConstant d r m * ‖localFiniteJet d r m K hK u‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hp).mp
  rw [mul_pow,show (localJetConstant d r m)^2 = (Fintype.card (JetIndex d m × Fin r) : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hlow.trans hhigh

/-- Every weak slot of the original compact Schwartz insertion has exactly
the original compact support; this is the input used at physical stages. -/
theorem original_core_slot_support {d r m : ℕ} (K : Set (NativeE d))
    (f : SchwartzGraphCore d r m) (hf : tsupport (schwartzReadout d r m f) ⊆ K)
    (a : JetIndex d m) :
    ∀ᵐ x ∂volume, x ∉ K → completedWeakSlot d r m a (f : SchwartzGraphCompletion d r m) x = 0 := by
  rw [completedWeakSlot_core]
  filter_upwards [(weakSchwartzSlot d r a.1.val a.2 (schwartzReadout d r m f)).coeFn_toLp 2 volume] with x hx hKx
  change (weakSchwartzSlot d r a.1.val a.2 (schwartzReadout d r m f)).toLp 2 volume x = 0
  rw [hx,weakSchwartzSlot_tensor_readback]
  have hzero : iteratedFDeriv ℝ a.1.val (fun y => schwartzReadout d r m f y) x = 0 := by
    apply Function.notMem_support.mp
    exact fun h => hKx (hf (support_iteratedFDeriv_subset a.1.val h))
  rw [hzero]
  rfl

theorem original_core_norm_le {d r m : ℕ} (K : Set (NativeE d)) (hK : IsCompact K)
    (f : SchwartzGraphCore d r m) (hf : tsupport (schwartzReadout d r m f) ⊆ K) :
    ‖(f : SchwartzGraphCompletion d r m)‖ ≤
      localJetConstant d r m * ‖localFiniteJet d r m K hK (f : SchwartzGraphCompletion d r m)‖ :=
  original_norm_le_localFiniteJet K hK _ (original_core_slot_support K f hf)

#print axioms original_core_norm_le
end P038.RellichLocalJetNorm
