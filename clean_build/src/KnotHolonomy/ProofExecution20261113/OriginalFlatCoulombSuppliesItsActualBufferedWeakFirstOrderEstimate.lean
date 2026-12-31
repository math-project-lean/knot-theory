import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalFlatCoulombRowsGiveTheirActualFirstJetEstimate

noncomputable section
open Set MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Pointwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatCoulombSuppliesItsActualBufferedWeakFirstOrderEstimate

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (C4 weakFirstOrder actualFirstOrder)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatPrincipal)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)

def ExpectedActualFlatCoulombSuppliesItsSameBufferedWeakFirstOrderEstimate : Prop :=
  ∀ (K : Set E4) (ε : ℝ) (coord : (Fin 2 × Fin 2) ≃ Fin 4),
    IsCompact K → 0 < ε →
    ∃ (η : E4 → ℝ) (M : Fin 4 → C4 →L[ℂ] C4),
      let A := fun i x => (η x : ℂ) • M i
      let B : E4 → C4 →L[ℂ] C4 := fun _ => 0
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ x ∈ K + Metric.closedBall (0 : E4) ε, η x = 1) ∧
      (∀ j (u : C4) s, (M j u) s =
        ∑ i : Fin 2 × Fin 2, (flatPrincipal (coord s) j (coord i) : ℂ) * u i) ∧
      (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) ∧
      (∀ (v g : E4 → C4), Function.support v ⊆ K →
        weakFirstOrder (fun i _ => M i) B v g → weakFirstOrder A B v g) ∧
      (∀ f : E4 → C4, ContDiff ℝ ∞ f →
        tsupport f ⊆ K + Metric.closedBall (0 : E4) ε →
        ∀ (i : Fin 4) (hD : MemLp (D f i) 2 volume)
          (hg : MemLp (actualFirstOrder A B f) 2 volume),
          ‖hD.toLp _‖ ≤ (1 : ℝ) * ‖hg.toLp _‖)


open scoped InnerProductSpace
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
  (the_same_principal_row_has_its_actual_compact_buffer)
open private clm_dx compact_comp_clm from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

private abbrev Color := Fin 2 × Fin 2

private def flatCoefficient (coord : Color ≃ Fin 4) (j : Fin 4) : C4 →L[ℂ] C4 :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Color => ℂ)).symm.toContinuousLinearMap.comp
    (.pi fun s => ∑ i : Color,
      (flatPrincipal (coord s) j (coord i) : ℂ) •
        PiLp.proj 2 (𝕜 := ℂ) (fun _ : Color => ℂ) i)

private theorem flatCoefficient_apply (coord : Color ≃ Fin 4) (j : Fin 4) (u : C4)
    (s : Color) : (flatCoefficient coord j u) s =
      ∑ i : Color, (flatPrincipal (coord s) j (coord i) : ℂ) * u i := by
  change (∑ i : Color, (flatPrincipal (coord s) j (coord i) : ℂ) •
    PiLp.proj 2 (𝕜 := ℂ) (fun _ : Color => ℂ) i) u = _
  rw [sum_apply]
  rfl

private theorem norm_sq_toLp_by_coordinates (coord : Color ≃ Fin 4) (w : E4 → C4)
    (hw : MemLp w 2 volume)
    (hpart : ∀ i : Fin 4, Integrable (fun x => ‖w x (coord.symm i)‖ ^ 2) volume) :
    ‖hw.toLp w‖ ^ 2 = ∑ i : Fin 4, ∫ x, ‖w x (coord.symm i)‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) (hw.toLp w) (hw.toLp w))]
  rw [← integral_finsetSum _ (fun i _ => hpart i)]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [hx, ← @norm_sq_eq_re_inner ℂ, EuclideanSpace.norm_sq_eq]
  exact (Equiv.sum_comp coord.symm (fun s : Color => ‖w x s‖ ^ 2)).symm

set_option maxHeartbeats 3000000 in
theorem the_actual_flat_coulomb_supplies_its_same_buffered_weak_first_order_estimate :
    ExpectedActualFlatCoulombSuppliesItsSameBufferedWeakFirstOrderEstimate := by
  classical
  let energy := KnotHolonomy.ProofExecution20261113.OriginalFlatCoulombRowsGiveTheirActualFirstJetEstimate.the_actual_complex_flat_coulomb_rows_give_every_first_jet_energy
  intro K ε coord hK hε
  let S := K + Metric.closedBall (0 : E4) ε
  have hS : IsCompact S := hK.add (isCompact_closedBall _ _)
  have hKS : K ⊆ S := by
    intro x hx
    exact Set.mem_add.mpr ⟨x, hx, 0, by simpa using hε.le, add_zero x⟩
  obtain ⟨R, hR, hSR⟩ := hS.isBounded.subset_ball_lt 0 (0 : E4)
  let η : ContDiffBump (0 : E4) := ⟨R, R + 1, hR, lt_add_one R⟩
  let U := Metric.ball (0 : E4) R
  have hηU : EqOn (η : E4 → ℝ) 1 U :=
    fun _ hx => η.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  let M := flatCoefficient coord
  let A : Fin 4 → E4 → C4 →L[ℂ] C4 := fun i x => (η x : ℂ) • M i
  let B : E4 → C4 →L[ℂ] C4 := fun _ => 0
  have hA : (fun i x => η x • M i) = A := by
    funext i x
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) (η x) (M i)
  have hB : (fun x => η x • B x) = B := by
    funext x
    change η x • (0 : C4 →L[ℂ] C4) = 0
    exact smul_zero (M := ℝ) (A := C4 →L[ℂ] C4) (η x)
  have hbuffer := the_same_principal_row_has_its_actual_compact_buffer
    (fun i _ => M i) B η U K (fun _ => contDiff_const) contDiff_const
    η.contDiff η.hasCompactSupport Metric.isOpen_ball (hKS.trans hSR) hηU
  dsimp only at hbuffer
  rw [hA, hB] at hbuffer
  refine ⟨η, M, η.contDiff, η.hasCompactSupport, (fun x hx => hηU (hSR hx)),
    flatCoefficient_apply coord, hbuffer.1, fun v g hv hw => (hbuffer.2.2.2.1 v g hv).mp hw, ?_⟩
  intro f hf hfs j hD hg
  let ev (s : Color) : C4 →L[ℝ] ℂ := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Color => ℂ) s
  let parts (i : Fin 4) (x : E4) := f x (coord.symm i)
  let L (s : Fin 4) (x : E4) :=
    ∑ l : Fin 4, ∑ k : Fin 4, (flatPrincipal s l k : ℂ) * D (parts k) l x
  have hfC : HasCompactSupport f := hS.of_isClosed_subset (isClosed_tsupport f) hfs
  have hparts (k : Fin 4) : ContDiff ℝ ∞ (parts k) ∧ HasCompactSupport (parts k) :=
    ⟨(ev (coord.symm k)).contDiff.comp hf, compact_comp_clm (ev (coord.symm k)) hfC⟩
  have hread (k l : Fin 4) (x : E4) :
      D (parts k) l x = (D f l x) (coord.symm k) :=
    clm_dx (ev (coord.symm k)) hf l x
  have hflat (x : E4) (l : Fin 4) : A l x (D f l x) = M l (D f l x) := by
    by_cases hx : x ∈ S
    · have hηx : η x = 1 := hηU (hSR hx)
      simp [A, hηx]
    · have h0 : D f l x = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
        hx (hfs (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis l) h)))
      rw [h0, map_zero, map_zero]
  have houtput (x : E4) (s : Color) : actualFirstOrder A B f x s = L (coord s) x := by
    have hraw : actualFirstOrder A B f x = ∑ l : Fin 4, M l (D f l x) := by
      simp only [actualFirstOrder, B, zero_apply, add_zero, ← hflat]
    rw [hraw]
    change (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Color => ℂ) s) (∑ l : Fin 4, M l (D f l x)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change (M l (D f l x)) s = _
    rw [flatCoefficient_apply]
    simpa only [Function.comp_apply, hread, Equiv.symm_apply_apply] using
      Equiv.sum_comp coord
        (fun k : Fin 4 => (flatPrincipal (coord s) l k : ℂ) * D (parts k) l x)
  obtain ⟨hL, hJ, hEnergy⟩ := energy parts hparts
  have hcompD (k : Fin 4) :
      (fun x => ‖D f j x (coord.symm k)‖ ^ 2) = (fun x => ‖D (parts k) j x‖ ^ 2) := by
    funext x
    rw [hread]
  have hcompG (s : Fin 4) :
      (fun x => ‖actualFirstOrder A B f x (coord.symm s)‖ ^ 2) = (fun x => ‖L s x‖ ^ 2) := by
    funext x
    rw [houtput, Equiv.apply_symm_apply]
  have hnormD := norm_sq_toLp_by_coordinates coord (D f j) hD
    (fun k => hcompD k ▸ hJ k j)
  have hnormG := norm_sq_toLp_by_coordinates coord (actualFirstOrder A B f) hg
    (fun s => hcompG s ▸ hL s)
  have hDin : ‖hD.toLp _‖ ^ 2 = ∑ k : Fin 4, ∫ x, ‖D (parts k) j x‖ ^ 2 := by
    rw [hnormD]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun p : E4 → ℝ => ∫ x, p x) (hcompD k)
  have hGout : ‖hg.toLp _‖ ^ 2 = ∑ s : Fin 4, ∫ x, ‖L s x‖ ^ 2 := by
    rw [hnormG]
    exact Finset.sum_congr rfl fun s _ => congrArg (fun p : E4 → ℝ => ∫ x, p x) (hcompG s)
  have hsq : ‖hD.toLp _‖ ^ 2 ≤ ‖hg.toLp _‖ ^ 2 := by
    rw [hDin, hGout, hEnergy]
    refine Finset.sum_le_sum fun k _ => Finset.single_le_sum
      (f := fun l => ∫ x, ‖D (parts k) l x‖ ^ 2) (fun l _ => ?_) (Finset.mem_univ j)
    exact integral_nonneg fun _ => sq_nonneg _
  simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end KnotHolonomy.ProofExecution20261113.OriginalFlatCoulombSuppliesItsActualBufferedWeakFirstOrderEstimate
