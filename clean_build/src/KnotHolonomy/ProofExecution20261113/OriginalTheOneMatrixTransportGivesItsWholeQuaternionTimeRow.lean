import KnotHolonomy.ProofExecution20261113.OriginalTheActualTemporalGaugeStartsAtTheSelectedUnitarySlice
import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open scoped ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.ProofExecution20261113
open Set
open OriginalTheActualTemporalGaugeStartsAtTheSelectedUnitarySlice
open OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneMatrixTransportGivesItsWholeQuaternionTimeRow

universe u

attribute [local instance] LieRing.ofAssociativeRing

private theorem read_product
    (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (hψ : ∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ))
    (A : Matrix2) (hA : A ∈ su2) (k : SU2) :
    ‖ψ k.val‖ = 1 ∧ ψ (k.val * A) = ψ k.val * ψ A := by
  obtain ⟨R, P, _, hP, hleft, hmul, _, _, _, hu, _, hD⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames
      0 A su2.zero_mem hA
  have hread (B : Matrix2) : ψ B = P B := (hψ B).trans (hP B).symm
  have hone : R (P (1 : Matrix2)) = 1 := (hu (1 : SU2)).1
  have h := hD.1 (P (1 : Matrix2)) 0
  change R (0 + P 0 * P 1 - P 1 * P A) = R 0 + 0 * R (P 1) - R (P 1) * A at h
  simp only [map_zero, zero_mul, add_zero, zero_sub, map_neg, hmul, hone,
    one_mul, neg_inj] at h
  rw [hread k.val, hread (k.val * A), hread A]
  have hp := hleft (P k.val * P A)
  rw [hmul, (hu k).1, h] at hp
  exact ⟨(hu k).2.1, hp⟩

private theorem line_fderiv {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × E → Matrix2) (t : ℝ) (x : E) (hf : DifferentiableAt ℝ f (t, x))
    (v : Matrix2) (hl : HasDerivAt (fun s => f (s, x)) v t) :
    fderiv ℝ f (t, x) (1, 0) = v := by
  have ht : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact (hf.hasFDerivAt.comp_hasDerivAt t ht).unique hl

theorem the_one_matrix_transport_gives_its_whole_quaternion_time_row :
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (b : ℝ) (φ : ℝ × E → Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    IsOpen U → 2 < b →
    let D := Ioi (1 : ℝ) ×ˢ U
    ContDiffOn ℝ ∞ φ D → (∀ p ∈ D, φ p ∈ su2) →
    ∀ h : E → SU2, ContDiffOn ℝ ∞ (fun x => (h x).val) U →
    let D' := Ioo 2 (b + 1) ×ˢ U
    ∃ g : ℝ × E → SU2,
      let G := fun z => ψ (g z).val
      ContDiffOn ℝ ∞ (fun z => (g z).val) D' ∧
      ContDiffOn ℝ ∞ G D' ∧
      (∀ z, ‖G z‖ = 1) ∧
      (∀ x ∈ U, g (b, x) = h x) ∧
      (∀ z ∈ D', fderiv ℝ G z (1, 0) = G z * ψ (φ z)) ∧
      (∀ x ∈ U, ∀ v : ℝ → SU2,
        (∀ t ∈ Ioo 2 (b + 1),
          HasDerivAt (fun s => (v s).val) ((v t).val * φ (t, x)) t) →
        ∀ t ∈ Ioo 2 (b + 1), v t = v b * (h x)⁻¹ * g (t, x)) ∧
      (∀ z ∈ D', ∀ d : ℝ × E,
        fderiv ℝ G z d = ψ (fderiv ℝ (fun z => (g z).val) z d)) := by
  intro E _ _ U b φ ψ hψ hU hb D hφ hLie h hh D'
  have hlt : b < b + 1 := lt_add_one b
  have hsub : Icc 2 (b + 1) ⊆ Ioi (1 : ℝ) :=
    fun _ ht => lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ht.1
  obtain ⟨_, g, _, hg, hinit, htime, hcompare, _⟩ :=
    the_actual_temporal_gauge_starts_at_the_selected_unitary_slice
      E U (Ioi 1) 2 (b + 1) φ hU isOpen_Ioi (hb.trans hlt) hsub hφ hLie
        b ⟨hb, hlt⟩ h hh
  let G := fun z => ψ (g z).val
  have hG : ContDiffOn ℝ ∞ G D' :=
    ψ.contDiff.contDiffOn.comp (t := univ) hg (fun _ _ => mem_univ _)
  have hopen : IsOpen D' := isOpen_Ioo.prod hU
  have hreg (z : ℝ × E) (hz : z ∈ D') :
      DifferentiableAt ℝ (fun z => (g z).val) z :=
    (hg.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  have hchain (z : ℝ × E) (hz : z ∈ D') (d : ℝ × E) :
      fderiv ℝ G z d = ψ (fderiv ℝ (fun z => (g z).val) z d) := by
    have hd : HasFDerivAt G (ψ.comp (fderiv ℝ (fun z => (g z).val) z)) z :=
      ψ.hasFDerivAt.comp z (hreg z hz).hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  refine ⟨g, hg, hG, ?_, hinit, ?_, ?_, hchain⟩
  · exact fun z => (read_product ψ hψ 0 su2.zero_mem (g z)).1
  · rintro ⟨t, x⟩ hz
    have hm : (t, x) ∈ D := ⟨hsub (Ioo_subset_Icc_self hz.1), hz.2⟩
    have hd := line_fderiv (fun z => (g z).val) t x (hreg _ hz)
      _ (htime x hz.2 t hz.1)
    change fderiv ℝ G (t, x) (1, 0) = G (t, x) * ψ (φ (t, x))
    rw [hchain _ hz, hd]
    exact (read_product ψ hψ _ (hLie _ hm) (g (t, x))).2
  · exact fun x hx v hv t ht => (hcompare x hx v hv t ht).2.1

private theorem checkedExpected :
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (b : ℝ) (φ : ℝ × E → Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    IsOpen U → 2 < b →
    let D := Ioi (1 : ℝ) ×ˢ U
    ContDiffOn ℝ ∞ φ D → (∀ p ∈ D, φ p ∈ su2) →
    ∀ h : E → SU2, ContDiffOn ℝ ∞ (fun x => (h x).val) U →
    let D' := Ioo 2 (b + 1) ×ˢ U
    ∃ g : ℝ × E → SU2,
      let G := fun z => ψ (g z).val
      ContDiffOn ℝ ∞ (fun z => (g z).val) D' ∧
      ContDiffOn ℝ ∞ G D' ∧
      (∀ z, ‖G z‖ = 1) ∧
      (∀ x ∈ U, g (b, x) = h x) ∧
      (∀ z ∈ D', fderiv ℝ G z (1, 0) = G z * ψ (φ z)) ∧
      (∀ x ∈ U, ∀ v : ℝ → SU2,
        (∀ t ∈ Ioo 2 (b + 1),
          HasDerivAt (fun s => (v s).val) ((v t).val * φ (t, x)) t) →
        ∀ t ∈ Ioo 2 (b + 1), v t = v b * (h x)⁻¹ * g (t, x)) ∧
      (∀ z ∈ D', ∀ d : ℝ × E,
        fderiv ℝ G z d = ψ (fderiv ℝ (fun z => (g z).val) z d)) := the_one_matrix_transport_gives_its_whole_quaternion_time_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOneMatrixTransportGivesItsWholeQuaternionTimeRow
