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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualRescaledTransportKillsTheQuaternionTimeRow

private abbrev X := EuclideanSpace ℝ (Fin 4)

private def axis : X := EuclideanSpace.single 0 (1 : ℝ)

private def base (z : X) : X := z - z 0 • axis

private def insertTime (p : ℝ × X) : X := base p.2 + p.1 • axis

private def splitTime (z : X) : ℝ × X := (z 0, base z)

private def tube (U : Set X) (I : Set ℝ) : Set X :=
  {z | z 0 ∈ I ∧ base z ∈ U}

private theorem axis_zero : axis 0 = 1 := by
  simp [axis]

private theorem base_zero (z : X) : base z 0 = 0 := by
  change z 0 - z 0 * axis 0 = 0
  rw [axis_zero, mul_one, sub_self]

private theorem base_fixed (y : X) (hy : y 0 = 0) : base y = y := by
  simp only [base, hy, zero_smul, sub_zero]

private theorem base_idem (z : X) : base (base z) = base z :=
  base_fixed _ (base_zero z)

private theorem time_line (y : X) (hy : y 0 = 0) (s : ℝ) :
    (y + s • axis) 0 = s := by
  change y 0 + s * axis 0 = s
  rw [axis_zero, hy, mul_one, zero_add]

private theorem base_line (y : X) (hy : y 0 = 0) (s : ℝ) :
    base (y + s • axis) = y := by
  unfold base
  rw [time_line y hy s, add_sub_cancel_right]

private theorem split_line (y : X) (hy : y 0 = 0) (s : ℝ) :
    splitTime (y + s • axis) = (s, y) := by
  unfold splitTime
  rw [time_line y hy, base_line y hy]

private theorem line_center (z : X) : base z + z 0 • axis = z :=
  sub_add_cancel _ _

private theorem insert_split (z : X) : insertTime (splitTime z) = z := by
  change base (base z) + z 0 • axis = z
  rw [base_idem, line_center]

private theorem time_smooth : ContDiff ℝ ∞ (fun z : X => z 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff

private theorem base_smooth : ContDiff ℝ ∞ base :=
  contDiff_id.sub (time_smooth.smul contDiff_const)

private theorem insert_smooth : ContDiff ℝ ∞ insertTime :=
  (base_smooth.comp contDiff_snd).add (contDiff_fst.smul contDiff_const)

private theorem split_smooth : ContDiff ℝ ∞ splitTime :=
  time_smooth.prodMk base_smooth

private theorem tube_open {U : Set X} {I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I) :
    IsOpen (tube U I) :=
  (hI.preimage time_smooth.continuous).inter (hU.preimage base_smooth.continuous)

private theorem insert_maps (U : Set X) (I : Set ℝ) :
    MapsTo insertTime (I ×ˢ (base ⁻¹' U)) (tube U I) := by
  intro p hp
  change (base p.2 + p.1 • axis) 0 ∈ I ∧ base (base p.2 + p.1 • axis) ∈ U
  rw [time_line _ (base_zero _), base_line _ (base_zero _)]
  exact ⟨hp.1, hp.2⟩

private theorem split_maps (U : Set X) (I : Set ℝ) :
    MapsTo splitTime (tube U I) (I ×ˢ (base ⁻¹' U)) := by
  intro z hz
  change z 0 ∈ I ∧ base (base z) ∈ U
  rw [base_idem]
  exact hz

private theorem line_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X → F) (z : X) (hf : DifferentiableAt ℝ f z) (v : F)
    (hl : HasDerivAt (fun s : ℝ => f (base z + s • axis)) v (z 0)) :
    fderiv ℝ f z axis = v := by
  have ht : HasDerivAt (fun s : ℝ => base z + s • axis) axis (z 0) := by
    simpa only [one_smul] using ((hasDerivAt_id' (z 0)).smul_const axis).const_add (base z)
  have hd : HasFDerivAt f (fderiv ℝ f z) (base z + z 0 • axis) := by
    rw [line_center]
    exact hf.hasFDerivAt
  exact (hd.comp_hasDerivAt (z 0) ht).unique hl

private theorem matrix_solution (U : Set X) (V : Set ℝ) (a b : ℝ)
    (φ : X → Matrix2) (t₀ : ℝ) (h : X → SU2)
    (hU : IsOpen U) (hV : IsOpen V) (hab : a < b) (hsub : Icc a b ⊆ V)
    (hφ : ContDiffOn ℝ ∞ φ (tube U V)) (hLie : ∀ z ∈ tube U V, φ z ∈ su2)
    (ht : t₀ ∈ Ioo a b) (hh : ContDiffOn ℝ ∞ (fun y => (h y).val) U) :
    ∃ g : X → SU2,
      ContDiffOn ℝ ∞ (fun z => (g z).val) (tube U (Ioo a b)) ∧
      (∀ y ∈ U, y 0 = 0 → g (y + t₀ • axis) = h y) ∧
      ∀ z ∈ tube U (Ioo a b),
        fderiv ℝ (fun x => (g x).val) z axis = (g z).val * φ z := by
  let W := base ⁻¹' U
  let Φ := φ ∘ insertTime
  let H := h ∘ base
  have hW : IsOpen W := hU.preimage base_smooth.continuous
  have hΦ : ContDiffOn ℝ ∞ Φ (V ×ˢ W) :=
    hφ.comp insert_smooth.contDiffOn (insert_maps U V)
  have hΦLie : ∀ p ∈ V ×ˢ W, Φ p ∈ su2 :=
    fun p hp => hLie _ (insert_maps U V hp)
  have hH : ContDiffOn ℝ ∞ (fun x => (H x).val) W :=
    hh.comp base_smooth.contDiffOn (fun _ hx => hx)
  obtain ⟨_, g₀, _, hg₀, hinit, hder, _⟩ :=
    the_actual_temporal_gauge_starts_at_the_selected_unitary_slice
      X W V a b Φ hW hV hab hsub hΦ hΦLie t₀ ht H hH
  let g := g₀ ∘ splitTime
  have hg : ContDiffOn ℝ ∞ (fun z => (g z).val) (tube U (Ioo a b)) :=
    hg₀.comp split_smooth.contDiffOn (split_maps U (Ioo a b))
  refine ⟨g, hg, ?_, ?_⟩
  · intro y hy hy0
    have hyW : y ∈ W := by
      change base y ∈ U
      rw [base_fixed y hy0]
      exact hy
    change g₀ (splitTime (y + t₀ • axis)) = h y
    rw [split_line y hy0, hinit y hyW]
    exact congrArg h (base_fixed y hy0)
  · intro z hz
    have hopen : IsOpen (tube U (Ioo a b)) := tube_open hU isOpen_Ioo
    have hdiff := (hg.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
    have hm := split_maps U (Ioo a b) hz
    have hd := hder (base z) hm.2 (z 0) hz.1
    have hc : Φ (z 0, base z) = φ z := congrArg φ (insert_split z)
    rw [hc] at hd
    have hline : (fun s : ℝ => (g (base z + s • axis)).val) =
        (fun s => (g₀ (s, base z)).val) := by
      funext s
      change (g₀ (splitTime (base z + s • axis))).val = _
      rw [split_line _ (base_zero z)]
    apply line_fderiv (fun x => (g x).val) z hdiff
    rw [hline]
    exact hd

attribute [local instance] LieRing.ofAssociativeRing

private theorem recover_lie (ρ : Quaternion ℝ →L[ℝ] Matrix2)
    (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (hρ : ∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0))
    (hψ : ∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ))
    (A : Matrix2) (hA : A ∈ su2) : ρ (ψ A) = A := by
  obtain ⟨R, P, hR, hP, _, hmul, _, _, _, hu, _, hD⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames
      0 A su2.zero_mem hA
  have hread : ψ A = P A := (hψ A).trans (hP A).symm
  have hwrite (q : Quaternion ℝ) : ρ q = R q := by
    obtain ⟨h00, h01, h10, h11⟩ := hρ q
    obtain ⟨H00, H01, H10, H11⟩ := hR q
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact h00.trans H00.symm
    · exact h01.trans H01.symm
    · change ρ q 1 0 = R q 1 0
      rw [h10, H10, h01, H01]
    · change ρ q 1 1 = R q 1 1
      rw [h11, H11, h00, H00]
  have hone : R (P (1 : Matrix2)) = 1 := (hu (1 : SU2)).1
  have h := hD.1 (P (1 : Matrix2)) 0
  change R (0 + P 0 * P 1 - P 1 * P A) = R 0 + 0 * R (P 1) - R (P 1) * A at h
  simp only [map_zero, zero_mul, add_zero, zero_sub, map_neg, hmul, hone,
    one_mul, neg_inj] at h
  rw [hread, hwrite]
  exact h

private theorem quaternion_row
    (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (hleft : ∀ q, ψ (ρ q) = q)
    (hmul : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (hu : ∀ k : SU2, ρ (ψ k.val) = k.val)
    (hlie : ∀ A ∈ su2, ρ (ψ A) = A)
    (g : X → SU2) (z : X) (A : Matrix2) (hA : A ∈ su2)
    (hreg : DifferentiableAt ℝ (fun x => (g x).val) z)
    (hd : fderiv ℝ (fun x => (g x).val) z axis = (g z).val * A) :
    fderiv ℝ (fun x => ψ (g x).val) z axis = ψ (g z).val * ψ A := by
  have hcomp : HasFDerivAt (fun x => ψ (g x).val)
      (ψ.comp (fderiv ℝ (fun x => (g x).val) z)) z :=
    ψ.hasFDerivAt.comp z hreg.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hd]
  have hp := hleft (ψ (g z).val * ψ A)
  rw [hmul, hu, hlie A hA] at hp
  exact hp

theorem the_actual_rescaled_transport_kills_the_quaternion_time_row :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))) (V : Set ℝ) (a b : ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → Matrix2) (t₀ : ℝ)
    (h : EuclideanSpace ℝ (Fin 4) → SU2),
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let π := fun z : EuclideanSpace ℝ (Fin 4) => z - z 0 • e 0
    let Tube := fun I : Set ℝ => {z : EuclideanSpace ℝ (Fin 4) | z 0 ∈ I ∧ π z ∈ U}
    let S := Tube (Ioo a b)
    IsOpen U → IsOpen V → a < b → Icc a b ⊆ V →
    ContDiffOn ℝ ∞ φ (Tube V) → (∀ z ∈ Tube V, φ z ∈ su2) →
    t₀ ∈ Ioo a b → ContDiffOn ℝ ∞ (fun y => (h y).val) U →
    IsOpen S ∧
    ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (g : EuclideanSpace ℝ (Fin 4) → SU2) (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
      (∀ q, ψ (ρ q) = q) ∧
      (∀ q r, ρ (q * r) = ρ q * ρ r) ∧
      (∀ q, ρ (star q) = star (ρ q)) ∧
      (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖q‖ = 1) ∧
      (∀ k : SU2, ρ (ψ k.val) = k.val ∧ ‖ψ k.val‖ = 1) ∧
      (∀ A ∈ su2, ρ (ψ A) = A) ∧
      ContDiffOn ℝ ∞ (fun z => (g z).val) S ∧
      ContDiffOn ℝ ∞ w S ∧
      (∀ z, w z = ψ (g z).val ∧ ‖w z‖ = 1 ∧ ρ (w z) = (g z).val) ∧
      (∀ y ∈ U, y 0 = 0 → g (y + t₀ • e 0) = h y) ∧
      (∀ z ∈ S,
        fderiv ℝ (fun x => (g x).val) z (e 0) = (g z).val * φ z ∧
        fderiv ℝ w z (e 0) = w z * ψ (φ z) ∧
        fderiv ℝ w z (e 0) + 0 * w z - w z * ψ (φ z) = 0) := by
  intro U V a b φ t₀ h e π Tube S hU hV hab hsub hφ hLie ht hh
  have hopen : IsOpen S := tube_open hU isOpen_Ioo
  obtain ⟨g, hg, hinit, hd⟩ :=
    matrix_solution U V a b φ t₀ h hU hV hab hsub hφ hLie ht hh
  obtain ⟨ρ, ψ, hρ, hψ, hleft, hmul, hstar, hn, _, hu, _⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames
      0 0 su2.zero_mem su2.zero_mem
  have hl : ∀ A ∈ su2, ρ (ψ A) = A := recover_lie ρ ψ hρ hψ
  let w := fun z => ψ (g z).val
  have hw : ContDiffOn ℝ ∞ w S := by
    have hψc : ContDiff ℝ ∞ ψ := ψ.contDiff
    exact hψc.contDiffOn.comp (t := univ) hg (fun _ _ => mem_univ _)
  refine ⟨hopen, ρ, ψ, g, w, hρ, hψ, hleft, hmul, hstar, ?_, ?_, hl,
    hg, hw, ?_, hinit, ?_⟩
  · exact fun q => (hn q).2.2.2
  · exact fun k => ⟨(hu k).1, (hu k).2.1⟩
  · exact fun z => ⟨rfl, (hu (g z)).2.1, (hu (g z)).1⟩
  · intro z hz
    have hz' : z ∈ tube U (Ioo a b) := hz
    have hm : z ∈ Tube V := ⟨hsub (Ioo_subset_Icc_self hz'.1), hz'.2⟩
    have hreg : DifferentiableAt ℝ (fun x => (g x).val) z :=
      (hg.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
    have hrow : fderiv ℝ w z (e 0) = w z * ψ (φ z) :=
      quaternion_row ρ ψ hleft hmul (fun k => (hu k).1) hl
        g z (φ z) (hLie z hm) hreg (hd z hz')
    refine ⟨hd z hz', hrow, ?_⟩
    rw [hrow, zero_mul, add_zero, sub_self]

private theorem checkedExpected :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))) (V : Set ℝ) (a b : ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → Matrix2) (t₀ : ℝ)
    (h : EuclideanSpace ℝ (Fin 4) → SU2),
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let π := fun z : EuclideanSpace ℝ (Fin 4) => z - z 0 • e 0
    let Tube := fun I : Set ℝ => {z : EuclideanSpace ℝ (Fin 4) | z 0 ∈ I ∧ π z ∈ U}
    let S := Tube (Ioo a b)
    IsOpen U → IsOpen V → a < b → Icc a b ⊆ V →
    ContDiffOn ℝ ∞ φ (Tube V) → (∀ z ∈ Tube V, φ z ∈ su2) →
    t₀ ∈ Ioo a b → ContDiffOn ℝ ∞ (fun y => (h y).val) U →
    IsOpen S ∧
    ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (g : EuclideanSpace ℝ (Fin 4) → SU2) (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
      (∀ q, ψ (ρ q) = q) ∧
      (∀ q r, ρ (q * r) = ρ q * ρ r) ∧
      (∀ q, ρ (star q) = star (ρ q)) ∧
      (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖q‖ = 1) ∧
      (∀ k : SU2, ρ (ψ k.val) = k.val ∧ ‖ψ k.val‖ = 1) ∧
      (∀ A ∈ su2, ρ (ψ A) = A) ∧
      ContDiffOn ℝ ∞ (fun z => (g z).val) S ∧
      ContDiffOn ℝ ∞ w S ∧
      (∀ z, w z = ψ (g z).val ∧ ‖w z‖ = 1 ∧ ρ (w z) = (g z).val) ∧
      (∀ y ∈ U, y 0 = 0 → g (y + t₀ • e 0) = h y) ∧
      (∀ z ∈ S,
        fderiv ℝ (fun x => (g x).val) z (e 0) = (g z).val * φ z ∧
        fderiv ℝ w z (e 0) = w z * ψ (φ z) ∧
        fderiv ℝ w z (e 0) + 0 * w z - w z * ψ (φ z) = 0) := the_actual_rescaled_transport_kills_the_quaternion_time_row

end KnotHolonomy.ProofExecution20261113.OriginalTheActualRescaledTransportKillsTheQuaternionTimeRow
