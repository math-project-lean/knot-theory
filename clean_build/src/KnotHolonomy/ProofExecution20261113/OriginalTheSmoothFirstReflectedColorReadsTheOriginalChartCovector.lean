import KnotHolonomy.ProofExecution20261113.OriginalTheReflectedZeroWordIsOneSmoothRepresentativeOnASingleWindow
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (V C I)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalTheReflectedZeroWordIsOneSmoothRepresentativeOnASingleWindow

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 900000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSmoothFirstReflectedColorReadsTheOriginalChartCovector

/- The two indices of D have distinct roles. Its column k is the image
of axis k. The inverse coefficients below expand the physical axis i
in those columns, before the covector is evaluated. -/
private theorem inverse_column
    (J : V ≃L[ℝ] V) (D : Matrix (Fin 4) (Fin 4) ℝ)
    (hD : ∀ k j, (J (EuclideanSpace.basisFun (Fin 4) ℝ k)).ofLp j = D j k)
    (i j : Fin 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    (∑ k : Fin 4, (J.symm (b i)).ofLp k * D j k) =
      if j = i then (1 : ℝ) else 0 := by
  intro b
  let u := J.symm (b i)
  have hexp : (∑ k : Fin 4, u.ofLp k • b k) = u :=
    b.sum_repr u
  have hcol : (∑ k : Fin 4, u.ofLp k • J (b k)) = b i := by
    calc
      _ = J (∑ k : Fin 4, u.ofLp k • b k) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => (map_smul J (u.ofLp k) (b k)).symm
      _ = J u := congrArg J hexp
      _ = b i := J.apply_symm_apply _
  let ev : V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) j
  have heval (k : Fin 4) : ev (J (b k)) = D j k := hD k j
  have haxis : ev (b i) = if j = i then (1 : ℝ) else 0 := by
    change (EuclideanSpace.basisFun (Fin 4) ℝ i) j = _
    rw [EuclideanSpace.basisFun_apply]
    exact PiLp.single_apply 2 ℝ i (1 : ℝ) j
  calc
    _ = ∑ k : Fin 4, ev (u.ofLp k • J (b k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, heval, smul_eq_mul]
    _ = ev (∑ k : Fin 4, u.ofLp k • J (b k)) := (map_sum ev _ _).symm
    _ = _ := (congrArg ev hcol).trans haxis

private theorem invert_covector
    (J : V ≃L[ℝ] V) (D : Matrix (Fin 4) (Fin 4) ℝ)
    (hD : ∀ k j, (J (EuclideanSpace.basisFun (Fin 4) ℝ k)).ofLp j = D j k)
    (y : Fin 4 → ℝ) (i : Fin 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    (∑ k : Fin 4, (J.symm (b i)).ofLp k * (∑ j : Fin 4, D j k * y j)) = y i := by
  intro b
  let a := fun k : Fin 4 => (J.symm (b i)).ofLp k
  calc
    _ = ∑ k : Fin 4, ∑ j : Fin 4, a k * D j k * y j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc (a k) (D j k) (y j)).symm
    _ = ∑ j : Fin 4, ∑ k : Fin 4, a k * D j k * y j := Finset.sum_comm
    _ = ∑ j : Fin 4, (if j = i then (1 : ℝ) else 0) * y j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      exact congrArg (fun c : ℝ => c * y j) (inverse_column J D hD i j)
    _ = y i := by simp

/- Extract just the zeroth color. Neither of the other colors enters
the inverse, and there is no differentiability condition on y. -/
private def decode (J : V ≃L[ℝ] V) (R : Fin 4 → ℝ) (v : C) (i : Fin 4) : ℝ :=
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  ∑ k : Fin 4, (J.symm (b i)).ofLp k * (R k * v (0,k))

private theorem decode_read
    (J : V ≃L[ℝ] V) (D : Matrix (Fin 4) (Fin 4) ℝ)
    (hD : ∀ k j, (J (EuclideanSpace.basisFun (Fin 4) ℝ k)).ofLp j = D j k)
    (R : Fin 4 → ℝ) (hR : ∀ k, R k * R k = 1)
    (y : Fin 4 → ℝ) (v : C)
    (hv : ∀ k : Fin 4, v (0,k) = R k * (∑ j : Fin 4, D j k * y j)) :
    decode J R v = y := by
  funext i
  refine Eq.trans ?_ (invert_covector J D hD y i)
  unfold decode
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hv, ← mul_assoc (R k) (R k), hR, one_mul]

private theorem decode_smooth
    (J : V ≃L[ℝ] V) (R : Fin 4 → ℝ) (g : V → C) (U : Set V)
    (hg : ContDiffOn ℝ ∞ g U) :
    ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun w => decode J R (g w) i) U := by
  intro i
  have hcomponent : ∀ p : I, ContDiffOn ℝ ∞ (fun w => g w p) U :=
    (contDiffOn_piLp 2).mp hg
  unfold decode
  apply ContDiffOn.sum
  intro k _
  exact contDiffOn_const.mul (contDiffOn_const.mul (hcomponent (0,k)))

/- Transfer the exceptional set in the forward direction. No measurability
of the equality locus or of the chosen physical representative is needed. -/
private theorem ae_read_in_image
    (φ ψ : V → V) (hφ : Differentiable ℝ φ)
    (hleft : Function.LeftInverse ψ φ)
    (B : Set V) (hB : IsOpen B) (hU : IsOpen (φ '' B))
    (f Yc : V → C)
    (hf : f =ᵐ[volume.restrict B] Yc ∘ φ) :
    (f ∘ ψ) =ᵐ[volume.restrict (φ '' B)] Yc := by
  let bad := {z : V | ¬(z ∈ B → f z = Yc (φ z))}
  have hread : ∀ᵐ z ∂(volume : Measure V), z ∈ B → f z = Yc (φ z) :=
    (ae_restrict_iff' hB.measurableSet).mp hf
  have hnull : (volume : Measure V) bad = 0 := ae_iff.mp hread
  have hpush : (volume : Measure V) (φ '' bad) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      (volume : Measure V) hφ.differentiableOn hnull
  have hgood : ∀ᵐ w ∂(volume : Measure V), w ∉ φ '' bad := by
    rw [ae_iff]
    refine measure_mono_null ?_ hpush
    intro w hw
    exact not_not.mp hw
  apply (ae_restrict_iff' hU.measurableSet).mpr
  filter_upwards [hgood] with w hw
  rintro ⟨z, hz, rfl⟩
  have hnot : z ∉ bad := fun h => hw ⟨z, h, rfl⟩
  have hz' : z ∈ B → f z = Yc (φ z) := not_not.mp hnot
  change f (ψ (φ z)) = Yc (φ z)
  rw [hleft z]
  exact hz' hz

private theorem transport_representative
    (x : V) (J : V ≃L[ℝ] V)
    (s : ℝ) (hs : 0 < s)
    (f Yc : V → C)
    (hf : f =ᵐ[volume.restrict (Metric.ball (0 : V) s)] Yc ∘ (fun z => x + J z))
    (hsm : ContDiffOn ℝ ∞ f (Metric.ball (0 : V) s)) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
      ∃ g : V → C, ContDiffOn ℝ ∞ g U ∧ (g =ᵐ[volume.restrict U] Yc) := by
  let φ := fun z : V => x + J z
  let ψ := fun w : V => J.symm (w - x)
  let B := Metric.ball (0 : V) s
  let U := φ '' B
  have hleft : Function.LeftInverse ψ φ := by
    intro z
    change J.symm (x + J z - x) = z
    rw [add_sub_cancel_left, J.symm_apply_apply]
  have hright : Function.RightInverse ψ φ := by
    intro w
    change x + J (J.symm (w - x)) = w
    rw [J.apply_symm_apply, add_comm x, sub_add_cancel]
  have hback : ContDiff ℝ ∞ ψ :=
    J.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hfwd : ContDiff ℝ ∞ φ := contDiff_const.add J.contDiff
  have hpre : U = ψ ⁻¹' B := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change ψ (φ z) ∈ B
      rw [hleft z]
      exact hz
    · intro hw
      exact ⟨ψ w, hw, hright w⟩
  have hB : IsOpen B := Metric.isOpen_ball
  have hU : IsOpen U := by
    rw [hpre]
    exact hB.preimage hback.continuous
  have hx : x ∈ U := by
    refine ⟨0, Metric.mem_ball_self hs, ?_⟩
    simp [φ]
  have hm : MapsTo ψ U B := by
    intro w hw
    rw [hpre] at hw
    exact hw
  refine ⟨U, hU, hx, f ∘ ψ, hsm.comp hback.contDiffOn hm, ?_⟩
  exact ae_read_in_image φ ψ (hfwd.differentiable (by simp)) hleft B hB hU f Yc hf

private theorem restore_field
    (J : V ≃L[ℝ] V) (D : Matrix (Fin 4) (Fin 4) ℝ)
    (hD : ∀ k j, (J (EuclideanSpace.basisFun (Fin 4) ℝ k)).ofLp j = D j k)
    (R : Fin 4 → ℝ) (hR : ∀ k, R k * R k = 1)
    (Y : V → Fin 4 → ℝ) (Yc : V → C)
    (hc : ∀ w k, Yc w (0,k) = R k * (∑ j : Fin 4, D j k * Y w j))
    (U : Set V) (hU : IsOpen U)
    (g : V → C) (hg : ContDiffOn ℝ ∞ g U)
    (ha : g =ᵐ[volume.restrict U] Yc) :
    ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) U) ∧
      (H =ᵐ[volume.restrict U] Y) ∧
      (∀ H' : V → Fin 4 → ℝ, ContinuousOn H' U →
        (H' =ᵐ[volume.restrict U] Y) → EqOn H' H U) := by
  let H := fun w => decode J R (g w)
  have hsm : ∀ i, ContDiffOn ℝ ∞ (fun w => H w i) U :=
    decode_smooth J R g U hg
  have hcont : ContinuousOn H U :=
    continuousOn_pi.mpr fun i => (hsm i).continuousOn
  have heq : H =ᵐ[volume.restrict U] Y := by
    filter_upwards [ha] with w hw
    change decode J R (g w) = Y w
    rw [hw]
    exact decode_read J D hD R hR (Y w) (Yc w) (hc w)
  refine ⟨H, hsm, heq, ?_⟩
  intro H' hcont' heq'
  exact Measure.eqOn_open_of_ae_eq (μ := (volume : Measure V))
    (heq'.trans heq.symm) hU hcont' hcont


theorem the_smooth_first_reflected_color_reads_the_original_chart_covector :
  ∀ x : V, ∀ J : V ≃L[ℝ] V,
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  ∀ D : Matrix (Fin 4) (Fin 4) ℝ, (∀ i k, (J (b i)).ofLp k = D k i) →
  ∀ Y : V → Fin 4 → ℝ,
  let Z := fun (w : V) (i : Fin 4) => ∑ k : Fin 4, D k i * Y w k;
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
  let Yc := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C);
  let φ := fun z : V => x + J z;
  let Y' := Yc ∘ φ;
  ∀ t : ℝ, 0 < t →
    let O := Metric.ball (0 : V) (3 * t)
    let L := Metric.closedBall (0 : V) t
    let μ := (volume : Measure V).restrict O
    (∀ n : ℕ, ∃ jets : List (Fin 4) → Lp C 2 μ, OrderedWeakJets O (n+1) jets ∧
      (fun z => jets [] z) =ᵐ[μ.restrict L] Y') →
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) U) ∧
      (H =ᵐ[volume.restrict U] Y) ∧
      (∀ H' : V → Fin 4 → ℝ, ContinuousOn H' U →
        (H' =ᵐ[volume.restrict U] Y) → EqOn H' H U) := by
  intro x J b D hD Y Z R Yc φ Y' t ht O L μ hjets
  obtain ⟨s, hs, _, f, hf, hsm, _⟩ :=
    the_reflected_zero_word_is_one_smooth_representative_on_a_single_window
      t ht Y' hjets
  obtain ⟨U, hU, hx, g, hg, ha⟩ :=
    transport_representative x J s hs f Yc hf hsm
  have hR : ∀ k : Fin 4, R k * R k = 1 := by
    intro k
    by_cases hk : k = 0
    · simp [R, hk]
    · simp [R, hk]
  have hc : ∀ w k, Yc w (0,k) = R k * (∑ j : Fin 4, D j k * Y w j) := by
    intro w k
    change (if (0 : Fin 3) = 0 then R k * Z w k else 0) = R k * Z w k
    simp
  exact ⟨U, hU, hx, restore_field J D hD R hR Y Yc hc U hU g hg ha⟩

private theorem checkedExpected :
  ∀ x : V, ∀ J : V ≃L[ℝ] V,
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  ∀ D : Matrix (Fin 4) (Fin 4) ℝ, (∀ i k, (J (b i)).ofLp k = D k i) →
  ∀ Y : V → Fin 4 → ℝ,
  let Z := fun (w : V) (i : Fin 4) => ∑ k : Fin 4, D k i * Y w k;
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
  let Yc := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C);
  let φ := fun z : V => x + J z;
  let Y' := Yc ∘ φ;
  ∀ t : ℝ, 0 < t →
    let O := Metric.ball (0 : V) (3 * t)
    let L := Metric.closedBall (0 : V) t
    let μ := (volume : Measure V).restrict O
    (∀ n : ℕ, ∃ jets : List (Fin 4) → Lp C 2 μ, OrderedWeakJets O (n+1) jets ∧
      (fun z => jets [] z) =ᵐ[μ.restrict L] Y') →
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) U) ∧
      (H =ᵐ[volume.restrict U] Y) ∧
      (∀ H' : V → Fin 4 → ℝ, ContinuousOn H' U →
        (H' =ᵐ[volume.restrict U] Y) → EqOn H' H U) := the_smooth_first_reflected_color_reads_the_original_chart_covector

end KnotHolonomy.ProofExecution20261113.OriginalTheSmoothFirstReflectedColorReadsTheOriginalChartCovector
