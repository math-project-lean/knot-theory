import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Filter Set _root_.Topology
open scoped InnerProductSpace
open private boundedLinearODE_eq_exponential from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

namespace KnotHolonomy.ProofExecution20261113.OriginalCenteredCartanExponentialsSupplyCauchyRepresentatives

universe u v

section Growth

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem exponential_bound (D : E →L[ℝ] E) (C : ℝ)
    (h : ∀ u, ⟪u, D u⟫_ℝ ≤ C * ‖u‖^2) (u : E) :
    ‖NormedSpace.exp D u‖ ≤ Real.exp C * ‖u‖ := by
  let z := fun t : ℝ => NormedSpace.exp (t • D) u
  have hz (t : ℝ) : HasDerivAt z (D (z t)) t := by
    have hd := (hasDerivAt_exp_smul_const' D t).clm_apply (hasDerivAt_const t u)
    exact hd.congr_deriv (by simp [z])
  let F := fun t : ℝ => Real.exp (-2*C*t) * ‖z t‖^2
  have hF (t : ℝ) : HasDerivAt F
      (Real.exp (-2*C*t) * (2 * ⟪z t, D (z t)⟫_ℝ - 2*C * ‖z t‖^2)) t := by
    have hd := (((hasDerivAt_id' t).const_mul (-2*C)).exp).mul (hz t).norm_sq
    exact hd.congr_deriv (by ring)
  have hanti : Antitone F := by
    apply antitone_of_deriv_nonpos (fun t => (hF t).differentiableAt)
    intro t
    rw [(hF t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [h (z t)])
  have h1 := hanti (show (0 : ℝ) ≤ 1 by norm_num)
  change Real.exp (-2*C*1) * ‖NormedSpace.exp ((1:ℝ) • D) u‖^2 ≤
    Real.exp (-2*C*0) * ‖NormedSpace.exp ((0:ℝ) • D) u‖^2 at h1
  rw [show -2*C*1 = -(C+C) by ring, Real.exp_neg, one_smul,
    mul_zero, Real.exp_zero, one_mul, zero_smul, NormedSpace.exp_zero,
    inv_mul_le_iff₀ (Real.exp_pos _), Real.exp_add] at h1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq (Real.exp C)]
  exact h1

/-- The constant uses only the upper energy bounds of P and Q. -/
private theorem exp_difference (P Q : E →L[ℝ] E) (C : ℝ)
    (hP : ∀ u, ⟪u, P u⟫_ℝ ≤ C * ‖u‖^2)
    (hQ : ∀ u, ⟪u, Q u⟫_ℝ ≤ C * ‖u‖^2)
    (hc : Commute P Q) (u : E) :
    ‖NormedSpace.exp P u - NormedSpace.exp Q u‖ ≤ Real.exp C * ‖P u - Q u‖ := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  let A := fun t : ℝ => Q + t • (P - Q)
  let F := fun t : ℝ => NormedSpace.exp (A t) u
  let f := fun t : ℝ => NormedSpace.exp (A t) (P u - Q u)
  have hcomb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (v : E) :
      ⟪v, A t v⟫_ℝ ≤ C * ‖v‖^2 := by
    change ⟪v, Q v + t • (P v - Q v)⟫_ℝ ≤ _
    rw [inner_add_right, real_inner_smul_right, inner_sub_right]
    linarith only [mul_le_mul_of_nonneg_left (hP v) ht.1,
      mul_le_mul_of_nonneg_left (hQ v) (sub_nonneg.mpr ht.2.le)]
  have hre (s : ℝ) : NormedSpace.exp (A s) =
      NormedSpace.exp Q * NormedSpace.exp (s • (P-Q)) :=
    NormedSpace.exp_add_of_commute ((hc.symm.sub_right (Commute.refl Q)).smul_right s)
  have hd (t : ℝ) : HasDerivAt F (f t) t := by
    have he := (hasDerivAt_exp_smul_const (P - Q) t).const_mul (NormedSpace.exp Q)
    have hff : F = fun s : ℝ =>
        (NormedSpace.exp Q * NormedSpace.exp (s • (P-Q))) u := by
      funext s
      exact congrArg (fun D : E →L[ℝ] E => D u) (hre s)
    rw [hff]
    exact (he.clm_apply (hasDerivAt_const t u)).congr_deriv (by simp [f, hre])
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖f t‖ ≤ Real.exp C * ‖P u - Q u‖ :=
    exponential_bound _ _ (hcomb t ht) _
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) hb
  simpa only [F, A, one_smul, zero_smul, add_zero,
    show Q + (P - Q) = P by abel] using he

private theorem commuting_phase_cauchy
    (D : ℕ → E →L[ℝ] E) (C : ℝ)
    (h : ∀ n u, ⟪u, D n u⟫_ℝ ≤ C * ‖u‖^2)
    (hc : ∀ i j, Commute (D i) (D j))
    (S : Set E) (hS : Dense S) (hD : ∀ u ∈ S, CauchySeq fun n => D n u)
    (U : ℕ → E) (hU : CauchySeq U) :
    CauchySeq fun n => NormedSpace.exp (D n) (U n) := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  let δ := ε / (6 * Real.exp C)
  have hd : 0 < δ := div_pos hε (by positivity)
  obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.mp hU δ hd
  obtain ⟨u, hu, hdist⟩ := hS.exists_dist_lt (U k) hd
  obtain ⟨l, hl⟩ := Metric.cauchySeq_iff.mp (hD u hu) δ hd
  let T := fun n => NormedSpace.exp (D n)
  have htest (i : ℕ) (hi : max k l ≤ i) : dist (T i (U i)) (T i u) ≤
      Real.exp C * (2*δ) := by
    rw [dist_eq_norm, ← map_sub]
    refine (exponential_bound _ C (h i) _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos C).le
    rw [← dist_eq_norm]
    exact (dist_triangle _ (U k) _).trans (by
      linarith only [hdist, hk i ((le_max_left _ _).trans hi) k le_rfl])
  refine ⟨max k l, fun i hi j hj => ?_⟩
  have hm : dist (T i u) (T j u) ≤ Real.exp C * δ := by
    rw [dist_eq_norm]
    refine (exp_difference (D i) (D j) C (h i) (h j) (hc i j) u).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos C).le
    rw [← dist_eq_norm]
    exact (hl i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)).le
  change dist (T i (U i)) (T j (U j)) < ε
  have he : δ * (6 * Real.exp C) = ε := div_mul_cancel₀ _ (by positivity)
  have hlast := htest j hj
  rw [dist_comm] at hlast
  linarith only [he, hε, hm, htest i hi, hlast,
    dist_triangle (T i (U i)) (T i u) (T j (U j)),
    dist_triangle (T i u) (T j u) (T j (U j))]

end Growth

section Action

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- K is ad(j). The orientation here is fixed by J = K / 2. -/
private theorem exp_is_rotation (P J : E →L[ℝ] E)
    (hJP : ∀ u, J (P u) = J u) (hJJ : ∀ u, J (J u) = -P u)
    (s : ℝ) (u : E) :
    NormedSpace.exp (s • ((2:ℝ) • J)) u =
      (ContinuousLinearMap.id ℝ E + (Real.cos (2*s)-1) • P + Real.sin (2*s) • J) u := by
  let F := fun t : ℝ => u + (Real.cos (2*t)-1) • P u + Real.sin (2*t) • J u
  have h (t : ℝ) : HasDerivAt F (((2:ℝ) • J) (F t)) t := by
    have ha := (hasDerivAt_id' t).const_mul (2:ℝ)
    have hd := ((hasDerivAt_const t u).add ((ha.cos.sub_const 1).smul_const (P u))).add
      (ha.sin.smul_const (J u))
    refine hd.congr_deriv ?_
    change _ = (2:ℝ) • J (u + (Real.cos (2*t)-1) • P u + Real.sin (2*t) • J u)
    rw [map_add, map_add, map_smul, map_smul, hJP, hJJ]
    (module)
  have he := boundedLinearODE_eq_exponential ((2:ℝ) • J) F h s
  rw [show F 0 = u by simp [F]] at he
  exact he.symm

private theorem affine_phase (H : (E × ℝ) →L[ℝ] (E × ℝ))
    (L : E →L[ℝ] E) (h Y u : E) (hH : ∀ p, H p = (L p.1 - p.2 • Y, 0))
    (hh : L h = 0) (hY : L Y = 0) :
    (
        letI : IsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((E × ℝ) →L[ℝ] (E × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (E × ℝ))));
        (NormedSpace.exp H (h + u, 1)).1) = h - Y + NormedSpace.exp L u := by
  let U := fun t : ℝ => NormedSpace.exp (t • L) u
  let F := fun t : ℝ => (h - t • Y + U t, (1:ℝ))
  have hU (t : ℝ) : HasDerivAt U (L (U t)) t := by
    have hd := (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t u)
    exact hd.congr_deriv (by simp [U])
  have hd (t : ℝ) : HasDerivAt F (H (F t)) t := by
    have hf := (((hasDerivAt_const t h).sub
      ((hasDerivAt_id' t).smul_const Y)).add (hU t)).prodMk (hasDerivAt_const t (1:ℝ))
    refine hf.congr_deriv ?_
    rw [hH]
    simp only [F, map_add, map_sub, map_smul, hh, hY, smul_zero,
      one_smul, sub_zero, zero_add]
    exact Prod.ext (by abel) rfl
  have he := boundedLinearODE_eq_exponential H F hd 1
  rw [one_smul, show F 0 = (h + u, 1) by simp [F, U, NormedSpace.exp_zero]] at he
  rw [← he]
  simp only [F, U, one_smul]

/-- The two arrows used here are the globally defined original high affine
    exponential and the constant stabilizer. The coefficient m is unconstrained. -/
private theorem centered_actual_phase {A : Type v} (incl : E → A) (R : A → A → Prop)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (H : (E × ℝ) →L[ℝ] (E × ℝ)) (L P J : E →L[ℝ] E)
    (h Y u : E) (m : ℝ)
    (hH : ∀ p, H p = (L p.1 - p.2 • Y, 0))
    (hh : L h = 0) (hY : L Y = 0) (hc : Commute J L)
    (hJ : J (h - Y) = 0) (hJP : ∀ v, J (P v) = J v) (hJJ : ∀ v, J (J v) = -P v)
    (ha : ∀ v, R (incl v) (incl (
        letI : IsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((E × ℝ) →L[ℝ] (E × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (E × ℝ))));
        (NormedSpace.exp H (v,1)).1)))
    (hr : ∀ s : ℝ, ∀ v, R (incl v) (incl
      ((ContinuousLinearMap.id ℝ E + (Real.cos (2*s)-1) • P + Real.sin (2*s) • J) v))) :
    R (incl (h + u)) (incl (h - Y + NormedSpace.exp (L - m • ((2:ℝ) • J)) u)) := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  let K : E →L[ℝ] E := (2:ℝ) • J
  have he := ha (h + u)
  rw [affine_phase H L h Y u hH hh hY] at he
  have hfix : NormedSpace.exp ((-m) • K) (h - Y) = h - Y := by
    have hzero : K (h - Y) = 0 := by
      change (2:ℝ) • J (h-Y) = 0
      rw [hJ, smul_zero]
    exact (boundedLinearODE_eq_exponential K (fun _ => h - Y)
      (fun t => (hasDerivAt_const t _).congr_deriv hzero.symm) (-m)).symm
  have hrr := hr (-m) (h - Y + NormedSpace.exp L u)
  rw [← exp_is_rotation P J hJP hJJ] at hrr
  change R _ (incl (NormedSpace.exp ((-m) • K) (h - Y + NormedSpace.exp L u))) at hrr
  rw [map_add, hfix] at hrr
  have hp : Commute ((-m) • K) L := (hc.smul_left (2:ℝ)).smul_left (-m)
  have hsum : NormedSpace.exp ((-m) • K) (NormedSpace.exp L u) =
      NormedSpace.exp (L - m • K) u := by
    change (NormedSpace.exp ((-m) • K) * NormedSpace.exp L) u = _
    rw [← NormedSpace.exp_add_of_commute hp, neg_smul, add_comm, sub_eq_add_neg]
  rw [hsum] at hrr
  exact htrans _ _ _ he hrr

end Action

private theorem centered_commute
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℕ → E →L[ℝ] E) (J : E →L[ℝ] E) (m : ℕ → ℝ)
    (hc : ∀ i, Commute J (L i)) (hL : ∀ i j, Commute (L i) (L j))
    (i j : ℕ) :
    Commute (L i - m i • ((2 : ℝ) • J)) (L j - m j • ((2 : ℝ) • J)) := by
  have hleft := ((hc j).smul_left (2 : ℝ)).smul_left (m i)
  have hright := ((hc i).symm.smul_right (2 : ℝ)).smul_right (m j)
  have hrot := ((Commute.refl ((2 : ℝ) • J)).smul_left (m i)).smul_right (m j)
  exact ((hL i j).sub_right hright).sub_left (hleft.sub_right hrot)

/-- Each endpoint uses the affine action followed by the rotation at time
`-m n`. Strong control on the dense tests suffices for this same sequence. -/
theorem original_centered_cartan_exponentials_supply_cauchy_representatives :
    ∀ {E : Type u} {A : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (incl : E → A) (R : A → A → Prop)
    (P J : E →L[ℝ] E)
    (H : ℕ → (E × ℝ) →L[ℝ] (E × ℝ)) (L : ℕ → E →L[ℝ] E)
    (h Y u : ℕ → E) (m : ℕ → ℝ) (C : ℝ) (S : Set E),
    let D := fun n => L n - m n • ((2 : ℝ) • J)
    (∀ x y z, R x y → R y z → R x z) →
    (∀ n p, H n p = (L n p.1 - p.2 • Y n, 0)) →
    (∀ n, L n (h n) = 0) →
    (∀ n, L n (Y n) = 0) →
    (∀ n, Commute J (L n)) →
    (∀ n, J (h n - Y n) = 0) →
    (∀ v, J (P v) = J v) →
    (∀ v, J (J v) = -P v) →
    (∀ n v, R (incl v) (incl (
        letI : IsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((E × ℝ) →L[ℝ] (E × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (E × ℝ))));
        (NormedSpace.exp (H n) (v, 1)).1))) →
    (∀ s : ℝ, ∀ v, R (incl v) (incl
      ((ContinuousLinearMap.id ℝ E + (Real.cos (2*s)-1) • P + Real.sin (2*s) • J) v))) →
    (∀ i j, Commute (L i) (L j)) →
    (∀ n v, ⟪v, D n v⟫_ℝ ≤ C * ‖v‖^2) →
    Dense S →
    (∀ v ∈ S, CauchySeq (fun n => D n v)) →
    CauchySeq u →
    CauchySeq (fun n => h n - Y n) →
    (∀ n, R (incl (h n + u n)) (incl (h n - Y n + NormedSpace.exp (D n) (u n)))) ∧
    CauchySeq (fun n => h n - Y n + NormedSpace.exp (D n) (u n)) := by
  intro E A _ _ _ incl R P J H L h Y u m C S D
    htrans hH hh hY hc hJ hJP hJJ ha hr hL henergy hS hD hu hbase
  constructor
  · intro n
    exact centered_actual_phase incl R htrans (H n) (L n) P J
      (h n) (Y n) (u n) (m n) (hH n) (hh n) (hY n) (hc n) (hJ n)
      hJP hJJ (ha n) hr
  · have hcomm : ∀ i j, Commute (D i) (D j) :=
      centered_commute L J m hc hL
    have hphase := commuting_phase_cauchy D C henergy hcomm S hS hD u hu
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hbase
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hphase
    exact (hv.add hw).cauchySeq

private theorem checkedExpected :
  ∀ {E : Type u} {A : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (incl : E → A) (R : A → A → Prop)
    (P J : E →L[ℝ] E)
    (H : ℕ → (E × ℝ) →L[ℝ] (E × ℝ)) (L : ℕ → E →L[ℝ] E)
    (h Y u : ℕ → E) (m : ℕ → ℝ) (C : ℝ) (S : Set E),
    let D := fun n => L n - m n • ((2 : ℝ) • J)
    (∀ x y z, R x y → R y z → R x z) →
    (∀ n p, H n p = (L n p.1 - p.2 • Y n, 0)) →
    (∀ n, L n (h n) = 0) →
    (∀ n, L n (Y n) = 0) →
    (∀ n, Commute J (L n)) →
    (∀ n, J (h n - Y n) = 0) →
    (∀ v, J (P v) = J v) →
    (∀ v, J (J v) = -P v) →
    (∀ n v, R (incl v) (incl (
        letI : IsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((E × ℝ) →L[ℝ] (E × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((E × ℝ) →L[ℝ] (E × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (E × ℝ))));
        (NormedSpace.exp (H n) (v, 1)).1))) →
    (∀ s : ℝ, ∀ v, R (incl v) (incl
      ((ContinuousLinearMap.id ℝ E + (Real.cos (2*s)-1) • P + Real.sin (2*s) • J) v))) →
    (∀ i j, Commute (L i) (L j)) →
    (∀ n v, ⟪v, D n v⟫_ℝ ≤ C * ‖v‖^2) →
    Dense S →
    (∀ v ∈ S, CauchySeq (fun n => D n v)) →
    CauchySeq u →
    CauchySeq (fun n => h n - Y n) →
    (∀ n, R (incl (h n + u n)) (incl (h n - Y n + NormedSpace.exp (D n) (u n)))) ∧
    CauchySeq (fun n => h n - Y n + NormedSpace.exp (D n) (u n)) := original_centered_cartan_exponentials_supply_cauchy_representatives.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalCenteredCartanExponentialsSupplyCauchyRepresentatives
