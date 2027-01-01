import DR02ActualProductNilpotence

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualFiniteContraction.RingKernel

variable {R : Type*} [Ring R]

/-- Truncated geometric series, including the empty sum for `k = 0`. -/
def geom (X : R) (k : ℕ) : R := ∑ i ∈ Finset.range k, X ^ i

theorem geom_succ (X : R) (k : ℕ) :
    geom X (k + 1) = geom X k + X ^ k := by
  simp only [geom, Finset.sum_range_succ]

private theorem telescope_step (a b : R) :
    (1 - a) + (a - b) = 1 - b := by
  calc
    (1 - a) + (a - b) = 1 + ((-a + a) + -b) := by
      simp only [sub_eq_add_neg, add_assoc]
    _ = 1 - b := by simp only [neg_add_cancel, zero_add, sub_eq_add_neg]

theorem geom_left (X : R) (k : ℕ) : (1 - X) * geom X k = 1 - X ^ k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
      rw [geom_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      exact telescope_step _ _

theorem geom_right (X : R) (k : ℕ) : geom X k * (1 - X) = 1 - X ^ k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
      rw [geom_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      exact telescope_step _ _

private theorem neg_pow_eq_or (x : R) (k : ℕ) :
    (-x) ^ k = x ^ k ∨ (-x) ^ k = -(x ^ k) := by
  induction k with
  | zero => exact Or.inl (by simp)
  | succ k ih =>
      rcases ih with h | h
      · exact Or.inr (by simp only [pow_succ, h, mul_neg])
      · exact Or.inl (by simp only [pow_succ, h, neg_mul_neg])

def N (V H : R) : R := V * H
def A (V H : R) : R := 1 + N V H
def B (V H : R) (k : ℕ) : R := geom (-(N V H)) k
def D (δ V : R) : R := δ + V
def J (V H : R) (k : ℕ) : R := A V H * H * B V H k

theorem inverse_pair (V H : R) (k : ℕ) (hn : (N V H) ^ k = 0) :
    A V H * B V H k = 1 ∧ B V H k * A V H = 1 := by
  have hx : (-(N V H)) ^ k = 0 := by
    rcases neg_pow_eq_or (N V H) k with h | h <;> simp only [h, hn, neg_zero]
  exact ⟨by simpa only [A, B, sub_neg_eq_add, hx, sub_zero]
              using geom_left (-(N V H)) k,
         by simpa only [A, B, sub_neg_eq_add, hx, sub_zero]
              using geom_right (-(N V H)) k⟩

theorem square_zero (δ V : R) (hδ : δ ^ 2 = 0) (hV : V ^ 2 = 0)
    (hmixed : δ * V + V * δ = 0) : D δ V ^ 2 = 0 := by
  have hδ0 : δ * δ = 0 := by simpa only [pow_two] using hδ
  have hV0 : V * V = 0 := by simpa only [pow_two] using hV
  simpa only [D, pow_two, add_mul, mul_add, hδ0, hV0, zero_add, add_zero] using (add_comm (V * δ) (δ * V)).trans hmixed

theorem intertwine_forward (δ V H : R) (hV : V ^ 2 = 0)
    (hmixed : δ * V + V * δ = 0) (hH : δ * H + H * δ = 1) :
    D δ V * A V H = A V H * δ := by
  have hV0 : V * V = 0 := by simpa only [pow_two] using hV
  have hDV : D δ V * V = -(V * δ) := by
    simpa only [D, add_mul, hV0, add_zero] using eq_neg_of_add_eq_zero_left hmixed
  have hVH : V * (δ * H) + V * (H * δ) = V := by
    rw [← mul_add, hH, mul_one]
  have hcor : V + -(V * (δ * H)) = V * (H * δ) := by
    calc
      _ = (V * (δ * H) + V * (H * δ)) + -(V * (δ * H)) :=
        congrArg (fun w : R => w + -(V * (δ * H))) hVH.symm
      _ = _ := by
        rw [add_comm (V * (δ * H)) (V * (H * δ)), add_assoc,
          add_neg_cancel, add_zero]
  calc
    D δ V * A V H = (δ + V) + -(V * (δ * H)) := by
      change D δ V * (1 + V * H) = D δ V + -(V * (δ * H))
      rw [mul_add, mul_one, ← mul_assoc (D δ V) V H, hDV, neg_mul,
        mul_assoc V δ H]
    _ = δ + V * (H * δ) := by rw [add_assoc, hcor]
    _ = A V H * δ := by simp only [A, N, add_mul, one_mul, mul_assoc]

theorem intertwine_backward (δ V H : R) (k : ℕ)
    (hAB : A V H * B V H k = 1) (hBA : B V H k * A V H = 1)
    (hDA : D δ V * A V H = A V H * δ) :
    B V H k * D δ V = δ * B V H k := by
  calc
    B V H k * D δ V = (B V H k * D δ V) * (A V H * B V H k) := by
      rw [hAB, mul_one]
    _ = B V H k * (D δ V * A V H) * B V H k := by simp only [mul_assoc]
    _ = B V H k * (A V H * δ) * B V H k := by rw [hDA]
    _ = (B V H k * A V H) * δ * B V H k := by simp only [mul_assoc]
    _ = δ * B V H k := by rw [hBA, one_mul]

/-- The exact finite perturbation identity; multiplication is ordered composition
in an endomorphism-ring application. There is no commutativity assumption. -/
theorem finiteSignedContraction (δ V H : R) (k : ℕ)
    (hδ : δ ^ 2 = 0) (hV : V ^ 2 = 0)
    (hmixed : δ * V + V * δ = 0) (hH : δ * H + H * δ = 1)
    (hn : (N V H) ^ k = 0) :
    D δ V ^ 2 = 0 ∧ D δ V * J V H k + J V H k * D δ V = 1 := by
  refine ⟨square_zero δ V hδ hV hmixed, ?_⟩
  obtain ⟨hAB, hBA⟩ := inverse_pair V H k hn
  have hDA := intertwine_forward δ V H hV hmixed hH
  have hBD := intertwine_backward δ V H k hAB hBA hDA
  have hDJ : D δ V * J V H k = A V H * (δ * H) * B V H k := by
    calc
      _ = (D δ V * A V H) * H * B V H k := by simp only [J, mul_assoc]
      _ = _ := by rw [hDA, mul_assoc (A V H) δ H]
  have hJD : J V H k * D δ V = A V H * (H * δ) * B V H k := by
    calc
      _ = A V H * H * (B V H k * D δ V) := by simp only [J, mul_assoc]
      _ = _ := by rw [hBD]; simp only [mul_assoc]
  rw [hDJ, hJD, ← add_mul, ← mul_add, hH, mul_one, hAB]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualFiniteContraction.RingKernel

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualFiniteContraction

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier GC01 SC01 DR01
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02ActualRelativeHorizontal DR02ActualRelativeSignedSquares DR02ActualProductNilpotence

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local notation "δ₀" => (dHorz x d n hn raw)
local notation "V₀" => (dVert x d n hn raw)
local notation "H₀" => (homHorz x d n hn raw)
local notation "N₀" => (DR02ActualProductNilpotence.N x d n hn raw)
local notation "k₀" => (slots x d n hn raw + 1)

/-- Horizontal square, checked in every original form degree. -/
theorem actual_horizontal_square : δ₀ ^ 2 = 0 := by
  rw [pow_two]
  apply LinearMap.ext
  intro a
  funext q
  change δ₀ (δ₀ a) q = 0
  simp only [dHorz_apply]
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    LinearMap.congr_fun (delta_sq x d n hn raw q) (a q)

/-- Vertical square. The first two output degrees have no double predecessor. -/
theorem actual_vertical_square : V₀ ^ 2 = 0 := by
  rw [pow_two]
  apply LinearMap.ext
  intro a
  funext q
  change V₀ (V₀ a) q = 0
  cases q with
  | zero => exact dVert_zero x d n hn raw (V₀ a)
  | succ q =>
    cases q with
    | zero =>
      rw [dVert_succ x d n hn raw (V₀ a) 0, dVert_zero, map_zero]
    | succ q =>
      simp only [dVert_succ]
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun (V_sq x d n hn raw q) (a q)

set_option maxHeartbeats 550000 in
/-- The signed degreewise mixed identity on the same full product. -/
theorem actual_mixed_anticommutator : δ₀ * V₀ + V₀ * δ₀ = 0 := by
  apply LinearMap.ext
  intro a
  funext q
  change δ₀ (V₀ a) q + V₀ (δ₀ a) q = 0
  cases q with
  | zero =>
    simp only [dHorz_apply, dVert_zero, map_zero, add_zero]
  | succ q =>
    simp only [dHorz_apply, dVert_succ]
    exact LinearMap.congr_fun (delta_V_anti x d n hn raw q) (a q)

@[instance_reducible] private def subAG {M : Type*} [AddCommGroup M] [Module ℂ M]
    (U : Submodule ℂ M) : AddCommGroup U := inferInstance
@[instance_reducible] private def piAG {I : Type*} {C : I → Type*}
    [∀ i, AddCommGroup (C i)] : AddCommGroup (∀ i, C i) := inferInstance

attribute [local irreducible] rawSelected
set_option synthInstance.maxHeartbeats 120000 in
@[instance_reducible] private def cellAG (q : ℕ) (s : Finset ↥((rawSelected x d n hn raw).partition.labels)) :
    AddCommGroup ↥(localRelative x d n hn (W x d n hn raw s) q) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let U := W x d n hn raw s
  letI : AddCommGroup ↥(localForms x d n hn U q) := subAG (NativeSmooth (M := U) (𝓡∂ 4) q)
  exact subAG (localRelative x d n hn U q)

@[instance_reducible] local instance : AddCommGroup (All x d n hn raw) :=
  @piAG ℕ _ (fun q => @piAG _ _ (fun s => cellAG x d n hn raw q s))

/-- The original vertical-after-horizontal correction plus the identity. -/
def A : Module.End ℂ (All x d n hn raw) := 1 + N₀

set_option synthInstance.maxHeartbeats 160000 in
/-- Finite signed inverse, with exactly the original slot count plus one terms. -/
def B : Module.End ℂ (All x d n hn raw) := ∑ r ∈ Finset.range k₀, (-N₀) ^ r

/-- The sum of the original horizontal and signed vertical differentials. -/
def D : Module.End ℂ (All x d n hn raw) := δ₀ + V₀

/-- The transported contracting homotopy, with right factor applied first. -/
def J : Module.End ℂ (All x d n hn raw) := A x d n hn raw * H₀ * B x d n hn raw

local notation "A₀" => (A x d n hn raw)
local notation "B₀" => (B x d n hn raw)
local notation "D₀" => (D x d n hn raw)
local notation "J₀" => (J x d n hn raw)

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 550000 in
private theorem actual_N_nilpotent : (RingKernel.N V₀ H₀) ^ k₀ = 0 :=
  N_nilpotent x d n hn raw

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 550000 in
theorem actual_finite_inverse_pair : A₀ * B₀ = 1 ∧ B₀ * A₀ = 1 :=
  RingKernel.inverse_pair V₀ H₀ k₀ (actual_N_nilpotent x d n hn raw)

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 550000 in
theorem actual_intertwine_forward : D₀ * A₀ = A₀ * δ₀ :=
  RingKernel.intertwine_forward δ₀ V₀ H₀ (actual_vertical_square x d n hn raw)
    (actual_mixed_anticommutator x d n hn raw) (horizontal_product_anti x d n hn raw)

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 550000 in
theorem actual_total_square : D₀ ^ 2 = 0 :=
  RingKernel.square_zero δ₀ V₀ (actual_horizontal_square x d n hn raw)
    (actual_vertical_square x d n hn raw) (actual_mixed_anticommutator x d n hn raw)

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 550000 in
theorem actual_finite_contraction_identity : D₀ * J₀ + J₀ * D₀ = 1 :=
  (RingKernel.finiteSignedContraction δ₀ V₀ H₀ k₀
    (actual_horizontal_square x d n hn raw) (actual_vertical_square x d n hn raw)
    (actual_mixed_anticommutator x d n hn raw) (horizontal_product_anti x d n hn raw)
    (actual_N_nilpotent x d n hn raw)).2

#print axioms actual_horizontal_square
#print axioms actual_vertical_square
#print axioms actual_mixed_anticommutator
#print axioms actual_finite_inverse_pair
#print axioms actual_intertwine_forward
#print axioms actual_total_square
#print axioms actual_finite_contraction_identity

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualFiniteContraction
