import KnotHolonomy.ProofExecution20261113.S4AmbientClifford
import Mathlib.Analysis.Matrix.Normed

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators Matrix ComplexConjugate Manifold InnerProductSpace ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.ProofExecution20261113.S4ProjectorFrames

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:BEGIN:NOT_PASS"; err.flush

abbrev E5 := KnotHolonomy.ProofExecution20261113.S4AmbientClifford.E5
abbrev S4 := KnotHolonomy.ProofExecution20261113.S4AmbientClifford.S4
abbrev I4 := Fin 2 ⊕ Fin 2
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Mat42 := Matrix I4 (Fin 2) ℂ
abbrev Mat4 := Matrix I4 I4 ℂ
abbrev H2 := EuclideanSpace ℂ (Fin 2)
abbrev H4 := EuclideanSpace ℂ I4

-- Non-authoritative typeclass diagnosis, no declaration or model change.
set_option pp.all true in
#synth TopologicalSpace Mat42
set_option pp.all true in
#synth ChartedSpace Mat42 Mat42
set_option pp.all true in
#check (@chartedSpaceSelf Mat42 (inferInstance))
set_option pp.all true in
#synth TopologicalSpace M2
set_option pp.all true in
#synth ChartedSpace M2 M2
set_option pp.all true in
#check (@chartedSpaceSelf M2 (inferInstance))

private theorem mat42_pi_topology_eq :
    (inferInstance : TopologicalSpace Mat42) =
      (@UniformSpace.toTopologicalSpace Mat42
        (@PseudoMetricSpace.toUniformSpace Mat42
          (@SeminormedAddCommGroup.toPseudoMetricSpace Mat42
            (@NormedAddCommGroup.toSeminormedAddCommGroup Mat42
              (Matrix.normedAddCommGroup : NormedAddCommGroup Mat42))))) := by rfl

private theorem m2_pi_topology_eq :
    (inferInstance : TopologicalSpace M2) =
      (@UniformSpace.toTopologicalSpace M2
        (@PseudoMetricSpace.toUniformSpace M2
          (@SeminormedAddCommGroup.toPseudoMetricSpace M2
            (@NormedAddCommGroup.toSeminormedAddCommGroup M2
              (Matrix.normedAddCommGroup : NormedAddCommGroup M2))))) := by rfl

local instance : Fact (Module.finrank ℝ E5 = 4 + 1) :=
  ⟨by simpa [E5, KnotHolonomy.ProofExecution20261113.S4AmbientClifford.E5] using
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 5))⟩

def UN : Set S4 := {p | -1 < (p : E5) 0}
def US : Set S4 := {p | (p : E5) 0 < 1}
def q (p : S4) : M2 := ((p.1 1 : ℝ) : ℂ) • (1 : M2) +
  ((p.1 2 : ℝ) : ℂ) • KnotHolonomy.ProofExecution20261113.S4AmbientClifford.A + ((p.1 3 : ℝ) : ℂ) • KnotHolonomy.ProofExecution20261113.S4AmbientClifford.B +
  ((p.1 4 : ℝ) : ℂ) • KnotHolonomy.ProofExecution20261113.S4AmbientClifford.C
noncomputable def NN (p : S4) : ℝ := Real.sqrt (2 * (1 + p.1 0))
noncomputable def NS (p : S4) : ℝ := Real.sqrt (2 * (1 - p.1 0))
noncomputable def r (p : S4) : ℝ := Real.sqrt (1 - (p.1 0)^2)
def block (a b : M2) : Mat42 := fun i j => Sum.elim (fun k => a k j) (fun k => b k j) i
noncomputable def FNplus (p : S4) : Mat42 := ((NN p : ℂ)⁻¹) • block (((1 + p.1 0 : ℝ) : ℂ) • 1) (q p)ᴴ
noncomputable def FNminus (p : S4) : Mat42 := ((NN p : ℂ)⁻¹) • block (-(q p)) (((1 + p.1 0 : ℝ) : ℂ) • 1)
noncomputable def FSplus (p : S4) : Mat42 := ((NS p : ℂ)⁻¹) • block (q p) (((1 - p.1 0 : ℝ) : ℂ) • 1)
noncomputable def FSminus (p : S4) : Mat42 := ((NS p : ℂ)⁻¹) • block (((1 - p.1 0 : ℝ) : ℂ) • 1) (-(q p)ᴴ)
noncomputable def Tplus (p : S4) : M2 := ((r p : ℂ)⁻¹) • (q p)ᴴ
noncomputable def Tminus (p : S4) : M2 := ((r p : ℂ)⁻¹) • (-(q p))
def act (F : Mat42) (z : H2) : H4 := WithLp.toLp 2 (F *ᵥ (WithLp.ofLp z))
def pact (P : Mat4) (z : H4) : H4 := WithLp.toLp 2 (P *ᵥ (WithLp.ofLp z))

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:DATA:NOT_PASS"; err.flush

theorem data_full_values :
    UN = {p : S4 | -1 < (p : E5) 0} ∧
    US = {p : S4 | (p : E5) 0 < 1} ∧
    q = (fun p : S4 => ((p.1 1 : ℝ) : ℂ) • (1 : M2) +
      ((p.1 2 : ℝ) : ℂ) • KnotHolonomy.ProofExecution20261113.S4AmbientClifford.A +
      ((p.1 3 : ℝ) : ℂ) • KnotHolonomy.ProofExecution20261113.S4AmbientClifford.B +
      ((p.1 4 : ℝ) : ℂ) • KnotHolonomy.ProofExecution20261113.S4AmbientClifford.C) ∧
    NN = (fun p : S4 => Real.sqrt (2 * (1 + p.1 0))) ∧
    NS = (fun p : S4 => Real.sqrt (2 * (1 - p.1 0))) ∧
    r = (fun p : S4 => Real.sqrt (1 - (p.1 0)^2)) ∧
    block = (fun a b : M2 => fun i j => Sum.elim (fun k => a k j) (fun k => b k j) i) ∧
    FNplus = (fun p : S4 => ((NN p : ℂ)⁻¹) • block (((1 + p.1 0 : ℝ) : ℂ) • 1) (q p)ᴴ) ∧
    FNminus = (fun p : S4 => ((NN p : ℂ)⁻¹) • block (-(q p)) (((1 + p.1 0 : ℝ) : ℂ) • 1)) ∧
    FSplus = (fun p : S4 => ((NS p : ℂ)⁻¹) • block (q p) (((1 - p.1 0 : ℝ) : ℂ) • 1)) ∧
    FSminus = (fun p : S4 => ((NS p : ℂ)⁻¹) • block (((1 - p.1 0 : ℝ) : ℂ) • 1) (-(q p)ᴴ)) ∧
    Tplus = (fun p : S4 => ((r p : ℂ)⁻¹) • (q p)ᴴ) ∧
    Tminus = (fun p : S4 => ((r p : ℂ)⁻¹) • (-(q p))) ∧
    act = (fun (F : Mat42) (z : H2) => WithLp.toLp 2 (F *ᵥ (WithLp.ofLp z))) ∧
    pact = (fun (P : Mat4) (z : H4) => WithLp.toLp 2 (P *ᵥ (WithLp.ofLp z))) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:DATA_RFL:NOT_PASS"; err.flush

private theorem sphere_coordinates (p : S4) :
    (p.1 0)^2 + (p.1 1)^2 + (p.1 2)^2 + (p.1 3)^2 + (p.1 4)^2 = 1 := by
  have hn : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hs := EuclideanSpace.real_norm_sq_eq p.1
  rw [hn] at hs
  simpa [Fin.sum_univ_succ, add_assoc] using hs.symm

private theorem sphere_first_bound (p : S4) : -1 ≤ p.1 0 ∧ p.1 0 ≤ 1 := by
  have hs := sphere_coordinates p
  have h1 := sq_nonneg (p.1 1)
  have h2 := sq_nonneg (p.1 2)
  have h3 := sq_nonneg (p.1 3)
  have h4 := sq_nonneg (p.1 4)
  constructor <;> nlinarith [sq_nonneg (p.1 0 + 1), sq_nonneg (p.1 0 - 1)]

private theorem north_denominator (p : S4) (hp : p ∈ UN) :
    0 < NN p ∧ (NN p)^2 = 2 * (1 + p.1 0) := by
  have hpos : 0 < 2 * (1 + p.1 0) := by
    change -1 < p.1 0 at hp
    linarith
  exact ⟨Real.sqrt_pos.2 hpos, Real.sq_sqrt (le_of_lt hpos)⟩

private theorem south_denominator (p : S4) (hp : p ∈ US) :
    0 < NS p ∧ (NS p)^2 = 2 * (1 - p.1 0) := by
  have hpos : 0 < 2 * (1 - p.1 0) := by
    change p.1 0 < 1 at hp
    linarith
  exact ⟨Real.sqrt_pos.2 hpos, Real.sq_sqrt (le_of_lt hpos)⟩

private theorem overlap_denominators (p : S4) (hn : p ∈ UN) (hs : p ∈ US) :
    0 < r p ∧ (r p)^2 = 1 - (p.1 0)^2 ∧ NN p * NS p = 2 * r p := by
  have hN := north_denominator p hn
  have hS := south_denominator p hs
  have htN : -1 < p.1 0 := hn
  have htS : p.1 0 < 1 := hs
  have harg : 0 < 1 - (p.1 0)^2 := by nlinarith
  have hr : 0 < r p := Real.sqrt_pos.2 harg
  have hr2 : (r p)^2 = 1 - (p.1 0)^2 := Real.sq_sqrt (le_of_lt harg)
  refine ⟨hr, hr2, ?_⟩
  have hprod : 0 < NN p * NS p := mul_pos hN.1 hS.1
  have hp2 : (NN p * NS p)^2 = 4 * (1 - (p.1 0)^2) := by
    rw [mul_pow, hN.2, hS.2]
    ring
  nlinarith

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:SPHERE_DENOMINATORS:NOT_PASS"; err.flush

private theorem quaternion_matrix_identities (p : S4) :
    (q p)ᴴ * q p = (((1 - (p.1 0)^2 : ℝ) : ℂ) • (1 : M2)) ∧
    q p * (q p)ᴴ = (((1 - (p.1 0)^2 : ℝ) : ℂ) • (1 : M2)) ∧
    Matrix.det (q p) = ((1 - (p.1 0)^2 : ℝ) : ℂ) := by
  have hs := sphere_coordinates p
  have hsc : (((p.1 0)^2 + (p.1 1)^2 + (p.1 2)^2 + (p.1 3)^2 +
      (p.1 4)^2 : ℝ) : ℂ) = 1 := by
    simpa only [Complex.ofReal_one] using congrArg Complex.ofReal hs
  push_cast at hsc
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [q, KnotHolonomy.ProofExecution20261113.S4AmbientClifford.A,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.B,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.C,
        Matrix.conjTranspose, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_succ, Complex.I_mul_I] <;>
      push_cast <;> ring_nf <;> try simp [Complex.I_sq] <;> ring_nf <;>
      first | ring | linear_combination hsc
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [q, KnotHolonomy.ProofExecution20261113.S4AmbientClifford.A,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.B,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.C,
        Matrix.conjTranspose, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_succ, Complex.I_mul_I] <;>
      push_cast <;> ring_nf <;> try simp [Complex.I_sq] <;> ring_nf <;>
      first | ring | linear_combination hsc
  · norm_num [q, KnotHolonomy.ProofExecution20261113.S4AmbientClifford.A,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.B,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.C,
        Matrix.det_fin_two, Complex.I_mul_I] <;>
      push_cast <;> ring_nf <;> try simp [Complex.I_sq] <;> ring_nf <;>
      first | ring | linear_combination hsc

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:QUATERNION:NOT_PASS"; err.flush

private theorem frame_reconstruction (F : Mat42) (P : Mat4)
    (hFP : F * Fᴴ = P) (y : H4) (hy : pact P y = y) :
    act F (WithLp.toLp 2 (Fᴴ *ᵥ WithLp.ofLp y)) = y := by
  calc
    act F (WithLp.toLp 2 (Fᴴ *ᵥ WithLp.ofLp y)) =
        WithLp.toLp 2 ((F * Fᴴ) *ᵥ WithLp.ofLp y) := by
      simp only [act, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
    _ = pact P y := by rw [hFP]; rfl
    _ = y := hy

private theorem frame_left_inverse (F : Mat42) (hF : Fᴴ * F = 1) (z : H2) :
    WithLp.toLp 2 (Fᴴ *ᵥ WithLp.ofLp (act F z)) = z := by
  calc
    WithLp.toLp 2 (Fᴴ *ᵥ WithLp.ofLp (act F z)) =
        WithLp.toLp 2 ((Fᴴ * F) *ᵥ WithLp.ofLp z) := by
      simp only [act, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
    _ = z := by simp [hF]

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:RECONSTRUCTION:NOT_PASS"; err.flush

private theorem sphere_coordinate_smooth (i : Fin 5) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p : S4 => p.1 i) := by
  have hc : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) := contMDiff_coe_sphere
  have he : ContDiff ℝ ∞ (fun x : E5 => x i) := by fun_prop
  exact he.contMDiff.comp hc

private theorem north_open : IsOpen UN := by
  have hc : Continuous (fun p : S4 => p.1 0) :=
    (sphere_coordinate_smooth 0).continuous
  exact isOpen_lt continuous_const hc

private theorem south_open : IsOpen US := by
  have hc : Continuous (fun p : S4 => p.1 0) :=
    (sphere_coordinate_smooth 0).continuous
  exact isOpen_lt hc continuous_const

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:CHARTS:NOT_PASS"; err.flush

theorem frame_identities :
    (∀ p : S4, p ∈ UN →
 ((FNplus p)ᴴ * FNplus p = 1) ∧ (FNplus p * (FNplus p)ᴴ = KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pplus p) ∧
 (KnotHolonomy.ProofExecution20261113.S4AmbientClifford.G p.1 * FNplus p = FNplus p) ∧
 ((FNminus p)ᴴ * FNminus p = 1) ∧ (FNminus p * (FNminus p)ᴴ = KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pminus p) ∧
 (KnotHolonomy.ProofExecution20261113.S4AmbientClifford.G p.1 * FNminus p = -(FNminus p))) ∧
(∀ p : S4, p ∈ US →
 ((FSplus p)ᴴ * FSplus p = 1) ∧ (FSplus p * (FSplus p)ᴴ = KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pplus p) ∧
 (KnotHolonomy.ProofExecution20261113.S4AmbientClifford.G p.1 * FSplus p = FSplus p) ∧
 ((FSminus p)ᴴ * FSminus p = 1) ∧ (FSminus p * (FSminus p)ᴴ = KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pminus p) ∧
 (KnotHolonomy.ProofExecution20261113.S4AmbientClifford.G p.1 * FSminus p = -(FSminus p))) := by
  constructor
  · intro p hp
    have hc := sphere_coordinates p
    have hsc : (((p.1 0)^2 + (p.1 1)^2 + (p.1 2)^2 + (p.1 3)^2 +
        (p.1 4)^2 : ℝ) : ℂ) = 1 := by
      simpa only [Complex.ofReal_one] using congrArg Complex.ofReal hc
    push_cast at hsc

    have hd := north_denominator p hp
    have hdn : (NN p : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd.1
    have hd2 : ((NN p : ℂ)^2) = ((2 * (1 + p.1 0) : ℝ) : ℂ) := by
      exact_mod_cast hd.2
    push_cast at hd2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ext i j <;>
      (first | fin_cases i | (rcases i with i | i <;> fin_cases i)) <;>
      (first | fin_cases j | (rcases j with j | j <;> fin_cases j)) <;>
      norm_num [FNplus, FNminus, block, q,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pplus,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pminus,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.G,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.gam,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.A,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.B,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.C,
        Matrix.conjTranspose, Matrix.mul_apply, Matrix.one_apply, Matrix.fromBlocks,
        Fintype.sum_sum_type, Fin.sum_univ_succ, Complex.I_mul_I] <;>
      push_cast <;> field_simp <;> ring_nf <;> (try simp [Complex.I_sq]) <;>
      (try rw [hd2]) <;> (try ring_nf) <;> (solve | ring | linear_combination 2 * hsc | linear_combination (-1) * hsc | linear_combination 4 * hsc | linear_combination hsc | linear_combination (-2) * hsc)

  · intro p hp
    have hc := sphere_coordinates p
    have hsc : (((p.1 0)^2 + (p.1 1)^2 + (p.1 2)^2 + (p.1 3)^2 +
        (p.1 4)^2 : ℝ) : ℂ) = 1 := by
      simpa only [Complex.ofReal_one] using congrArg Complex.ofReal hc
    push_cast at hsc

    have hd := south_denominator p hp
    have hdn : (NS p : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd.1
    have hd2 : ((NS p : ℂ)^2) = ((2 * (1 - p.1 0) : ℝ) : ℂ) := by
      exact_mod_cast hd.2
    push_cast at hd2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ext i j <;>
      (first | fin_cases i | (rcases i with i | i <;> fin_cases i)) <;>
      (first | fin_cases j | (rcases j with j | j <;> fin_cases j)) <;>
      norm_num [FSplus, FSminus, block, q,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pplus,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pminus,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.G,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.gam,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.A,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.B,
        KnotHolonomy.ProofExecution20261113.S4AmbientClifford.C,
        Matrix.conjTranspose, Matrix.mul_apply, Matrix.one_apply, Matrix.fromBlocks,
        Fintype.sum_sum_type, Fin.sum_univ_succ, Complex.I_mul_I] <;>
      push_cast <;> field_simp <;> ring_nf <;> (try simp [Complex.I_sq]) <;>
      (try rw [hd2]) <;> (try ring_nf) <;> (solve | ring | linear_combination 2 * hsc | linear_combination (-1) * hsc | linear_combination 4 * hsc | linear_combination hsc | linear_combination (-2) * hsc)
run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:FRAMES:NOT_PASS"; err.flush

theorem transition_su2 :
    (∀ p : S4, p ∈ UN → p ∈ US →
 (FNplus p = FSplus p * Tplus p) ∧ (FNminus p = FSminus p * Tminus p) ∧
 ((Tplus p)ᴴ * Tplus p = 1) ∧ (Tplus p * (Tplus p)ᴴ = 1) ∧
 (Matrix.det (Tplus p) = 1) ∧
 ((Tminus p)ᴴ * Tminus p = 1) ∧ (Tminus p * (Tminus p)ᴴ = 1) ∧
 (Matrix.det (Tminus p) = 1)) := by
  intro p hn hs
  have hN := north_denominator p hn
  have hS := south_denominator p hs
  have hr := overlap_denominators p hn hs
  have hqc := sphere_coordinates p
  have hsc : (((p.1 0)^2 + (p.1 1)^2 + (p.1 2)^2 + (p.1 3)^2 +
      (p.1 4)^2 : ℝ) : ℂ) = 1 := by
    simpa only [Complex.ofReal_one] using congrArg Complex.ofReal hqc
  have hN2 : (NN p : ℂ)^2 = ((2 * (1 + p.1 0) : ℝ) : ℂ) := by exact_mod_cast hN.2
  have hS2 : (NS p : ℂ)^2 = ((2 * (1 - p.1 0) : ℝ) : ℂ) := by exact_mod_cast hS.2
  have hr2 : (r p : ℂ)^2 = ((1 - (p.1 0)^2 : ℝ) : ℂ) := by exact_mod_cast hr.2.1
  have hprod : (NN p : ℂ) * (NS p : ℂ) = 2 * (r p : ℂ) := by exact_mod_cast hr.2.2
  have hn0 : (NN p : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hN.1
  have hs0 : (NS p : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hS.1
  have hr0 : (r p : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr.1
  push_cast at hsc hN2 hS2 hr2
  have hbc : (NS p : ℂ) * (r p : ℂ) = (NN p : ℂ) * (1 - (p.1 0 : ℂ)) := by
    linear_combination ((NN p : ℂ) / 2) * hS2 - ((NS p : ℂ) / 2) * hprod
  have hquad : (p.1 1 : ℂ)^2 + (p.1 2 : ℂ)^2 + (p.1 3 : ℂ)^2 + (p.1 4 : ℂ)^2 = (r p : ℂ)^2 := by
    linear_combination hsc - hr2
  have hdiag : (1 + (p.1 0 : ℂ)) * ((NS p : ℂ) * (r p : ℂ)) =
      (NN p : ℂ) * ((p.1 1 : ℂ)^2 + (p.1 2 : ℂ)^2 + (p.1 3 : ℂ)^2 + (p.1 4 : ℂ)^2) := by
    linear_combination (1 + (p.1 0 : ℂ)) * hbc - (NN p : ℂ) * hsc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | ext i j <;>
      (first | fin_cases i | (rcases i with i | i <;> fin_cases i)) <;>
      (first | fin_cases j | (rcases j with j | j <;> fin_cases j))
    | skip
  all_goals
    norm_num [FNplus, FNminus, FSplus, FSminus, Tplus, Tminus, block, q,
      KnotHolonomy.ProofExecution20261113.S4AmbientClifford.A,
      KnotHolonomy.ProofExecution20261113.S4AmbientClifford.B,
      KnotHolonomy.ProofExecution20261113.S4AmbientClifford.C,
      Matrix.conjTranspose, Matrix.mul_apply, Matrix.one_apply, Matrix.det_fin_two,
      Fintype.sum_sum_type, Fin.sum_univ_succ, Complex.I_mul_I] <;>
    push_cast <;> field_simp <;> ring_nf <;> (try simp only [Complex.I_sq]) <;>
    (try ring_nf) <;>
    (solve | ring | linear_combination hquad | linear_combination hdiag |
      linear_combination ((p.1 1 : ℂ) - (p.1 2 : ℂ) * Complex.I) * hbc |
      linear_combination ((p.1 3 : ℂ) + (p.1 4 : ℂ) * Complex.I) * hbc |
      linear_combination (-(p.1 3 : ℂ) + (p.1 4 : ℂ) * Complex.I) * hbc |
      linear_combination ((p.1 1 : ℂ) + (p.1 2 : ℂ) * Complex.I) * hbc |
      linear_combination (-(p.1 1 : ℂ) - (p.1 2 : ℂ) * Complex.I) * hbc |
      linear_combination (-(p.1 1 : ℂ) + (p.1 2 : ℂ) * Complex.I) * hbc |
      linear_combination hsc | linear_combination hr2 | linear_combination hprod |
      linear_combination hN2 | linear_combination hS2)

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:TRANSITIONS:NOT_PASS"; err.flush

private theorem frame_norm (F : Mat42) (hF : Fᴴ * F = 1) (z : H2) :
    ‖act F z‖ = ‖z‖ := by
  have hi : ⟪act F z, act F z⟫_ℂ = ⟪z, z⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [act, WithLp.ofLp_toLp]
    rw [dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, hF,
      Matrix.one_mulVec, dotProduct_comm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, @InnerProductSpace.norm_sq_eq_re_inner ℂ]
  exact congrArg Complex.re hi

theorem frame_isometries_surjectivity :
    (∀ p : S4, p ∈ UN → (∀ z : H2, ‖act (FNplus p) z‖ = ‖z‖ ∧ ‖act (FNminus p) z‖ = ‖z‖) ∧
 (∀ y : H4, pact (KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pplus p) y = y → ∃ z : H2, act (FNplus p) z = y) ∧
 (∀ y : H4, pact (KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pminus p) y = y → ∃ z : H2, act (FNminus p) z = y)) ∧
(∀ p : S4, p ∈ US → (∀ z : H2, ‖act (FSplus p) z‖ = ‖z‖ ∧ ‖act (FSminus p) z‖ = ‖z‖) ∧
 (∀ y : H4, pact (KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pplus p) y = y → ∃ z : H2, act (FSplus p) z = y) ∧
 (∀ y : H4, pact (KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pminus p) y = y → ∃ z : H2, act (FSminus p) z = y)) := by
  constructor
  · intro p hp
    have hf := frame_identities.1 p hp
    refine ⟨?_, ?_, ?_⟩
    · intro z; exact ⟨frame_norm _ hf.1 z, frame_norm _ hf.2.2.2.1 z⟩
    · intro y hy; exact ⟨WithLp.toLp 2 ((FNplus p)ᴴ *ᵥ WithLp.ofLp y),
        frame_reconstruction _ _ hf.2.1 y hy⟩
    · intro y hy; exact ⟨WithLp.toLp 2 ((FNminus p)ᴴ *ᵥ WithLp.ofLp y),
        frame_reconstruction _ _ hf.2.2.2.2.1 y hy⟩
  · intro p hp
    have hf := frame_identities.2 p hp
    refine ⟨?_, ?_, ?_⟩
    · intro z; exact ⟨frame_norm _ hf.1 z, frame_norm _ hf.2.2.2.1 z⟩
    · intro y hy; exact ⟨WithLp.toLp 2 ((FSplus p)ᴴ *ᵥ WithLp.ofLp y),
        frame_reconstruction _ _ hf.2.1 y hy⟩
    · intro y hy; exact ⟨WithLp.toLp 2 ((FSminus p)ᴴ *ᵥ WithLp.ofLp y),
        frame_reconstruction _ _ hf.2.2.2.2.1 y hy⟩

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:ISOMETRY:NOT_PASS"; err.flush

private theorem north_sqrt_smooth : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ NN UN := by
  have hc := sphere_coordinate_smooth 0
  have ha : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p : S4 => 2 * (1 + p.1 0)) := by
    have hf : ContDiff ℝ ∞ (fun t : ℝ => 2 * (1 + t)) := by fun_prop
    exact hf.contMDiff.comp hc
  intro p hp
  have hn : 2 * (1 + p.1 0) ≠ 0 := by
    have ht : -1 < p.1 0 := hp
    linarith
  simpa only [NN, Function.comp_def] using!
    (Real.contDiffAt_sqrt (n := ∞) hn).comp_contMDiffWithinAt
      (f := fun p : S4 => 2 * (1 + p.1 0)) (ha.contMDiffOn p hp)

private theorem south_sqrt_smooth : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ NS US := by
  have hc := sphere_coordinate_smooth 0
  have ha : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p : S4 => 2 * (1 - p.1 0)) := by
    have hf : ContDiff ℝ ∞ (fun t : ℝ => 2 * (1 - t)) := by fun_prop
    exact hf.contMDiff.comp hc
  intro p hp
  have hn : 2 * (1 - p.1 0) ≠ 0 := by
    have ht : p.1 0 < 1 := hp
    linarith
  simpa only [NS, Function.comp_def] using!
    (Real.contDiffAt_sqrt (n := ∞) hn).comp_contMDiffWithinAt
      (f := fun p : S4 => 2 * (1 - p.1 0)) (ha.contMDiffOn p hp)

private theorem overlap_sqrt_smooth : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ r (UN ∩ US) := by
  have hc := sphere_coordinate_smooth 0
  have ha : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p : S4 => 1 - (p.1 0)^2) := by
    have hf : ContDiff ℝ ∞ (fun t : ℝ => 1 - t^2) := by fun_prop
    exact hf.contMDiff.comp hc
  intro p hp
  have hR := overlap_denominators p hp.1 hp.2
  have hn : 1 - (p.1 0)^2 ≠ 0 := by nlinarith [hR.1, hR.2.1]
  simpa only [r, Function.comp_def] using!
    (Real.contDiffAt_sqrt (n := ∞) hn).comp_contMDiffWithinAt
      (f := fun p : S4 => 1 - (p.1 0)^2) (ha.contMDiffOn p hp)

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:SQRT_SMOOTH:NOT_PASS"; err.flush

private def ambientQ (x : E5) : M2 := ((x 1 : ℝ) : ℂ) • (1 : M2) +
  ((x 2 : ℝ) : ℂ) • KnotHolonomy.ProofExecution20261113.S4AmbientClifford.A +
  ((x 3 : ℝ) : ℂ) • KnotHolonomy.ProofExecution20261113.S4AmbientClifford.B +
  ((x 4 : ℝ) : ℂ) • KnotHolonomy.ProofExecution20261113.S4AmbientClifford.C

private theorem ambientQ_smooth : ContDiff ℝ ∞ ambientQ := by
  have h (i : Fin 5) : ContDiff ℝ ∞ (fun x : E5 => ((x i : ℝ) : ℂ)) := by
    simpa [Function.comp_def] using! (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).contDiff
  unfold ambientQ
  exact ((((h 1).smul contDiff_const).add ((h 2).smul contDiff_const)).add
    ((h 3).smul contDiff_const)).add ((h 4).smul contDiff_const)

private theorem ambientQ_adj_smooth : ContDiff ℝ ∞ (fun x : E5 => (ambientQ x)ᴴ) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have h : ContDiff ℝ ∞ (fun x : E5 => ambientQ x j i) :=
    (contDiff_pi.mp ((contDiff_pi.mp ambientQ_smooth) j)) i
  simpa only [Matrix.conjTranspose_apply, Complex.conjCLE_apply, Function.comp_def] using!
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h

private theorem ambient_block_smooth {s : Set E5} {a b : E5 → M2}
    (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s) :
    ContDiffOn ℝ ∞ (fun x => block (a x) (b x)) s := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  rcases i with i | i
  · simpa only [block, Sum.elim_inl] using (contDiffOn_pi.mp ((contDiffOn_pi.mp ha) i)) j
  · simpa only [block, Sum.elim_inr] using (contDiffOn_pi.mp ((contDiffOn_pi.mp hb) i)) j

private def ambientN : Set E5 := {x | -1 < x 0}
private def ambientS : Set E5 := {x | x 0 < 1}
private def ambientOverlap : Set E5 := {x | -1 < x 0 ∧ x 0 < 1}

private theorem ambientN_inverse_smooth :
    ContDiffOn ℝ ∞ (fun x : E5 => ((Real.sqrt (2 * (1 + x 0)) : ℝ) : ℂ)⁻¹) ambientN := by
  have harg : ContDiff ℝ ∞ (fun x : E5 => 2 * (1 + x 0)) := by fun_prop
  have hn : ∀ x ∈ ambientN, 2 * (1 + x 0) ≠ 0 := by
    intro x hx
    change -1 < x 0 at hx
    linarith
  have hs := harg.contDiffOn.sqrt hn
  have hc : ContDiffOn ℝ ∞ (fun x : E5 => ((Real.sqrt (2 * (1 + x 0)) : ℝ) : ℂ)) ambientN := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using!
      Complex.ofRealCLM.contDiff.comp_contDiffOn hs
  apply hc.inv
  intro x hx
  have hpos : 0 < 2 * (1 + x 0) := by
    change -1 < x 0 at hx
    linarith
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 hpos))

private theorem ambientS_inverse_smooth :
    ContDiffOn ℝ ∞ (fun x : E5 => ((Real.sqrt (2 * (1 - x 0)) : ℝ) : ℂ)⁻¹) ambientS := by
  have harg : ContDiff ℝ ∞ (fun x : E5 => 2 * (1 - x 0)) := by fun_prop
  have hn : ∀ x ∈ ambientS, 2 * (1 - x 0) ≠ 0 := by
    intro x hx
    change x 0 < 1 at hx
    linarith
  have hs := harg.contDiffOn.sqrt hn
  have hc : ContDiffOn ℝ ∞ (fun x : E5 => ((Real.sqrt (2 * (1 - x 0)) : ℝ) : ℂ)) ambientS := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using!
      Complex.ofRealCLM.contDiff.comp_contDiffOn hs
  apply hc.inv
  intro x hx
  have hpos : 0 < 2 * (1 - x 0) := by
    change x 0 < 1 at hx
    linarith
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 hpos))

private theorem ambientR_inverse_smooth :
    ContDiffOn ℝ ∞ (fun x : E5 => ((Real.sqrt (1 - (x 0)^2) : ℝ) : ℂ)⁻¹) ambientOverlap := by
  have harg : ContDiff ℝ ∞ (fun x : E5 => 1 - (x 0)^2) := by fun_prop
  have hp : ∀ x ∈ ambientOverlap, 0 < 1 - (x 0)^2 := by
    intro x hx
    change -1 < x 0 ∧ x 0 < 1 at hx
    nlinarith [mul_pos (show 0 < 1 + x 0 by linarith) (show 0 < 1 - x 0 by linarith)]
  have hs := harg.contDiffOn.sqrt (fun x hx => ne_of_gt (hp x hx))
  have hc : ContDiffOn ℝ ∞ (fun x : E5 => ((Real.sqrt (1 - (x 0)^2) : ℝ) : ℂ)) ambientOverlap := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using!
      Complex.ofRealCLM.contDiff.comp_contDiffOn hs
  apply hc.inv
  intro x hx
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (hp x hx)))

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:AMBIENT_SMOOTH_HELPERS:NOT_PASS"; err.flush

set_option pp.all true in
theorem frame_transition_smoothness :
    (ContMDiffOn (𝓡 4) 𝓘(ℝ, Mat42) ∞ FNplus UN) ∧
(ContMDiffOn (𝓡 4) 𝓘(ℝ, Mat42) ∞ FNminus UN) ∧
(ContMDiffOn (𝓡 4) 𝓘(ℝ, Mat42) ∞ FSplus US) ∧
(ContMDiffOn (𝓡 4) 𝓘(ℝ, Mat42) ∞ FSminus US) ∧
(ContMDiffOn (𝓡 4) 𝓘(ℝ, M2) ∞ Tplus (UN ∩ US)) ∧
(ContMDiffOn (𝓡 4) 𝓘(ℝ, M2) ∞ Tminus (UN ∩ US)) := by
  have hcoord : ContDiff ℝ ∞ (fun x : E5 => ((x 0 : ℝ) : ℂ)) := by
    simpa [Function.comp_def] using! (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 5))).contDiff
  have hOneN : ContDiff ℝ ∞ (fun x : E5 => (((1 + x 0 : ℝ) : ℂ) • (1 : M2))) := by
    have ht : ContDiff ℝ ∞ (fun x : E5 => ((1 + x 0 : ℝ) : ℂ)) := by
      simpa only [Complex.ofReal_add, Complex.ofReal_one] using! (contDiff_const.add hcoord)
    exact ht.smul contDiff_const
  have hOneS : ContDiff ℝ ∞ (fun x : E5 => (((1 - x 0 : ℝ) : ℂ) • (1 : M2))) := by
    have ht : ContDiff ℝ ∞ (fun x : E5 => ((1 - x 0 : ℝ) : ℂ)) := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using! (contDiff_const.sub hcoord)
    exact ht.smul contDiff_const
  have hFNp := ambientN_inverse_smooth.smul
    (ambient_block_smooth (s := ambientN) hOneN.contDiffOn ambientQ_adj_smooth.contDiffOn)
  have hFNm := ambientN_inverse_smooth.smul
    (ambient_block_smooth (s := ambientN) ambientQ_smooth.neg.contDiffOn hOneN.contDiffOn)
  have hFSp := ambientS_inverse_smooth.smul
    (ambient_block_smooth (s := ambientS) ambientQ_smooth.contDiffOn hOneS.contDiffOn)
  have hFSm := ambientS_inverse_smooth.smul
    (ambient_block_smooth (s := ambientS) hOneS.contDiffOn ambientQ_adj_smooth.neg.contDiffOn)
  have hTp := ambientR_inverse_smooth.smul (ambientQ_adj_smooth.contDiffOn (s := ambientOverlap))
  have hTm := ambientR_inverse_smooth.smul (ambientQ_smooth.neg.contDiffOn (s := ambientOverlap))
  have hco : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) := contMDiff_coe_sphere
  have mN : Set.MapsTo ((↑) : S4 → E5) UN ambientN := by
    intro p hp; exact hp
  have mS : Set.MapsTo ((↑) : S4 → E5) US ambientS := by
    intro p hp; exact hp
  have mR : Set.MapsTo ((↑) : S4 → E5) (UN ∩ US) ambientOverlap := by
    intro p hp; exact hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [FNplus, NN, q, ambientQ, Function.comp_def] using!
      hFNp.contMDiffOn.comp hco.contMDiffOn mN
  · simpa only [FNminus, NN, q, ambientQ, Function.comp_def] using!
      hFNm.contMDiffOn.comp hco.contMDiffOn mN
  · simpa only [FSplus, NS, q, ambientQ, Function.comp_def] using!
      hFSp.contMDiffOn.comp hco.contMDiffOn mS
  · simpa only [FSminus, NS, q, ambientQ, Function.comp_def] using!
      hFSm.contMDiffOn.comp hco.contMDiffOn mS
  · simpa only [Tplus, r, q, ambientQ, Function.comp_def] using!
      hTp.contMDiffOn.comp hco.contMDiffOn mR
  · simpa only [Tminus, r, q, ambientQ, Function.comp_def] using!
      hTm.contMDiffOn.comp hco.contMDiffOn mR

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:SMOOTH:NOT_PASS"; err.flush

-- Proof bodies above are draft attempts pending registration and strict validation.

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_PROJECTOR_FRAMES:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.S4ProjectorFrames
