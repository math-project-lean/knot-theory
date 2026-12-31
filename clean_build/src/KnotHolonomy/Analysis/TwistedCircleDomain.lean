import KnotHolonomy.Analysis.TwistedCircleGap
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# A closed common Fourier H¹ domain

The Fourier graph `dₙ = i n cₙ` is a concrete closed submodule of
`ℓ² × ℓ²`. It is complete with the inherited graph norm. On this single
space, `D_α(c,d) = d + i α c` is a bounded operator, and its operator norm
varies Lipschitz continuously with α.

This is a genuine common-domain model. It is not the 4D singular cone or
cylinder Fredholm package and proves no gauge-theory index comparison.
-/

noncomputable section

open scoped lp
open KnotHolonomy.Analysis.TwistedCircleGap

namespace KnotHolonomy.Analysis.TwistedCircleDomain

abbrev FourierL2 := ℓ²(ℤ, ℂ)

/-- Each Fourier graph equation is the kernel of an actual bounded coordinate map. -/
def frequencyConstraint (n : ℤ) : (FourierL2 × FourierL2) →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).comp
      (ContinuousLinearMap.snd ℂ FourierL2 FourierL2) -
    twistedSymbol 0 n •
      (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).comp
        (ContinuousLinearMap.fst ℂ FourierL2 FourierL2)

@[simp] theorem frequencyConstraint_apply (n : ℤ) (x : FourierL2 × FourierL2) :
    frequencyConstraint n x = x.2 n - twistedSymbol 0 n * x.1 n := rfl

/-- The graph is constructed as an intersection of closed coordinate kernels. -/
def commonGraph : ClosedSubmodule ℂ (FourierL2 × FourierL2) :=
  ⨅ n : ℤ, (⊥ : ClosedSubmodule ℂ ℂ).comap (frequencyConstraint n)

theorem mem_commonGraph_iff (x : FourierL2 × FourierL2) :
    x ∈ commonGraph ↔ ∀ n : ℤ, x.2 n = twistedSymbol 0 n * x.1 n := by
  simp [commonGraph, sub_eq_zero]

/-- Closedness is proved by the closed-kernel construction, not assumed as a domain field. -/
theorem commonGraph_isClosed : IsClosed (commonGraph : Set (FourierL2 × FourierL2)) :=
  commonGraph.isClosed

/-- Fourier H¹ with its graph norm `max(‖c‖₂, ‖d‖₂)`. -/
abbrev FourierH1 := commonGraph

instance : CompleteSpace FourierH1 := inferInstance

theorem fourierH1_complete : CompleteSpace FourierH1 := inferInstance

def valueProjection : FourierH1 →L[ℂ] FourierL2 :=
  (ContinuousLinearMap.fst ℂ FourierL2 FourierL2).comp commonGraph.toSubmodule.subtypeL

def derivativeProjection : FourierH1 →L[ℂ] FourierL2 :=
  (ContinuousLinearMap.snd ℂ FourierL2 FourierL2).comp commonGraph.toSubmodule.subtypeL

@[simp] theorem valueProjection_apply (x : FourierH1) : valueProjection x = x.val.1 := rfl
@[simp] theorem derivativeProjection_apply (x : FourierH1) : derivativeProjection x = x.val.2 := rfl

theorem derivativeProjection_apply_frequency (x : FourierH1) (n : ℤ) :
    derivativeProjection x n = twistedSymbol 0 n * valueProjection x n :=
  (mem_commonGraph_iff x.val).mp x.property n

@[simp] theorem norm_fourierH1 (x : FourierH1) :
    ‖x‖ = max ‖valueProjection x‖ ‖derivativeProjection x‖ := rfl

theorem norm_valueProjection_apply_le (x : FourierH1) : ‖valueProjection x‖ ≤ ‖x‖ :=
  le_max_left _ _

theorem norm_derivativeProjection_apply_le (x : FourierH1) :
    ‖derivativeProjection x‖ ≤ ‖x‖ := le_max_right _ _

theorem norm_valueProjection_le : ‖valueProjection‖ ≤ 1 :=
  valueProjection.opNorm_le_bound zero_le_one fun x => by
    simpa only [one_mul] using norm_valueProjection_apply_le x

theorem norm_derivativeProjection_le : ‖derivativeProjection‖ ≤ 1 :=
  derivativeProjection.opNorm_le_bound zero_le_one fun x => by
    simpa only [one_mul] using norm_derivativeProjection_apply_le x

/-- The actual bounded twisted angular operator on a single fixed complete domain. -/
def twistedOperator (α : ℝ) : FourierH1 →L[ℂ] FourierL2 :=
  derivativeProjection + (Complex.I * (α : ℂ)) • valueProjection

@[simp] theorem twistedOperator_apply (α : ℝ) (x : FourierH1) :
    twistedOperator α x = derivativeProjection x + (Complex.I * (α : ℂ)) • valueProjection x :=
  rfl

theorem twistedSymbol_shift (α : ℝ) (n : ℤ) :
    twistedSymbol α n = twistedSymbol 0 n + Complex.I * (α : ℂ) := by
  simp only [twistedSymbol]
  push_cast
  ring

/-- The bounded graph operator equals the genuine Fourier multiplier coordinatewise. -/
theorem twistedOperator_apply_frequency (α : ℝ) (x : FourierH1) (n : ℤ) :
    twistedOperator α x n = twistedSymbol α n * valueProjection x n := by
  change derivativeProjection x n + Complex.I * (α : ℂ) * valueProjection x n = _
  rw [derivativeProjection_apply_frequency, twistedSymbol_shift α n]
  ring

/-- The square-summability domain is independent of α, including at integer holonomy. -/
theorem multiplier_mem_iff_zero (α : ℝ) (c : FourierL2) :
    Memℓp (fun n => twistedSymbol α n * c n) 2 ↔
      Memℓp (fun n => twistedSymbol 0 n * c n) 2 := by
  constructor
  · intro h
    have hfun : (fun n => twistedSymbol 0 n * c n) =
        (fun n => twistedSymbol α n * c n) -
          (Complex.I * (α : ℂ)) • (c : ℤ → ℂ) := by
      funext n
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [twistedSymbol_shift α n]
      ring
    rw [hfun]
    exact h.sub ((lp.memℓp c).const_smul (Complex.I * (α : ℂ)))
  · intro h
    have hfun : (fun n => twistedSymbol α n * c n) =
        (fun n => twistedSymbol 0 n * c n) +
          (Complex.I * (α : ℂ)) • (c : ℤ → ℂ) := by
      funext n
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [twistedSymbol_shift α n]
      ring
    rw [hfun]
    exact h.add ((lp.memℓp c).const_smul (Complex.I * (α : ℂ)))

theorem exists_graphDerivative_iff (c : FourierL2) :
    (∃ d : FourierL2, (c, d) ∈ commonGraph) ↔
      Memℓp (fun n => twistedSymbol 0 n * c n) 2 := by
  constructor
  · rintro ⟨d, hd⟩
    have hfun : (fun n => twistedSymbol 0 n * c n) = (d : ℤ → ℂ) := by
      funext n
      exact ((mem_commonGraph_iff (c, d)).mp hd n).symm
    rw [hfun]
    exact lp.memℓp d
  · intro h
    refine ⟨⟨fun n => twistedSymbol 0 n * c n, h⟩, ?_⟩
    exact (mem_commonGraph_iff _).mpr fun _ => rfl

/-- The natural domain of every unbounded twisted multiplier is this same Fourier H¹ graph. -/
theorem multiplier_mem_iff_commonGraph (α : ℝ) (c : FourierL2) :
    Memℓp (fun n => twistedSymbol α n * c n) 2 ↔
      ∃ d : FourierL2, (c, d) ∈ commonGraph := by
  rw [multiplier_mem_iff_zero, exists_graphDerivative_iff]

/-- Parameter change is an explicit bounded zeroth-order term. -/
theorem twistedOperator_sub (α β : ℝ) :
    twistedOperator α - twistedOperator β =
      (Complex.I * ((α - β : ℝ) : ℂ)) • valueProjection := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext n
  change (derivativeProjection x n + Complex.I * (α : ℂ) * valueProjection x n) -
      (derivativeProjection x n + Complex.I * (β : ℂ) * valueProjection x n) =
    Complex.I * ((α - β : ℝ) : ℂ) * valueProjection x n
  push_cast
  ring

/-- Uniform operator-norm continuity on the actual common complete domain. -/
theorem norm_twistedOperator_sub_le (α β : ℝ) :
    ‖twistedOperator α - twistedOperator β‖ ≤ |α - β| := by
  apply (twistedOperator α - twistedOperator β).opNorm_le_bound (abs_nonneg (α - β))
  intro x
  have hdiff : (twistedOperator α - twistedOperator β) x =
      (Complex.I * ((α - β : ℝ) : ℂ)) • valueProjection x := by
    exact congrArg (fun A : FourierH1 →L[ℂ] FourierL2 => A x) (twistedOperator_sub α β)
  rw [hdiff, norm_smul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_valueProjection_apply_le x) (abs_nonneg _)

/-- An explicit operator-norm bound on the fixed graph domain. -/
theorem norm_twistedOperator_le (α : ℝ) : ‖twistedOperator α‖ ≤ 1 + |α| := by
  apply (twistedOperator α).opNorm_le_bound (by positivity)
  intro x
  rw [twistedOperator_apply]
  calc
    ‖derivativeProjection x + (Complex.I * (α : ℂ)) • valueProjection x‖ ≤
        ‖derivativeProjection x‖ + ‖(Complex.I * (α : ℂ)) • valueProjection x‖ :=
      norm_add_le (derivativeProjection x) ((Complex.I * (α : ℂ)) • valueProjection x)
    _ = ‖derivativeProjection x‖ + |α| * ‖valueProjection x‖ := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖x‖ + |α| * ‖x‖ :=
      add_le_add (norm_derivativeProjection_apply_le x)
        (mul_le_mul_of_nonneg_left (norm_valueProjection_apply_le x) (abs_nonneg α))
    _ = (1 + |α|) * ‖x‖ := by ring
theorem twistedOperator_lipschitz : LipschitzWith 1 twistedOperator := by
  apply LipschitzWith.of_dist_le_mul
  intro α β
  simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
    norm_twistedOperator_sub_le α β

theorem continuous_twistedOperator : Continuous twistedOperator :=
  twistedOperator_lipschitz.continuous

/-- The genuine multiplier gap controls the function component on the common domain. -/
theorem commonDomain_gap {a b α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b) (x : FourierH1) :
    intervalGap a b * ‖valueProjection x‖ ≤ ‖twistedOperator α x‖ := by
  have hfun : (fun n => twistedSymbol α n * valueProjection x n) =
      (twistedOperator α x : ℤ → ℂ) := by
    funext n
    exact (twistedOperator_apply_frequency α x n).symm
  let c : MultiplierDomain α :=
    ⟨valueProjection x, by rw [hfun]; exact lp.memℓp _⟩
  have hmult : twistedMultiplier α c = twistedOperator α x := by
    apply lp.ext
    exact hfun
  have h := twistedMultiplier_lower_bound ha hb hα c
  rw [hmult] at h
  exact h

end KnotHolonomy.Analysis.TwistedCircleDomain



