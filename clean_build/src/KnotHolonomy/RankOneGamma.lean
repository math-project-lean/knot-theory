import KnotHolonomy.RankOneComplex
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Ring

/-!
# Rank-one special cycles and Gamma at index one

This implements the actual rank-one specialization of the small/large equivariant
complexes in DISST (arXiv:2209.05400, sections 2.2 and 7.2). The equivariant x has
integer degree -2 and action zero. Since d_C=v=delta_2=0, the small differential is
zero and i(alpha,p)=p+delta_1(alpha)x^(-1). Thus there is no omitted infinite x tail.
The nonzero constant normalization is that of underline-N, not unit normalization.

Gamma_model1 is an infimum of filtration levels admitting special cycles. Its
valuation formula is proved below, not inserted into the definition. It is a raw
real-valued algebraic invariant; differential filtration compatibility, and any
identification with a knot invariant or enriched limit, are separate issues.
-/

noncomputable section
namespace KnotHolonomy.RankOne
namespace Model

abbrev SmallHat := Lambda × Polynomial Lambda
abbrev LargeHat := Polynomial Lambda × Polynomial Lambda × Polynomial Lambda

def smallD (_M : Model) (_z : SmallHat) : SmallHat := 0

def largeD (M : Model) (z : LargeHat) : LargeHat :=
  (0, Polynomial.X * z.1, -(Polynomial.C M.deltaCoefficient * z.1))

def psi (z : SmallHat) : LargeHat := (0, Polynomial.C z.1, z.2)

@[simp] theorem smallD_sq (M : Model) (z : SmallHat) : M.smallD (M.smallD z) = 0 := rfl

@[simp] theorem largeD_sq (M : Model) (z : LargeHat) : M.largeD (M.largeD z) = 0 := by
  simp only [largeD, mul_zero, neg_zero]
  rfl

@[simp] theorem psi_cycle (M : Model) (z : SmallHat) : M.largeD (psi z) = 0 := by
  simp only [largeD, psi, mul_zero, neg_zero]
  rfl

/-- Coefficients of i(alpha,p)=p+delta_1(alpha)x^(-1).
The formula is finite Laurent support because p is a polynomial and v=0. -/
def iCoeff (M : Model) (z : SmallHat) (n : ℤ) : Lambda :=
  if 0 ≤ n then z.2.coeff n.toNat else if n = -1 then M.deltaOne z.1 else 0

/-- The actual finite Laurent target of the equivariant i map. -/
def iMap (M : Model) (z : SmallHat) : LaurentPolynomial Lambda :=
  z.2.toLaurent + AddMonoidAlgebra.single (-1) (M.deltaOne z.1)

private theorem polynomial_toLaurent_coeff_nat (p : Polynomial Lambda) (n : ℕ) :
    p.toLaurent.coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  simpa only [Polynomial.toFinsupp_apply, Nat.castEmbedding_apply] using
    Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding : ℕ ↪ ℤ).injective
      p.toFinsupp.coeff n

private theorem polynomial_toLaurent_coeff_neg (p : Polynomial Lambda) {n : ℤ}
    (hn : n < 0) : p.toLaurent.coeff n = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨k, hk⟩
  change (k : ℤ) = n at hk
  omega

/-- The coefficient definition is exactly the Laurent-polynomial i map. -/
theorem iMap_coeff (M : Model) (z : SmallHat) (n : ℤ) :
    (M.iMap z).coeff n = M.iCoeff z n := by
  simp only [iMap, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hn : 0 ≤ n
  · have hncast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
    have hc : z.2.toLaurent.coeff n = z.2.coeff n.toNat := by
      calc
        z.2.toLaurent.coeff n = z.2.toLaurent.coeff (n.toNat : ℤ) :=
          congrArg (fun j : ℤ => z.2.toLaurent.coeff j) hncast.symm
        _ = z.2.coeff n.toNat := polynomial_toLaurent_coeff_nat z.2 n.toNat
    rw [hc]
    simp [iCoeff, hn, show (-1 : ℤ) ≠ n by omega]
  · have hn' : n < 0 := lt_of_not_ge hn
    rw [polynomial_toLaurent_coeff_neg z.2 hn']
    simp [iCoeff, hn, eq_comm]
/-- Degree in the large equivariant complex; x has degree -2. -/
def LargeGraded (M : Model) (k : ℤ) (z : LargeHat) : Prop :=
  ∀ n : ℕ, M.Graded (k + 2 * (n : ℤ))
    (z.1.coeff n, z.2.1.coeff n, z.2.2.coeff n)

/-- x does not change the action filtration. -/
def LargeBelow (M : Model) (r : ℝ) (z : LargeHat) : Prop :=
  ∀ n : ℕ, M.Filtered r (z.1.coeff n, z.2.1.coeff n, z.2.2.coeff n)

/-- Normalized reducible output lives in U degree zero. -/
def NormalizedLambda (q : Lambda) : Prop :=
  ∃ s : Series, q = uMonomial 0 s ∧ Normalized s

@[simp] theorem normalizedLambda_monomial (s : Series) :
    NormalizedLambda (uMonomial 0 s) ↔ Normalized s := by
  constructor
  · rintro ⟨b, heq, hb⟩
    have hsb : s = b := by
      have := congrArg (fun q : Lambda => q.coeff 0) heq
      simpa using this
    simpa [hsb] using hb
  · exact fun hs => ⟨s, rfl, hs⟩

/-- A genuine (1,f,-infinity) special cycle in the rank-one small complex.
`psi z` has degree two, is a cycle, and the leading x^(-1) coefficient has the
nonzero constant normalization. The nonnegative x coefficients must vanish. -/
def SpecialOne (M : Model) (z : SmallHat) : Prop :=
  M.LargeGraded 2 (psi z) ∧ M.smallD z = 0 ∧
  (∀ n : ℕ, M.iCoeff z (n : ℤ) = 0) ∧ NormalizedLambda (M.iCoeff z (-1))

@[simp] theorem iCoeff_nat (M : Model) (z : SmallHat) (n : ℕ) :
    M.iCoeff z (n : ℤ) = z.2.coeff n := by
  simp [iCoeff]

@[simp] theorem iCoeff_neg_one (M : Model) (z : SmallHat) :
    M.iCoeff z (-1) = M.deltaOne z.1 := by
  norm_num [iCoeff]

/-- The absence of nonnegative x powers is exactly the vanishing of p. -/
theorem no_nonnegative_iff (M : Model) (z : SmallHat) :
    (∀ n : ℕ, M.iCoeff z (n : ℤ) = 0) ↔ z.2 = 0 := by
  simp only [iCoeff_nat]
  exact ⟨fun h => Polynomial.ext (by simpa using h), fun h => by simp [h]⟩

theorem psi_zero_graded_iff (M : Model) (p : Lambda) :
    M.LargeGraded 2 (psi (p, 0)) ↔ Homogeneous (1 + 4 * M.ell) 1 p := by
  constructor
  · intro h i hi
    have h0 := (h 0).2.1
    simp only [psi, Polynomial.coeff_C] at h0
    have := h0 i hi
    omega
  · intro hp n
    by_cases hn : n = 0
    · subst n
      simp only [psi, Polynomial.coeff_zero, Polynomial.coeff_C,
        Nat.cast_zero, mul_zero, add_zero, Graded, homogeneous_zero, true_and, and_true]
      intro i hi
      have := hp i hi
      omega
    · simp [psi, Graded, Polynomial.coeff_C, hn]

/-- Exact algebraic correspondence with the normalized degree-one internal cycles.
In particular alpha need not be a cycle of the full S differential. -/
theorem specialOne_iff (M : Model) (z : SmallHat) :
    M.SpecialOne z ↔ ∃ b : Series,
      z.1 = uMonomial (-M.ell) b ∧ z.2 = 0 ∧ Normalized (b * M.a) := by
  constructor
  · rintro ⟨hg, _, hn, hnorm⟩
    have hz := (M.no_nonnegative_iff z).mp hn
    rcases z with ⟨p, q⟩
    dsimp only at hz
    subst q
    obtain ⟨b, hp⟩ := (homogeneous_one_iff M.ell p).mp ((M.psi_zero_graded_iff p).mp hg)
    refine ⟨b, hp, rfl, ?_⟩
    simpa [hp] using hnorm
  · rintro ⟨b, hb, hz, hn⟩
    rcases z with ⟨p, q⟩
    dsimp only at hb hz
    subst p
    subst q
    refine ⟨(M.psi_zero_graded_iff _).mpr ?_, rfl, ?_, ?_⟩
    · exact (homogeneous_one_iff M.ell _).mpr ⟨b, rfl⟩
    · simp
    · simpa using hn

/-- The large special cycle has exactly the filtration of its internal alpha. -/
theorem psi_zero_below_iff (M : Model) (r : ℝ) (p : Lambda) :
    M.LargeBelow r (psi (p, 0)) ↔ LambdaBelow M.e M.eta r p := by
  constructor
  · intro h
    have h0 := (h 0).2.1
    simpa [psi] using h0
  · intro h n
    by_cases hn : n = 0
    · subst n
      simpa [psi, Filtered] using h
    · simp [psi, Filtered, Polynomial.coeff_C, hn]

/-- Admissibility is a coefficient condition, before any valuation is calculated. -/
def Admissible (M : Model) (b : Series) : Prop := Normalized (b * M.a)

theorem admissible_nonzero (M : Model) {b : Series} (hb : M.Admissible b) : b ≠ 0 := by
  intro h
  have := (normalized_iff (b * M.a)).mp hb
  simp [h] at this

/-- Normalization and the independently proved product valuation fix the order of b. -/
theorem admissible_order (M : Model) {b : Series} (hb : M.Admissible b) :
    b.order = -M.a.order := by
  have horder := ((normalized_iff (b * M.a)).mp hb).2
  rw [order_product (M.admissible_nonzero hb) M.a_ne] at horder
  omega

/-- Every admissible special cycle has this energy; it was not a hypothesis. -/
theorem admissible_energy (M : Model) {b : Series} (hb : M.Admissible b) :
    fixedEnergy M.e M.eta (-M.ell) b =
      M.e - (M.ell : ℝ) - (M.a.order : ℝ) * M.eta := by
  simp [fixedEnergy, M.admissible_order hb]
  ring

theorem admissible_nonempty (M : Model) : ∃ b : Series, M.Admissible b :=
  ⟨tPower (-M.a.order), normalized_shift M.a_ne⟩

/-- Filtration levels admitting actual rank-one (1,f,-infinity) special cycles. -/
def gammaLevels (M : Model) : Set ℝ :=
  {r | ∃ z : SmallHat, M.SpecialOne z ∧ M.LargeBelow r (psi z)}

/-- Gamma at index one, defined by an infimum, not a valuation expression. -/
def Gamma_model1 (M : Model) : ℝ := sInf M.gammaLevels

/-- The admissible levels are a closed upper interval, whose endpoint is derived. -/
theorem gammaLevels_iff (M : Model) (r : ℝ) :
    r ∈ M.gammaLevels ↔ M.e - (M.ell : ℝ) - (M.a.order : ℝ) * M.eta ≤ r := by
  constructor
  · rintro ⟨z, hs, hf⟩
    obtain ⟨b, hb, hz, hn⟩ := (M.specialOne_iff z).mp hs
    rcases z with ⟨p, q⟩
    dsimp only at hb hz
    subst p
    subst q
    have h := (M.psi_zero_below_iff r _).mp hf
    have h' := (lambdaBelow_monomial _ _ _ _ _).mp h
    have he := (below_iff M.eta_neg (M.admissible_nonzero hn)).mp h'
    rwa [M.admissible_energy hn] at he
  · intro h
    obtain ⟨b, hb⟩ := M.admissible_nonempty
    refine ⟨(uMonomial (-M.ell) b, 0), (M.specialOne_iff _).mpr ⟨b, rfl, rfl, hb⟩, ?_⟩
    apply (M.psi_zero_below_iff _ _).mpr
    apply (lambdaBelow_monomial _ _ _ _ _).mpr
    apply (below_iff M.eta_neg (M.admissible_nonzero hb)).mpr
    rwa [M.admissible_energy hb]

theorem gammaLevels_eq_Ici (M : Model) :
    M.gammaLevels = Set.Ici (M.e - (M.ell : ℝ) - (M.a.order : ℝ) * M.eta) := by
  ext r
  exact M.gammaLevels_iff r

theorem gammaLevels_nonempty (M : Model) : M.gammaLevels.Nonempty := by
  rw [M.gammaLevels_eq_Ici]
  exact Set.nonempty_Ici

/-- The rank-one valuation formula. No spectrality or order-product hypothesis is assumed. -/
theorem Gamma_model1_eq (M : Model) :
    M.Gamma_model1 = M.e - (M.ell : ℝ) - (M.a.order : ℝ) * M.eta := by
  rw [Gamma_model1, M.gammaLevels_eq_Ici, csInf_Ici]

/-- Sign convention used by the integer-lock argument: j is minus the T valuation. -/
theorem Gamma_model1_spectral (M : Model) :
    M.Gamma_model1 = M.e - (M.ell : ℝ) + ((-M.a.order : ℤ) : ℝ) * M.eta := by
  rw [M.Gamma_model1_eq]
  push_cast
  ring

private theorem admissible_chain_below (M : Model) {b : Series} (hb : M.Admissible b) :
    M.Filtered (fixedEnergy M.e M.eta (-M.ell) b) (uMonomial (-M.ell) b, 0, 0) := by
  refine ⟨?_, lambdaBelow_zero _ _ _, lambdaBelow_zero _ _ _⟩
  apply (lambdaBelow_monomial _ _ _ _ _).mpr
  exact (below_iff M.eta_neg (M.admissible_nonzero hb)).mpr le_rfl

private theorem normalized_output_nonneg (M : Model) {b : Series} {r : ℝ}
    (hb : M.Admissible b)
    (hf : M.Filtered r (M.differential (uMonomial (-M.ell) b, 0, 0))) : 0 ≤ r := by
  have hout : LambdaBelow 0 M.eta r (uMonomial 0 (b * M.a)) := by
    simpa using hf.2.2
  have hterm := (lambdaBelow_monomial _ _ _ _ _).mp hout
  have hc : (b * M.a).coeff 0 ≠ 0 := hb.1
  simpa using hterm 0 hc

/-- Nonnegativity follows from structural filtration preservation, separately from
all purely algebraic and valuation calculations. -/
theorem Gamma_model1_nonneg (M : Model) (hf : M.DifferentialFiltered) :
    0 ≤ M.Gamma_model1 := by
  obtain ⟨b, hb⟩ := M.admissible_nonempty
  have h := M.normalized_output_nonneg hb
    (hf _ _ (M.admissible_chain_below hb))
  rwa [M.admissible_energy hb, ← M.Gamma_model1_eq] at h

/-- The actual strict-decrease axiom forces positivity; it is not smuggled into the
Gamma definition as a desired inequality on e and the valuation. -/
theorem Gamma_model1_pos (M : Model) (hf : M.DifferentialStrictlyFiltered) :
    0 < M.Gamma_model1 := by
  obtain ⟨b, hb⟩ := M.admissible_nonempty
  obtain ⟨s, hs, hsf⟩ := hf _ _ (M.admissible_chain_below hb)
  have hs0 := M.normalized_output_nonneg hb hsf
  have h := lt_of_le_of_lt hs0 hs
  rwa [M.admissible_energy hb, ← M.Gamma_model1_eq] at h
end Model
end KnotHolonomy.RankOne




