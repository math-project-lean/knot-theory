import P023LocalComparison
import P023LocalBoundaryComparison
import P023ComparisonNaturality

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Results
open SC20Actual SC22 P023Cochain P023LocalCochains P023Comparison
open P023OriginalLocalIntegration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (V : TopologicalSpace.Opens (SC01.Filled x d n))

/-- The actual integration map on H⁰, defined by its cochain value. -/
def integrationH0 : FormsH0 x d n hn V → AdmissibleH0 x d n hn V :=
  fun f => ⟨absolute x d n hn V 0 f.val, by
    rw [absolute_stokes,f.property,absolute_zero]⟩

/-- The actual ordinary-to-admissible H⁰ map, defined by the original
contravariant chain comparison, not by an arbitrary chosen equivalence. -/
def ordinaryComparisonH0 : OrdinaryH0 V → AdmissibleH0 x d n hn V :=
  fun a => ⟨cochainPullback
    (P013Actual.localSmooth x d n hn (inclusion x d n V)).ι 0 a.val, by
      rw [← cochainPullback_d,a.property]
      exact comp_zero⟩

theorem integrationH0_value (f : FormsH0 x d n hn V) :
    (integrationH0 x d n hn V f).val = absolute x d n hn V 0 f.val := rfl

theorem ordinaryComparisonH0_value (a : OrdinaryH0 V) :
    (ordinaryComparisonH0 x d n hn V a).val =
      (P013Local.absoluteInclusion x d n hn (inclusion x d n V)).f 0 ≫ a.val := rfl

variable (b : V) (P : ℝ × V → V) (A : P023Forms.AbsoluteData x d n hn V b P)
variable (E : Set V) (H : (ContinuousMap.id V).Homotopy (ContinuousMap.const V b))
  (hE : ∀ (t : unitInterval) (y : V), y ∈ E → H (t,y) ∈ E)
variable (cert : P013Local.Certificate x d n hn E (inclusion x d n V) b H hE)

theorem integrationH0_eq_equiv :
    integrationH0 x d n hn V =
      (integrationH0Equiv x d n hn V b P A E H hE cert : FormsH0 x d n hn V → AdmissibleH0 x d n hn V) := by
  funext f
  apply Subtype.ext
  exact (integrationH0Equiv_value x d n hn V b P A E H hE cert f).symm

theorem ordinaryComparisonH0_eq_equiv :
    ordinaryComparisonH0 x d n hn V =
      (ordinaryComparisonH0Equiv x d n hn V b E H hE cert : OrdinaryH0 V → AdmissibleH0 x d n hn V) := by
  funext a
  apply Subtype.ext
  exact (ordinaryComparisonH0Equiv_value x d n hn V b E H hE cert a).symm

/-- Complete local absolute output with the fixed form operator and original
point/homotopy. The actual selected constructor supplies these inputs; the
record does not choose a second cover or a second constant generator. -/
structure AbsoluteResults : Prop where
  certificate : P013Local.Certificate x d n hn E (inclusion x d n V) b H hE
  form_closed_zero : ∀ (f : DR01.localForms x d n hn V 0),
    DR01.localD x d n hn V 0 f = 0 →
    f = DR01.localConstantZeroForm x d n hn V (f.val b (fun i => Fin.elim0 i))
  form_closed_zero_unique : ∀ (f : DR01.localForms x d n hn V 0),
    DR01.localD x d n hn V 0 f = 0 →
    ∃! c : ℂ, f = DR01.localConstantZeroForm x d n hn V c
  ordinary_closed_zero : ∀ (a : Cochain (ordinarySimplicial V) 0),
    cochainD (ordinarySimplicial V) 0 a = 0 →
    a = constantCochain (ordinarySimplicial V) 0 (a.hom (ordinaryUnit0 b))
  ordinary_closed_zero_unique : ∀ (a : Cochain (ordinarySimplicial V) 0),
    cochainD (ordinarySimplicial V) 0 a = 0 →
    ∃! c : ℂ, a = constantCochain (ordinarySimplicial V) 0 c
  admissible_closed_zero : ∀ (a : Cochain (species x d n hn V) 0),
    cochainD (species x d n hn V) 0 a = 0 →
    a = constantCochain (species x d n hn V) 0
      (a.hom (admissibleUnit0 x d n hn (inclusion x d n V) b))
  admissible_closed_zero_unique : ∀ (a : Cochain (species x d n hn V) 0),
    cochainD (species x d n hn V) 0 a = 0 →
    ∃! c : ℂ, a = constantCochain (species x d n hn V) 0 c
  integral_closed_zero : ∀ (f : DR01.localForms x d n hn V 0),
    DR01.localD x d n hn V 0 f = 0 →
    absolute x d n hn V 0 f = constantCochain (species x d n hn V) 0
      (f.val b (fun i => Fin.elim0 i))
  integral_coefficient : ∀ (f : DR01.localForms x d n hn V 0),
    (absolute x d n hn V 0 f).hom (admissibleUnit0 x d n hn (inclusion x d n V) b) =
      f.val b (fun i => Fin.elim0 i)
  constant_coefficient : ∀ c : ℂ,
    (absolute x d n hn V 0 (DR01.localConstantZeroForm x d n hn V c)).hom
      (admissibleUnit0 x d n hn (inclusion x d n V) b) = c
  same_unit_comparison :
    ((P013Local.absoluteInclusion x d n hn (inclusion x d n V)).f 0).hom
      (admissibleUnit0 x d n hn (inclusion x d n V) b) = ordinaryUnit0 b
  integration_H0_bijective : Function.Bijective (integrationH0 x d n hn V)
  comparison_H0_bijective : Function.Bijective (ordinaryComparisonH0 x d n hn V)
  ordinary_integration : ∀ (f : DR01.localForms x d n hn V 0),
    DR01.localD x d n hn V 0 f = 0 →
    ∀ (a : Cochain (ordinarySimplicial V) 0), cochainD (ordinarySimplicial V) 0 a = 0 →
    a.hom (ordinaryUnit0 b) = f.val b (fun i => Fin.elim0 i) →
    (P013Local.absoluteInclusion x d n hn (inclusion x d n V)).f 0 ≫ a = absolute x d n hn V 0 f
  positive_exact : ∀ k : ℕ,
    (∀ a : DR01.localForms x d n hn V (k+1), DR01.localD x d n hn V (k+1) a = 0 →
      ∃ eta, DR01.localD x d n hn V k eta = a) ∧
    (∀ a : Cochain (ordinarySimplicial V) (k+1), cochainD (ordinarySimplicial V) (k+1) a = 0 →
      ∃ eta, cochainD (ordinarySimplicial V) k eta = a) ∧
    (∀ a : Cochain (species x d n hn V) (k+1), cochainD (species x d n hn V) (k+1) a = 0 →
      ∃ eta, cochainD (species x d n hn V) k eta = a)
  integral_primitive : ∀ (k : ℕ) (a : DR01.localForms x d n hn V (k+1)),
    DR01.localD x d n hn V (k+1) a = 0 →
    DR01.localD x d n hn V k (A.K k a) = a ∧
    cochainD (species x d n hn V) k (absolute x d n hn V k (A.K k a)) =
      absolute x d n hn V (k+1) a
  stokes : ∀ (k : ℕ) (a : DR01.localForms x d n hn V k),
    cochainD (species x d n hn V) k (absolute x d n hn V k a) =
      absolute x d n hn V (k+1) (DR01.localD x d n hn V k a)
  integral_restriction : ∀ (W : TopologicalSpace.Opens (SC01.Filled x d n)) (h : W ≤ V)
    (k : ℕ) (a : DR01.localForms x d n hn V k),
    cochainPullback (restrictionPair x d n hn V W h).right k (absolute x d n hn V k a) =
      absolute x d n hn W k (P023Forms.restriction x d n hn V W h k a)
  form_coefficient_restriction : ∀ (W : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : W ≤ V) (bW : W) (f : DR01.localForms x d n hn V 0),
    DR01.localD x d n hn V 0 f = 0 →
    (P023Forms.restriction x d n hn V W h 0 f).val bW (fun i => Fin.elim0 i) =
      f.val b (fun i => Fin.elim0 i)
  ordinary_coefficient_restriction : ∀ (W : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : W ≤ V) (bW : W) (a : Cochain (ordinarySimplicial V) 0),
    cochainD (ordinarySimplicial V) 0 a = 0 →
    (cochainPullback (ordinaryRestrictionPair x d n hn V W h).right 0 a).hom (ordinaryUnit0 bW) =
      a.hom (ordinaryUnit0 b)
  admissible_coefficient_restriction : ∀ (W : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : W ≤ V) (bW : W) (a : Cochain (species x d n hn V) 0),
    cochainD (species x d n hn V) 0 a = 0 →
    (cochainPullback (restrictionPair x d n hn V W h).right 0 a).hom
      (admissibleUnit0 x d n hn (inclusion x d n W) bW) =
      a.hom (admissibleUnit0 x d n hn (inclusion x d n V) b)

/-- Assemble the actual local output solely from the fixed DR01 operator and
its same-point ordinary/admissible certificate. -/
def actualAbsoluteResults : AbsoluteResults x d n hn V b P A E H hE where
  certificate := cert
  form_closed_zero := P023Forms.closed_eq_constant A
  form_closed_zero_unique := by
    intro f hf
    refine ⟨f.val b (fun i => Fin.elim0 i),P023Forms.closed_eq_constant A f hf,?_⟩
    intro c hc
    exact P023Forms.constant_injective V b (hc.symm.trans (P023Forms.closed_eq_constant A f hf))
  ordinary_closed_zero := ordinary_closed_zero_constant E b H hE
  ordinary_closed_zero_unique := P023LocalCochains.ordinary_closed_zero_unique E b H hE
  admissible_closed_zero := admissible_closed_zero_constant x d n hn (inclusion x d n V) E b H hE cert
  admissible_closed_zero_unique := P023LocalCochains.admissible_closed_zero_unique
    x d n hn (inclusion x d n V) E b H hE cert
  integral_closed_zero := integration_closed_zero x d n hn V b P A
  integral_coefficient := fun f => absolute_zero_value x d n hn V f b
  constant_coefficient := fun c => absolute_constant x d n hn V c b
  same_unit_comparison := admissibleUnit0_forget x d n hn (inclusion x d n V) b
  integration_H0_bijective := by
    rw [integrationH0_eq_equiv x d n hn V b P A E H hE cert]
    exact (integrationH0Equiv x d n hn V b P A E H hE cert).bijective
  comparison_H0_bijective := by
    rw [ordinaryComparisonH0_eq_equiv x d n hn V b E H hE cert]
    exact (ordinaryComparisonH0Equiv x d n hn V b E H hE cert).bijective
  ordinary_integration := ordinary_integration_comparison x d n hn V b P A E H hE
  positive_exact := P023Comparison.absolute_positive_exact x d n hn V b P A E H hE cert
  integral_primitive := positive_integral_primitive x d n hn V b P A
  stokes := absolute_stokes x d n hn V
  integral_restriction := fun W h => absolute_natural x d n hn V W h
  form_coefficient_restriction := fun W h bW =>
    P023Forms.closed_coefficient_restriction x d n hn V W h b P A bW
  ordinary_coefficient_restriction := fun W h bW =>
    P023Comparison.ordinary_coefficient_restriction x d n hn V W h b bW E H hE
  admissible_coefficient_restriction := fun W h bW =>
    P023Comparison.admissible_coefficient_restriction x d n hn V W h b bW E H hE cert

section Boundary
local instance : ∀ k, AddCommGroup (DR01.localForms x d n hn V k) := fun _ => inferInstance
local instance : ∀ k, Module ℂ (DR01.localForms x d n hn V k) := fun _ => inferInstance
local instance : ∀ k, AddCommGroup (DR01.localRelative x d n hn V k) := fun _ => inferInstance
local instance : ∀ k, Module ℂ (DR01.localRelative x d n hn V k) := fun _ => inferInstance
variable (L : DR01.ActualLocalDR01Data x d n hn V)

/-- Relative local output is restricted to the genuine retained boundary
contraction. Every form and chain has the unchanged actual relative face. -/
structure BoundaryResults : Prop where
  certificate : P023Comparison.BoundaryCertificate x d n hn V L
  positive_exact : ∀ k : ℕ,
    (∀ a : DR01.localRelative x d n hn V (k+1),
      DR01.localRelativeD x d n hn V (k+1) a = 0 →
      ∃ eta, DR01.localRelativeD x d n hn V k eta = a) ∧
    (∀ a : RelativeCochain (P013Local.ordinarySSetPair (openFace x d n hn V)) (k+1),
      relativeCochainD (P013Local.ordinarySSetPair (openFace x d n hn V)) (k+1) a = 0 →
      ∃ eta, relativeCochainD (P013Local.ordinarySSetPair (openFace x d n hn V)) k eta = a) ∧
    (∀ a : RelativeCochain (pair x d n hn V) (k+1),
      relativeCochainD (pair x d n hn V) (k+1) a = 0 →
      ∃ eta, relativeCochainD (pair x d n hn V) k eta = a)
  closed_zero :
    (∀ a : DR01.localRelative x d n hn V 0, DR01.localRelativeD x d n hn V 0 a = 0 → a = 0) ∧
    (∀ a : RelativeCochain (P013Local.ordinarySSetPair (openFace x d n hn V)) 0,
      relativeCochainD (P013Local.ordinarySSetPair (openFace x d n hn V)) 0 a = 0 → a = 0) ∧
    (∀ a : RelativeCochain (pair x d n hn V) 0,
      relativeCochainD (pair x d n hn V) 0 a = 0 → a = 0)
  integral_primitive : ∀ (k : ℕ) (a : DR01.localRelative x d n hn V (k+1)),
    DR01.localRelativeD x d n hn V (k+1) a = 0 →
    DR01.localRelativeD x d n hn V k (L.Krel k a) = a ∧
    relativeCochainD (pair x d n hn V) k (relative x d n hn V k (L.Krel k a)) =
      relative x d n hn V (k+1) a
  zero_integral : ∀ (a : DR01.localRelative x d n hn V 0),
    DR01.localRelativeD x d n hn V 0 a = 0 →
    a = 0 ∧ relative x d n hn V 0 a = 0
  trace_zero : ∀ (k : ℕ) (a : DR01.localRelative x d n hn V k),
    (SSet.chainComplexMap (pair x d n hn V).hom rationalCoeff).f k ≫
      absolute x d n hn V k a.val = 0
  quotient_descent : ∀ (k : ℕ) (a : DR01.localRelative x d n hn V k),
    relativeForget (pair x d n hn V) k (relative x d n hn V k a) = absolute x d n hn V k a.val
  stokes : ∀ (k : ℕ) (a : DR01.localRelative x d n hn V k),
    relativeCochainD (pair x d n hn V) k (relative x d n hn V k a) =
      relative x d n hn V (k+1) (DR01.localRelativeD x d n hn V k a)
  quotient_comparison : ∀ k : ℕ,
    (P013Local.absoluteInclusion x d n hn (inclusion x d n V)).f k ≫
      ((P013Local.ordinarySSetPair (openFace x d n hn V)).chainComplexπ rationalCoeff).f k =
      ((pair x d n hn V).chainComplexπ rationalCoeff).f k ≫
        (P013Local.relativeInclusion x d n hn (openFace x d n hn V) (inclusion x d n V)).f k
  integral_restriction : ∀ (W : TopologicalSpace.Opens (SC01.Filled x d n)) (h : W ≤ V)
    (k : ℕ) (a : DR01.localRelative x d n hn V k),
    (SSetPair.chainComplexMap (restrictionPair x d n hn V W h) rationalCoeff).f k ≫
      relative x d n hn V k a =
      relative x d n hn W k (P023Forms.relativeRestriction x d n hn V W h k a)
  restriction_quotient : ∀ (W : TopologicalSpace.Opens (SC01.Filled x d n)) (h : W ≤ V),
    SSet.chainComplexMap (restrictionPair x d n hn V W h).right rationalCoeff ≫
      (pair x d n hn V).chainComplexπ rationalCoeff =
      (pair x d n hn W).chainComplexπ rationalCoeff ≫
        SSetPair.chainComplexMap (restrictionPair x d n hn V W h) rationalCoeff

def actualBoundaryResults (boundaryCert : P023Comparison.BoundaryCertificate x d n hn V L) :
    BoundaryResults x d n hn V L where
  certificate := boundaryCert
  positive_exact := boundary_positive_exact x d n hn V L boundaryCert
  closed_zero := boundary_closed_zero x d n hn V L boundaryCert
  integral_primitive := relative_integral_primitive x d n hn V L
  zero_integral := boundary_zero_integral x d n hn V L
  trace_zero := P023LocalIntegration.originalAbsolute_boundary_zero x d n hn V
  quotient_descent := relative_forget x d n hn V
  stokes := relative_stokes x d n hn V
  quotient_comparison := P013Local.π x d n hn (openFace x d n hn V) (inclusion x d n V)
  integral_restriction := fun W h => relative_natural x d n hn V W h
  restriction_quotient := fun W h => P023OriginalLocalIntegration.restriction_quotient x d n hn V W h
end Boundary

#print axioms integrationH0
#print axioms ordinaryComparisonH0
#print axioms integrationH0_eq_equiv
#print axioms ordinaryComparisonH0_eq_equiv
#print axioms actualAbsoluteResults
#print axioms actualBoundaryResults
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Results
