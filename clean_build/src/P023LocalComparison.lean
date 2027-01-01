import P023LocalFormContraction
import P023OriginalLocalIntegrationNormalization

/-!
The degree-zero comparison and positive-degree exactness on the original
local complexes.  All complexes are nonnegative, so their degree-zero
cohomology is their degree-zero kernel.  The ordinary map below is the
original smooth-to-ordinary chain comparison, read contravariantly; no
continuous simplex is assigned a differential-form integral.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Comparison
open SC20Actual SC22 P023Cochain P023LocalCochains
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

theorem constant_closed (S : SSet.{0}) (c : ℂ) :
    cochainD S 0 (constantCochain S 0 c) = 0 := by
  rw [constantCochain_d]
  have hs : alternatingSum 2 = 0 := by
    norm_num [alternatingSum, Fin.sum_univ_succ]
  rw [hs, zero_smul]
  unfold constantCochain
  apply SSet.chainComplex_hom_ext
  intro s
  rw [ι_cochainOfValues, comp_zero]
  ext q
  simp [valueCoefficient]

theorem constant_pullback {S T : SSet.{0}} (f : S ⟶ T) (k : ℕ) (c : ℂ) :
    cochainPullback f k (constantCochain T k c) = constantCochain S k c :=
  cochainOfValues_natural f k (fun _ => c)

/-- The kernel is H⁰ because the original complexes are indexed by ℕ. -/
def CochainH0 (S : SSet.{0}) := {a : Cochain S 0 // cochainD S 0 a = 0}

abbrev OrdinaryH0 (X : Type) [TopologicalSpace X] := CochainH0 (ordinarySimplicial X)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (V : TopologicalSpace.Opens (SC01.Filled x d n))

abbrev FormsH0 :=
  {f : DR01.localForms x d n hn V 0 // DR01.localD x d n hn V 0 f = 0}
abbrev AdmissibleH0 := CochainH0 (P023OriginalLocalIntegration.species x d n hn V)

variable (b : V) (P : ℝ × V → V)
variable (A : P023Forms.AbsoluteData x d n hn V b P)

/-- The coefficient is the value at the retained original contraction point. -/
def formH0Equiv : FormsH0 x d n hn V ≃ ℂ where
  toFun f := f.val.val b (fun i => Fin.elim0 i)
  invFun c := ⟨DR01.localConstantZeroForm x d n hn V c,
    DR01.localConstantZeroForm_closed x d n hn V b c⟩
  left_inv f := Subtype.ext (P023Forms.closed_eq_constant A f.val f.property).symm
  right_inv _ := rfl

variable (E : Set V)
  (H : (ContinuousMap.id V).Homotopy (ContinuousMap.const V b))
  (hE : ∀ (t : unitInterval) (y : V), y ∈ E → H (t,y) ∈ E)

def ordinaryH0Equiv : OrdinaryH0 V ≃ ℂ where
  toFun a := a.val.hom (ordinaryUnit0 b)
  invFun c := ⟨constantCochain (ordinarySimplicial V) 0 c, constant_closed _ c⟩
  left_inv a := Subtype.ext (ordinary_closed_zero_constant E b H hE a.val a.property).symm
  right_inv c := ordinary_constant_unit0 b c

variable (cert : P013Local.Certificate x d n hn E
  (P023OriginalLocalIntegration.inclusion x d n V) b H hE)

def admissibleH0Equiv : AdmissibleH0 x d n hn V ≃ ℂ where
  toFun a := a.val.hom
    (admissibleUnit0 x d n hn (P023OriginalLocalIntegration.inclusion x d n V) b)
  invFun c := ⟨constantCochain (P023OriginalLocalIntegration.species x d n hn V) 0 c,
    constant_closed _ c⟩
  left_inv a := Subtype.ext (admissible_closed_zero_constant x d n hn
    (P023OriginalLocalIntegration.inclusion x d n V) E b H hE cert a.val a.property).symm
  right_inv c := admissible_constant_unit0 x d n hn
    (P023OriginalLocalIntegration.inclusion x d n V) b c

include A in
theorem integration_closed_zero (f : DR01.localForms x d n hn V 0)
    (hf : DR01.localD x d n hn V 0 f = 0) :
    P023OriginalLocalIntegration.absolute x d n hn V 0 f =
      constantCochain (P023OriginalLocalIntegration.species x d n hn V) 0
        (f.val b (fun i => Fin.elim0 i)) := by
  rw [P023Forms.closed_eq_constant A f hf]
  exact P023OriginalLocalIntegration.absolute_constant_cochain x d n hn V _

/-- The H⁰ isomorphism has the literal original SC22 local integral as value. -/
def integrationH0Equiv : FormsH0 x d n hn V ≃ AdmissibleH0 x d n hn V :=
  (formH0Equiv x d n hn V b P A).trans
    (admissibleH0Equiv x d n hn V b E H hE cert).symm

theorem integrationH0Equiv_value (f : FormsH0 x d n hn V) :
    (integrationH0Equiv x d n hn V b P A E H hE cert f).val =
      P023OriginalLocalIntegration.absolute x d n hn V 0 f.val :=
  (integration_closed_zero x d n hn V b P A f.val f.property).symm

/-- The original comparison on H⁰ is completely fixed by its same rational unit. -/
def ordinaryComparisonH0Equiv : OrdinaryH0 V ≃ AdmissibleH0 x d n hn V :=
  (ordinaryH0Equiv x d n V b E H hE).trans
    (admissibleH0Equiv x d n hn V b E H hE cert).symm

theorem ordinaryComparisonH0Equiv_value (a : OrdinaryH0 V) :
    (ordinaryComparisonH0Equiv x d n hn V b E H hE cert a).val =
      (P013Local.absoluteInclusion x d n hn
        (P023OriginalLocalIntegration.inclusion x d n V)).f 0 ≫ a.val := by
  change constantCochain _ 0 (a.val.hom (ordinaryUnit0 b)) = _
  have ha := ordinary_closed_zero_constant E b H hE a.val a.property
  calc
    _ = (P013Local.absoluteInclusion x d n hn
        (P023OriginalLocalIntegration.inclusion x d n V)).f 0 ≫
          constantCochain (ordinarySimplicial V) 0 (a.val.hom (ordinaryUnit0 b)) :=
      (constant_pullback
        (P013Actual.localSmooth x d n hn (P023OriginalLocalIntegration.inclusion x d n V)).ι
        0 _).symm
    _ = _ := congrArg (fun t => (P013Local.absoluteInclusion x d n hn
      (P023OriginalLocalIntegration.inclusion x d n V)).f 0 ≫ t) ha.symm

include A E H hE in
/-- Matching a closed ordinary cocycle and closed form uses the same actual
coefficient, and the equality is through the original comparison chain map. -/
theorem ordinary_integration_comparison
    (f : DR01.localForms x d n hn V 0)
    (hf : DR01.localD x d n hn V 0 f = 0)
    (a : Cochain (ordinarySimplicial V) 0)
    (ha : cochainD (ordinarySimplicial V) 0 a = 0)
    (hc : a.hom (ordinaryUnit0 b) = f.val b (fun i => Fin.elim0 i)) :
    (P013Local.absoluteInclusion x d n hn
      (P023OriginalLocalIntegration.inclusion x d n V)).f 0 ≫ a =
      P023OriginalLocalIntegration.absolute x d n hn V 0 f := by
  rw [integration_closed_zero x d n hn V b P A f hf]
  rw [ordinary_closed_zero_constant E b H hE a ha]
  change cochainPullback
    (P013Actual.localSmooth x d n hn (P023OriginalLocalIntegration.inclusion x d n V)).ι
    0 (constantCochain _ 0 (a.hom (ordinaryUnit0 b))) = _
  rw [constant_pullback,hc]

/-- The primitive is the retained DR01 integral, and its image is an actual
primitive in the original SC20 admissible cochain complex. -/
theorem positive_integral_primitive (k : ℕ)
    (a : DR01.localForms x d n hn V (k+1))
    (ha : DR01.localD x d n hn V (k+1) a = 0) :
    DR01.localD x d n hn V k (A.K k a) = a ∧
    cochainD (P023OriginalLocalIntegration.species x d n hn V) k
      (P023OriginalLocalIntegration.absolute x d n hn V k (A.K k a)) =
      P023OriginalLocalIntegration.absolute x d n hn V (k+1) a := by
  have he := P023Forms.positive_primitive A k a ha
  exact ⟨he, P023OriginalLocalIntegration.absolute_primitive x d n hn V k a (A.K k a) he⟩

include A E H hE cert in
/-- All three original absolute complexes have zero positive cohomology. -/
theorem absolute_positive_exact (k : ℕ) :
    (∀ a : DR01.localForms x d n hn V (k+1),
      DR01.localD x d n hn V (k+1) a = 0 →
      ∃ eta, DR01.localD x d n hn V k eta = a) ∧
    (∀ a : Cochain (ordinarySimplicial V) (k+1),
      cochainD (ordinarySimplicial V) (k+1) a = 0 →
      ∃ eta, cochainD (ordinarySimplicial V) k eta = a) ∧
    (∀ a : Cochain (P023OriginalLocalIntegration.species x d n hn V) (k+1),
      cochainD (P023OriginalLocalIntegration.species x d n hn V) (k+1) a = 0 →
      ∃ eta, cochainD (P023OriginalLocalIntegration.species x d n hn V) k eta = a) := by
  refine ⟨?_, ordinary_positive_exact E b H hE k,
    admissible_positive_exact x d n hn (P023OriginalLocalIntegration.inclusion x d n V)
      E b H hE cert k⟩
  intro a ha
  exact ⟨A.K k a, P023Forms.positive_primitive A k a ha⟩

#print axioms formH0Equiv
#print axioms integrationH0Equiv_value
#print axioms ordinaryComparisonH0Equiv_value
#print axioms ordinary_integration_comparison
#print axioms absolute_positive_exact
#print axioms positive_integral_primitive

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Comparison
