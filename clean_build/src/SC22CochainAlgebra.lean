import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
open SC20Actual

/-- Evaluate an original ULift rational coefficient in a complex value. -/
def valueCoefficient (z : ℂ) : rationalCoeff ⟶ complexCoeff :=
  ModuleCat.ofHom
    { toFun := fun q => q.down • z
      map_add' := by
        intro a b
        change (a.down + b.down) • z = a.down • z + b.down • z
        exact add_smul _ _ _
      map_smul' := by
        intro r q
        change (r * q.down) • z = r • (q.down • z)
        exact mul_smul _ _ _ }

@[simp] theorem valueCoefficient_apply (z : ℂ) (q : rationalCoeff) :
    (valueCoefficient z).hom q = q.down • z := rfl

@[simp] theorem valueCoefficient_one (z : ℂ) :
    (valueCoefficient z).hom (ULift.up (1 : ℚ)) = z := by
  change (1 : ℚ) • z = z
  exact one_smul ℚ z

/-- The coproduct is the actual unnormalized SC20 chain object. -/
def cochainOfValues (S : SSet.{0}) (k : ℕ) (a : S _⦋k⦌ → ℂ) : Cochain S k :=
  Sigma.desc (fun s => valueCoefficient (a s))

@[reassoc (attr := simp)]
theorem ι_cochainOfValues (S : SSet.{0}) (k : ℕ) (a : S _⦋k⦌ → ℂ)
    (s : S _⦋k⦌) :
    S.ιChainComplex s ≫ cochainOfValues S k a = valueCoefficient (a s) := by
  simp [cochainOfValues, SSet.ιChainComplex]

@[simp] theorem cochainOfValues_generator (S : SSet.{0}) (k : ℕ)
    (a : S _⦋k⦌ → ℂ) (s : S _⦋k⦌) :
    (cochainOfValues S k a).hom
      ((S.ιChainComplex (R := rationalCoeff) s).hom (ULift.up (1 : ℚ))) = a s := by
  change (S.ιChainComplex s ≫ cochainOfValues S k a).hom (ULift.up (1 : ℚ)) = a s
  rw [ι_cochainOfValues]
  exact valueCoefficient_one _

theorem cochainOfValues_congr (S : SSet.{0}) (k : ℕ)
    {a b : S _⦋k⦌ → ℂ} (h : ∀ s, a s = b s) :
    cochainOfValues S k a = cochainOfValues S k b := by
  congr 1
  funext s
  exact h s

theorem cochainOfValues_d (S : SSet.{0}) (k : ℕ)
    (a : S _⦋k⦌ → ℂ) (b : S _⦋k+1⦌ → ℂ)
    (h : ∀ s, b s = ∑ i : Fin (k+2), (-1 : ℤ)^i.val • a (S.δ i s)) :
    cochainD S k (cochainOfValues S k a) = cochainOfValues S (k+1) b := by
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [cochainD, ← Category.assoc, SSet.ιChainComplex_d,
    Preadditive.sum_comp, Preadditive.zsmul_comp, ι_cochainOfValues]
  ext q
  simp [valueCoefficient, h s, Finset.smul_sum]

theorem cochainOfValues_natural {S T : SSet.{0}} (f : S ⟶ T) (k : ℕ)
    (a : T _⦋k⦌ → ℂ) :
    cochainPullback f k (cochainOfValues T k a) =
      cochainOfValues S k (fun s => a (f.app _ s)) := by
  apply SSet.chainComplex_hom_ext
  intro s
  simp [cochainPullback, ← Category.assoc]

/-- Descent through the original degreewise cokernel, with its literal
quotient projection; this internal lemma adds no SC22 public hypothesis. -/
def relativeDesc (P : SSetPair.{0}) (k : ℕ) (a : Cochain P.right k)
    (ha : (SSet.chainComplexMap P.hom rationalCoeff).f k ≫ a = 0) :
    RelativeCochain P k :=
  (P.isColimitCokernelCoforkChainComplexX rationalCoeff k).desc
    (CokernelCofork.ofπ a ha)

@[simp] theorem relativeDesc_forget (P : SSetPair.{0}) (k : ℕ)
    (a : Cochain P.right k)
    (ha : (SSet.chainComplexMap P.hom rationalCoeff).f k ≫ a = 0) :
    relativeForget P k (relativeDesc P k a ha) = a := by
  exact (P.isColimitCokernelCoforkChainComplexX rationalCoeff k).fac
    (CokernelCofork.ofπ a ha) WalkingParallelPair.one

theorem cochainOfValues_boundary_zero (P : SSetPair.{0}) (k : ℕ)
    (a : P.right _⦋k⦌ → ℂ) (ha : ∀ s : P.left _⦋k⦌, a (P.hom.app _ s) = 0) :
    (SSet.chainComplexMap P.hom rationalCoeff).f k ≫
      cochainOfValues P.right k a = 0 := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, comp_zero]
  change P.right.ιChainComplex (P.hom.app _ s) ≫ cochainOfValues P.right k a = 0
  rw [ι_cochainOfValues P.right k a (P.hom.app _ s), ha s]
  ext q
  change q.down • (0 : ℂ) = 0
  exact smul_zero _

theorem relativeDesc_d (P : SSetPair.{0}) (k : ℕ)
    (a : Cochain P.right k) (b : Cochain P.right (k+1))
    (ha : (SSet.chainComplexMap P.hom rationalCoeff).f k ≫ a = 0)
    (hb : (SSet.chainComplexMap P.hom rationalCoeff).f (k+1) ≫ b = 0)
    (hd : cochainD P.right k a = b) :
    relativeCochainD P k (relativeDesc P k a ha) = relativeDesc P (k+1) b hb := by
  apply (cancel_epi ((P.chainComplexπ rationalCoeff).f (k+1))).mp
  change relativeForget P (k+1) (relativeCochainD P k (relativeDesc P k a ha)) =
    relativeForget P (k+1) (relativeDesc P (k+1) b hb)
  rw [relativeForget_d, relativeDesc_forget, relativeDesc_forget, hd]

#print axioms cochainOfValues_d
#print axioms relativeDesc_d
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22
