import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductLinearization

/-! Source-only data recipe for the actual original universal K.
The proof of the recursive fill equation and relative receiver are separate. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators DirectSum TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
open TE03.PureAW
open AD07.UniversalSingular
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

def universalIdentityPair (n : ℕ) : OrdinalPair n n :=
  (𝟙 ⦋n⦌, 𝟙 ⦋n⦌)

def formalPostcompose {a b m : ℕ} (f g : ⦋a⦌ ⟶ ⦋b⦌) :
    FormalChain a m →ₗ[ℚ] FormalChain b m :=
  Finsupp.lift _ ℚ _ (fun t => formalUnit (t.1 ≫ f, t.2 ≫ g))

@[simp] theorem formalPostcompose_unit {a b m : ℕ} (f g : ⦋a⦌ ⟶ ⦋b⦌)
    (t : OrdinalPair a m) :
    formalPostcompose f g (formalUnit t) = formalUnit (t.1 ≫ f, t.2 ≫ g) := by
  simp [formalPostcompose, formalUnit, Finsupp.sum_single_index]

/-- The finite formal selector pair of the actual staircase at the indicated
original AW cut. The only cast is the exact source total degree. -/
def universalCutWord {n : ℕ} (b : Bidegree n)
    (w : ShuffleWord b.1.1 b.1.2) : OrdinalPair n n :=
  (simplexOrdinalGradeBack b.property ≫ shuffleLeft w ≫
    awFrontInGrade b.1.1 b.1.2 b.property,
   simplexOrdinalGradeBack b.property ≫ shuffleRight w ≫
    awBackInGrade b.1.1 b.1.2 b.property)

/-- No sign is recomputed: this uses the exact accepted `shuffleSign`. -/
def formalUniversalShAW (n : ℕ) : FormalChain n n :=
  ∑ b : Bidegree n, ∑ w : ShuffleWord b.1.1 b.1.2,
     shuffleSign w • formalUnit (universalCutWord b w)

/-- Lower term from all the actual diagonal faces of the universal
identity pair. No chosen target-space primitive. -/
def formalLowerFaceSum (n : ℕ) (z : FormalChain n (n + 1)) :
    FormalChain (n + 1) (n + 1) :=
  ∑ i : Fin (n + 2), ((-1 : ℤ)^i.val) •
    formalPostcompose (SimplexCategory.δ i) (SimplexCategory.δ i) z

/-- Plain recursion on the degree; finite support inherited from the actual
grade/cut/word sums and the Finite ordinal cofaces. In degree zero the original
shAW fixes the unit (its sole grade and shuffle), so the chosen fill is zero. -/
def formalUniversalFiller (n : ℕ) : FormalChain n (n + 1) :=
  Nat.rec (motive := fun k => FormalChain k (k + 1)) 0 (fun k prev =>
    formalCone (k + 1) (k + 1)
      (formalUnit (universalIdentityPair (k + 1)) - formalUniversalShAW (k + 1) -
        formalLowerFaceSum k prev)) n

def actualUniversalKChain (n : ℕ) :
    (chainComplexQ (universalTop n)).X (n + 1) :=
  formalRealize n (n + 1) (formalUniversalFiller n)

/-- The original realized simplex coordinates give one genuine map
Δⁿ×Δⁿ → X×Y, never a target coning operation. -/
def realizedCoordinatePair (X Y : TopCat.{0}) (n : ℕ)
    (s : originalSimplex (actualProduct X Y) n) :
    universalTop n ⟶ actualProduct X Y :=
  actualProductMap
    (realization X n ((TopCat.toSSet.map (actualProductFst X Y)).app (Opposite.op ⦋n⦌) s))
    (realization Y n ((TopCat.toSSet.map (actualProductSnd X Y)).app (Opposite.op ⦋n⦌) s))

def originalKOnUnit (X Y : TopCat.{0}) (n : ℕ)
    (s : originalSimplex (actualProduct X Y) n) :
    (chainComplexQ (actualProduct X Y)).X (n + 1) :=
  (originalChainPush (realizedCoordinatePair X Y n s)).f (n + 1)
    (actualUniversalKChain n)

/-- Linear extension onto the entire original (unnormalized) product. -/
def originalKAdj (X Y : TopCat.{0}) (n : ℕ) :
    (chainComplexQ (actualProduct X Y)).X n ⟶
      (chainComplexQ (actualProduct X Y)).X (n + 1) :=
  Sigma.desc (fun s => fromCoefficient (originalKOnUnit X Y n s))

theorem originalKAdj_unit (X Y : TopCat.{0}) (n : ℕ)
    (s : originalSimplex (actualProduct X Y) n) :
    originalKAdj X Y n (originalUnit (actualProduct X Y) s) = originalKOnUnit X Y n s := by
  change ((((TopCat.toSSet.obj (actualProduct X Y)).ιChainComplex (R := rationalCoefficient) s) ≫
    originalKAdj X Y n) (ULift.up (1 : ℚ))) = _
  simpa [originalKAdj, SSet.ιChainComplex] using
    (fromCoefficient_one (originalKOnUnit X Y n s))

#print axioms formalUniversalFiller
#print axioms originalKAdj_unit

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
