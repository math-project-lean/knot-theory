import MP01ActualArchiveSphereReceiver
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
open CategoryTheory AlgebraicTopology
open scoped TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open SC20Actual CurrentCoefficients MP01Physical MP01Port MP01Port.SheetSum
namespace MP01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "F" => CapFilledCarrier x d
def coordinatesAt (n : ℕ) (hn : 0<n) : currentH2CObject (F n) ≃ₗ[ℂ] relativeCoordinates n hn := by
  cases n with
  | zero => omega
  | succ p => exact actualComplexAdjacentCoordinates x d p
def eigenClassAt (n : ℕ) (hn : 0<n) : ℂ → CapVector → currentH2CObject (F n) := by
  cases n with
  | zero => omega
  | succ p => exact actualCapEigenClass x d p
def physicalBinding (n : ℕ) (hn : 0<n) : Prop :=
  (∀ z : currentH2CObject (F n),
    (∑ j : Fin n, ∑ i : Fin 2, (coordinatesAt x d n hn z).val j i •
        currentFilledComplexMembrane x d n hn j i) = z) ∧
  (∀ (eta : ℂ) (v : CapVector), eigenClassAt x d n hn eta v =
    ∑ j : Fin n, ∑ i : Fin 2, ((eta⁻¹ ^ j.val - 1) * v i) •
      currentFilledComplexMembrane x d n hn j i)
def physicalPrefix (p : ℕ) : Prop :=
  let n := p+1
  (actualComplexAdjacentCoordinates x d p = nativeRelEquiv x d p) ∧
  (∀ z : currentH2CObject (F n), (actualComplexAdjacentCoordinates x d p z).val =
      prefixCoordinates (actualComplexFiniteSheetRead x d p z))
def sameCapCoefficient (n : ℕ) : Prop :=
  (currentH2CObject (F n) =
    ((singularHomologyFunctor (ModuleCat.{0} ℂ) 2).obj (ModuleCat.of ℂ (ULift.{0} ℂ))).obj (TopCat.of (F n))) ∧
  ((filledH2CoefficientExtension x d n).hom =
      ((tensorHomologyNat 2).app (filledQChains x d n)).inv ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) 2).map
        (filledCoefficientExtension x d n).hom) ∧
  (∀ (Y : TopCat.{0}) (f : TopCat.of (F n) ⟶ Y),
    complexify.map ((rationalH 2).map f) ≫ (tensorSingularHomologyIso Y 2).hom =
      (filledH2CoefficientExtension x d n).hom ≫ (complexH 2).map f)
end MP01
structure MP01Data : Prop where
  originalPhysicalCoordinates : ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n),
      MP01.physicalBinding x d n hn
  originalSheetPrefix : ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ), MP01.physicalPrefix x d p
  originalCapCoefficient : ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ), 0<n →
      MP01.sameCapCoefficient x d n
namespace MP01
theorem actual : MP01Data := by
  constructor
  · intro x d n hn
    cases n with
    | zero => omega
    | succ p => exact ⟨actualCap_adjacent_expansion x d p,actualCapEigenClass_physical_expansion x d p⟩
  · intro x d p
    exact ⟨actualComplexAdjacentCoordinates_eq_native_iso x d p,actualComplexAdjacentCoordinates_value x d p⟩
  · intro x d n hn
    cases n with
    | zero => omega
    | succ p =>
      exact ⟨physicalH2C_exactExpression x d p,physicalH2C_fromFilledChain x d p,
        fun Y f => tensorSingularHomologyIso_natural f 2⟩
#print axioms actual
end MP01
end KnotHolonomy.ContractRevision20261117.SourceForward0306
