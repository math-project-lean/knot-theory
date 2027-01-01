import P023SelectedPairTransport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open Set CategoryTheory CategoryTheory.Limits Opposite Topology
open scoped Topology Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023SelectedCochains
open SC20Actual P013Actual P013Local P023PairTransport
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

/-- Cochains are transported by precomposition with the inverse of the
actual chain isomorphism. The coefficient module remains the original ℚ-linear ℂ. -/
def cochainIso {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ} (e : A ≅ B) (k : ℕ) :
    (A.X k ⟶ complexCoeff) ≃ₗ[ℚ] (B.X k ⟶ complexCoeff) where
  toFun a := e.inv.f k ≫ a
  invFun a := e.hom.f k ≫ a
  left_inv a := by
    change e.hom.f k ≫ e.inv.f k ≫ a = a
    rw [← Category.assoc, ← HomologicalComplex.comp_f, e.hom_inv_id,
      HomologicalComplex.id_f, Category.id_comp]
  right_inv a := by
    change e.inv.f k ≫ e.hom.f k ≫ a = a
    rw [← Category.assoc, ← HomologicalComplex.comp_f, e.inv_hom_id,
      HomologicalComplex.id_f, Category.id_comp]
  map_add' a b := Preadditive.comp_add _ _ _ _ _ _
  map_smul' q a := Linear.comp_smul _ _ _ _ _ _

@[simp] theorem cochainIso_apply {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (e : A ≅ B) (k : ℕ) (a : A.X k ⟶ complexCoeff) :
    cochainIso e k a = e.inv.f k ≫ a := rfl

@[simp] theorem cochainIso_symm_apply {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (e : A ≅ B) (k : ℕ) (a : B.X k ⟶ complexCoeff) :
    (cochainIso e k).symm a = e.hom.f k ≫ a := rfl

theorem cochainIso_d {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (e : A ≅ B) (i j : ℕ) (a : A.X j ⟶ complexCoeff) :
    cochainIso e i (A.d i j ≫ a) = B.d i j ≫ cochainIso e j a := by
  change e.inv.f i ≫ A.d i j ≫ a = B.d i j ≫ e.inv.f j ≫ a
  rw [← Category.assoc, e.inv.comm, Category.assoc]

theorem cochainIso_symm_d {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (e : A ≅ B) (i j : ℕ) (a : B.X j ⟶ complexCoeff) :
    (cochainIso e i).symm (B.d i j ≫ a) = A.d i j ≫ (cochainIso e j).symm a := by
  change e.hom.f i ≫ B.d i j ≫ a = A.d i j ≫ e.hom.f j ≫ a
  rw [← Category.assoc, e.hom.comm, Category.assoc]

theorem cochainIso_evaluate {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (e : A ≅ B) (k : ℕ) (a : A.X k ⟶ complexCoeff) (u : A.X k) :
    (cochainIso e k a).hom ((e.hom.f k).hom u) = a.hom u := by
  change (e.hom.f k ≫ e.inv.f k ≫ a).hom u = a.hom u
  rw [← Category.assoc, ← HomologicalComplex.comp_f, e.hom_inv_id,
    HomologicalComplex.id_f, Category.id_comp]

/-- Dual of a commuting chain square, using the fixed inverse maps. -/
theorem cochainIso_naturality
    {A B C D : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (e : A ≅ B) (f : C ≅ D) (u : A ⟶ C) (v : B ⟶ D)
    (h : e.inv ≫ u = v ≫ f.inv) (k : ℕ) (a : C.X k ⟶ complexCoeff) :
    cochainIso e k (u.f k ≫ a) = v.f k ≫ cochainIso f k a := by
  simpa only [cochainIso_apply, HomologicalComplex.comp_f, Category.assoc] using
    congrArg (fun w : B ⟶ C => w.f k ≫ a) h

section Selected
open GC01 DR01 P023Selected
open SourceCapBranchedCarrier SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true))) (hS : ∀ p, IsOpen (S p))
    (J : Set (range (inclusion (actualBoundary x d n hn) true)))
    (hJa : J ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))

/-- Ordinary absolute cochains on the fixed original selected carrier. -/
def ordinaryAbsolute (k : ℕ) :=
  cochainIso (ordinaryAbsoluteIso x d n hn S a hS J hJa) k

/-- Original SC20 admissible absolute cochains on the fixed selected carrier. -/
def admissibleAbsolute (k : ℕ) :=
  cochainIso (admissibleAbsoluteIso x d n hn S a hS J hJa) k

/-- Cochains on the original ordinary relative quotient. -/
def ordinaryRelative (k : ℕ) :=
  cochainIso (ordinaryRelativeIso x d n hn S a hS J hJa) k

/-- Cochains on the original SC20/P013 admissible relative quotient. -/
def admissibleRelative (k : ℕ) :=
  cochainIso (admissibleRelativeIso x d n hn S a hS J hJa) k

theorem ordinary_unit0
    (b : actualIntersectionOpen x d n hn S a hS J hJa) :
    ((ordinaryAbsoluteIso x d n hn S a hS J hJa).hom.f 0).hom
      (P023LocalCochains.ordinaryUnit0 b) =
    DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J))
      (openToSelected x d n hn S a hS J hJa b)) := by
  change ((SSet.chainComplexMap _ rationalCoeff).f 0).hom (DR03.unit0 _ _) = _
  rw [DR03.unit0_push]
  rfl

theorem admissible_unit0
    (b : actualIntersectionOpen x d n hn S a hS J hJa) :
    ((admissibleAbsoluteIso x d n hn S a hS J hJa).hom.f 0).hom
      (P023LocalCochains.admissibleUnit0 x d n hn
        (P023LocalIntegration.openIntoCap x d n (actualIntersectionOpen x d n hn S a hS J hJa)) b) =
    P013PointReceiver.localUnit0 x d n hn S a J
      (openToSelected x d n hn S a hS J hJa b) := by
  change ((SSet.chainComplexMap _ rationalCoeff).f 0).hom (DR03.unit0 _ _) = _
  rw [DR03.unit0_push]
  rfl

theorem ordinary_unit0_evaluation
    (b : actualIntersectionOpen x d n hn S a hS J hJa)
    (u : ((P023LocalIntegration.originalOrdinaryPair x d n hn
      (actualIntersectionOpen x d n hn S a hS J hJa)).right.chainComplex rationalCoeff).X 0 ⟶ complexCoeff) :
    (ordinaryAbsolute x d n hn S a hS J hJa 0 u).hom
      (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J))
        (openToSelected x d n hn S a hS J hJa b))) =
    u.hom (P023LocalCochains.ordinaryUnit0 b) := by
  exact (congrArg (fun z => (ordinaryAbsolute x d n hn S a hS J hJa 0 u).hom z)
    (ordinary_unit0 x d n hn S a hS J hJa b).symm).trans
    (cochainIso_evaluate _ _ _ _)

theorem admissible_unit0_evaluation
    (b : actualIntersectionOpen x d n hn S a hS J hJa)
    (u : ((P023LocalIntegration.originalPair x d n hn
      (actualIntersectionOpen x d n hn S a hS J hJa)).right.chainComplex rationalCoeff).X 0 ⟶ complexCoeff) :
    (admissibleAbsolute x d n hn S a hS J hJa 0 u).hom
      (P013PointReceiver.localUnit0 x d n hn S a J
        (openToSelected x d n hn S a hS J hJa b)) =
    u.hom (P023LocalCochains.admissibleUnit0 x d n hn
      (P023LocalIntegration.openIntoCap x d n (actualIntersectionOpen x d n hn S a hS J hJa)) b) := by
  rw [← admissible_unit0]
  exact cochainIso_evaluate _ _ _ _

/-- Dual quotient compatibility for the original ordinary pair. -/
theorem ordinary_quotient_pullback (k : ℕ)
    (u : ((P023LocalIntegration.originalOrdinaryPair x d n hn
      (actualIntersectionOpen x d n hn S a hS J hJa)).chainComplex rationalCoeff).X k ⟶ complexCoeff) :
    ordinaryAbsolute x d n hn S a hS J hJa k
      (((P023LocalIntegration.originalOrdinaryPair x d n hn
        (actualIntersectionOpen x d n hn S a hS J hJa)).chainComplexπ rationalCoeff).f k ≫ u) =
    ((selectedOrdinaryPair x d n hn S a J).chainComplexπ rationalCoeff).f k ≫
      ordinaryRelative x d n hn S a hS J hJa k u :=
  cochainIso_naturality _ _ _ _
    (ordinary_inverse_quotient_naturality x d n hn S a hS J hJa) k u

/-- Dual quotient compatibility for the original admissible pair. -/
theorem admissible_quotient_pullback (k : ℕ)
    (u : ((P023LocalIntegration.originalPair x d n hn
      (actualIntersectionOpen x d n hn S a hS J hJa)).chainComplex rationalCoeff).X k ⟶ complexCoeff) :
    admissibleAbsolute x d n hn S a hS J hJa k
      (((P023LocalIntegration.originalPair x d n hn
        (actualIntersectionOpen x d n hn S a hS J hJa)).chainComplexπ rationalCoeff).f k ≫ u) =
    ((selectedAdmissiblePair x d n hn S a J).chainComplexπ rationalCoeff).f k ≫
      admissibleRelative x d n hn S a hS J hJa k u :=
  cochainIso_naturality _ _ _ _
    (admissible_inverse_quotient_naturality x d n hn S a hS J hJa) k u

/-- The relative SC20 comparison is unchanged by the cochain transport. -/
theorem relative_comparison_pullback (k : ℕ)
    (u : ((P023LocalIntegration.originalOrdinaryPair x d n hn
      (actualIntersectionOpen x d n hn S a hS J hJa)).chainComplex rationalCoeff).X k ⟶ complexCoeff) :
    admissibleRelative x d n hn S a hS J hJa k
      ((SSetPair.chainComplexMap
        (P023LocalIntegration.originalAdmissibleInclusion x d n hn
          (actualIntersectionOpen x d n hn S a hS J hJa)) rationalCoeff).f k ≫ u) =
    (selectedRelativeComparison x d n hn S a J).f k ≫
      ordinaryRelative x d n hn S a hS J hJa k u :=
  cochainIso_naturality _ _ _ _
    (inverse_comparison_naturality x d n hn S a hS J hJa) k u

end Selected

#print axioms cochainIso
#print axioms cochainIso_naturality
#print axioms cochainIso_d
#print axioms cochainIso_symm_d
#print axioms ordinary_unit0
#print axioms admissible_unit0
#print axioms ordinary_unit0_evaluation
#print axioms admissible_unit0_evaluation
#print axioms ordinary_quotient_pullback
#print axioms admissible_quotient_pullback
#print axioms relative_comparison_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023SelectedCochains
