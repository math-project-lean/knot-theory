import P023SelectedCohomology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open Set CategoryTheory CategoryTheory.Limits Opposite Topology
open scoped Topology Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023SelectedCoefficients
open SC20Actual SC22 P023Cochain P023LocalCochains P023PairTransport P023SelectedCochains
open P013Actual P013Local P023Selected GC01 DR01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Closed degree-zero normalization transports through the fixed chain
isomorphism and the actual image of the same unit. -/
theorem closed_zero_constant_of_iso
    {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ} (e : A ≅ B)
    (cA : ℂ → (A.X 0 ⟶ complexCoeff)) (cB : ℂ → (B.X 0 ⟶ complexCoeff))
    (uA : A.X 0) (uB : B.X 0)
    (hc : ∀ z, cochainIso e 0 (cA z) = cB z)
    (hu : (e.hom.f 0).hom uA = uB)
    (hA : ∀ a : A.X 0 ⟶ complexCoeff, A.d 1 0 ≫ a = 0 → a = cA (a.hom uA))
    (a : B.X 0 ⟶ complexCoeff) (ha : B.d 1 0 ≫ a = 0) : a = cB (a.hom uB) := by
  let b := (cochainIso e 0).symm a
  have hb : A.d 1 0 ≫ b = 0 := by
    dsimp only [b]
    rw [← cochainIso_symm_d, ha]
    exact (cochainIso e 1).symm.map_zero
  have hv : b.hom uA = a.hom uB := by
    have h := cochainIso_evaluate e 0 b uA
    rw [hu] at h
    change ((cochainIso e 0) ((cochainIso e 0).symm a)).hom uB = b.hom uA at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  calc
    a = cochainIso e 0 b := ((cochainIso e 0).apply_symm_apply a).symm
    _ = cochainIso e 0 (cA (b.hom uA)) := congrArg (cochainIso e 0) (hA b hb)
    _ = cB (a.hom uB) := by rw [hc,hv]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true))) (hS : ∀ p, IsOpen (S p))
    (J : Set (range (inclusion (actualBoundary x d n hn) true)))
    (hJa : J ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))

theorem ordinary_constant_transport (k : ℕ) (z : ℂ) :
    ordinaryAbsolute x d n hn S a hS J hJa k
      (constantCochain (P023LocalIntegration.originalOrdinaryPair x d n hn
        (actualIntersectionOpen x d n hn S a hS J hJa)).right k z) =
    constantCochain (selectedOrdinaryPair x d n hn S a J).right k z :=
  cochainOfValues_natural (ordinaryOpenSelectedIso x d n hn S a hS J hJa).inv.right k (fun _ => z)

theorem admissible_constant_transport (k : ℕ) (z : ℂ) :
    admissibleAbsolute x d n hn S a hS J hJa k
      (constantCochain (P023LocalIntegration.originalPair x d n hn
        (actualIntersectionOpen x d n hn S a hS J hJa)).right k z) =
    constantCochain (selectedAdmissiblePair x d n hn S a J).right k z :=
  cochainOfValues_natural (admissibleOpenSelectedIso x d n hn S a hS J hJa).inv.right k (fun _ => z)

theorem ordinary_constant_unit (y : DR03.selectedLocal x d n hn S a J) (z : ℂ) :
    (constantCochain (selectedOrdinaryPair x d n hn S a J).right 0 z).hom
      (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J)) y)) = z :=
  cochainOfValues_generator _ _ (fun _ => z) _

theorem admissible_constant_unit (y : DR03.selectedLocal x d n hn S a J) (z : ℂ) :
    (constantCochain (selectedAdmissiblePair x d n hn S a J).right 0 z).hom
      (P013PointReceiver.localUnit0 x d n hn S a J y) = z :=
  cochainOfValues_generator _ _ (fun _ => z) _

variable (E : Set (actualIntersectionOpen x d n hn S a hS J hJa))
    (b : actualIntersectionOpen x d n hn S a hS J hJa)
    (H : (ContinuousMap.id (actualIntersectionOpen x d n hn S a hS J hJa)).Homotopy
      (ContinuousMap.const (actualIntersectionOpen x d n hn S a hS J hJa) b))
    (hE : ∀ (t : unitInterval) (y : actualIntersectionOpen x d n hn S a hS J hJa),
      y ∈ E → H (t,y) ∈ E)

include E H hE in
/-- Ordinary closed zero-cochains use the original selected unit at the
image of the retained contraction point. -/
theorem ordinary_closed_zero_constant
    (u : Cochain (selectedOrdinaryPair x d n hn S a J).right 0)
    (hu : cochainD (selectedOrdinaryPair x d n hn S a J).right 0 u = 0) :
    u = constantCochain (selectedOrdinaryPair x d n hn S a J).right 0
      (u.hom (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J))
        (openToSelected x d n hn S a hS J hJa b)))) :=
  closed_zero_constant_of_iso (ordinaryAbsoluteIso x d n hn S a hS J hJa)
    _ _ _ _ (ordinary_constant_transport x d n hn S a hS J hJa 0)
    (ordinary_unit0 x d n hn S a hS J hJa b)
    (P023LocalCochains.ordinary_closed_zero_constant E b H hE) u hu

variable (cert : P013Local.Certificate x d n hn E
    (P023LocalIntegration.openIntoCap x d n (actualIntersectionOpen x d n hn S a hS J hJa)) b H hE)

include cert in
/-- Original SC20 admissible closed zero-cochains use the literal
P013PointReceiver.localUnit0, with no replacement coefficient. -/
theorem admissible_closed_zero_constant
    (u : Cochain (selectedAdmissiblePair x d n hn S a J).right 0)
    (hu : cochainD (selectedAdmissiblePair x d n hn S a J).right 0 u = 0) :
    u = constantCochain (selectedAdmissiblePair x d n hn S a J).right 0
      (u.hom (P013PointReceiver.localUnit0 x d n hn S a J
        (openToSelected x d n hn S a hS J hJa b))) :=
  closed_zero_constant_of_iso (admissibleAbsoluteIso x d n hn S a hS J hJa)
    _ _ _ _ (admissible_constant_transport x d n hn S a hS J hJa 0)
    (admissible_unit0 x d n hn S a hS J hJa b)
    (P023LocalCochains.admissible_closed_zero_constant x d n hn _ E b H hE cert) u hu

variable (K : Set (range (inclusion (actualBoundary x d n hn) true)))
    (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))
    (hJK : J ⊆ K) (bK : actualIntersectionOpen x d n hn S a hS K hKa)

include E H hE in
/-- Original selected restriction preserves the coefficient even when the
retained points in the two intersections are different. -/
theorem ordinary_coefficient_restriction
    (u : Cochain (selectedOrdinaryPair x d n hn S a J).right 0)
    (hu : cochainD (selectedOrdinaryPair x d n hn S a J).right 0 u = 0) :
    (cochainPullback (selectedRestrictionOrdinary x d n hn S a hJK).right 0 u).hom
      (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a K))
        (openToSelected x d n hn S a hS K hKa bK))) =
    u.hom (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J))
      (openToSelected x d n hn S a hS J hJa b))) := by
  have he := ordinary_closed_zero_constant x d n hn S a hS J hJa E b H hE u hu
  have hp := cochainOfValues_natural (selectedRestrictionOrdinary x d n hn S a hJK).right 0
    (fun _ => u.hom (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J))
      (openToSelected x d n hn S a hS J hJa b))))
  calc
    _ = (cochainPullback (selectedRestrictionOrdinary x d n hn S a hJK).right 0
        (constantCochain (selectedOrdinaryPair x d n hn S a J).right 0
          (u.hom (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J))
            (openToSelected x d n hn S a hS J hJa b)))))).hom
      (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a K))
        (openToSelected x d n hn S a hS K hKa bK))) :=
      congrArg (fun q => (cochainPullback
        (selectedRestrictionOrdinary x d n hn S a hJK).right 0 q).hom
        (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a K))
          (openToSelected x d n hn S a hS K hKa bK)))) he
    _ = _ := by
      change (cochainPullback _ 0 (cochainOfValues _ 0 _)).hom _ = _
      rw [hp]
      exact cochainOfValues_generator _ _ _ _

include cert in
theorem admissible_coefficient_restriction
    (u : Cochain (selectedAdmissiblePair x d n hn S a J).right 0)
    (hu : cochainD (selectedAdmissiblePair x d n hn S a J).right 0 u = 0) :
    (cochainPullback (selectedRestrictionAdmissible x d n hn S a hJK).right 0 u).hom
      (P013PointReceiver.localUnit0 x d n hn S a K (openToSelected x d n hn S a hS K hKa bK)) =
    u.hom (P013PointReceiver.localUnit0 x d n hn S a J (openToSelected x d n hn S a hS J hJa b)) := by
  have he := admissible_closed_zero_constant x d n hn S a hS J hJa E b H hE cert u hu
  have hp := cochainOfValues_natural (selectedRestrictionAdmissible x d n hn S a hJK).right 0
    (fun _ => u.hom (P013PointReceiver.localUnit0 x d n hn S a J
      (openToSelected x d n hn S a hS J hJa b)))
  calc
    _ = (cochainPullback (selectedRestrictionAdmissible x d n hn S a hJK).right 0
        (constantCochain (selectedAdmissiblePair x d n hn S a J).right 0
          (u.hom (P013PointReceiver.localUnit0 x d n hn S a J
            (openToSelected x d n hn S a hS J hJa b))))).hom
      (P013PointReceiver.localUnit0 x d n hn S a K (openToSelected x d n hn S a hS K hKa bK)) :=
      congrArg (fun q => (cochainPullback
        (selectedRestrictionAdmissible x d n hn S a hJK).right 0 q).hom
        (P013PointReceiver.localUnit0 x d n hn S a K
          (openToSelected x d n hn S a hS K hKa bK))) he
    _ = _ := by
      change (cochainPullback _ 0 (cochainOfValues _ 0 _)).hom _ = _
      rw [hp]
      exact cochainOfValues_generator _ _ _ _

#print axioms closed_zero_constant_of_iso
#print axioms ordinary_constant_transport
#print axioms admissible_constant_transport
#print axioms ordinary_closed_zero_constant
#print axioms admissible_closed_zero_constant
#print axioms ordinary_coefficient_restriction
#print axioms admissible_coefficient_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023SelectedCoefficients
