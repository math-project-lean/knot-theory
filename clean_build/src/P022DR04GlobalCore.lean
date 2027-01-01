import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD06

universe uRaw36

/-! The actual global DR04 receiver of whole AD06. Closed representatives are
on the original full Filled/B complexes. The inverse is read from AD06's
split cone, with literal class and coboundary readbacks in both directions. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022DR04
open SC20Actual P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02RelativeWeightedOpenExtension DR02RelativeWeightRestriction

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

def absoluteOrdinaryRepresentative (E : ModuleCat ℚ) (q : ℕ)
    (a : (AD06.absoluteAdmissible x d n hn).X q ⟶ E) : (AD06.absoluteOrdinary x d n hn).X q ⟶ E :=
  (actualAD06Data x d n hn raw).absoluteChainEquivalence.inv.f q ≫ a

theorem absoluteOrdinaryRepresentative_closed (E : ModuleCat ℚ) (q : ℕ)
    (a : (AD06.absoluteAdmissible x d n hn).X q ⟶ E) (ha : (AD06.absoluteAdmissible x d n hn).d (q+1) q ≫ a = 0) :
    (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫ absoluteOrdinaryRepresentative x d n hn raw E q a = 0 := by
  letI := AD06.absolute_quasiIso x d n hn raw
  exact inverseCochainFromSplitCone_closed (AD06.absoluteMap x d n hn) E q a ha

/-- The actual induced inverse class, not an assumed representative equivalence. -/
theorem absolute_inverse_class (E : ModuleCat ℚ) (q : ℕ)
    (a : (AD06.absoluteAdmissible x d n hn).X q ⟶ E) (ha : (AD06.absoluteAdmissible x d n hn).d (q+1) q ≫ a = 0) :
    (AD06.absoluteCohomologyIso x d n hn raw E q).inv.hom
      (cochainClass (dualComplex (AD06.absoluteAdmissible x d n hn) E) q a ha) =
      cochainClass (dualComplex (AD06.absoluteOrdinary x d n hn) E) q (absoluteOrdinaryRepresentative x d n hn raw E q a)
        (absoluteOrdinaryRepresentative_closed x d n hn raw E q a ha) := by
  letI := AD06.absolute_quasiIso x d n hn raw
  exact cohomologyIsoFromSplitCone_inverse_class (AD06.absoluteMap x d n hn) E q a ha

theorem absolute_complex_inverse_class (q : ℕ)
    (a : (AD06.absoluteAdmissible x d n hn).X q ⟶ complexCoeff) (ha : (AD06.absoluteAdmissible x d n hn).d (q+1) q ≫ a = 0) :
    (AD06.absoluteComplexCohomologyIso x d n hn raw q).inv.hom
      (cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.absoluteAdmissible x d n hn)) q a ha) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)) q
        (absoluteOrdinaryRepresentative x d n hn raw complexCoeff q a)
        (absoluteOrdinaryRepresentative_closed x d n hn raw complexCoeff q a ha) := by
  letI := AD06.absolute_quasiIso x d n hn raw
  exact coefficientCohomologyIsoFromSplitCone_inverse_class (AD06.absoluteMap x d n hn) complexCoeff ℂ q a ha

theorem absolute_pullback_closed (E : ModuleCat ℚ) (q : ℕ)
    (b : (AD06.absoluteOrdinary x d n hn).X q ⟶ E) (hb : (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫ b = 0) :
    (AD06.absoluteAdmissible x d n hn).d (q+1) q ≫ ((AD06.absoluteMap x d n hn).f q ≫ b) = 0 := by
  rw [←Category.assoc, ←(AD06.absoluteMap x d n hn).comm (q+1) q, Category.assoc, hb, comp_zero]

theorem absolute_direct_class (E : ModuleCat ℚ) (q : ℕ)
    (b : (AD06.absoluteOrdinary x d n hn).X q ⟶ E) (hb : (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫ b = 0) :
    (AD06.absoluteCohomologyIso x d n hn raw E q).hom.hom
      (cochainClass (dualComplex (AD06.absoluteOrdinary x d n hn) E) q b hb) =
      cochainClass (dualComplex (AD06.absoluteAdmissible x d n hn) E) q ((AD06.absoluteMap x d n hn).f q ≫ b)
        (absolute_pullback_closed x d n hn E q b hb) :=
  cochainClass_natural (dualMap (AD06.absoluteMap x d n hn) E) q b hb

/-- The exact difference is the displayed original differential of a cone homotopy. -/
theorem absolute_inverse_coboundary (E : ModuleCat ℚ) (q : ℕ)
    (a : (AD06.absoluteAdmissible x d n hn).X (q+1) ⟶ E) (ha : (AD06.absoluteAdmissible x d n hn).d (q+2) (q+1) ≫ a = 0) :
    a - (AD06.absoluteMap x d n hn).f (q+1) ≫ absoluteOrdinaryRepresentative x d n hn raw E (q+1) a =
      (AD06.absoluteAdmissible x d n hn).d (q+1) q ≫ ((AD06.absoluteChainEquivalence x d n hn raw).homotopyHomInvId.symm.hom q (q+1) ≫ a) := by
  letI := AD06.absolute_quasiIso x d n hn raw
  exact inverseCochainFromSplitCone_coboundary (AD06.absoluteMap x d n hn) E q a ha

theorem absolute_ordinary_coboundary (E : ModuleCat ℚ) (q : ℕ)
    (b : (AD06.absoluteOrdinary x d n hn).X (q+1) ⟶ E) (hb : (AD06.absoluteOrdinary x d n hn).d (q+2) (q+1) ≫ b = 0) :
    b - absoluteOrdinaryRepresentative x d n hn raw E (q+1) ((AD06.absoluteMap x d n hn).f (q+1) ≫ b) =
      (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫ ((AD06.absoluteChainEquivalence x d n hn raw).homotopyInvHomId.symm.hom q (q+1) ≫ b) := by
  letI := AD06.absolute_quasiIso x d n hn raw
  exact pullback_inverseCochainFromSplitCone_coboundary (AD06.absoluteMap x d n hn) E q b hb

theorem absolute_inverse_zero (E : ModuleCat ℚ)
    (a : (AD06.absoluteAdmissible x d n hn).X 0 ⟶ E) (ha : (AD06.absoluteAdmissible x d n hn).d 1 0 ≫ a = 0) :
    a = (AD06.absoluteMap x d n hn).f 0 ≫ absoluteOrdinaryRepresentative x d n hn raw E 0 a := by
  letI := AD06.absolute_quasiIso x d n hn raw
  exact inverseCochainFromSplitCone_zero (AD06.absoluteMap x d n hn) E a ha

theorem absolute_ordinary_zero (E : ModuleCat ℚ)
    (b : (AD06.absoluteOrdinary x d n hn).X 0 ⟶ E) (hb : (AD06.absoluteOrdinary x d n hn).d 1 0 ≫ b = 0) :
    b = absoluteOrdinaryRepresentative x d n hn raw E 0 ((AD06.absoluteMap x d n hn).f 0 ≫ b) := by
  letI := AD06.absolute_quasiIso x d n hn raw
  exact pullback_inverseCochainFromSplitCone_zero (AD06.absoluteMap x d n hn) E b hb

def relativeOrdinaryRepresentative (E : ModuleCat ℚ) (q : ℕ)
    (a : (AD06.relativeAdmissible x d n hn).X q ⟶ E) : (AD06.relativeOrdinary x d n hn).X q ⟶ E :=
  (actualAD06Data x d n hn raw).relativeChainEquivalence.inv.f q ≫ a

theorem relativeOrdinaryRepresentative_closed (E : ModuleCat ℚ) (q : ℕ)
    (a : (AD06.relativeAdmissible x d n hn).X q ⟶ E) (ha : (AD06.relativeAdmissible x d n hn).d (q+1) q ≫ a = 0) :
    (AD06.relativeOrdinary x d n hn).d (q+1) q ≫ relativeOrdinaryRepresentative x d n hn raw E q a = 0 := by
  letI := AD06.relative_quasiIso x d n hn raw
  exact inverseCochainFromSplitCone_closed (AD06.relativeMap x d n hn) E q a ha

/-- The actual induced inverse class, not an assumed representative equivalence. -/
theorem relative_inverse_class (E : ModuleCat ℚ) (q : ℕ)
    (a : (AD06.relativeAdmissible x d n hn).X q ⟶ E) (ha : (AD06.relativeAdmissible x d n hn).d (q+1) q ≫ a = 0) :
    (AD06.relativeCohomologyIso x d n hn raw E q).inv.hom
      (cochainClass (dualComplex (AD06.relativeAdmissible x d n hn) E) q a ha) =
      cochainClass (dualComplex (AD06.relativeOrdinary x d n hn) E) q (relativeOrdinaryRepresentative x d n hn raw E q a)
        (relativeOrdinaryRepresentative_closed x d n hn raw E q a ha) := by
  letI := AD06.relative_quasiIso x d n hn raw
  exact cohomologyIsoFromSplitCone_inverse_class (AD06.relativeMap x d n hn) E q a ha

theorem relative_complex_inverse_class (q : ℕ)
    (a : (AD06.relativeAdmissible x d n hn).X q ⟶ complexCoeff) (ha : (AD06.relativeAdmissible x d n hn).d (q+1) q ≫ a = 0) :
    (AD06.relativeComplexCohomologyIso x d n hn raw q).inv.hom
      (cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.relativeAdmissible x d n hn)) q a ha) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)) q
        (relativeOrdinaryRepresentative x d n hn raw complexCoeff q a)
        (relativeOrdinaryRepresentative_closed x d n hn raw complexCoeff q a ha) := by
  letI := AD06.relative_quasiIso x d n hn raw
  exact coefficientCohomologyIsoFromSplitCone_inverse_class (AD06.relativeMap x d n hn) complexCoeff ℂ q a ha

theorem relative_pullback_closed (E : ModuleCat ℚ) (q : ℕ)
    (b : (AD06.relativeOrdinary x d n hn).X q ⟶ E) (hb : (AD06.relativeOrdinary x d n hn).d (q+1) q ≫ b = 0) :
    (AD06.relativeAdmissible x d n hn).d (q+1) q ≫ ((AD06.relativeMap x d n hn).f q ≫ b) = 0 := by
  rw [←Category.assoc, ←(AD06.relativeMap x d n hn).comm (q+1) q, Category.assoc, hb, comp_zero]

theorem relative_direct_class (E : ModuleCat ℚ) (q : ℕ)
    (b : (AD06.relativeOrdinary x d n hn).X q ⟶ E) (hb : (AD06.relativeOrdinary x d n hn).d (q+1) q ≫ b = 0) :
    (AD06.relativeCohomologyIso x d n hn raw E q).hom.hom
      (cochainClass (dualComplex (AD06.relativeOrdinary x d n hn) E) q b hb) =
      cochainClass (dualComplex (AD06.relativeAdmissible x d n hn) E) q ((AD06.relativeMap x d n hn).f q ≫ b)
        (relative_pullback_closed x d n hn E q b hb) :=
  cochainClass_natural (dualMap (AD06.relativeMap x d n hn) E) q b hb

/-- The exact difference is the displayed original differential of a cone homotopy. -/
theorem relative_inverse_coboundary (E : ModuleCat ℚ) (q : ℕ)
    (a : (AD06.relativeAdmissible x d n hn).X (q+1) ⟶ E) (ha : (AD06.relativeAdmissible x d n hn).d (q+2) (q+1) ≫ a = 0) :
    a - (AD06.relativeMap x d n hn).f (q+1) ≫ relativeOrdinaryRepresentative x d n hn raw E (q+1) a =
      (AD06.relativeAdmissible x d n hn).d (q+1) q ≫ ((AD06.relativeChainEquivalence x d n hn raw).homotopyHomInvId.symm.hom q (q+1) ≫ a) := by
  letI := AD06.relative_quasiIso x d n hn raw
  exact inverseCochainFromSplitCone_coboundary (AD06.relativeMap x d n hn) E q a ha

theorem relative_ordinary_coboundary (E : ModuleCat ℚ) (q : ℕ)
    (b : (AD06.relativeOrdinary x d n hn).X (q+1) ⟶ E) (hb : (AD06.relativeOrdinary x d n hn).d (q+2) (q+1) ≫ b = 0) :
    b - relativeOrdinaryRepresentative x d n hn raw E (q+1) ((AD06.relativeMap x d n hn).f (q+1) ≫ b) =
      (AD06.relativeOrdinary x d n hn).d (q+1) q ≫ ((AD06.relativeChainEquivalence x d n hn raw).homotopyInvHomId.symm.hom q (q+1) ≫ b) := by
  letI := AD06.relative_quasiIso x d n hn raw
  exact pullback_inverseCochainFromSplitCone_coboundary (AD06.relativeMap x d n hn) E q b hb

theorem relative_inverse_zero (E : ModuleCat ℚ)
    (a : (AD06.relativeAdmissible x d n hn).X 0 ⟶ E) (ha : (AD06.relativeAdmissible x d n hn).d 1 0 ≫ a = 0) :
    a = (AD06.relativeMap x d n hn).f 0 ≫ relativeOrdinaryRepresentative x d n hn raw E 0 a := by
  letI := AD06.relative_quasiIso x d n hn raw
  exact inverseCochainFromSplitCone_zero (AD06.relativeMap x d n hn) E a ha

theorem relative_ordinary_zero (E : ModuleCat ℚ)
    (b : (AD06.relativeOrdinary x d n hn).X 0 ⟶ E) (hb : (AD06.relativeOrdinary x d n hn).d 1 0 ≫ b = 0) :
    b = relativeOrdinaryRepresentative x d n hn raw E 0 ((AD06.relativeMap x d n hn).f 0 ≫ b) := by
  letI := AD06.relative_quasiIso x d n hn raw
  exact pullback_inverseCochainFromSplitCone_zero (AD06.relativeMap x d n hn) E b hb

/-- Degreewise application of an original commuting chain square. -/
theorem square_precompose {A B C D : ChainComplex (ModuleCat ℚ) ℕ}
    (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ C) (g' : C ⟶ D)
    (h : f ≫ g = f' ≫ g') (E : ModuleCat ℚ) (q : ℕ) (a : D.X q ⟶ E) :
    f.f q ≫ (g.f q ≫ a) = f'.f q ≫ (g'.f q ≫ a) := by
  have hd := congrArg (fun z : A ⟶ D => z.f q) h
  simp only [HomologicalComplex.comp_f] at hd
  rw [←Category.assoc, ←Category.assoc, hd]

/-- Both rational and complex coefficient cochains see the original quotient. -/
theorem original_quotient_precomposition (E : ModuleCat ℚ) (q : ℕ)
    (a : (AD06.relativeOrdinary x d n hn).X q ⟶ E) :
    (AD06.absoluteMap x d n hn).f q ≫
      (((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff).f q ≫ a) =
      ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f q ≫
        ((AD06.relativeMap x d n hn).f q ≫ a) :=
  square_precompose _ _ _ _ (AD06.original_quotient x d n hn) E q a

variable (s : Finset (P023DR04Labels.Label x d n hn raw))
local notation "W₀" => W x d n hn raw s

/-- The new global inverse is consumed on the literal original W cell. -/
theorem actual_relative_inverse_on_W (E : ModuleCat ℚ) (q : ℕ)
    (a : (AD06.relativeAdmissible x d n hn).X q ⟶ E) :
    (SSetPair.chainComplexMap (P023LocalIntegration.originalIntoCap x d n hn W₀) rationalCoeff).f q ≫
      ((AD06.relativeMap x d n hn).f q ≫ relativeOrdinaryRepresentative x d n hn raw E q a) =
    (SSetPair.chainComplexMap (P023LocalIntegration.originalAdmissibleInclusion x d n hn W₀) rationalCoeff).f q ≫
      ((SSetPair.chainComplexMap (P023LocalIntegration.originalIntoCapOrdinary x d n hn W₀) rationalCoeff).f q ≫
        relativeOrdinaryRepresentative x d n hn raw E q a) :=
  square_precompose _ _ _ _ (P023LocalIntegration.originalIntoCap_comparison x d n hn W₀)
    E q (relativeOrdinaryRepresentative x d n hn raw E q a)

theorem actual_absolute_square_on_W :
    SSet.chainComplexMap (P023LocalIntegration.originalIntoCap x d n hn W₀).right rationalCoeff ≫
      AD06.absoluteMap x d n hn =
    SSet.chainComplexMap (P023LocalIntegration.originalAdmissibleInclusion x d n hn W₀).right rationalCoeff ≫
      SSet.chainComplexMap (P023LocalIntegration.originalIntoCapOrdinary x d n hn W₀).right rationalCoeff := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  have h := congrArg (fun z : P023LocalIntegration.originalPair x d n hn W₀ ⟶
      TopPair.toSSetPair.obj (filledBoundaryPair x d n hn) => z.right)
    (P023LocalIntegration.originalIntoCap_inclusion x d n hn W₀)
  change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
  rw [←F.map_comp, ←F.map_comp]
  exact congrArg F.map h

theorem actual_absolute_inverse_on_W (E : ModuleCat ℚ) (q : ℕ)
    (a : (AD06.absoluteAdmissible x d n hn).X q ⟶ E) :
    (SSet.chainComplexMap (P023LocalIntegration.originalIntoCap x d n hn W₀).right rationalCoeff).f q ≫
      ((AD06.absoluteMap x d n hn).f q ≫ absoluteOrdinaryRepresentative x d n hn raw E q a) =
    (SSet.chainComplexMap (P023LocalIntegration.originalAdmissibleInclusion x d n hn W₀).right rationalCoeff).f q ≫
      ((SSet.chainComplexMap (P023LocalIntegration.originalIntoCapOrdinary x d n hn W₀).right rationalCoeff).f q ≫
        absoluteOrdinaryRepresentative x d n hn raw E q a) :=
  square_precompose _ _ _ _ (actual_absolute_square_on_W x d n hn raw s)
    E q (absoluteOrdinaryRepresentative x d n hn raw E q a)

variable (t : Finset (P023DR04Labels.Label x d n hn raw)) (hst : s ⊆ t)
local notation "V₀" => W x d n hn raw t
local notation "hVU" => actual_W_anti x d n hn raw hst

/-- The actual ordinary inverse on W(s) obeys the original signed-cover
restriction direction W(t) → W(s), with the original comparison on each cell. -/
theorem actual_relative_inverse_restriction (E : ModuleCat ℚ) (q : ℕ)
    (a : (AD06.relativeAdmissible x d n hn).X q ⟶ E) :
    (SSetPair.chainComplexMap (P023LocalIntegration.originalRestriction x d n hn W₀ V₀ hVU) rationalCoeff).f q ≫
      ((SSetPair.chainComplexMap (P023LocalIntegration.originalAdmissibleInclusion x d n hn W₀) rationalCoeff).f q ≫
        ((SSetPair.chainComplexMap (P023LocalIntegration.originalIntoCapOrdinary x d n hn W₀) rationalCoeff).f q ≫
          relativeOrdinaryRepresentative x d n hn raw E q a)) =
    (SSetPair.chainComplexMap (P023LocalIntegration.originalAdmissibleInclusion x d n hn V₀) rationalCoeff).f q ≫
      ((SSetPair.chainComplexMap (P023LocalIntegration.originalRestrictionOrdinary x d n hn W₀ V₀ hVU) rationalCoeff).f q ≫
        ((SSetPair.chainComplexMap (P023LocalIntegration.originalIntoCapOrdinary x d n hn W₀) rationalCoeff).f q ≫
          relativeOrdinaryRepresentative x d n hn raw E q a)) :=
  square_precompose _ _ _ _ (P023LocalIntegration.originalRestriction_comparison x d n hn W₀ V₀ hVU)
    E q ((SSetPair.chainComplexMap (P023LocalIntegration.originalIntoCapOrdinary x d n hn W₀) rationalCoeff).f q ≫
      relativeOrdinaryRepresentative x d n hn raw E q a)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022DR04
