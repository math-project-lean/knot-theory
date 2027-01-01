import P023LocalResults
import P023OriginalLocalIntegrationInteriorCochains

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Results
open SC20Actual SC22 P023LocalCochains P023OriginalLocalIntegration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- The complete local SC22 port on the unchanged actual SC01 forms and
original P013/SC20 preimage species. The linear maps are fixed accessors below;
all fields state their proved behavior on actual generators and original maps. -/
structure IntegrationResults : Prop where
  absolute_linear : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ)
    (a b : DR01.localForms x d n hn V k) (r : ℚ),
    absolute x d n hn V k (a+b) = absolute x d n hn V k a + absolute x d n hn V k b ∧
    absolute x d n hn V k (r • a) = r • absolute x d n hn V k a
  relative_linear : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ)
    (a b : DR01.localRelative x d n hn V k) (r : ℚ),
    relative x d n hn V k (a+b) = relative x d n hn V k a + relative x d n hn V k b ∧
    relative x d n hn V k (r • a) = r • relative x d n hn V k a
  absolute_generator : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ)
    (a : DR01.localForms x d n hn V k) (s : (species x d n hn V) _⦋k⦌),
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (absolute x d n hn V k a).hom
      (((species x d n hn V).ιChainComplex (R := rationalCoeff) s).hom (ULift.up (1 : ℚ))) =
      P023LocalIntegration.simplexIntegral V k s.val
        (P023LocalIntegration.originalSmoothWitness x d n hn V k s) a
  relative_generator : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ)
    (a : DR01.localRelative x d n hn V k) (s : (species x d n hn V) _⦋k⦌),
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (relative x d n hn V k a).hom
      (((pair x d n hn V).chainComplexπ rationalCoeff).f k |>.hom
        (((species x d n hn V).ιChainComplex (R := rationalCoeff) s).hom (ULift.up (1 : ℚ)))) =
      P023LocalIntegration.simplexIntegral V k s.val
        (P023LocalIntegration.originalSmoothWitness x d n hn V k s) a.val
  signed_faces : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ)
    (s : (species x d n hn V) _⦋k+1⦌) (a : DR01.localForms x d n hn V k),
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    P023LocalIntegration.simplexIntegral V (k+1) s.val
      (P023LocalIntegration.originalSmoothWitness x d n hn V (k+1) s)
      (DR01.localD x d n hn V k a) =
    ∑ i : Fin (k+2), IF03.faceSign i.val •
      P023LocalIntegration.simplexIntegral V k (((species x d n hn V).δ i s).val)
        (P023LocalIntegration.originalSmoothWitness x d n hn V k ((species x d n hn V).δ i s)) a
  absolute_stokes : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ)
    (a : DR01.localForms x d n hn V k),
    cochainD (species x d n hn V) k (absolute x d n hn V k a) =
      absolute x d n hn V (k+1) (DR01.localD x d n hn V k a)
  relative_stokes : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ)
    (a : DR01.localRelative x d n hn V k),
    relativeCochainD (pair x d n hn V) k (relative x d n hn V k a) =
      relative x d n hn V (k+1) (DR01.localRelativeD x d n hn V k a)
  boundary_zero : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ)
    (a : DR01.localRelative x d n hn V k),
    (SSet.chainComplexMap (pair x d n hn V).hom rationalCoeff).f k ≫
      absolute x d n hn V k a.val = 0
  quotient_descent : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ)
    (a : DR01.localRelative x d n hn V k),
    relativeForget (pair x d n hn V) k (relative x d n hn V k a) = absolute x d n hn V k a.val
  zero_value : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n))
    (f : DR01.localForms x d n hn V 0) (p : V),
    (absolute x d n hn V 0 f).hom (admissibleUnit0 x d n hn (inclusion x d n V) p) =
      f.val p (fun i => Fin.elim0 i)
  constant_value : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)) (c : ℂ) (p : V),
    (absolute x d n hn V 0 (DR01.localConstantZeroForm x d n hn V c)).hom
      (admissibleUnit0 x d n hn (inclusion x d n V) p) = c
  unit_comparison : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)) (p : V),
    ((P013Local.absoluteInclusion x d n hn (inclusion x d n V)).f 0).hom
      (admissibleUnit0 x d n hn (inclusion x d n V) p) = ordinaryUnit0 p
  global_absolute : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ)
    (a : SC01.OmegaF x d n hn k),
    cochainPullback (intoCapPair x d n hn V).right k ((actualSC22Data x d n hn).absolute k a) =
      absolute x d n hn V k (DR01.restrictFilled x d n hn V k a)
  global_relative : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ)
    (a : SC01.Erel x d n hn k),
    (SSetPair.chainComplexMap (intoCapPair x d n hn V) rationalCoeff).f k ≫
      ((actualSC22Data x d n hn).relative k a) =
      relative x d n hn V k (DR01.restrictRelative x d n hn V k a)
  restriction_absolute : ∀ (U V : TopologicalSpace.Opens (SC01.Filled x d n)) (h : V ≤ U)
    (k : ℕ) (a : DR01.localForms x d n hn U k),
    cochainPullback (restrictionPair x d n hn U V h).right k (absolute x d n hn U k a) =
      absolute x d n hn V k (P023Forms.restriction x d n hn U V h k a)
  restriction_relative : ∀ (U V : TopologicalSpace.Opens (SC01.Filled x d n)) (h : V ≤ U)
    (k : ℕ) (a : DR01.localRelative x d n hn U k),
    (SSetPair.chainComplexMap (restrictionPair x d n hn U V h) rationalCoeff).f k ≫
      relative x d n hn U k a =
      relative x d n hn V k (P023Forms.relativeRestriction x d n hn U V h k a)
  restriction_quotient : ∀ (U V : TopologicalSpace.Opens (SC01.Filled x d n)) (h : V ≤ U),
    SSet.chainComplexMap (restrictionPair x d n hn U V h).right rationalCoeff ≫
      (pair x d n hn U).chainComplexπ rationalCoeff =
      (pair x d n hn V).chainComplexπ rationalCoeff ≫
        SSetPair.chainComplexMap (restrictionPair x d n hn U V h) rationalCoeff
  restriction_comparison : ∀ (U V : TopologicalSpace.Opens (SC01.Filled x d n)) (h : V ≤ U),
    SSetPair.chainComplexMap (restrictionPair x d n hn U V h) rationalCoeff ≫
      SSetPair.chainComplexMap (admissibleInclusion x d n hn U) rationalCoeff =
      SSetPair.chainComplexMap (admissibleInclusion x d n hn V) rationalCoeff ≫
        SSetPair.chainComplexMap (ordinaryRestrictionPair x d n hn U V h) rationalCoeff
  comparison_quotient : ∀ V : TopologicalSpace.Opens (SC01.Filled x d n),
    SSet.chainComplexMap (admissibleInclusion x d n hn V).right rationalCoeff ≫
      (P023LocalIntegration.originalOrdinaryPair x d n hn V).chainComplexπ rationalCoeff =
      (pair x d n hn V).chainComplexπ rationalCoeff ≫
        SSetPair.chainComplexMap (admissibleInclusion x d n hn V) rationalCoeff
  global_quotient : ∀ V : TopologicalSpace.Opens (SC01.Filled x d n),
    SSet.chainComplexMap (intoCapPair x d n hn V).right rationalCoeff ≫
      (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff =
      (pair x d n hn V).chainComplexπ rationalCoeff ≫
        SSetPair.chainComplexMap (intoCapPair x d n hn V) rationalCoeff
  global_comparison : ∀ V : TopologicalSpace.Opens (SC01.Filled x d n),
    SSetPair.chainComplexMap (intoCapPair x d n hn V) rationalCoeff ≫
      (SC20.actual.carrier x d n hn).relativeComparison =
      SSetPair.chainComplexMap (admissibleInclusion x d n hn V) rationalCoeff ≫
        SSetPair.chainComplexMap (intoCapOrdinaryPair x d n hn V) rationalCoeff
  global_original_quotient : ∀ V : TopologicalSpace.Opens (SC01.Filled x d n),
    SSet.chainComplexMap (intoCapPair x d n hn V).right rationalCoeff ≫
      SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
      (pair x d n hn V).chainComplexπ rationalCoeff ≫
        SSetPair.chainComplexMap (intoCapPair x d n hn V) rationalCoeff ≫
        (SC20.actual.carrier x d n hn).relativeComparison
  restriction_unit : ∀ (U V : TopologicalSpace.Opens (SC01.Filled x d n)) (h : V ≤ U) (p : V),
    ((SSet.chainComplexMap (restrictionPair x d n hn U V h).right rationalCoeff).f 0).hom
      (admissibleUnit0 x d n hn (inclusion x d n V) p) =
      admissibleUnit0 x d n hn (inclusion x d n U) (P023Forms.inclusion x d n U V h p)
  restriction_ordinary_unit : ∀ (U V : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : V ≤ U) (p : V),
    ((SSet.chainComplexMap (ordinaryRestrictionPair x d n hn U V h).right rationalCoeff).f 0).hom
      (ordinaryUnit0 p) = ordinaryUnit0 (P023Forms.inclusion x d n U V h p)
  restriction_relative_unit : ∀ (U V : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : V ≤ U) (p : V),
    ((SSetPair.chainComplexMap (restrictionPair x d n hn U V h) rationalCoeff).f 0).hom
      (((pair x d n hn V).chainComplexπ rationalCoeff).f 0 |>.hom
        (admissibleUnit0 x d n hn (inclusion x d n V) p)) =
      (((pair x d n hn U).chainComplexπ rationalCoeff).f 0 |>.hom
        (admissibleUnit0 x d n hn (inclusion x d n U) (P023Forms.inclusion x d n U V h p)))
  interior_trace : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)),
    openFace x d n hn V = ∅ → ∀ (k : ℕ) (a : DR01.localForms x d n hn V k),
    DR01.localTrace x d n hn V k a = 0
  interior_form_bijective : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)),
    openFace x d n hn V = ∅ → ∀ k : ℕ,
    Function.Bijective (fun a : DR01.localRelative x d n hn V k => a.val)
  interior_quotient_isIso : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)),
    openFace x d n hn V = ∅ → IsIso ((pair x d n hn V).chainComplexπ rationalCoeff)
  interior_cochain_bijective : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n)),
    openFace x d n hn V = ∅ → ∀ k : ℕ,
    Function.Bijective (relativeForget (pair x d n hn V) k)
  interior_integral : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n))
    (hEmpty : openFace x d n hn V = ∅) (k : ℕ) (a : DR01.localForms x d n hn V k),
    relative x d n hn V k ((interiorFormEquiv x d n hn V hEmpty k).symm a) =
      interiorChainInverse x d n hn V hEmpty k ≫ absolute x d n hn V k a
  interior_constant : ∀ (V : TopologicalSpace.Opens (SC01.Filled x d n))
    (hEmpty : openFace x d n hn V = ∅) (c : ℂ) (p : V),
    (relative x d n hn V 0 ((interiorFormEquiv x d n hn V hEmpty 0).symm
      (DR01.localConstantZeroForm x d n hn V c))).hom
      (((pair x d n hn V).chainComplexπ rationalCoeff).f 0 |>.hom
        (admissibleUnit0 x d n hn (inclusion x d n V) p)) = c

namespace IntegrationResults
variable {x d n hn}

/-- Fixed original SC01-to-SC20 map, rational-linear with complex values. -/
def absolute (_ : IntegrationResults x d n hn)
    (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ) :=
  P023OriginalLocalIntegration.absoluteLinear x d n hn V k

/-- The fixed original quotient-descent map, with the same coefficient direction. -/
def relative (_ : IntegrationResults x d n hn)
    (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ) :=
  P023OriginalLocalIntegration.relativeLinear x d n hn V k

theorem absolute_actual (D : IntegrationResults x d n hn)
    (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ) (a : DR01.localForms x d n hn V k) :
    D.absolute V k a = P023OriginalLocalIntegration.absolute x d n hn V k a := rfl

theorem relative_actual (D : IntegrationResults x d n hn)
    (V : TopologicalSpace.Opens (SC01.Filled x d n)) (k : ℕ) (a : DR01.localRelative x d n hn V k) :
    D.relative V k a = P023OriginalLocalIntegration.relative x d n hn V k a := rfl
end IntegrationResults

/-- Construct the full local integration port from the original parents.
There is no extra local geometry, normalization, descent or Stokes hypothesis. -/
def actualIntegrationResults : IntegrationResults x d n hn where
  absolute_linear := fun V k a b r =>
    ⟨absolute_add x d n hn V k a b,absolute_rat_smul x d n hn V k r a⟩
  relative_linear := fun V k a b r =>
    ⟨relative_add x d n hn V k a b,relative_rat_smul x d n hn V k r a⟩
  absolute_generator := P023LocalIntegration.originalAbsolute_generator x d n hn
  relative_generator := P023OriginalLocalIntegration.relative_generator x d n hn
  signed_faces := by
    intro V k s a
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    exact P023LocalIntegration.simplexIntegral_stokes V k s.val
      (P023LocalIntegration.originalSmoothWitness x d n hn V (k+1) s) a
  absolute_stokes := P023OriginalLocalIntegration.absolute_stokes x d n hn
  relative_stokes := P023OriginalLocalIntegration.relative_stokes x d n hn
  boundary_zero := P023LocalIntegration.originalAbsolute_boundary_zero x d n hn
  quotient_descent := relative_forget x d n hn
  zero_value := absolute_zero_value x d n hn
  constant_value := absolute_constant x d n hn
  unit_comparison := fun V => admissibleUnit0_forget x d n hn (inclusion x d n V)
  global_absolute := absolute_global x d n hn
  global_relative := relative_global x d n hn
  restriction_absolute := absolute_natural x d n hn
  restriction_relative := relative_natural x d n hn
  restriction_quotient := P023OriginalLocalIntegration.restriction_quotient x d n hn
  restriction_comparison := P023OriginalLocalIntegration.restriction_comparison x d n hn
  comparison_quotient := P023OriginalLocalIntegration.comparison_quotient x d n hn
  global_quotient := intoCap_quotient x d n hn
  global_comparison := intoCap_comparison x d n hn
  global_original_quotient := quotient_SC20 x d n hn
  restriction_unit := restriction_unit0 x d n hn
  restriction_ordinary_unit := P023Comparison.ordinary_restriction_unit0 x d n hn
  restriction_relative_unit := restriction_relative_unit0 x d n hn
  interior_trace := interior_trace_zero x d n hn
  interior_form_bijective := fun V hEmpty k => (interiorFormEquiv x d n hn V hEmpty k).bijective
  interior_quotient_isIso := by
    intro V hEmpty
    change IsIso (interiorChainComplexIso x d n hn V hEmpty).hom
    infer_instance
  interior_cochain_bijective := fun V hEmpty k => (interiorCochainEquiv x d n hn V hEmpty k).bijective
  interior_integral := interior_integral_inverse x d n hn
  interior_constant := interior_relative_constant x d n hn

#print axioms IntegrationResults.absolute
#print axioms IntegrationResults.relative
#print axioms actualIntegrationResults
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Results
