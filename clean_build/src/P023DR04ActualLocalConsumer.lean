import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DR03
import P023DR04SelectionReadback

universe uRaw36

/-!
The actual DR04 local receiver on the unchanged native GC10 labels and W(s).
This module imports the canonical DR03 module and calls actualDR03Data.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023DR04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01 SC01 DR01 SC20Actual SC22
open P023LocalCochains P023OriginalLocalIntegration
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02ActualDR01LocalSupplier
attribute [local irreducible] rawSelected

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "F" => SC01.Filled x d n
local notation "P" => rawSelected x d n hn raw
local notation "DI" => range (actualInteriorInclusion x d n hn)

local instance (V : TopologicalSpace.Opens F) :
    ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens F) :
    ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens F) :
    ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens F) :
    ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance

abbrev AbsoluteOutput (V : TopologicalSpace.Opens F) (A : P023Actual.AbsoluteData x d n hn V) :=
  P023Results.AbsoluteResults x d n hn V (A).point (A).map (A).formData
    (openFace x d n hn V) (A).homotopy (A).faceLaw

def castAbsolute {U V : TopologicalSpace.Opens F} (h : U = V)
    (A : P023Actual.AbsoluteData x d n hn U) : P023Actual.AbsoluteData x d n hn V :=
  Eq.ndrec (motive := fun Z => P023Actual.AbsoluteData x d n hn Z) A h

theorem castAbsolute_results {U V : TopologicalSpace.Opens F} (h : U = V)
    (A : P023Actual.AbsoluteData x d n hn U) (R : AbsoluteOutput x d n hn U A) :
    AbsoluteOutput x d n hn V (castAbsolute x d n hn h A) := by
  cases h
  exact R

def castBoundary {U V : TopologicalSpace.Opens F} (h : U = V)
    (L : ActualLocalDR01Data x d n hn U) : ActualLocalDR01Data x d n hn V :=
  Eq.ndrec (motive := fun Z => ActualLocalDR01Data x d n hn Z) L h

theorem castBoundary_results {U V : TopologicalSpace.Opens F} (h : U = V)
    (L : ActualLocalDR01Data x d n hn U) (R : P023Results.BoundaryResults x d n hn U L) :
    P023Results.BoundaryResults x d n hn V (castBoundary x d n hn h L) := by
  cases h
  exact R

variable (s : Finset (P023DR04Labels.Label x d n hn raw)) (hs : s.Nonempty)
variable (hW : Nonempty (W x d n hn raw s))

/-- Transport only along the native equality of actual opens. This preserves
the entire selected point, homotopy and actual integral together. -/
def absoluteOnW : P023Actual.AbsoluteData x d n hn (W x d n hn raw s) :=
  castAbsolute x d n hn (U := P023Actual.openAt x d n hn raw (geometricCenters x d n hn raw s)
      (centers_in_DR01_cover x d n hn raw s)) (V := W x d n hn raw s) (W_readback x d n hn raw s)
    (P023Actual.actualAbsolute x d n hn raw (geometricCenters x d n hn raw s)
      (centers_nonempty x d n hn raw s hs) (centers_in_DR01_cover x d n hn raw s)
      (qualifying_intersection_of_centers_subset x d n hn raw s
        (centers_in_DR01_cover x d n hn raw s) hW))

/-- Actual invocation of the full DR03 producer on the original DR04 cell. -/
theorem absoluteOnW_results :
    AbsoluteOutput x d n hn (W x d n hn raw s) (absoluteOnW x d n hn raw s hs hW) :=
  castAbsolute_results x d n hn (U := P023Actual.openAt x d n hn raw (geometricCenters x d n hn raw s)
      (centers_in_DR01_cover x d n hn raw s)) (V := W x d n hn raw s) (W_readback x d n hn raw s) _
    ((actualDR03Data x d n hn raw).absolute (geometricCenters x d n hn raw s)
      (centers_nonempty x d n hn raw s hs) (centers_in_DR01_cover x d n hn raw s)
      (qualifying_intersection_of_centers_subset x d n hn raw s
        (centers_in_DR01_cover x d n hn raw s) hW))

variable (hb : ∀ (i : P023DR04Labels.Label x d n hn raw), i ∈ s →
  (((rawSelected x d n hn raw).partition.index i).val).val ∉
    Set.range (actualInteriorInclusion x d n hn))

def boundaryOnW : ActualLocalDR01Data x d n hn (W x d n hn raw s) :=
  castBoundary x d n hn (U := LocalOpen x d n hn raw s) (V := W x d n hn raw s)
    (localOpen_eq_W x d n hn raw s)
    (selectedLocal x d n hn raw s hs hb hW)

/-- Actual boundary call uses the native selectedLocal, so b/H/Krel remain
the original ones, not a new existential contraction. -/
theorem boundaryOnW_results :
    P023Results.BoundaryResults x d n hn (W x d n hn raw s)
      (boundaryOnW x d n hn raw s hs hW hb) :=
  castBoundary_results x d n hn (U := LocalOpen x d n hn raw s) (V := W x d n hn raw s)
    (localOpen_eq_W x d n hn raw s) _
    ((actualDR03Data x d n hn raw).boundary (geometricCenters x d n hn raw s)
      (centers_nonempty x d n hn raw s hs) (centers_in_DR01_cover x d n hn raw s)
      (qualifying_intersection_of_centers_subset x d n hn raw s
        (centers_in_DR01_cover x d n hn raw s) hW)
      (qualifying_boundary x d n hn raw s hb))

theorem boundary_Krel_readback (k : ℕ) :
    (boundaryOnW x d n hn raw s hs hW hb).Krel k =
      KrelOnW x d n hn raw s hs hb hW k := rfl

local notation "U" => W x d n hn raw s
local notation "A" => absoluteOnW x d n hn raw s hs hW

/-- SC01's constant, its actual SC22 value and the ordinary generator
share exactly the retained point and the original unit rational chain. -/
theorem actual_zero_comparison (c : ℂ) :
    (absolute x d n hn U 0 (localConstantZeroForm x d n hn U c)).hom
      (admissibleUnit0 x d n hn (inclusion x d n U) (A).point) = c ∧
    ((P013Local.absoluteInclusion x d n hn (inclusion x d n U)).f 0).hom
      (admissibleUnit0 x d n hn (inclusion x d n U) (A).point) = ordinaryUnit0 (A).point :=
  ⟨(absoluteOnW_results x d n hn raw s hs hW).constant_coefficient c,
    (absoluteOnW_results x d n hn raw s hs hW).same_unit_comparison⟩

theorem actual_closed_zero_comparison (f : localForms x d n hn U 0)
    (hf : localD x d n hn U 0 f = 0) (a : Cochain (ordinarySimplicial U) 0)
    (ha : cochainD (ordinarySimplicial U) 0 a = 0)
    (hc : a.hom (ordinaryUnit0 (A).point) = f.val (A).point (fun i => Fin.elim0 i)) :
    (P013Local.absoluteInclusion x d n hn (inclusion x d n U)).f 0 ≫ a =
      absolute x d n hn U 0 f :=
  (absoluteOnW_results x d n hn raw s hs hW).ordinary_integration f hf a ha hc

include hs hW in
theorem actual_H0_comparison :
    Function.Bijective (P023Results.integrationH0 x d n hn U) ∧
    Function.Bijective (P023Results.ordinaryComparisonH0 x d n hn U) :=
  ⟨(absoluteOnW_results x d n hn raw s hs hW).integration_H0_bijective,
    (absoluteOnW_results x d n hn raw s hs hW).comparison_H0_bijective⟩

include hs hW in
/-- A genuinely interior partition member gives the empty original face;
the receiver does not classify every nonempty cell as a boundary cell. -/
theorem actual_interior_face (i : P023DR04Labels.Label x d n hn raw) (hi : i ∈ s)
    (hint : (((P).partition.index i).val).val ∈ DI) : openFace x d n hn U = ∅ := by
  have h := (actualDR03Data x d n hn raw).interior_face
    (geometricCenters x d n hn raw s) (centers_nonempty x d n hn raw s hs)
    (centers_in_DR01_cover x d n hn raw s)
    (qualifying_intersection_of_centers_subset x d n hn raw s
      (centers_in_DR01_cover x d n hn raw s) hW)
    (P023DR04Labels.interior_center x d n hn raw s i hi hint)
  exact Eq.mp (congrArg
    (fun Z : TopologicalSpace.Opens F => openFace x d n hn Z = ∅)
    (W_readback x d n hn raw s)) h

theorem actual_interior_relative_constant
    (i : P023DR04Labels.Label x d n hn raw) (hi : i ∈ s)
    (hint : (((P).partition.index i).val).val ∈ DI) (c : ℂ) :
    let hEmpty := actual_interior_face x d n hn raw s hs hW i hi hint
    (relative x d n hn U 0 ((interiorFormEquiv x d n hn U hEmpty 0).symm
      (localConstantZeroForm x d n hn U c))).hom
      (((pair x d n hn U).chainComplexπ rationalCoeff).f 0 |>.hom
        (admissibleUnit0 x d n hn (inclusion x d n U) (A).point)) = c := by
  dsimp only
  exact (actualDR03Data x d n hn raw).integration.interior_constant U
    (actual_interior_face x d n hn raw s hs hW i hi hint) c (A).point

/-- The displayed primitive is the actual selected homotopy integral. -/
theorem actual_positive_primitive (k : ℕ) (a : localForms x d n hn U (k+1))
    (ha : localD x d n hn U (k+1) a = 0) :
    localD x d n hn U k ((A).formData.K k a) = a ∧
    cochainD (species x d n hn U) k (absolute x d n hn U k ((A).formData.K k a)) =
      absolute x d n hn U (k+1) a :=
  (absoluteOnW_results x d n hn raw s hs hW).integral_primitive k a ha

include hs hW in
theorem actual_positive_exact (k : ℕ) :
    (∀ a : localForms x d n hn U (k+1), localD x d n hn U (k+1) a = 0 →
      ∃ eta, localD x d n hn U k eta = a) ∧
    (∀ a : Cochain (ordinarySimplicial U) (k+1), cochainD (ordinarySimplicial U) (k+1) a = 0 →
      ∃ eta, cochainD (ordinarySimplicial U) k eta = a) ∧
    (∀ a : Cochain (species x d n hn U) (k+1), cochainD (species x d n hn U) (k+1) a = 0 →
      ∃ eta, cochainD (species x d n hn U) k eta = a) :=
  (absoluteOnW_results x d n hn raw s hs hW).positive_exact k

/-- The relative primitive is exactly the original native DR04 supplier's
KrelOnW; its actual SC22 image is the displayed cochain primitive. -/
theorem actual_boundary_primitive (k : ℕ) (a : localRelative x d n hn U (k+1))
    (ha : localRelativeD x d n hn U (k+1) a = 0) :
    localRelativeD x d n hn U k (KrelOnW x d n hn raw s hs hb hW k a) = a ∧
    relativeCochainD (pair x d n hn U) k
      (relative x d n hn U k (KrelOnW x d n hn raw s hs hb hW k a)) =
      relative x d n hn U (k+1) a := by
  simpa only [boundary_Krel_readback] using
    (boundaryOnW_results x d n hn raw s hs hW hb).integral_primitive k a ha

include hs hW hb in
theorem actual_boundary_zero :
    (∀ a : localRelative x d n hn U 0, localRelativeD x d n hn U 0 a = 0 → a = 0) ∧
    (∀ a : RelativeCochain (P013Local.ordinarySSetPair (openFace x d n hn U)) 0,
      relativeCochainD (P013Local.ordinarySSetPair (openFace x d n hn U)) 0 a = 0 → a = 0) ∧
    (∀ a : RelativeCochain (pair x d n hn U) 0,
      relativeCochainD (pair x d n hn U) 0 a = 0 → a = 0) :=
  (boundaryOnW_results x d n hn raw s hs hW hb).closed_zero

include hs hW hb in
theorem actual_boundary_positive_exact (k : ℕ) :
    (∀ a : localRelative x d n hn U (k+1),
      localRelativeD x d n hn U (k+1) a = 0 →
      ∃ eta, localRelativeD x d n hn U k eta = a) ∧
    (∀ a : RelativeCochain (P013Local.ordinarySSetPair (openFace x d n hn U)) (k+1),
      relativeCochainD (P013Local.ordinarySSetPair (openFace x d n hn U)) (k+1) a = 0 →
      ∃ eta, relativeCochainD (P013Local.ordinarySSetPair (openFace x d n hn U)) k eta = a) ∧
    (∀ a : RelativeCochain (pair x d n hn U) (k+1),
      relativeCochainD (pair x d n hn U) (k+1) a = 0 →
      ∃ eta, relativeCochainD (pair x d n hn U) k eta = a) :=
  (boundaryOnW_results x d n hn raw s hs hW hb).positive_exact k

theorem actual_relative_quotient (k : ℕ) (a : localRelative x d n hn U k) :
    relativeForget (pair x d n hn U) k (relative x d n hn U k a) =
      absolute x d n hn U k a.val :=
  (actualDR03Data x d n hn raw).integration.quotient_descent U k a

variable (t : Finset (P023DR04Labels.Label x d n hn raw)) (hst : s ⊆ t)
local notation "V" => W x d n hn raw t
local notation "hVU" => DR02RelativeWeightRestriction.actual_W_anti x d n hn raw hst

/-- The real overlap direction W(t)→W(s), with the original form and
admissible cochain restrictions. -/
theorem actual_restriction (k : ℕ) (a : localForms x d n hn U k) :
    cochainPullback (restrictionPair x d n hn U V hVU).right k (absolute x d n hn U k a) =
      absolute x d n hn V k (P023Forms.restriction x d n hn U V hVU k a) :=
  (actualDR03Data x d n hn raw).integration.restriction_absolute U V hVU k a

theorem actual_relative_restriction (k : ℕ) (a : localRelative x d n hn U k) :
    (SSetPair.chainComplexMap (restrictionPair x d n hn U V hVU) rationalCoeff).f k ≫
      relative x d n hn U k a =
      relative x d n hn V k (P023Forms.relativeRestriction x d n hn U V hVU k a) :=
  (actualDR03Data x d n hn raw).integration.restriction_relative U V hVU k a

theorem actual_restriction_quotient :
    SSet.chainComplexMap (restrictionPair x d n hn U V hVU).right rationalCoeff ≫
      (pair x d n hn U).chainComplexπ rationalCoeff =
      (pair x d n hn V).chainComplexπ rationalCoeff ≫
        SSetPair.chainComplexMap (restrictionPair x d n hn U V hVU) rationalCoeff :=
  (actualDR03Data x d n hn raw).integration.restriction_quotient U V hVU

theorem actual_restriction_comparison :
    SSetPair.chainComplexMap (restrictionPair x d n hn U V hVU) rationalCoeff ≫
      SSetPair.chainComplexMap (admissibleInclusion x d n hn U) rationalCoeff =
      SSetPair.chainComplexMap (admissibleInclusion x d n hn V) rationalCoeff ≫
        SSetPair.chainComplexMap (ordinaryRestrictionPair x d n hn U V hVU) rationalCoeff :=
  (actualDR03Data x d n hn raw).integration.restriction_comparison U V hVU

theorem actual_coefficient_restriction (ht : t.Nonempty) (hWt : Nonempty V)
    (f : localForms x d n hn U 0) (hf : localD x d n hn U 0 f = 0) :
    (P023Forms.restriction x d n hn U V hVU 0 f).val
      (absoluteOnW x d n hn raw t ht hWt).point (fun i => Fin.elim0 i) =
        f.val (A).point (fun i => Fin.elim0 i) :=
  (absoluteOnW_results x d n hn raw s hs hW).form_coefficient_restriction V hVU
    (absoluteOnW x d n hn raw t ht hWt).point f hf

theorem actual_ordinary_coefficient_restriction (ht : t.Nonempty) (hWt : Nonempty V)
    (a : Cochain (ordinarySimplicial U) 0) (ha : cochainD (ordinarySimplicial U) 0 a = 0) :
    (cochainPullback (ordinaryRestrictionPair x d n hn U V hVU).right 0 a).hom
      (ordinaryUnit0 (absoluteOnW x d n hn raw t ht hWt).point) = a.hom (ordinaryUnit0 (A).point) :=
  (absoluteOnW_results x d n hn raw s hs hW).ordinary_coefficient_restriction V hVU
    (absoluteOnW x d n hn raw t ht hWt).point a ha

theorem actual_admissible_coefficient_restriction (ht : t.Nonempty) (hWt : Nonempty V)
    (a : Cochain (species x d n hn U) 0) (ha : cochainD (species x d n hn U) 0 a = 0) :
    (cochainPullback (restrictionPair x d n hn U V hVU).right 0 a).hom
      (admissibleUnit0 x d n hn (inclusion x d n V) (absoluteOnW x d n hn raw t ht hWt).point) =
        a.hom (admissibleUnit0 x d n hn (inclusion x d n U) (A).point) :=
  (absoluteOnW_results x d n hn raw s hs hW).admissible_coefficient_restriction V hVU
    (absoluteOnW x d n hn raw t ht hWt).point a ha

#print axioms absoluteOnW_results
#print axioms boundaryOnW_results
#print axioms boundary_Krel_readback
#print axioms actual_zero_comparison
#print axioms actual_closed_zero_comparison
#print axioms actual_H0_comparison
#print axioms actual_interior_face
#print axioms actual_interior_relative_constant
#print axioms actual_positive_primitive
#print axioms actual_positive_exact
#print axioms actual_boundary_primitive
#print axioms actual_boundary_zero
#print axioms actual_boundary_positive_exact
#print axioms actual_relative_quotient
#print axioms actual_restriction
#print axioms actual_relative_restriction
#print axioms actual_restriction_quotient
#print axioms actual_restriction_comparison
#print axioms actual_coefficient_restriction
#print axioms actual_ordinary_coefficient_restriction
#print axioms actual_admissible_coefficient_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023DR04
