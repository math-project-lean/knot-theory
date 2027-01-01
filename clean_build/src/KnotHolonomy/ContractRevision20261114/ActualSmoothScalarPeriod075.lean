import KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPhaseBridge075
import KnotHolonomy.ContractRevision20261114.ScalarRealPeriodQuotient075

/-!
The SAME original S boundary supplies a REAL continuous-path transport and
its fundamental-group homomorphism. Smoothness is internally read from S;
hAb supplies closedness. No desired potential, weak eta, cover certificate
or connected-overlap datum is a new SOURCE premise. This is the complement
boundary manifold, not a full-filled cap or an axis extension. The real
integral comparison, outgoing meridian dictionary retaining late hR, and
comparison with the legacy zero-eta representation are SEPARATE bridges.
SOURCE_ONLY/UNBUILT until matching parent kernel/axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold unitInterval

namespace KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open ActualSmoothBoundaryPhaseAtlas075 ActualSmoothScalarPhaseBridge075
open ScalarPathSubdivision075 ScalarPathValue075 ScalarPathConcatenation075
open ScalarPathHomotopy075 ScalarRealPeriodQuotient075

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hAb : AbelianBoundary S) (side : Bool)

noncomputable def actualSmoothScalarPhaseFamily
    (p : Complement (ASDGeometry.endKnot (K := K) side)) : SmoothScalarPhasePatch S side p :=
  Classical.choice (smoothScalarPhasePatch_nonempty S hAb side p)

private def phaseDomain (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    Set (Complement (ASDGeometry.endKnot (K := K) side)) :=
  (actualSmoothScalarPhaseFamily S hAb side p).domain

private def phaseScalar (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    Complement (ASDGeometry.endKnot (K := K) side) → ℝ :=
  (actualSmoothScalarPhaseFamily S hAb side p).phase

private theorem phaseDomain_open (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    IsOpen (phaseDomain S hAb side p) :=
  (actualSmoothScalarPhaseFamily S hAb side p).domain_isOpen

private theorem phaseDomain_cover (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    ∃ p, x ∈ phaseDomain S hAb side p :=
  ⟨x,(actualSmoothScalarPhaseFamily S hAb side x).center_mem⟩

private theorem phase_increment_compat
    (a b x y : Complement (ASDGeometry.endKnot (K := K) side))
    (hxy : JoinedIn (phaseDomain S hAb side a ∩ phaseDomain S hAb side b) x y) :
    phaseScalar S hAb side a y-phaseScalar S hAb side a x =
      phaseScalar S hAb side b y-phaseScalar S hAb side b x :=
  smoothScalarPhasePatch_increment_eq_of_joinedIn S side
    (actualSmoothScalarPhaseFamily S hAb side a) (actualSmoothScalarPhaseFamily S hAb side b) hxy

noncomputable def actualSmoothScalarPathValue
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (p : Path x y) : ℝ :=
  scalarPathValue (phaseDomain S hAb side) (phaseDomain_open S hAb side)
    (phaseDomain_cover S hAb side) (phaseScalar S hAb side) (phase_increment_compat S hAb side)
    p p.continuous

/-- Any actual phase-adapted partition computes the selected real value. -/
theorem actualSmoothScalarPathValue_eq_sum
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (p : Path x y)
    (t : ℕ → unitInterval) (ht0 : t 0 = 0) (ht : Monotone t)
    (N : ℕ) (htN : t N = 1)
    (chart : ℕ → Complement (ASDGeometry.endKnot (K := K) side))
    (hchart : ∀ i < N, MapsTo p (Icc (t i) (t (i+1)))
      (actualSmoothScalarPhaseFamily S hAb side (chart i)).domain) :
    actualSmoothScalarPathValue S hAb side p =
      scalarSubdivisionSum p t chart
        (fun a => (actualSmoothScalarPhaseFamily S hAb side a).phase) N :=
  scalarPathValue_eq_sum (phaseDomain S hAb side) (phaseDomain_open S hAb side)
    (phaseDomain_cover S hAb side) (phaseScalar S hAb side) (phase_increment_compat S hAb side)
    p p.continuous t ht0 ht N htN chart hchart

theorem actualSmoothScalarPathValue_trans
    {x y z : Complement (ASDGeometry.endKnot (K := K) side)} (p : Path x y) (q : Path y z) :
    actualSmoothScalarPathValue S hAb side (p.trans q) =
      actualSmoothScalarPathValue S hAb side p+actualSmoothScalarPathValue S hAb side q :=
  scalarPathValue_trans (phaseDomain S hAb side) (phaseDomain_open S hAb side)
    (phaseDomain_cover S hAb side) (phaseScalar S hAb side) (phase_increment_compat S hAb side) p q

theorem actualSmoothScalarPathValue_symm
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (p : Path x y) :
    actualSmoothScalarPathValue S hAb side p.symm = -actualSmoothScalarPathValue S hAb side p :=
  scalarPathValue_symm (phaseDomain S hAb side) (phaseDomain_open S hAb side)
    (phaseDomain_cover S hAb side) (phaseScalar S hAb side) (phase_increment_compat S hAb side) p

theorem actualSmoothScalarPathValue_homotopy
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (p q : Path x y) (H : Path.Homotopy p q) :
    actualSmoothScalarPathValue S hAb side p = actualSmoothScalarPathValue S hAb side q :=
  scalarPathValue_homotopy (phaseDomain S hAb side) (phaseDomain_open S hAb side)
    (phaseDomain_cover S hAb side) (phaseScalar S hAb side) (phase_increment_compat S hAb side) p q H

noncomputable def actualSmoothScalarPeriodHom
    (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) x →* Multiplicative ℝ :=
  scalarPeriodHom (phaseDomain S hAb side) (phaseDomain_open S hAb side)
    (phaseDomain_cover S hAb side) (phaseScalar S hAb side) (phase_increment_compat S hAb side) x

/-- This reads back the real value, not an exponential or legacy action. -/
theorem actualSmoothScalarPeriodHom_path
    (x : Complement (ASDGeometry.endKnot (K := K) side)) (p : Path x x) :
    Multiplicative.toAdd (actualSmoothScalarPeriodHom S hAb side x
      (FundamentalGroup.fromPath ⟦p⟧)) = actualSmoothScalarPathValue S hAb side p := rfl

/-- Every genuine basepoint transport preserves the SAME S real character.
This is not yet its meridian/line-integral/legacy-object comparison. -/
theorem actualSmoothScalarPeriodHom_basepoint
    {x y : Complement (ASDGeometry.endKnot (K := K) side)}
    (p : Path x y) (g : FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) x) :
    actualSmoothScalarPeriodHom S hAb side y (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) =
      actualSmoothScalarPeriodHom S hAb side x g :=
  scalarPeriodHom_basepoint (phaseDomain S hAb side) (phaseDomain_open S hAb side)
    (phaseDomain_cover S hAb side) (phaseScalar S hAb side) (phase_increment_compat S hAb side) p g

end KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
end
