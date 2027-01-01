import KnotHolonomy.ContractRevision20261110.SourceActualBoundaryScalarPeriod
import KnotHolonomy.ContractRevision20261031.ActualBoundarySmoothLoopPhase

/-! The constructed real period, read back as the literal integral of
the SAME original scalar connection along its actual smooth circle.
Only the real FTC sum is extracted; no inversion of an exponential and
no integer-period ambiguity occurs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold unitInterval BigOperators

namespace KnotHolonomy.ContractRevision20261110.SourceActualBoundaryScalarPeriodReadback
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.ContractRevision20261031
open NativeLocalConeCoordinateReadout ActualBoundaryEndpointHomotopyGrid
open ActualBoundaryPathQuotient ActualBoundarySmoothLoopPhase ActualNormalMeridianScalarLimit
open SourceActualBoundaryScalarEndpoint SourceActualBoundaryScalarPeriod
open KnotHolonomy.Topology.CircleFundamentalGroup

theorem scalarSubdivision_FTC {X J : Type*}
    (gamma : ℝ → X) (ell : ℝ) (hell : 0 < ell)
    (t : ℕ → I) (ht0 : t 0 = 0) (ht : Monotone t) (N : ℕ) (htN : t N = 1)
    (chart : ℕ → J) (psi : J → X → ℝ)
    (a : ℝ → ℝ) (hint : IntervalIntegrable a volume 0 ell)
    (hderiv : ∀ i < N, ∀ x ∈ uIcc (ell*(t i : ℝ)) (ell*(t (i+1) : ℝ)),
      HasDerivAt (fun y => psi (chart i) (gamma y)) (a x) x) :
    (∑ i ∈ Finset.range N,
      (psi (chart i) (gamma (ell*(t (i+1) : ℝ))) -
       psi (chart i) (gamma (ell*(t i : ℝ))))) = ∫ x in (0 : ℝ)..ell, a x := by
  have hi (i : ℕ) : IntervalIntegrable a volume (ell*(t i : ℝ)) (ell*(t (i+1) : ℝ)) := by
    apply hint.mono_set
    have hti : (t i : ℝ) ≤ (t (i+1) : ℝ) := ht (Nat.le_succ i)
    rw [uIcc_of_le (mul_le_mul_of_nonneg_left hti hell.le),uIcc_of_le hell.le]
    exact Icc_subset_Icc (mul_nonneg hell.le (t i).property.1)
      (mul_le_of_le_one_right hell.le (t (i+1)).property.2)
  have hs : (∑ i ∈ Finset.range N,
      (psi (chart i) (gamma (ell*(t (i+1) : ℝ))) -
       psi (chart i) (gamma (ell*(t i : ℝ))))) =
      ∑ i ∈ Finset.range N, ∫ x in (ell*(t i : ℝ))..(ell*(t (i+1) : ℝ)), a x := by
    apply Finset.sum_congr rfl
    intro i hiN
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (hderiv i (Finset.mem_range.mp hiN)) (hi i)).symm
  rw [hs]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i => ell*(t i : ℝ)) (n := N) (fun i _ => hi i)
  simpa only [ht0,htN,Set.Icc.coe_zero,Set.Icc.coe_one,mul_zero,mul_one] using hsum

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (anchor : Circle) (side : Bool)

theorem actualBoundaryCircle_scalarPeriodHom (hAb : AbelianBoundary S)
    (N : C(Circle,Complement (ASDGeometry.endKnot (K := K) side)))
    (hgamma : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (fun t : ℝ => N (Circle.exp t))) :
    Multiplicative.toAdd (actualBoundaryScalarPeriodHom S hS anchor side hAb (N 1)
      (FundamentalGroup.map N 1 positiveClass)) =
        actualBoundaryCurveScalarPeriod S side (fun t : ℝ => N (Circle.exp t)) := by
  let gamma : ℝ → Complement (ASDGeometry.endKnot (K := K) side) := fun t => N (Circle.exp t)
  let L := ASDGeometry.endKnot (K := K) side
  let path := positiveLoop.map N.continuous
  let A := actualBoundaryLocalPhaseData S hS anchor side hAb
  let C := nativeConeModelCoordinates L anchor
  let d := actualBoundaryPathCoverData S hS anchor side hAb path
  have hell : 0 < 2*Real.pi := Real.two_pi_pos
  have hint : IntervalIntegrable (actualBoundaryCurveScalarIntegrand S side gamma)
      volume 0 (2*Real.pi) :=
    (actualBoundaryCurveScalarIntegrand_continuous S side gamma hgamma).intervalIntegrable
      0 (2*Real.pi)
  have hderiv (i : ℕ) (hi : i < d.N) (x : ℝ)
      (hx : x ∈ uIcc ((2*Real.pi)*(d.t i : ℝ)) ((2*Real.pi)*(d.t (i+1) : ℝ))) :
      HasDerivAt (fun y => (A (d.chart i)).phase (C (gamma y)))
        (actualBoundaryCurveScalarIntegrand S side gamma x) x := by
    have hends : (2*Real.pi)*(d.t i : ℝ) ≤ (2*Real.pi)*(d.t (i+1) : ℝ) :=
      mul_le_mul_of_nonneg_left (d.monotone (Nat.le_succ i)) hell.le
    rw [uIcc_of_le hends] at hx
    have hx0 : 0 ≤ x := (mul_nonneg hell.le (d.t i).property.1).trans hx.1
    have hx1 : x ≤ 2*Real.pi := hx.2.trans
      (mul_le_of_le_one_right hell.le (d.t (i+1)).property.2)
    let v : I := ⟨x/(2*Real.pi),div_nonneg hx0 hell.le,(div_le_one hell).mpr hx1⟩
    have hv : v ∈ Icc (d.t i) (d.t (i+1)) := by
      constructor
      · change (d.t i : ℝ) ≤ x/(2*Real.pi)
        apply (le_div_iff₀ hell).mpr
        simpa only [mul_comm] using hx.1
      · change x/(2*Real.pi) ≤ (d.t (i+1) : ℝ)
        apply (div_le_iff₀ hell).mpr
        simpa only [mul_comm] using hx.2
    have hscale : (2*Real.pi)*(v : ℝ) = x := by dsimp only [v]; field_simp
    have hpatch := d.cover i hi hv
    change C (gamma ((2*Real.pi)*(v : ℝ))) ∈ (A (d.chart i)).domain at hpatch
    rw [hscale] at hpatch
    exact actualBoundaryPhase_curve_hasDerivAt S hS anchor side hAb gamma hgamma
      (d.chart i) x hpatch
  exact scalarSubdivision_FTC (fun t : ℝ => C (gamma t)) (2*Real.pi) hell
    d.t d.zero d.monotone d.N d.one d.chart (fun a => (A a).phase)
    (actualBoundaryCurveScalarIntegrand S side gamma) hint hderiv

end KnotHolonomy.ContractRevision20261110.SourceActualBoundaryScalarPeriodReadback
