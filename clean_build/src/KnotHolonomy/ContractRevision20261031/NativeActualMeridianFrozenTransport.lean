import KnotHolonomy.ContractRevision20261031.NativeActualMeridianCircle
import KnotHolonomy.Family.KnotExteriorPeripheralLoops

/-!
Direct replacement candidate for the same canonical frozen-meridian module.
Only the SAME original positive meridian and original frozen tube radius
are compared.  A positive linear radial interpolation supplies the whole
homotopy inside the original complement.  No ambient knot-to-knot map,
integer winding computation, or pending Seifert transport module is imported.

SOURCE_ONLY until same-source native and recursive-axiom validation.
Select this source explicitly in place of, never in addition to, the old
NativeActualMeridianFrozenTransport source.  Its public names and endpoints
are retained so the existing original affine-fixed-point caller can be reused.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff unitInterval

namespace KnotHolonomy.ContractRevision20261031.NativeActualMeridianFrozenTransport
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotExterior KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open NativeActualMeridianCircle
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup

private def meridianInclusion : C(Circle, TorusSource) :=
  ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩

/-- The original frozen boundary meridian, with its original basepoint. -/
def nativeFrozenMeridianCircle (K : Representative) : C(Circle, Complement K) :=
  (boundaryComplementMap K).comp meridianInclusion

private theorem frozen_circle_class (K : Representative) :
    FundamentalGroup.map (nativeFrozenMeridianCircle K) 1 positiveClass =
      complementMeridian K := by
  have hp : positiveLoop.map (nativeFrozenMeridianCircle K).continuous =
      complementMeridianLoop K := by
    apply Path.ext
    funext t
    rfl
  change Path.Homotopic.Quotient.mk
      (positiveLoop.map (nativeFrozenMeridianCircle K).continuous) =
    Path.Homotopic.Quotient.mk (complementMeridianLoop K)
  rw [hp]

private def frozenRadius (K : Representative) (r : TubeRadial K) (t : I) : ℝ :=
  (r : ℝ) + (t : ℝ) * (tubeRadius K - (r : ℝ))

private theorem frozenRadius_bounds (K : Representative) (r : TubeRadial K) (t : I) :
    0 < frozenRadius K r t ∧ frozenRadius K r t ≤ tubeRadius K := by
  have hd : 0 ≤ tubeRadius K - (r : ℝ) := sub_nonneg.mpr r.property.2.le
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  dsimp [frozenRadius]
  constructor
  · nlinarith [r.property.1, mul_nonneg ht0 hd]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hd]

private theorem frozenRadius_norm (K : Representative) (r : TubeRadial K)
    (t : I) (z : Circle) :
    ‖frozenRadius K r t • circleCoordinates z‖ = frozenRadius K r t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (frozenRadius_bounds K r t).1,
    circleCoordinates_norm, mul_one]

private def frozenRadialPoint (K : Representative) (r : TubeRadial K)
    (t : I) (z : Circle) : Complement K :=
  ⟨tubeMap K (1, frozenRadius K r t • circleCoordinates z), by
    intro hk
    have hnorm := frozenRadius_norm K r t z
    have hclosed : (1, frozenRadius K r t • circleCoordinates z) ∈
        closedRadialDomain (tubeRadius K) := by
      change ‖frozenRadius K r t • circleCoordinates z‖ ≤ tubeRadius K
      rw [hnorm]
      exact (frozenRadius_bounds K r t).2
    have hz : frozenRadius K r t • circleCoordinates z = 0 :=
      (closedTubeMap_mem_knotImage_iff K
        ⟨(1, frozenRadius K r t • circleCoordinates z), hclosed⟩).mp hk
    rw [hz, norm_zero] at hnorm
    exact (frozenRadius_bounds K r t).1.ne' hnorm.symm⟩

private theorem frozenRadialPoint_continuous (K : Representative) (r : TubeRadial K) :
    Continuous (fun tz : I × Circle => frozenRadialPoint K r tz.1 tz.2) := by
  have hrad : Continuous (fun tz : I × Circle => frozenRadius K r tz.1) :=
    continuous_const.add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hsource : Continuous (fun tz : I × Circle =>
      ((1 : Circle), frozenRadius K r tz.1 • circleCoordinates tz.2)) :=
    continuous_const.prodMk
      (hrad.smul (circleCoordinates_contMDiff.continuous.comp continuous_snd))
  exact ((tubeMap_contMDiff K).continuous.comp hsource).subtype_mk _

/-- Explicit radial expansion in the same actual closed tube.  Strict
positivity excludes the actual knot even at the original frozen endpoint. -/
def nativeActualMeridianCircle_frozenHomotopy (K : Representative) (r : TubeRadial K) :
    (nativeActualMeridianCircle K 1 r).Homotopy (nativeFrozenMeridianCircle K) where
  toFun tz := frozenRadialPoint K r tz.1 tz.2
  continuous_toFun := frozenRadialPoint_continuous K r
  map_zero_left := by
    intro z
    apply Subtype.ext
    change tubeMap K (1, frozenRadius K r 0 • circleCoordinates z) =
      tubeMap K (1, (r : ℝ) • circleCoordinates z)
    simp [frozenRadius]
  map_one_left := by
    intro z
    apply Subtype.ext
    change tubeMap K (1, frozenRadius K r 1 • circleCoordinates z) =
      tubeMap K (1, tubeRadius K • circleCoordinates z)
    have hr : frozenRadius K r 1 = tubeRadius K := by
      dsimp [frozenRadius]
      ring
    rw [hr]

/-- The based homotopy transport lands in the literal existing frozen
meridian class, at the literal existing frozen boundary basepoint. -/
theorem nativeActualMeridianCircle_frozenTransport (K : Representative) (r : TubeRadial K) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath
        ((nativeActualMeridianCircle_frozenHomotopy K r).evalAt 1)
        (FundamentalGroup.map (nativeActualMeridianCircle K 1 r) 1 positiveClass) =
      complementMeridian K :=
  (homotopy_based_transport (nativeActualMeridianCircle_frozenHomotopy K r) 1 positiveClass).trans
    (frozen_circle_class K)

#print axioms nativeActualMeridianCircle_frozenHomotopy
#print axioms nativeActualMeridianCircle_frozenTransport
end KnotHolonomy.ContractRevision20261031.NativeActualMeridianFrozenTransport
end
