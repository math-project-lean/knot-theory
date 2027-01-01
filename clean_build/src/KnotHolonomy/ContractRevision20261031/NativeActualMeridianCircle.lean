import KnotHolonomy.ContractRevision20261031.NativeActualMeridianCurve
import KnotHolonomy.Topology.ComplexLinearLocalWinding

/-!
The literal positive tube circle, with an arbitrary original longitude,
is connected to longitude zero inside the SAME punctured tube.  Only a
path in the original longitude Circle is used; its existence is supplied
internally, and the actual basepoint trace is retained.  The radius is an
original TubeRadial value throughout.  No knot-complement model, global
cut character or meridian orientation replacement is used.
SOURCE_ONLY until matching native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff unitInterval

namespace KnotHolonomy.ContractRevision20261031.NativeActualMeridianCircle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open NativeActualMeridianCurve
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup

local instance : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩

private def tubeCircleSource (K : Representative) (r : TubeRadial K)
    (s z : Circle) : nativeTubeSourceOpen K :=
  ⟨(s,(r : ℝ) • circleCoordinates z),by
    have hn : ‖(r : ℝ) • circleCoordinates z‖=(r : ℝ) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos r.property.1,circleCoordinates_norm,mul_one]
    constructor
    · change ‖(r : ℝ) • circleCoordinates z‖<tubeRadius K
      rw [hn]
      exact r.property.2
    · change (r : ℝ) • circleCoordinates z≠0
      intro hz
      exact r.property.1.ne' (hn.symm.trans (by rw [hz,norm_zero]))⟩

private theorem tubeCircleSource_continuous (K : Representative) (r : TubeRadial K) :
    Continuous (fun p : Circle × Circle=>tubeCircleSource K r p.1 p.2) := by
  have hn : Continuous (fun p : Circle × Circle=>(r : ℝ) • circleCoordinates p.2) :=
    (circleCoordinates_contMDiff.continuous.comp continuous_snd).const_smul (r : ℝ)
  exact (continuous_fst.prodMk hn).subtype_mk _

/-- Same original tube map, normal frame, positive angular coordinate and radius. -/
def nativeActualMeridianCircle (K : Representative) (s : Circle) (r : TubeRadial K) :
    C(Circle,Complement K) where
  toFun z := nativeTubeParam K (tubeCircleSource K r s z)
  continuous_toFun := (nativeTubeParam_contMDiff K).continuous.comp
    ((tubeCircleSource_continuous K r).comp (continuous_const.prodMk continuous_id))

theorem nativeActualMeridianCircle_coe (K : Representative) (s : Circle)
    (r : TubeRadial K) (z : Circle) :
    (nativeActualMeridianCircle K s r z : S3)=tubeMap K (s,(r : ℝ) • circleCoordinates z) := rfl

/-- Exact readback to the existing positive angular curve; no extra factor or sign. -/
theorem nativeActualMeridianCircle_exp (K : Representative) (s : TubeAngle)
    (r : TubeRadial K) (t : ℝ) :
    nativeActualMeridianCircle K (AddCircle.homeomorphCircle' s) r (Circle.exp t)=
      nativeActualMeridianCurve K s r t := rfl

private def longitudeHomotopy (K : Representative) (r : TubeRadial K)
    {s0 s1 : Circle} (p : Path s0 s1) :
    (nativeActualMeridianCircle K s0 r).Homotopy (nativeActualMeridianCircle K s1 r) where
  toFun tz := nativeTubeParam K (tubeCircleSource K r (p tz.1) tz.2)
  continuous_toFun := (nativeTubeParam_contMDiff K).continuous.comp
    ((tubeCircleSource_continuous K r).comp ((p.continuous.comp continuous_fst).prodMk continuous_snd))
  map_zero_left := by
    intro z
    change nativeTubeParam K (tubeCircleSource K r (p 0) z)=_
    rw [p.source]
    rfl
  map_one_left := by
    intro z
    change nativeTubeParam K (tubeCircleSource K r (p 1) z)=_
    rw [p.target]
    rfl

/-- An actual original longitude path is chosen internally. The returned
based equality is the literal homotopy transport to longitude zero. -/
theorem exists_nativeActualMeridianCircle_zeroTransport (K : Representative)
    (s : Circle) (r : TubeRadial K) :
    ∃ p : Path (nativeActualMeridianCircle K s r 1)
        (nativeActualMeridianCircle K (AddCircle.homeomorphCircle' (0 : TubeAngle)) r 1),
      FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map (nativeActualMeridianCircle K s r) 1 positiveClass)=
        FundamentalGroup.map
          (nativeActualMeridianCircle K (AddCircle.homeomorphCircle' (0 : TubeAngle)) r)
          1 positiveClass := by
  let q := PathConnectedSpace.somePath s (AddCircle.homeomorphCircle' (0 : TubeAngle))
  let H := longitudeHomotopy K r q
  exact ⟨H.evalAt 1,homotopy_based_transport H 1 positiveClass⟩

#print axioms nativeActualMeridianCircle_coe
#print axioms nativeActualMeridianCircle_exp
#print axioms exists_nativeActualMeridianCircle_zeroTransport
end KnotHolonomy.ContractRevision20261031.NativeActualMeridianCircle
end
