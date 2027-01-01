import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Path
import Mathlib.Tactic
noncomputable section
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22LocalAxisAvoidance

def realInterpolate (a b t : ℝ) : ℝ := (1-t)*a+t*b

theorem realInterpolate_pos {a b t : ℝ} (ha : 0<a) (hb : 0<b)
    (ht0 : 0≤t) (ht1 : t≤1) : 0<realInterpolate a b t := by
  rcases lt_or_eq_of_le ht1 with ht | rfl
  · have h1 := mul_pos (sub_pos.mpr ht) ha
    have h2 := mul_nonneg ht0 hb.le
    unfold realInterpolate
    linarith
  · simpa [realInterpolate] using hb

/-- Endpoint arguments are fixed constants. No globally continuous choice
of arg as the endpoints vary is asserted or required. -/
def complexDiskArcValue (u v : ℂ) (t : ℝ) : ℂ :=
  (realInterpolate ‖u‖ ‖v‖ t : ℂ)*
    Complex.exp ((realInterpolate u.arg v.arg t : ℂ)*Complex.I)

theorem complexDiskArcValue_continuous (u v : ℂ) : Continuous (complexDiskArcValue u v) := by
  have hc (a b : ℝ) : Continuous (realInterpolate a b) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
  exact (Complex.continuous_ofReal.comp (hc ‖u‖ ‖v‖)).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hc u.arg v.arg)).mul continuous_const))

def complexDiskArc (u v : ℂ) : Path u v where
  toFun t := complexDiskArcValue u v t.val
  continuous_toFun := (complexDiskArcValue_continuous u v).comp continuous_subtype_val
  source' := by simpa [complexDiskArcValue,realInterpolate] using Complex.norm_mul_exp_arg_mul_I u
  target' := by simpa [complexDiskArcValue,realInterpolate] using Complex.norm_mul_exp_arg_mul_I v

theorem complexDiskArcValue_norm (u v : ℂ) (t : ℝ) :
    ‖complexDiskArcValue u v t‖=|realInterpolate ‖u‖ ‖v‖ t| := by
  simp [complexDiskArcValue,norm_mul,Complex.norm_exp,Complex.mul_re]

theorem complexDiskArc_stays (u v : ℂ) (R : ℝ) (hu0 : u≠0) (hv0 : v≠0)
    (huR : ‖u‖<R) (hvR : ‖v‖<R) (t : unitInterval) :
    ‖complexDiskArc u v t‖<R ∧ complexDiskArc u v t≠0 := by
  have hp := realInterpolate_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0)
    t.property.1 t.property.2
  have hdiff := realInterpolate_pos (sub_pos.mpr huR) (sub_pos.mpr hvR)
    t.property.1 t.property.2
  have hlt : realInterpolate ‖u‖ ‖v‖ t.val<R := by
    unfold realInterpolate at *
    nlinarith
  have hn : ‖complexDiskArc u v t‖=realInterpolate ‖u‖ ‖v‖ t.val := by
    change ‖complexDiskArcValue u v t.val‖=_
    rw [complexDiskArcValue_norm,abs_of_pos hp]
  refine ⟨hn.trans_lt hlt,?_⟩
  intro hz
  rw [hz,norm_zero] at hn
  exact hp.ne' hn.symm

abbrev NativeNormalModel := EuclideanSpace ℝ (Fin 2)

/-- SAME standard Euclidean native normal plane. The complex orthonormal
basis is only its original isometric coordinate map, not a new norm. -/
def nativeNormalDiskArc (u v : NativeNormalModel) : Path u v where
  toFun t := Complex.orthonormalBasisOneI.repr
    (complexDiskArc (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v) t)
  continuous_toFun := Complex.orthonormalBasisOneI.repr.continuous.comp (complexDiskArc _ _).continuous
  source' := by
    change Complex.orthonormalBasisOneI.repr
      ((complexDiskArc (Complex.orthonormalBasisOneI.repr.symm u)
        (Complex.orthonormalBasisOneI.repr.symm v)) 0)=u
    rw [(complexDiskArc (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v)).source]
    exact Complex.orthonormalBasisOneI.repr.apply_symm_apply u
  target' := by
    change Complex.orthonormalBasisOneI.repr
      ((complexDiskArc (Complex.orthonormalBasisOneI.repr.symm u)
        (Complex.orthonormalBasisOneI.repr.symm v)) 1)=v
    rw [(complexDiskArc (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v)).target]
    exact Complex.orthonormalBasisOneI.repr.apply_symm_apply v

theorem nativeNormalDiskArc_stays (u v : NativeNormalModel) (R : ℝ)
    (hu0 : u≠0) (hv0 : v≠0) (huR : ‖u‖<R) (hvR : ‖v‖<R) (t : unitInterval) :
    ‖nativeNormalDiskArc u v t‖<R ∧ nativeNormalDiskArc u v t≠0 := by
  let e := Complex.orthonormalBasisOneI.repr
  have huc : e.symm u≠0 := by
    intro h
    exact hu0 (by simpa using congrArg e h)
  have hvc : e.symm v≠0 := by
    intro h
    exact hv0 (by simpa using congrArg e h)
  have hc := complexDiskArc_stays (e.symm u) (e.symm v) R huc hvc
    (by simpa using huR) (by simpa using hvR) t
  change ‖e (complexDiskArc (e.symm u) (e.symm v) t)‖<R ∧
    e (complexDiskArc (e.symm u) (e.symm v) t)≠0
  refine ⟨?_,?_⟩
  · rw [e.norm_map]
    exact hc.1
  · intro h
    exact hc.2 (e.injective (by simpa only [map_zero] using h))

theorem exists_nativeNormalDiskPath (u v : NativeNormalModel) (R : ℝ)
    (hu0 : u≠0) (hv0 : v≠0) (huR : ‖u‖<R) (hvR : ‖v‖<R) :
    ∃ γ : Path u v, ∀ t, γ t∈Metric.ball 0 R ∧ γ t≠0 := by
  refine ⟨nativeNormalDiskArc u v,?_⟩
  intro t
  have h := nativeNormalDiskArc_stays u v R hu0 hv0 huR hvR t
  exact ⟨by simpa only [Metric.mem_ball,dist_zero_right] using h.1,h.2⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22LocalAxisAvoidance
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22LocalAxisAvoidance.exists_nativeNormalDiskPath
