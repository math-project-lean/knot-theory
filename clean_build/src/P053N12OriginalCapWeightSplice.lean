import P053N12OriginalSignedCylinderProfile
import P053N12OriginalPostedCompactExtension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.Structures
/-! A constructed compact change of the original cap scalar.  The original
outward rate mu is unchanged.  On the literal signed posting u≥-5gamma/6
it is exactly the cylinder weight at raw time 2-u, hence equals the
retained scalar on the entire original common band. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01

/-- The compact modification is zero before -11gamma/12 and fully active
from -5gamma/6 on. -/
def capSpliceGuard (gamma u : ℝ) : ℝ :=
  Real.smoothTransition ((u+11*gamma/12)/(gamma/12))

theorem capSpliceGuard_smooth (gamma : ℝ) : ContDiff ℝ ∞ (capSpliceGuard gamma) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

theorem capSpliceGuard_zero {gamma : ℝ} (hgamma : 0<gamma) {u : ℝ}
    (hu : u≤-11*gamma/12) : capSpliceGuard gamma u=0 := by
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem capSpliceGuard_one {gamma : ℝ} (hgamma : 0<gamma) {u : ℝ}
    (hu : -5*gamma/6≤u) : capSpliceGuard gamma u=1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by positivity : 0<gamma/12)).mpr
  linarith

universe u v w a b
variable {EM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type v} [TopologicalSpace HM]
  {EY : Type w} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type a} [TopologicalSpace HY]
  {M : Type b} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [CompactSpace Y]
  (I : ModelWithCorners ℝ EM HM) (J : ModelWithCorners ℝ EY HY)
  (U : TopologicalSpace.Opens ℝ)
  (f : PartialDiffeomorph (J.prod 𝓘(ℝ)) I (Y × U) M ∞)
  (hfull : f.source=univ)
  (gamma delta mu : ℝ) (w0 : M → ℝ)

/-- The exact scalar correction on the literal signed tail. -/
def capPostingLogCorrection (q : Y × U) : ℝ :=
  capSpliceGuard gamma q.2.val *
    (signedCylinderLog gamma delta mu (2-q.2.val)-Real.log (w0 (f q)))

def capLogCorrection : M → ℝ :=
  postedCompactExtension I J U f (capPostingLogCorrection I J U f gamma delta mu w0)

/-- New N01 weight, visibly a positive multiplier of the original P039
weight on the same carrier. -/
def capSplicedValue (p : M) : ℝ :=
  w0 p * Real.exp (capLogCorrection I J U f gamma delta mu w0 p)

theorem capSplicedValue_positive (hw0 : ∀ p,0<w0 p) (p : M) :
    0<capSplicedValue I J U f gamma delta mu w0 p :=
  mul_pos (hw0 p) (Real.exp_pos _)

include hfull in
theorem capLogCorrection_posted (q : Y × U) :
    capLogCorrection I J U f gamma delta mu w0 (f q)=
      capPostingLogCorrection I J U f gamma delta mu w0 q :=
  postedCompactExtension_posted I J U f hfull _ q

include hfull in
theorem capSplicedValue_posted (hgamma : 0<gamma) (hw0 : ∀ p,0<w0 p)
    (q : Y × U) (hq : -5*gamma/6≤q.2.val) :
    capSplicedValue I J U f gamma delta mu w0 (f q)=
      signedCylinderValue gamma delta mu (2-q.2.val) := by
  rw [capSplicedValue,capLogCorrection_posted I J U f hfull]
  simp only [capPostingLogCorrection,capSpliceGuard_one hgamma hq,one_mul]
  rw [← Real.exp_log (hw0 (f q)),← Real.exp_add,Real.log_exp]
  congr 1
  ring

include hfull in
theorem capSplicedValue_outward (hgamma : 0<gamma) (hw0 : ∀ p,0<w0 p)
    (q : Y × U) (hq : 0≤q.2.val) :
    capSplicedValue I J U f gamma delta mu w0 (f q)=Real.exp (-mu*q.2.val) := by
  rw [capSplicedValue_posted I J U f hfull gamma delta mu w0 hgamma hw0 q (by linarith)]
  exact signedCylinderValue_cap_outward hgamma delta mu hq

include hfull in
theorem capLogCorrection_compact_smooth (hgamma : 0<gamma)
    (hband : Icc (-11*gamma/12) 0 ⊆ (U : Set ℝ))
    (hw0 : ∀ p,0<w0 p) (hw0smooth : ContMDiff I 𝓘(ℝ) ∞ w0)
    (hout : ∀ q : Y × U, 0≤q.2.val → w0 (f q)=Real.exp (-mu*q.2.val)) :
    HasCompactSupport (capLogCorrection I J U f gamma delta mu w0) ∧
      ContMDiff I 𝓘(ℝ) ∞ (capLogCorrection I J U f gamma delta mu w0) := by
  have hf : ContMDiff (J.prod 𝓘(ℝ)) I ∞ f :=
    contMDiffOn_univ.mp (hfull ▸ f.contMDiffOn_toFun)
  have hu : ContMDiff (J.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : Y × U => q.2.val) :=
    contMDiff_subtype_val.comp contMDiff_snd
  refine postedCompactExtension_compact_smooth I J U f hfull _ ?_ (-11*gamma/12) 0 hband ?_
  · exact ((capSpliceGuard_smooth gamma).contMDiff.comp hu).mul
      (((signedCylinderLog_smooth gamma delta mu).contMDiff.comp (contMDiff_const.sub hu)).sub
        ((contMDiff_log_of_pos I hw0smooth hw0).comp hf))
  · intro q hq
    constructor
    · by_contra hl
      have hz : capPostingLogCorrection I J U f gamma delta mu w0 q=0 := by
        simp only [capPostingLogCorrection,capSpliceGuard_zero hgamma (le_of_lt (lt_of_not_ge hl)),zero_mul]
      exact hq hz
    · by_contra hr
      have hpos : 0≤q.2.val := le_of_lt (lt_of_not_ge hr)
      have hz : capPostingLogCorrection I J U f gamma delta mu w0 q=0 := by
        rw [capPostingLogCorrection,hout q hpos,Real.log_exp,
          signedCylinderLog_lower hgamma delta mu (by linarith)]
        have he : mu*((2-q.2.val)-2)-(-mu*q.2.val)=0 := by ring
        rw [he,mul_zero]
      exact hq hz

include hfull in
theorem capSplicedValue_smooth (hgamma : 0<gamma)
    (hband : Icc (-11*gamma/12) 0 ⊆ (U : Set ℝ))
    (hw0 : ∀ p,0<w0 p) (hw0smooth : ContMDiff I 𝓘(ℝ) ∞ w0)
    (hout : ∀ q : Y × U, 0≤q.2.val → w0 (f q)=Real.exp (-mu*q.2.val)) :
    ContMDiff I 𝓘(ℝ) ∞ (capSplicedValue I J U f gamma delta mu w0) :=
  hw0smooth.mul (Real.contDiff_exp.contMDiff.comp
    (capLogCorrection_compact_smooth I J U f hfull gamma delta mu w0 hgamma hband hw0 hw0smooth hout).2)

/-- The original cap weight is unchanged away from the proved compact
support of its logarithmic multiplier. -/
theorem capSplicedValue_eq_original_off_support (p : M)
    (hp : p∉tsupport (capLogCorrection I J U f gamma delta mu w0)) :
    capSplicedValue I J U f gamma delta mu w0 p=w0 p := by
  have hz := image_eq_zero_of_notMem_tsupport hp
  simp only [capSplicedValue,hz,Real.exp_zero,mul_one]

include hfull in
/-- The compact change preserves the original finite deck whenever the
actual posting intertwines that deck and preserves its literal clock. -/
theorem capSplicedValue_invariant
    (T : M → M) (hT : Injective T) (tau : Y × U → Y × U) (htau : Surjective tau)
    (hpost : ∀ q, T (f q)=f (tau q))
    (htime : ∀ q, (tau q).2=q.2) (hw0 : ∀ p, w0 (T p)=w0 p) (p : M) :
    capSplicedValue I J U f gamma delta mu w0 (T p)=
      capSplicedValue I J U f gamma delta mu w0 p := by
  have htarget (p : M) : T p∈f.target ↔ p∈f.target := by
    constructor
    · intro hp
      obtain ⟨q,hq⟩ := htau (f.symm (T p))
      have he : T (f q)=T p := by
        rw [hpost,hq]
        exact f.right_inv hp
      have he' : f q=p := hT he
      rw [←he']
      exact f.map_source (hfull ▸ mem_univ q)
    · intro hp
      rw [←f.right_inv hp,hpost]
      exact f.map_source (hfull ▸ mem_univ (tau (f.symm p)))
  have hsource (q : Y × U) :
      capPostingLogCorrection I J U f gamma delta mu w0 (tau q)=
        capPostingLogCorrection I J U f gamma delta mu w0 q := by
    simp only [capPostingLogCorrection,htime,←hpost,hw0]
  have hcorrection : capLogCorrection I J U f gamma delta mu w0 (T p)=
      capLogCorrection I J U f gamma delta mu w0 p := by
    by_cases hp : p∈f.target
    · conv_lhs => rw [←f.right_inv hp,hpost]
      rw [capLogCorrection_posted I J U f hfull,hsource]
      rw [←capLogCorrection_posted I J U f hfull,f.right_inv hp]
    · have hTp : T p∉f.target := fun h => hp ((htarget p).mp h)
      simp only [capLogCorrection,postedCompactExtension,if_neg hp,if_neg hTp]
  simp only [capSplicedValue,hw0,hcorrection]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01
