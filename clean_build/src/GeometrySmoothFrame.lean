import GeometryDensity
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Constructed smooth Gram--Schmidt frames for the same positive native
metric.  The temporary metric norm below is confined to algebraic use of
Gram--Schmidt; all smoothness statements use the original fixed coordinate
norm on E and X. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function
open scoped ContDiff Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry

section Algebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℕ}

def positiveMetricCore (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v) : InnerProductSpace.Core ℝ E where
  inner := fun v w => g v w
  conj_inner_symm := by intro v w; exact hsym w v
  re_inner_nonneg := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · exact (hpos v hv).le
  add_left := by intro v w z; simp only [map_add, ContinuousLinearMap.add_apply]
  smul_left := by intro v w c; simp only [map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, RCLike.conj_to_real]
  definite := by
    intro v hv
    by_contra h
    exact (hpos v h).ne' hv

def metricGramSchmidt (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (b : Module.Basis (Fin r) ℝ E) (j : Fin r) : E := by
  letI : Module ℝ E := inferInstance
  let C := positiveMetricCore g hsym hpos
  letI : InnerProductSpace.Core ℝ E := C
  letI : NormedAddCommGroup E := C.toNormedAddCommGroup
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  exact InnerProductSpace.gramSchmidt ℝ b j

theorem metricGramSchmidt_nonzero (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (b : Module.Basis (Fin r) ℝ E) (j : Fin r) :
    metricGramSchmidt g hsym hpos b j ≠ 0 := by
  letI : Module ℝ E := inferInstance
  let C := positiveMetricCore g hsym hpos
  letI : InnerProductSpace.Core ℝ E := C
  letI : NormedAddCommGroup E := C.toNormedAddCommGroup
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  exact InnerProductSpace.gramSchmidt_ne_zero j b.linearIndependent

theorem metricGramSchmidt_recursive (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (b : Module.Basis (Fin r) ℝ E) (j : Fin r) :
    metricGramSchmidt g hsym hpos b j = b j -
      ∑ k ∈ Finset.Iio j,
        (g (metricGramSchmidt g hsym hpos b k) (b j) /
          g (metricGramSchmidt g hsym hpos b k)
            (metricGramSchmidt g hsym hpos b k)) •
          metricGramSchmidt g hsym hpos b k := by
  letI : Module ℝ E := inferInstance
  let C := positiveMetricCore g hsym hpos
  letI : InnerProductSpace.Core ℝ E := C
  letI : NormedAddCommGroup E := C.toNormedAddCommGroup
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  have hn (v : E) : ‖v‖ ^ 2 = g v v := norm_sq_eq_re_inner (𝕜 := ℝ) v
  have h := InnerProductSpace.gramSchmidt_def'' ℝ b j
  simp only [RCLike.ofReal_real_eq_id, id_eq, hn] at h
  exact eq_sub_iff_add_eq.mpr h.symm

def metricUnitFrame (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (b : Module.Basis (Fin r) ℝ E) (j : Fin r) : E :=
  (Real.sqrt (g (metricGramSchmidt g hsym hpos b j)
    (metricGramSchmidt g hsym hpos b j)))⁻¹ •
      metricGramSchmidt g hsym hpos b j

theorem metricUnitFrame_orthonormal (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (b : Module.Basis (Fin r) ℝ E) (i j : Fin r) :
    g (metricUnitFrame g hsym hpos b i) (metricUnitFrame g hsym hpos b j) =
      if i = j then 1 else 0 := by
  letI : Module ℝ E := inferInstance
  let C := positiveMetricCore g hsym hpos
  letI : InnerProductSpace.Core ℝ E := C
  letI : NormedAddCommGroup E := C.toNormedAddCommGroup
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  exact orthonormal_iff_ite.mp
    (InnerProductSpace.gramSchmidtNormed_orthonormal b.linearIndependent) i j

theorem metricUnitFrame_linearIndependent (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (b : Module.Basis (Fin r) ℝ E) :
    LinearIndependent ℝ (metricUnitFrame g hsym hpos b) := by
  letI : Module ℝ E := inferInstance
  let C := positiveMetricCore g hsym hpos
  letI : InnerProductSpace.Core ℝ E := C
  letI : NormedAddCommGroup E := C.toNormedAddCommGroup
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  exact InnerProductSpace.gramSchmidtNormed_linearIndependent b.linearIndependent

theorem metricUnitFrame_span (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (b : Module.Basis (Fin r) ℝ E) :
    Submodule.span ℝ (Set.range (metricUnitFrame g hsym hpos b)) = ⊤ := by
  letI : Module ℝ E := inferInstance
  let C := positiveMetricCore g hsym hpos
  letI : InnerProductSpace.Core ℝ E := C
  letI : NormedAddCommGroup E := C.toNormedAddCommGroup
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  exact (InnerProductSpace.span_gramSchmidtNormed_range (𝕜 := ℝ) b).trans
    ((InnerProductSpace.span_gramSchmidt ℝ b).trans b.span_eq)

def metricUnitBasis (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (b : Module.Basis (Fin r) ℝ E) : Module.Basis (Fin r) ℝ E :=
  Module.Basis.mk (metricUnitFrame_linearIndependent g hsym hpos b)
    (metricUnitFrame_span g hsym hpos b).ge

@[simp] theorem metricUnitBasis_apply (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (b : Module.Basis (Fin r) ℝ E) (j : Fin r) :
    metricUnitBasis g hsym hpos b j = metricUnitFrame g hsym hpos b j :=
  Module.Basis.mk_apply _ _ j

end Algebra

section SmoothField
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  (U : Set X) (g : X → E →L[ℝ] E →L[ℝ] ℝ)
  (hsym : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
  (hpos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
  (b : Module.Basis (Fin r) ℝ E)

def rawFrameField (j : Fin r) (z : X) : E := by
  classical
  exact if hz : z ∈ U then metricGramSchmidt (g z) (hsym z hz) (hpos z hz) b j else 0

theorem rawFrameField_nonzero (j : Fin r) (z : X) (hz : z ∈ U) :
    rawFrameField U g hsym hpos b j z ≠ 0 := by
  simpa only [rawFrameField, dif_pos hz] using
    metricGramSchmidt_nonzero (g z) (hsym z hz) (hpos z hz) b j

theorem rawFrameField_recursive (j : Fin r) (z : X) (hz : z ∈ U) :
    rawFrameField U g hsym hpos b j z = b j -
      ∑ k ∈ Finset.Iio j,
        (g z (rawFrameField U g hsym hpos b k z) (b j) /
          g z (rawFrameField U g hsym hpos b k z)
            (rawFrameField U g hsym hpos b k z)) •
          rawFrameField U g hsym hpos b k z := by
  simpa only [rawFrameField, dif_pos hz] using
    metricGramSchmidt_recursive (g z) (hsym z hz) (hpos z hz) b j

theorem rawFrameField_smooth (hg : ContDiffOn ℝ ∞ g U) (j : Fin r) :
    ContDiffOn ℝ ∞ (rawFrameField U g hsym hpos b j) U := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hsum : ContDiffOn ℝ ∞ (fun z =>
        ∑ k ∈ Finset.Iio j,
          (g z (rawFrameField U g hsym hpos b k z) (b j) /
            g z (rawFrameField U g hsym hpos b k z)
              (rawFrameField U g hsym hpos b k z)) •
            rawFrameField U g hsym hpos b k z) U := by
      apply ContDiffOn.sum
      intro k hk
      have hraw := ih k (Finset.mem_Iio.mp hk)
      have hnum := (hg.clm_apply hraw).clm_apply (contDiffOn_const (c := b j))
      have hden := (hg.clm_apply hraw).clm_apply hraw
      exact (hnum.div hden (fun z hz =>
        (hpos z hz _ (rawFrameField_nonzero U g hsym hpos b k z hz)).ne')).smul hraw
    apply (contDiffOn_const.sub hsum).congr
    intro z hz
    exact rawFrameField_recursive U g hsym hpos b j z hz

def unitFrameField (j : Fin r) (z : X) : E :=
  (Real.sqrt (g z (rawFrameField U g hsym hpos b j z)
    (rawFrameField U g hsym hpos b j z)))⁻¹ • rawFrameField U g hsym hpos b j z

theorem unitFrameField_smooth (hg : ContDiffOn ℝ ∞ g U) (j : Fin r) :
    ContDiffOn ℝ ∞ (unitFrameField U g hsym hpos b j) U := by
  have hr := rawFrameField_smooth U g hsym hpos b hg j
  have hp (z : X) (hz : z ∈ U) :
      0 < g z (rawFrameField U g hsym hpos b j z)
        (rawFrameField U g hsym hpos b j z) :=
    hpos z hz _ (rawFrameField_nonzero U g hsym hpos b j z hz)
  exact ((((hg.clm_apply hr).clm_apply hr).sqrt (fun z hz => (hp z hz).ne')).inv
    (fun z hz => (Real.sqrt_pos.mpr (hp z hz)).ne')).smul hr

theorem unitFrameField_orthonormal (i j : Fin r) (z : X) (hz : z ∈ U) :
    g z (unitFrameField U g hsym hpos b i z) (unitFrameField U g hsym hpos b j z) =
      if i = j then 1 else 0 := by
  simpa only [unitFrameField, rawFrameField, dif_pos hz, metricUnitFrame] using
    metricUnitFrame_orthonormal (g z) (hsym z hz) (hpos z hz) b i j

theorem unitFrameField_finiteJetBound (hg : ContDiffOn ℝ ∞ g U)
    (hU : IsOpen U) (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U)
    (m : ℕ) (j : Fin r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (unitFrameField U g hsym hpos b j) z‖ ≤ C :=
  smooth_compact_finiteJetBound hU hK hKU (unitFrameField_smooth U g hsym hpos b hg j) m

end SmoothField
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
