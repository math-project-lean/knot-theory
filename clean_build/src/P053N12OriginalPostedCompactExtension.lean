import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! A compactly supported smooth scalar on a literal product posting is
extended by zero to its original cap.  The proof uses the posting itself;
it does not supply any analytic matching law as a new assumption. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01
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

/-- Literal zero extension through the actual inverse posting. -/
def postedCompactExtension (H : Y × U → ℝ) (p : M) : ℝ := by
  classical
  exact if p∈f.target then H (f.symm p) else 0

include hfull in
@[simp] theorem postedCompactExtension_posted (H : Y × U → ℝ) (q : Y × U) :
    postedCompactExtension I J U f H (f q)=H q := by
  have hq : q∈f.source := hfull ▸ mem_univ q
  simp only [postedCompactExtension,if_pos (f.map_source hq)]
  exact congrArg H (f.left_inv hq)

include hfull in
/-- Compactness is proved using the actual compact boundary and a closed
finite interval strictly inside the original signed posting domain. -/
theorem postedCompactExtension_compact_smooth (H : Y × U → ℝ)
    (hH : ContMDiff (J.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ H)
    (l r : ℝ) (hband : Icc l r ⊆ (U : Set ℝ))
    (hs : ∀ q : Y × U, H q≠0 → q.2.val∈Icc l r) :
    HasCompactSupport (postedCompactExtension I J U f H) ∧
    ContMDiff I 𝓘(ℝ) ∞ (postedCompactExtension I J U f H) := by
  classical
  let liftBand : Y × Icc l r → Y × U :=
    fun q => (q.1,⟨q.2.val,hband q.2.property⟩)
  have hlift : Continuous liftBand :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hf : ContMDiff (J.prod 𝓘(ℝ)) I ∞ f := by
    exact contMDiffOn_univ.mp (hfull ▸ f.contMDiffOn_toFun)
  let K : Set M := range (fun q : Y × Icc l r => f (liftBand q))
  have hK : IsCompact K := isCompact_range (hf.continuous.comp hlift)
  have hKt : K⊆f.target := by
    rintro p ⟨q,rfl⟩
    exact f.map_source (hfull ▸ mem_univ (liftBand q))
  have hsupport : support (postedCompactExtension I J U f H)⊆K := by
    intro p hp
    change postedCompactExtension I J U f H p≠0 at hp
    have hpt : p∈f.target := by
      by_contra hn
      exact hp (by simp [postedCompactExtension,hn])
    have hpH : H (f.symm p)≠0 := by
      simpa only [postedCompactExtension,if_pos hpt] using hp
    have htime := hs (f.symm p) hpH
    refine ⟨((f.symm p).1,⟨(f.symm p).2.val,htime⟩),?_⟩
    change f ((f.symm p).1,⟨(f.symm p).2.val,_⟩)=p
    exact f.right_inv hpt
  have hts : tsupport (postedCompactExtension I J U f H)⊆K :=
    closure_minimal hsupport hK.isClosed
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport _) hts,?_⟩
  apply contMDiff_of_tsupport
  intro p hp
  have hpt := hKt (hts hp)
  have hi := f.symm.contMDiffOn_toFun.contMDiffAt (f.open_target.mem_nhds hpt)
  apply ((hH (f.symm p)).comp p hi).congr_of_eventuallyEq
  filter_upwards [f.open_target.mem_nhds hpt] with q hq
  simp only [postedCompactExtension,if_pos hq,Function.comp_apply]

/-- Positive global scalars have a smooth logarithm on the same manifold. -/
theorem contMDiff_log_of_pos {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (hp : ∀ p,0<F p) : ContMDiff I 𝓘(ℝ) ∞ (fun p => Real.log (F p)) := by
  intro p
  exact (Real.contDiffAt_log.mpr (hp p).ne').contMDiffAt.comp p (hF p)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01
