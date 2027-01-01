import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06UniformHessian
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
def ordinaryHessian (F : Phase m → ℝ) (z : Phase m) (v : Coord m) :=
  fderiv ℝ (fderiv ℝ F) z (0,v) (0,v)
theorem ordinary_smul (F : Phase m → ℝ) (z : Phase m) (v : Coord m) (a : ℝ) :
    ordinaryHessian F z (a • v) = a^2 * ordinaryHessian F z v := by
  have h : ((0,a • v) : Phase m) = a • (0,v) := by simp
  simp only [ordinaryHessian,h,map_smul,_root_.smul_apply,smul_eq_mul]; ring
theorem ordinary_cont (F : Phase m → ℝ) (z : Phase m) (v : Coord m) (f : ContDiffAt ℝ ∞ F z) :
    ContinuousAt (fun u : Phase m × Coord m => ordinaryHessian F u.1 u.2) (z,v) := by
  have V : ContinuousAt (fun u : Phase m × Coord m => ((0,u.2):Phase m)) (z,v) := continuousAt_const.prodMk continuousAt_snd
  have c := ((f.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuousAt.comp (continuousAt_fst (p := (z,v)))
  exact (c.clm_apply V).clm_apply V
theorem diagonal_gradient_zero (B : GC05Data D) (p a : Coord m)
    (inv : B.chart.symm (p,p) = (p,0))
    (H : HasFDerivAt (B.chart.symm : Phase m → Phase m) (diagonalLinear m).symm.toContinuousLinearMap (p,p))
    (sy : (g p).transpose = g p) (S : ContDiffAt ℝ ∞ (normalSquare B) (p,p)) :
    fderiv ℝ (normalSquare B) (p,p) (0,a) = 0 := by
  let line := fun t : ℝ => (p,p+t • a)
  have dd : HasDerivAt line (0,a) 0 := by
    apply (hasDerivAt_const (0:ℝ) p).prodMk
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const a).const_add p
  have lz : line 0 = (p,p) := by simp [line]
  have Hd : HasFDerivAt (B.chart.symm : Phase m → Phase m) (diagonalLinear m).symm.toContinuousLinearMap (line 0) := lz ▸ H
  have hk := kinetic_curve sy (Hd.comp_hasDerivAt 0 dd).snd
  have Fd : HasFDerivAt (normalSquare B) (fderiv ℝ (normalSquare B) (p,p)) (line 0) := by
    rw [lz]; exact (S.differentiableAt (by simp)).hasFDerivAt
  apply (Fd.comp_hasDerivAt 0 dd).unique
  simpa [line,normalSquare,metricSquare_eq,Function.comp_def,lz,inv,matrixPair,col,Matrix.mul_apply] using hk
theorem compact_positive_ordinary_hessian (A : GC04Data D) (B : GC05Data D) (hK : IsCompact K)
    (hio : I ⊆ O) (hi : IsOpen I) (hKI : K ⊆ I) (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hp : ∀ p ∈ I, (g p).PosDef) :
    ∃ R > 0, ∀ p ∈ K, ∀ q, dist q p < R → ∀ v : Coord m, v ≠ 0 →
      0 < ordinaryHessian (normalSquare B) (p,q) v := by
  let sphere := Metric.sphere (0:Coord m) 1
  let diag := (fun p : Coord m => (p,p)) '' K
  let C := diag ×ˢ sphere
  have hc : IsCompact C := (hK.image (continuous_id.prodMk continuous_id)).prod (isCompact_sphere _ _)
  let good := interior {w : Phase m × Coord m | 0 < ordinaryHessian (normalSquare B) w.1 w.2}
  have sub : C ⊆ good := by
    rintro ⟨z,v⟩ ⟨⟨p,pk,rfl⟩,hv⟩
    have src : (p,0) ∈ B.chart.source := B.source_eq ▸ in_tube pk (by simpa using B.positive)
    have ep : B.chart (p,0) = (p,p) := by rw [B.forward]; exact Prod.ext rfl (A.zero p pk)
    have tgt := B.chart.map_source src
    rw [ep] at tgt
    obtain ⟨iz,diz⟩ := actual_diagonal_log_derivative A B hio p pk (hs _ (hKI pk)) (hp _ (hKI pk)).det_pos.ne'
    have sy : (g p).transpose = g p := by ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hp p (hKI pk)).isHermitian i) j
    have sr := ((normal_square_laws B hi hs).1 _ tgt).contDiffAt (B.chart.open_target.mem_nhds tgt)
    have cov := phase_energy_hessian B p v sy iz diz tgt (normal_square_laws B hi hs).1
    have dz := diagonal_gradient_zero B p (acceleration g p v) iz diz sy sr
    have df : ordinaryHessian (normalSquare B) (p,p) v = 2*metricSquare g p v := by
      simpa only [geodesicHessian,dz,add_zero,ordinaryHessian] using cov
    have vn : v ≠ 0 := by intro vv; subst v; simpa [sphere,Metric.mem_sphere] using hv
    have pos := metricSquare_pos (hp p (hKI pk)) vn
    have hH : 0 < ordinaryHessian (normalSquare B) (p,p) v := by rw [df]; positivity
    apply mem_interior_iff_mem_nhds.mpr
    exact (ordinary_cont (normalSquare B) (p,p) v sr).preimage_mem_nhds (lt_mem_nhds hH)
  obtain ⟨R,hr,subR⟩ := hc.exists_thickening_subset_open isOpen_interior sub
  refine ⟨R,hr,?_⟩
  intro p pk q hq v hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,abs_of_nonneg (norm_nonneg v),norm_ne_zero_iff.mpr hv]
  have inc : ((p,q),u) ∈ Metric.thickening R C := Metric.mem_thickening_iff.mpr
    ⟨((p,p),u),⟨⟨p,pk,rfl⟩,by simpa [sphere,Metric.mem_sphere] using hu⟩,by simpa [Prod.dist_eq,hr] using hq⟩
  have g' : 0 < ordinaryHessian (normalSquare B) (p,q) u :=
    (interior_subset (s := {w : Phase m × Coord m | 0 < ordinaryHessian (normalSquare B) w.1 w.2}) (subR inc))
  rw [show u = ‖v‖⁻¹ • v from rfl,ordinary_smul] at g'
  exact pos_of_mul_pos_right g' (sq_nonneg _)
#print axioms compact_positive_ordinary_hessian
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
