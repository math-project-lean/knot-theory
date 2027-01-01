import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06DiagonalLogDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06UniformBarrier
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
theorem Hess_smul (F : Phase m → ℝ) (z : Phase m) (v : Coord m) (a : ℝ) :
    geodesicHessian g F z (a • v) = a^2 * geodesicHessian g F z v := by
  have h : ((0,a • v) : Phase m) = a • (0,v) := by simp
  have h' : ((0,acceleration g z.2 (a • v)) : Phase m) = a^2 • (0,acceleration g z.2 v) := by
    rw [acceleration_smul]; simp
  simp only [geodesicHessian,h,h',map_smul,_root_.smul_apply,smul_eq_mul]
  ring
theorem Hess_continuous (B : GC05Data D) (hi : IsOpen I) (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hp : ∀ p ∈ I, (g p).PosDef) (z : Phase m) (hz : z ∈ B.chart.target) (v : Coord m) :
    ContinuousAt (fun w : Phase m × Coord m => geodesicHessian g (normalSquare B) w.1 w.2) (z,v) := by
  let F := normalSquare B
  have f : ContDiffAt ℝ ∞ F z := ((normal_square_laws B hi hs).1 _ hz).contDiffAt (B.chart.open_target.mem_nhds hz)
  have dF := f.fderiv_right (m := ∞) (by simp)
  have ddF := dF.fderiv_right (m := ∞) (by simp)
  have V : ContinuousAt (fun w : Phase m × Coord m => ((0,w.2) : Phase m)) (z,v) := continuousAt_const.prodMk continuousAt_snd
  have dC := ddF.continuousAt.comp (continuousAt_fst (p := (z,v)))
  have ev := (dC.clm_apply V).clm_apply V
  have T : ContinuousAt (fun w : Phase m × Coord m => (w.1.2,w.2)) (z,v) := continuousAt_fst.snd.prodMk continuousAt_snd
  have hin := (B.target_box hz).2
  have ac0 : ContinuousAt (fun w : Phase m => acceleration g w.1 w.2) (z.2,v) := (spray_contDiffAt g (z.2,v) (hs _ hin) (hp _ hin).det_pos.ne').continuousAt.snd
  have acc : ContinuousAt (fun w : Phase m × Coord m => acceleration g w.1.2 w.2) (z,v) := ContinuousAt.comp (g := fun w : Phase m => acceleration g w.1 w.2) (f := fun w : Phase m × Coord m => (w.1.2,w.2)) ac0 T
  have last := (dF.continuousAt.comp (continuousAt_fst (p := (z,v)))).clm_apply ((continuousAt_const (y := (0 : Coord m))).prodMk acc)
  exact ev.add last
theorem compact_positive_covariant_hessian (A : GC04Data D) (B : GC05Data D) (hK : IsCompact K)
    (hio : I ⊆ O) (hi : IsOpen I) (hKI : K ⊆ I) (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hp : ∀ p ∈ I, (g p).PosDef) :
    ∃ R > 0, ∀ p ∈ K, ∀ q, dist q p < R → ∀ v : Coord m, v ≠ 0 →
      0 < geodesicHessian g (normalSquare B) (p,q) v := by
  let sphere := Metric.sphere (0:Coord m) 1
  let diag := (fun p : Coord m => (p,p)) '' K
  let C := diag ×ˢ sphere
  have hc : IsCompact C := (hK.image (continuous_id.prodMk continuous_id)).prod (isCompact_sphere _ _)
  let good := interior {w : Phase m × Coord m | 0 < geodesicHessian g (normalSquare B) w.1 w.2}
  have sub : C ⊆ good := by
    rintro ⟨z,v⟩ ⟨⟨p,pk,rfl⟩,hv⟩
    have src : (p,0) ∈ B.chart.source := B.source_eq ▸ in_tube pk (by simpa using B.positive)
    have ep : B.chart (p,0) = (p,p) := by rw [B.forward]; exact Prod.ext rfl (A.zero p pk)
    have tgt := B.chart.map_source src
    rw [ep] at tgt
    obtain ⟨iz,diz⟩ := actual_diagonal_log_derivative A B hio p pk (hs _ (hKI pk)) (hp _ (hKI pk)).det_pos.ne'
    have sy : (g p).transpose = g p := by ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hp p (hKI pk)).isHermitian i) j
    have df := phase_energy_hessian B p v sy iz diz tgt (normal_square_laws B hi hs).1
    have vn : v ≠ 0 := by intro vv; subst v; simpa [sphere,Metric.mem_sphere] using hv
    have pos := metricSquare_pos (hp p (hKI pk)) vn
    have hH : 0 < geodesicHessian g (normalSquare B) (p,p) v := by rw [df]; positivity
    apply mem_interior_iff_mem_nhds.mpr
    exact (Hess_continuous B hi hs hp (p,p) tgt v).preimage_mem_nhds (lt_mem_nhds hH)
  obtain ⟨R,hr,subR⟩ := hc.exists_thickening_subset_open isOpen_interior sub
  refine ⟨R,hr,?_⟩
  intro p pk q hq v hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,abs_of_nonneg (norm_nonneg v),norm_ne_zero_iff.mpr hv]
  have inc : ((p,q),u) ∈ Metric.thickening R C := Metric.mem_thickening_iff.mpr
    ⟨((p,p),u),⟨⟨p,pk,rfl⟩,by simpa [sphere,Metric.mem_sphere] using hu⟩,by simpa [Prod.dist_eq,hr] using hq⟩
  have g' : 0 < geodesicHessian g (normalSquare B) (p,q) u :=
    (interior_subset (s := {w : Phase m × Coord m | 0 < geodesicHessian g (normalSquare B) w.1 w.2}) (subR inc))
  rw [show u = ‖v‖⁻¹ • v from rfl,Hess_smul] at g'
  exact pos_of_mul_pos_right g' (sq_nonneg _)
#print axioms compact_positive_covariant_hessian
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
