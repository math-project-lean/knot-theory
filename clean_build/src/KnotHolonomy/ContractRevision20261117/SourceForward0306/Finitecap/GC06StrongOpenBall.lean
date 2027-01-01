import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06StrongBalls
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06AllSpeedUnique
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
structure StrongNormalBall (B : GC05Data D) (U : Set (Coord m)) (p : Coord m) (c window : ℝ) : Prop where
  center : p ∈ pathBall g U p c
  isOpen : IsOpen (pathBall g U p c)
  contained : pathBall g U p c ⊆ Metric.ball p window
  connects : ∀ x ∈ pathBall g U p c, ∀ y ∈ pathBall g U p c, (x,y) ∈ B.chart.target ∧
    (normalPath B (x,y) 0).1 = x ∧ (normalPath B (x,y) 1).1 = y ∧
    ∀ t ∈ Icc (0:ℝ) 1, (normalPath B (x,y) t).1 ∈ pathBall g U p c ∧
      HasDerivAt (normalPath B (x,y)) (spray g (normalPath B (x,y) t)) t
  unique : ∀ Y : ℝ → Phase m, (∀ t ∈ Icc (0:ℝ) 1, (Y t).1 ∈ pathBall g U p c ∧
    HasDerivAt Y (spray g (Y t)) t) → EqOn Y (normalPath B ((Y 0).1,(Y 1).1)) (Icc 0 1)
theorem strong_open_balls (A : GC04Data D) (B : GC05Data D) (hK : IsCompact K) (hKI : K ⊆ I) (hi : IsOpen I) (hio : I ⊆ O)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (window : ℝ) (hw : 0 < window) (U : Set (Coord m)) (iU : I ⊆ U) (gu : ∀ x ∈ U, ∀ i j, ContinuousAt (fun y => g y i j) x) :
    ∃ c > 0, ∀ p ∈ K, StrongNormalBall B U p c window := by
  obtain ⟨δ,hd,u⟩ := all_speed_uniqueness A B hK hs hp
  obtain ⟨c,hc,balls⟩ := small_path_balls A B hK hKI hi hio hs hp (min window δ) (lt_min hw hd) U iU gu
  refine ⟨c,hc,?_⟩
  intro p pk
  obtain ⟨fit,connects⟩ := balls p pk
  have unique (Y) (hY : ∀ t ∈ Icc (0:ℝ) 1, (Y t).1 ∈ pathBall g U p c ∧ HasDerivAt Y (spray g (Y t)) t) :=
    u p pk Y (fun t ht => ⟨(Metric.mem_ball.mp (fit (hY t ht).1)).trans_le (min_le_right _ _),(hY t ht).2⟩)
  have dd := fun x (hx : x ∈ I) i j => (hs x hx i j).differentiableAt (by simp)
  have diag := B.target_uniform (Metric.mem_thickening_iff.mpr
    ⟨(p,p),⟨p,pk,rfl⟩,show dist (p,p) (p,p) < B.targetRadius by simpa using B.targetPositive⟩)
  refine ⟨⟨rho B p p,by rwa [normal_zero A B p pk],piecewise_mono iU (genuine_competitor A B hi dd hp p p diag)⟩,?_,
    fun x hx => (Metric.mem_ball.mp (fit hx)).trans_le (min_le_left _ _),connects,unique⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have tg := (connects x hx x hx).1
  let Y := fun _ : ℝ => (x,(0:Coord m))
  have YY : ∀ t ∈ Icc (0:ℝ) 1, (Y t).1 ∈ pathBall g U p c ∧ HasDerivAt Y (spray g (Y t)) t :=
    fun t _ => ⟨hx,by simpa only [Y,spray_zero] using (hasDerivAt_const t x).prodMk (hasDerivAt_const t (0:Coord m))⟩
  have eq0 := unique Y YY (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
  have eq := (normalPath_laws A B (x,x) tg).1
  change (x,(0:Coord m)) = normalPath B (x,x) 0 at eq0
  have vel : (B.chart.symm (x,x)).2 = 0 := (congrArg Prod.snd (eq0.trans eq)).symm
  have rho0 : rho B x x = 0 := by simp [rho,normalSquare,vel,metricSquare]
  obtain ⟨l,hl,fromP⟩ := hx
  have ct := ((normal_square_laws B hi hs).1.continuousOn.sqrt.continuousAt (B.chart.open_target.mem_nhds tg)).comp
    (f := fun y : Coord m => (x,y)) (continuousAt_const.prodMk continuousAt_id)
  have pos : rho B x x < c-l := rho0 ▸ sub_pos.mpr hl
  have hn : ∀ᶠ y in 𝓝 x, rho B x y < c-l := ct.preimage_mem_nhds (gt_mem_nhds pos)
  have nt : ∀ᶠ y in 𝓝 x, (x,y) ∈ B.chart.target := (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (B.chart.open_target.mem_nhds tg)
  filter_upwards [hn,nt] with y small ty
  exact ⟨l + rho B x y,by linarith,.join fromP (piecewise_mono iU (genuine_competitor A B hi dd hp x y ty))⟩
#print axioms strong_open_balls
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
